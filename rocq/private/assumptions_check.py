#!/usr/bin/env python3
"""Runs `Print Assumptions` on every declaration in a rocq_library target and
fails if anything beyond an explicit allowlist is load-bearing (issues #45, #57).

A proof that is green but rests on an `Admitted` obligation or a project-local
`Axiom` is exactly a vacuous verification -- the guarantee is not enforced on
the path that executes. Coq computes the transitive closure natively:
`Print Assumptions thm.` prints `Closed under the global context` for a clean
theorem, or an `Axioms:` block naming everything it depends on (an `Admitted`
proof shows up as an axiom named after the theorem itself).

Declarations are enumerated from the COMPILED module, not from the source
text: `Search _ inside <module>.` lists every constant, inductive and
constructor the kernel accepted, including `Example`, `Definition ... Admitted.`,
`#[local]`/`Local` forms, `Program` constants, nested modules and top-level
`Axiom`s. An earlier version matched six source keywords with a regex and
returned 0 when the regex found nothing, so a file of only `Example`/`Axiom`
declarations passed without coqc ever running (#57). An empty enumeration is
now a failure.

Each query's output goes to its own file via `Redirect`, so one query's output
can never be attributed to another declaration.

The audited file must not be able to change what these queries print or skip:
- It is loaded with `Require`, not `Require Import`, so its notations and
  exported settings do not apply here. Settings that do carry over (`Global`)
  are set back in the preamble, and a search blacklist entry, which hides names
  from `Search`, fails the check.
- `Search` and `Print Assumptions` (and `rocqchk -o`) do not see inside functor
  bodies and module types, nor what the signature of a sealed module (`M : S`)
  leaves out. Each one fails the check unless the allowlist names it.
- A file can switch universe checking off for the files loaded after it. The
  project's files and their deps are loaded one by one to catch that.
- `Print Assumptions` relies on marks that coqc sets when a kernel check is
  off, and `Qed` drops the mark of an `abstract` subproof. So `rocqchk`, which
  checks compiled proofs again and has no such switch, runs on the same files.
  Its own list of axioms, by internal path, must be covered by the allowlist too.
- Neither of the two sees that a module was included or applied with universe
  checking off, which proves False without a trace in the .vo file. So the
  sources of the project files, also of those behind `deps`, must not contain
  what can switch a check off or run commands from elsewhere: `refused_words`.
  The rule does the same for compiler flags. A compile can write to any file
  (`Print Universes "x.v"`), so the rule has each source scanned before it is
  compiled (`--scan-source`). The audit reads those reports and fails if a
  source is no longer the one that was scanned.
- An allowlist entry matches a library axiom by any suffix of its full path,
  but something declared in the project only as `project:<full path>` (with its
  kind for modules, e.g. `project:functor:<full path>`). Otherwise
  a project axiom could pass under the name of an allowed Stdlib axiom.

Scope: the files of the targets in `deps`. A file in a subdirectory comes with
the logical prefix of that directory. Known limit: a statement that mentions an
unproven constant of a file outside `deps`, while its proof does not use it, is
not reported, because `Print Assumptions` looks at the proof.
"""
import argparse
import atexit
import hashlib
import json
import os
import re
import secrets
import shutil
import subprocess
import sys
import tempfile

_CLEAN = "Closed under the global context"

# A `Search` result line: "<qualid>: <type>". Rocq identifiers may be
# Unicode (`α_bad`), so the name is any run of non-space, non-colon
# characters. Continuation lines of a wrapped type start with whitespace and
# are skipped; any other top-level line is unparsed and fails the check.
_SEARCH_LINE_RE = re.compile(r"^([^\s:]+)\s*:(?:\s|$)")

_PREAMBLE = [
    # One statement per line, however long: a line break moves its type away.
    "Set Printing Width 1000000000.",
    "Set Printing Depth 1000000000.",
    # Lists modules as pairs of a keyword and a name, without any types. Rocq
    # also falls back to this form when it cannot print a type.
    "Set Short Module Printing.",
    "Unset Search Output Name Only.",
    # Search hides these name patterns by default; an Admitted lemma named
    # Private_foo would otherwise never be checked.
    'Remove Search Blacklist "_subproof" "_subterm" "Private_".',
    # From Rocq 9.1 on, Search leaves out Local lemmas. 9.0 ignores this line.
    "Unset Search Blacklist Locals.",
]

# Marks an allowlist entry for something declared in the project, so that an
# entry meant for a library axiom can never match a project one.
_PROJECT = "project:"
_IMPREDICATIVE_SET = "-impredicative-set"

# `Unset Universe Checking` and the like. `Declare ML Module` and Elpi programs
# could do the same without the word.
_REFUSED_WORDS = ("Checking", "ML", "Elpi", "elpi")

# The whole text of a good report on a source with this SHA-256.
_SCAN_CLEAN = "assumptions_check source scan: nothing refused in {}\n"

_STDLIB_ROOTS = ("Stdlib", "Corelib", "Coq")

# What a short `Print Module` lists; any other word there fails the check.
_LISTED = ("Definition", "Parameter", "Inductive", "CoInductive", "Variant", "Record")
_LABEL_RE = re.compile(r"[^\W\d][\w']*")


def parse_listing(words):
    """Parse `KEYWORD NAME ... End`: ([submodules], [module types], rest) or None.

    Words are read strictly in pairs: `Module`, `End` and `Struct` are also
    valid names of definitions.
    """
    submodules, module_types = [], []
    i = 0
    while i < len(words):
        if words[i] == "End":
            return submodules, module_types, words[i + 1 :]
        found = None
        if words[i : i + 2] == ["Module", "Type"]:
            found = module_types
            i += 1
        elif words[i] == "Module":
            found = submodules
        elif words[i] not in _LISTED:
            return None
        if i + 1 >= len(words) or not _LABEL_RE.fullmatch(words[i + 1]):
            return None
        if found is not None:
            found.append(words[i + 1])
        i += 2
    return None


def parse_print_module(text):
    """Parse one `Print Module` output, printed with `Short Module Printing`.

    Returns (kind, [submodules], [module types]) with kind "functor",
    "sealed module" or None, or None if the text is not a complete listing.
    """
    words = text.split()
    if len(words) < 4 or words[0] != "Module" or words[2] not in (":", ":="):
        return None
    after = words[3:]
    if after[0] in ("Functor", "Funsig") and after[1:2] and after[1].startswith("("):
        return "functor", [], []
    kind = None
    if words[2] == ":" and (after[0] != "Sig" or after[1:2] in ([], [":="], ["with"])):
        # `M : S` prints the signature's name. An alias or an applied functor
        # prints its content instead, as `Sig ... End`, which hides nothing.
        kind = "sealed module"
        if ":=" not in after:
            return kind, [], []
        after = after[after.index(":=") + 1 :]
        if after[:1] != ["Struct"]:
            return (kind, [], []) if after and "Struct" not in after else None
    elif after[0] != ("Sig" if words[2] == ":" else "Struct"):
        return None
    listing = parse_listing(after[1:])
    if listing is None:
        return None
    submodules, module_types, rest = listing
    if words[2] == ":" and kind is None:
        # The alias or application itself, and nothing with a body of its own.
        if len(rest) < 2 or rest[0] != ":=" or not all(re.fullmatch(r"\(*[\w'.]+\)*", w) for w in rest[1:]):
            return None
        if rest[1] in ("Struct", "Functor"):
            return None
    elif rest:
        return None
    return kind, submodules, module_types


def is_ambiguous(path, libraries):
    """Whether `path` could be in two files: `x.v`, in modules M.N, and `x/M/N.v`.

    Rocq loads both if M is sealed, and gives both constants the same path.
    """
    return sum(path.startswith(library + ".") for library in libraries) > 1


def resolve_axiom(name, text, libraries):
    """The full path of the axiom printed as `name`, or None if that is unsure.

    `text` is what `Locate Term` says. Rocq prints a constant that has no name
    in this context (hidden by a sealed functor, say) with its internal path,
    and `Locate` may then answer with another constant whose path ends the same.
    """
    m = re.match(r"Constant (\S+)(?:\s+\(shorter name to refer to it in current context is (\S+)\))?", text)
    if not m:
        return None
    path, shorter = m.groups()
    if is_ambiguous(path, libraries):
        return None
    if path == name:
        return path
    if any(name.startswith(library + ".") for library in libraries):
        return None  # already a full path, but of something else
    return path if shorter in (None, name) else None


def is_project_path(path, prefixes, modules):
    """Whether `path` was declared in project code rather than in a library."""
    if any(path.startswith(m + ".") for m in modules):
        return True
    for prefix in prefixes:
        if prefix:
            if path.startswith(prefix + "."):
                return True
        elif path.split(".", 1)[0] not in _STDLIB_ROOTS:
            return True
    return False


def opaque_entry(kind, path):
    """The entry for a functor, module type or sealed module.

    It names the kind: a theorem may have the same name as a functor.
    """
    return "{}{}:{}".format(_PROJECT, kind.replace(" ", "-"), path)


def allowlist_entry(path, prefixes, modules):
    """The entry that allows exactly `path`."""
    return _PROJECT + path if is_project_path(path, prefixes, modules) else path


def is_allowed(path, allowed, prefixes, modules):
    if is_project_path(path, prefixes, modules):
        return _PROJECT + path in allowed
    parts = path.split(".")
    return any(".".join(parts[i:]) in allowed for i in range(len(parts)))


def short_name(name, modules):
    """`name` without the audited module's own prefix, if there is one module."""
    if len(modules) == 1:
        parts = modules[0].split(".")
        for i in range(len(parts)):
            prefix = ".".join(parts[i:]) + "."
            if name.startswith(prefix):
                return name[len(prefix):]
    return name


class UnreadableOutput(Exception):
    pass


_NAME_RE = re.compile(r"[^\W\d][\w']*(?:\.[^\W\d][\w']*)*")


def checked_names(names):
    """`names`, each of which goes into a query, so it must be only a name.

    Text from a string literal could otherwise add commands to the query.
    """
    for name in names:
        if not _NAME_RE.fullmatch(name):
            raise UnreadableOutput("not a name: {!r}".format(name[:200]))
    return names


def refuse_unusual_whitespace(text):
    """Raise if `text` has whitespace other than space, tab and newline.

    Rocq allows a no-break space in names, while Python counts it as
    whitespace. `foo` and `foo` plus such a space would look the same.
    """
    for i, c in enumerate(text):
        if c.isspace() and c not in " \t\n":
            line = text[text.rfind("\n", 0, i) + 1 :].split("\n", 1)[0]
            raise UnreadableOutput("unusual whitespace U+{:04X} in {!r}".format(ord(c), line[:200]))
    return text


def read_output(path):
    """Read a file written by Rocq; every query result goes through here."""
    with open(path, encoding="utf-8", newline="") as f:
        return refuse_unusual_whitespace(f.read())


def parse_search_output(text):
    """Parse a `Search` output.

    Returns (names, unparsed): declaration names deduplicated in order, and
    every non-indented, non-empty line that did not parse. The caller fails on
    a non-empty `unparsed` -- a line the parser cannot read is a declaration
    that would otherwise go unchecked.
    """
    names = []
    unparsed = []
    seen = set()
    for line in text.splitlines():
        if not line.strip() or line[0].isspace() or line.startswith('(use "About" for '):
            continue
        m = _SEARCH_LINE_RE.match(line)
        if not m:
            unparsed.append(line)
        elif m.group(1) not in seen:
            seen.add(m.group(1))
            names.append(m.group(1))
    return names, unparsed


# The headings `Print Assumptions` prints. Any other line is an entry.
_SECTIONS = ("Axioms:", "Section Variables:", "Opaque constants:", "Transparent constants:", "Theory:")


def parse_assumptions(text):
    """Parse one `Print Assumptions` output. Returns (is_clean, [entries]).

    Entries under `Axioms:` that look like `name : type` contribute `name`
    (matchable against the allowlist). Any other line -- e.g. `foo is assumed
    to be guarded.`, or a line under another section header -- is kept whole,
    prefixed with its section, so it cannot match an allowlist entry by accident.
    """
    stripped = text.strip()
    if stripped == _CLEAN:
        return True, []
    if not stripped:
        return False, ["<empty Print Assumptions output>"]
    entries = []
    section = None
    for line in text.splitlines():
        if not line.strip() or line[0].isspace():
            continue
        if line in _SECTIONS:
            section = line[:-1]
            continue
        # Details of the axiom above it: a `match` on a proof of False.
        if section == "Axioms" and re.fullmatch(r"used in \S+ to prove", line):
            continue
        # A name whose type starts on the next line prints as `name :`.
        if section == "Axioms" and " : " in line + " ":
            entries.append((line + " ").split(" : ", 1)[0].strip())
        else:
            entries.append("[{}] {}".format(section or "?", line.strip()))
    if not entries:
        entries.append("<unparsed Print Assumptions output: {!r}>".format(stripped[:200]))
    return False, entries


_SUMMARY = (
    "Axioms",
    "Constants/Inductives relying on type-in-type",
    "Constants/Inductives relying on unsafe (co)fixpoints",
    "Inductives whose positivity is assumed",
)


def parse_context_summary(text):
    """Parse the summary of `rocqchk -o`: {heading: [full internal paths]}."""
    summary = {}
    entries = None
    lines = refuse_unusual_whitespace(text).split("\n")
    start = lines.index("* Axioms:") if "* Axioms:" in lines else None
    if start is None:
        start = lines.index("* Axioms: <none>") if "* Axioms: <none>" in lines else len(lines)
    for line in lines[start:]:
        if line.startswith("* "):
            heading, _, rest = line[2:].partition(":")
            if heading not in _SUMMARY or heading in summary or rest.strip() not in ("", "<none>"):
                raise UnreadableOutput("rocqchk printed {!r}".format(line[:200]))
            entries = summary[heading] = []
        elif line.strip():
            if entries is None or not line.startswith("    "):
                raise UnreadableOutput("rocqchk printed {!r}".format(line[:200]))
            entries.append(line.strip())
    if set(summary) != set(_SUMMARY):
        raise UnreadableOutput("rocqchk printed no complete summary")
    return summary


def refused_words(text):
    """(line, word) for all that may switch a kernel check off in this source.

    It does not tell comments and strings from code: a mistake there would be a
    way past it. `Load`, which runs another file, is also a common name. As a
    command it starts a sentence, so it is accepted right after `(*` and after
    characters that end neither a sentence, a comment, a string nor a prefix
    such as `Time`.
    """
    found = []
    for m in re.finditer(r"[A-Za-z0-9_']+", text):
        word = m.group()
        if word[0] in "0123456789'":  # `0x5Load` is a number and a word
            word = next((w for w in _REFUSED_WORDS + ("Load",) if word.endswith(w)), word)
        before = text[: m.start()].rstrip(" \t\r\n") if word == "Load" else ""
        if word in _REFUSED_WORDS or (word == "Load" and not before.endswith(("(*", "|", "=", "(", ",", ">"))):
            found.append((text.count("\n", 0, m.start()) + 1, word))
    return found


def scan_source(source, out):
    """Report on one source; the build goes on, only an audit fails on it."""
    with open(source, "rb") as f:
        data = f.read()
    refused = refused_words(data.decode("utf-8", errors="replace"))
    clean = _SCAN_CLEAN.format(hashlib.sha256(data).hexdigest())
    with open(out, "w", encoding="utf-8") as f:
        f.write("".join("{}:{}: {}\n".format(source, line, word) for line, word in refused) or clean)


def run_coqc(coqc, qflags, driver_path, outdir):
    # A warning, e.g. for a deprecated lemma, would end up in the query output.
    cmd = [coqc, "-q", "-w", "-all", "-output-directory", outdir]
    for qspec in qflags:
        physical, logical = qspec.split(":", 1)
        cmd += ["-Q", physical, logical]
    cmd.append(driver_path)
    return subprocess.run(cmd, capture_output=True, encoding="utf-8", errors="replace")


def compiled_files(library, qflags):
    """The files that `library` can be loaded from, given these -Q pairs."""
    found = set()
    for qspec in qflags:
        physical, logical = qspec.split(":", 1)
        if not logical or library.startswith(logical + "."):
            rest = library[len(logical) + 1 :] if logical else library
            vo = os.path.join(physical, *rest.split(".")) + ".vo"
            if os.path.exists(vo):
                found.add(os.path.realpath(vo))
    return found


def run_rocqchk(coqc, qflags, libraries, impredicative, cwd):
    """Run the checker that ships next to coqc on exactly these libraries."""
    cmd = [os.path.join(os.path.dirname(os.path.abspath(coqc)), "coqchk"), "-silent", "-o"]
    if impredicative:
        cmd.append(_IMPREDICATIVE_SET)
    for q in qflags:
        physical, logical = q.split(":", 1)
        cmd += ["-Q", os.path.abspath(physical), logical]
    for library in libraries:
        cmd += ["-norec", library]
    return subprocess.run(cmd, capture_output=True, encoding="utf-8", errors="replace", cwd=cwd)


def query(args, requires, workdir, stem, commands, setup=()):
    """Runs each command with its output redirected. Returns (proc, [text])."""
    stem = "assumptions_check_" + stem
    driver = os.path.join(workdir, stem + ".v")
    with open(driver, "w", encoding="utf-8") as f:
        lines = requires + _PREAMBLE + list(setup)
        lines += ['Redirect "{}_{}" {}'.format(stem, i, c) for i, c in enumerate(commands)]
        f.write("\n".join(lines) + "\n")
    proc = run_coqc(args.coqc, args.qflag, driver, workdir)
    texts = []
    if proc.returncode == 0:
        for i in range(len(commands)):
            texts.append(read_output(os.path.join(workdir, "{}_{}.out".format(stem, i))))
    return proc, texts


def driver_failed(proc, what):
    sys.stderr.write(proc.stdout)
    sys.stderr.write(proc.stderr)
    sys.stderr.write(
        "\nassumptions_check: {} driver failed to compile (coqc exit code {}) -- the generated "
        "Require Import / names didn't resolve. This is a build problem, not "
        "an axiom finding. Check --qflag / --module.\n".format(what, proc.returncode)
    )
    return 1


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--coqc", required=True)
    ap.add_argument("--qflag", action="append", default=[], help="physical:logical pairs for -Q")
    ap.add_argument("--module", action="append", default=[], help="compiled file:logical_prefix pairs to audit")
    ap.add_argument(
        "--module-target",
        action="append",
        default=[],
        help="the target of each --module, in the same order; without it all modules count as one target",
    )
    ap.add_argument(
        "--scan",
        action="append",
        default=[],
        help="report:source, the --scan-source report of every project source behind the modules, also of indirect deps",
    )
    ap.add_argument(
        "--compiled", action="append", default=[], help="every compiled project file that `deps` provide, also indirectly"
    )
    ap.add_argument("--allowed-axiom", action="append", default=[])
    ap.add_argument(
        "--project-prefix",
        action="append",
        default=[],
        help="logical prefix of project code; axioms under it are allowed as project:<full path> only",
    )
    ap.add_argument("--driver-out", required=True)
    ap.add_argument("--report-out", required=True)
    ap.add_argument("--marker-out", required=True)
    args = ap.parse_args()

    allowed = set(args.allowed_axiom)
    project_prefixes = set(args.project_prefix)

    modules = []
    compiled = {}
    for spec in args.module:
        vo_path, logical_prefix = spec.split(":", 1)
        project_prefixes.add(logical_prefix)
        module_basename = os.path.basename(vo_path)[: -len(".vo")]
        module_path = "{}.{}".format(logical_prefix, module_basename) if logical_prefix else module_basename
        # `foo.bar/x.v` would be mistaken for `foo/bar/x.v`.
        parts = logical_prefix.split(".") if logical_prefix else []
        if not all(_LABEL_RE.fullmatch(p) for p in parts + [module_basename]):
            sys.stderr.write(
                "assumptions_check: FAILED -- {} has no valid module name ({}). Its file and "
                "directory names must be Rocq identifiers.\n".format(vo_path, module_path)
            )
            return 1
        if module_path in modules:
            sys.stderr.write(
                "assumptions_check: FAILED -- two sources map to the module {}; only one "
                "of them would be checked.\n".format(module_path)
            )
            return 1
        modules.append(module_path)
        compiled[module_path] = os.path.realpath(vo_path)

    if not modules:
        sys.stderr.write("assumptions_check: FAILED -- no source modules in deps; nothing would be checked.\n")
        return 1

    if args.module_target and len(args.module_target) != len(modules):
        sys.stderr.write("assumptions_check: FAILED -- --module and --module-target differ in number.\n")
        return 1

    if len(set(args.scan)) < len(modules):
        sys.stderr.write("assumptions_check: FAILED -- fewer --scan reports than modules; some would go unread.\n")
        return 1
    refused = []
    for scan in args.scan:
        report, source = scan.split(":", 1)
        with open(report, encoding="utf-8", errors="replace", newline="") as f:
            text = f.read()
        with open(source, "rb") as f:
            clean = _SCAN_CLEAN.format(hashlib.sha256(f.read()).hexdigest())
        if text != clean:
            # Refused words, or else the source or its report has changed.
            words = [x for x in text.splitlines() if x.startswith(source + ":")]
            refused += words or ["{} was changed after it was scanned".format(source)]
    if refused:
        sys.stderr.write(
            "assumptions_check: FAILED -- these can switch a kernel check off, or run commands that "
            "do, without a trace in the compiled file. Comments count too. Remove or rename them "
            "(for one definition, `#[bypass_check(...)]` is reported like an axiom):\n"
        )
        for line in refused:
            sys.stderr.write("  {}\n".format(line))
        return 1

    # With an empty logical prefix, a project file can take a library's root name.
    for qspec in args.qflag:
        physical, logical = qspec.split(":", 1)
        # Exact names: a directory `coq` is not `Coq`, also on macOS.
        entries = os.listdir(physical or ".") if not logical and os.path.isdir(physical or ".") else []
        for root in _STDLIB_ROOTS:
            if root in entries or root + ".vo" in entries:
                sys.stderr.write(
                    "assumptions_check: FAILED -- {} contains a module named {}, which "
                    "cannot be told apart from the library.\n".format(physical or ".", root)
                )
                return 1

    # coqc picks one if two directories provide a module; it may not be ours.
    for m in modules:
        found = compiled_files(m, args.qflag)
        if len(found) != 1:
            sys.stderr.write(
                "assumptions_check: FAILED -- expected one compiled file for {}, found {}: {}\n".format(
                    m, len(found), ", ".join(sorted(found)) or "none"
                )
            )
            return 1
        if found != {compiled[m]}:
            sys.stderr.write(
                "assumptions_check: FAILED -- {} would be loaded from {}, not from {}.\n".format(
                    m, found.pop(), compiled[m]
                )
            )
            return 1

    project_qflags = [q for q in args.qflag if q.split(":", 1)[1] in project_prefixes]
    requires = ["Require {}.".format(m) for m in modules]
    workdir = tempfile.mkdtemp(prefix="assumptions_check_")
    atexit.register(shutil.rmtree, workdir, ignore_errors=True)

    # Pass 1: enumerate declarations from the compiled modules.
    enum_driver = os.path.join(workdir, "assumptions_check_enumerate.v")
    with open(enum_driver, "w", encoding="utf-8") as f:
        lines = requires + _PREAMBLE
        for i, m in enumerate(modules):
            lines.append('Redirect "decls_{}" Search _ inside {}.'.format(i, m))
        f.write("\n".join(lines) + "\n")
    proc = run_coqc(args.coqc, args.qflag, enum_driver, workdir)
    if proc.returncode != 0:
        return driver_failed(proc, "enumeration")

    all_names = []
    targets = args.module_target or [", ".join(modules)] * len(modules)
    measured = set()  # targets with a declaration
    for i in range(len(modules)):
        out = os.path.join(workdir, "decls_{}.out".format(i))
        if not os.path.exists(out):
            sys.stderr.write("assumptions_check: FAILED -- coqc wrote no Search output for {}.\n".format(modules[i]))
            return 1
        names, unparsed = parse_search_output(read_output(out))
        if unparsed:
            sys.stderr.write(
                "assumptions_check: FAILED -- unparsed Search output for {}; "
                "these declarations would go unchecked:\n".format(modules[i])
            )
            for line in unparsed:
                sys.stderr.write("  {}\n".format(line))
            return 1
        if names:
            measured.add(targets[i])
        for name in checked_names(names):
            if name not in all_names:
                all_names.append(name)

    # Each target, not the sum: next to a clean target, one that only re-exports
    # unproven files would look checked.
    empty = [t for t in dict.fromkeys(targets) if t not in measured]
    if empty:
        report = {"declarations_checked": len(all_names), "theorems": {}}
        with open(args.report_out, "w", encoding="utf-8") as f:
            json.dump(report, f, indent=2)
        with open(args.driver_out, "w", encoding="utf-8") as f:
            f.write("\n".join(requires) + "\n")
        sys.stderr.write(
            "assumptions_check: FAILED -- found no declarations in {}. "
            "Refusing to pass a target that was never measured. If it only re-exports other "
            "files, list the targets that compile them in deps instead.\n".format(", ".join(empty))
        )
        return 1

    # A file may switch universe checking off for whatever is loaded after it.
    # Load the files in the same order, one by one, and look after each.
    proc, texts = query(args, requires, workdir, "libraries", ["Print Libraries."])
    if proc.returncode != 0:
        return driver_failed(proc, "library listing")
    loaded = [x.strip() for x in texts[0].split("\n")[1:] if x.strip()]
    # Only the real library is trusted, not a project file under its root name.
    libraries = [
        x
        for x in loaded
        if x.split(".", 1)[0] not in _STDLIB_ROOTS
        or x in modules
        or is_project_path(x, project_prefixes, modules)
    ]
    if not set(modules) <= set(libraries):
        sys.stderr.write("assumptions_check: FAILED -- unparsed Print Libraries output:\n{}\n".format(texts[0]))
        return 1
    # Any other project file, e.g. one that another target left in the output
    # folder, was compiled from a source and with flags that nobody looked at.
    declared = {os.path.realpath(f) for f in args.compiled} | set(compiled.values())
    for library in loaded:
        if compiled_files(library, project_qflags):
            found = compiled_files(library, args.qflag)
            if len(found) != 1 or not found <= declared:
                sys.stderr.write(
                    "assumptions_check: FAILED -- {} is loaded from {}, which no target in deps "
                    "provides. Add the target that compiles it to the deps of the one that uses "
                    "it.\n".format(library, " or ".join(sorted(found)))
                )
                return 1
    steps = []
    for i, library in enumerate(libraries):
        steps += ["Require {}.".format(library)] + _PREAMBLE[:2]
        steps.append('Redirect "flags_{}" Print Typing Flags.'.format(i))
    proc, _ = query(args, steps, workdir, "flags", [])
    if proc.returncode != 0:
        return driver_failed(proc, "typing flags")
    for i, library in enumerate(libraries):
        if "check_universes: true" not in read_output(os.path.join(workdir, "flags_{}.out".format(i))):
            sys.stderr.write(
                "assumptions_check: FAILED -- {} leaves universe checking off for the files "
                "loaded after it; their proofs cannot be trusted.\n".format(library)
            )
            return 1

    # Check the compiled files again, without trusting what coqc recorded.
    project = [x for x in libraries if x in modules or compiled_files(x, project_qflags)]
    # -impredicative-set changes the logic: with it, some classical axioms prove
    # False. So it is an assumption like any other and must be allowed by name.
    impredicative = False
    proc = run_rocqchk(args.coqc, args.qflag, project, False, workdir)
    if proc.returncode != 0 and _IMPREDICATIVE_SET in allowed:
        impredicative = True
        proc = run_rocqchk(args.coqc, args.qflag, project, True, workdir)
    if proc.returncode != 0:
        sys.stderr.write(proc.stdout)
        sys.stderr.write(proc.stderr)
        sys.stderr.write(
            "assumptions_check: FAILED -- rocqchk rejects {}: a proof was accepted only "
            "because a kernel check was off, or rocqchk could not run (`Anomaly` above: it "
            "crashed on this file). If it needs "
            "-impredicative-set, add that flag to allowed_axioms.\n".format(" or ".join(project))
        )
        return 1

    proc_chk = proc

    # Nothing may be hidden from that enumeration. The table is printed with one
    # entry added that no audited file can know, so none can imitate the result.
    canary = "assumptions_check_" + secrets.token_hex(16)
    proc, texts = query(
        args,
        requires,
        workdir,
        "blacklist",
        ["Print Table Search Blacklist."],
        setup=['Add Search Blacklist "{}".'.format(canary)],
    )
    if proc.returncode != 0:
        return driver_failed(proc, "search blacklist")
    if texts[0].strip() != "Current search blacklist : : {}.".format(canary):
        sys.stderr.write(
            "assumptions_check: FAILED -- an audited file or its deps extend the search "
            "blacklist, which hides declarations from this check: {}\n".format(texts[0].strip())
        )
        return 1

    opaque = []  # (kind, full path)
    level, depth = modules, 0
    hidden = set()  # submodules of sealed modules
    while level:
        proc, texts = query(
            args, requires, workdir, "located{}".format(depth), ["Locate Module {}.".format(m) for m in level]
        )
        if proc.returncode != 0:
            return driver_failed(proc, "module lookup")
        # Only a signature can hide a submodule, and the sealed module is reported.
        missing = [m for m, t in zip(level, texts) if t.startswith("No module of ")]
        if not hidden.issuperset(missing):
            sys.stderr.write("assumptions_check: FAILED -- cannot find these modules: {}\n".format(", ".join(missing)))
            return 1
        found = [(m, t.split()[:2]) for m, t in zip(level, texts) if m not in missing]
        wrong = [m for m, words in found if words != ["Module", m]]
        if wrong:
            sys.stderr.write(
                "assumptions_check: FAILED -- Rocq finds another module instead of: {}\n".format(", ".join(wrong))
            )
            return 1
        level = [m for m, _ in found]
        proc, texts = query(
            args, requires, workdir, "modules{}".format(depth), ["Print Module {}.".format(m) for m in level]
        )
        if proc.returncode != 0:
            return driver_failed(proc, "module listing")
        next_level = []
        for m, text in zip(level, texts):
            parsed = parse_print_module(text)
            if parsed is None:
                sys.stderr.write("assumptions_check: FAILED -- unparsed Print Module output for {}.\n".format(m))
                return 1
            kind, submodules, module_types = parsed
            if kind:
                opaque.append((kind, m))
            if kind == "functor":
                continue
            opaque += [("module type", "{}.{}".format(m, t)) for t in checked_names(module_types)]
            below = ["{}.{}".format(m, sub) for sub in checked_names(submodules)]
            next_level += below
            if kind == "sealed module":
                hidden.update(below)
        level, depth = next_level, depth + 1
    unlisted_opaque = [(kind, path) for kind, path in opaque if opaque_entry(kind, path) not in allowed]
    if unlisted_opaque:
        sys.stderr.write(
            "assumptions_check: FAILED -- Print Assumptions does not see all of these; an "
            "Admitted proof inside would go unnoticed. Allow one by the name below if "
            "that is acceptable:\n"
        )
        for kind, path in unlisted_opaque:
            sys.stderr.write("  {}\n".format(opaque_entry(kind, path)))
        return 1

    # Pass 2: one Print Assumptions per declaration, each redirected to its
    # own file.
    driver_lines = requires + _PREAMBLE
    for i, name in enumerate(all_names):
        driver_lines.append('Redirect "pa_{}" Print Assumptions {}.'.format(i, name))
    with open(args.driver_out, "w", encoding="utf-8") as f:
        f.write("\n".join(driver_lines) + "\n")
    proc = run_coqc(args.coqc, args.qflag, args.driver_out, workdir)
    if proc.returncode != 0:
        return driver_failed(proc, "Print Assumptions")

    report = {
        "declarations_checked": len(all_names),
        "theorems": {},
        "impredicative_set": impredicative,
        "not_checked": [{"kind": kind, "path": path} for kind, path in opaque],
    }
    violations = []
    findings = []
    for i, name in enumerate(all_names):
        out = os.path.join(workdir, "pa_{}.out".format(i))
        if os.path.exists(out):
            is_clean, axioms = parse_assumptions(read_output(out))
        else:
            is_clean, axioms = False, ["<no Print Assumptions output>"]
        report["theorems"][short_name(name, modules)] = {
            "clean": is_clean,
            "axioms": [short_name(a, modules) for a in axioms],
        }
        if is_clean:
            continue
        findings.append((name, axioms))

    # Resolve each printed axiom name to its full path.
    printed = sorted({a for _, axioms in findings for a in axioms if not a.startswith(("[", "<"))})
    checked_names(printed)
    paths = {}
    if printed:
        proc, texts = query(args, requires, workdir, "locate", ["Locate Term {}.".format(a) for a in printed])
        if proc.returncode != 0:
            return driver_failed(proc, "Locate")
        paths = {a: resolve_axiom(a, t, loaded) for a, t in zip(printed, texts)}

    for name, axioms in findings:
        unlisted = [
            a
            for a in axioms
            if not paths.get(a) or not is_allowed(paths[a], allowed, project_prefixes, modules)
        ]
        if unlisted:
            violations.append((name, unlisted))

    with open(args.report_out, "w", encoding="utf-8") as f:
        json.dump(report, f, indent=2)

    # rocqchk lists the same things by internal path, without the names, the
    # context and the printing that the queries above depend on.
    summary = parse_context_summary(proc_chk.stderr)  # where rocqchk prints it
    unseen = []
    if "* Theory: Rewrite rules are not allowed" not in proc_chk.stderr.split("\n"):
        unseen.append("rewrite rules are allowed; they can prove False and cannot be allowed here")
    for heading in _SUMMARY:
        for path in summary[heading]:
            if any(path.startswith(m + ".") for m in modules):
                if heading != "Axioms" or _PROJECT + path not in allowed or is_ambiguous(path, loaded):
                    unseen.append("{} ({})".format(_PROJECT + path, heading))
    if unseen and not violations:
        sys.stderr.write(
            "assumptions_check: FAILED -- rocqchk finds something unproven that Print Assumptions "
            "did not report. An entry under `Axioms` can be allowed by the name below:\n"
        )
        for line in unseen:
            sys.stderr.write("  {}\n".format(line))
        return 1

    if violations:
        sys.stderr.write("assumptions_check: FAILED -- unlisted axioms/admitted obligations found:\n")
        for name, unlisted in violations:
            sys.stderr.write(
                "  {}: {}\n".format(short_name(name, modules), ", ".join(short_name(a, modules) for a in unlisted))
            )
        sys.stderr.write("\nAllowlist entries:\n")
        for a in sorted({a for _, unlisted in violations for a in unlisted}):
            sys.stderr.write("  {} = {}\n".format(
                    short_name(a, modules),
                    allowlist_entry(paths[a], project_prefixes, modules) if paths.get(a) else "<no unique full path, cannot be allowed>",
                )
            )
        sys.stderr.write(
            "\nIf these are intentional, add them to allowed_axioms on the "
            "rocq_assumptions_test target, exactly as printed above. An Admitted proof shows up here "
            "as an axiom named after the declaration itself.\n"
        )
        return 1

    with open(args.marker_out, "w", encoding="utf-8") as f:
        if impredicative:
            f.write("NOTE (allowed): valid only with {}\n".format(_IMPREDICATIVE_SET))
        f.write("{} declaration(s) checked, all clean or explicitly allowed\n".format(len(all_names)))
        for kind, path in opaque:
            f.write("NOT CHECKED (allowed): {} {}\n".format(kind, path))
    return 0


if __name__ == "__main__":
    if len(sys.argv) == 4 and sys.argv[1] == "--scan-source":
        sys.exit(scan_source(sys.argv[2], sys.argv[3]))
    try:
        sys.exit(main())
    except UnreadableOutput as e:
        sys.exit(
            "assumptions_check: FAILED -- cannot read Rocq's output reliably: {}. "
            "Something would go unchecked; rename the declaration.".format(e)
        )
