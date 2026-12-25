#!/usr/bin/env python3
"""Tests for assumptions_check.py (issues #45, #57).

The parser tests use coqc 9.0.1 output captured on 2026-11-13. The
integration tests run the real checker against real coqc on planted sources;
they need `COQC` (path to coqc). Without it they skip, unless
`ASSUMPTIONS_REQUIRE_COQC=1` is set, in which case a missing coqc is a
failure -- CI sets it so the negative control cannot silently skip.
"""
import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
import unittest.mock

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from assumptions_check import (  # noqa: E402
    UnreadableOutput,
    parse_assumptions,
    parse_context_summary,
    parse_print_module,
    parse_search_output,
    refused_words,
    resolve_axiom,
)

CHECKER = os.path.join(HERE, "assumptions_check.py")


class ParseSearchOutputTest(unittest.TestCase):
    def test_captured_output(self):
        # `Search _ inside P.T.` after `Require Import P.T.`, nested module and
        # Local declarations print qualified.
        text = (
            "Inner.inner_bad: False\n"
            "cheat: False\n"
            "T.l1: False\n"
            "ok: True\n"
            "usev: nat -> nat\n"
            "d1: 1 = 2\n"
        )
        self.assertEqual(
            parse_search_output(text),
            (["Inner.inner_bad", "cheat", "T.l1", "ok", "usev", "d1"], []),
        )

    def test_unicode_names(self):
        # Captured: `Lemma α_bad` / `Lemma bad_λ` print verbatim.
        text = "bad_λ: False\nα_bad: False\nok: True\n"
        self.assertEqual(parse_search_output(text), (["bad_λ", "α_bad", "ok"], []))

    def test_unrecognised_top_level_line_is_reported(self):
        names, unparsed = parse_search_output("ok: True\nweird line without colon\n")
        self.assertEqual(names, ["ok"])
        self.assertEqual(unparsed, ["weird line without colon"])

    def test_skips_continuation_lines_and_dedups(self):
        text = "foo: forall n : nat,\n  n = n\nfoo: forall n : nat, n = n\nbar : True\n"
        self.assertEqual(parse_search_output(text), (["foo", "bar"], []))

    def test_empty(self):
        self.assertEqual(parse_search_output(""), ([], []))


class ParsePrintModuleTest(unittest.TestCase):
    def test_known_forms(self):
        for text, parsed in [
            ("Module\nT.A := Struct Definition u Module B Module Type M End\n", (None, ["B"], ["M"])),
            ("Module T.A := Struct  End\n", (None, [], [])),
            ("Module T.A : Sig Definition w Module B End := (T.G T.Tr)\n", (None, ["B"], [])),
            ("Module T.A : T.S := Struct Parameter bad Module B End\n", ("sealed module", ["B"], [])),
            ("Module T.A : T.S with Definition n := T.B\n", ("sealed module", [], [])),
            ("Module T.A : Sig := Struct Parameter bad End\n", ("sealed module", [], [])),
            ("Module T.A : T.S\n", ("sealed module", [], [])),
            ("Module T.F : Funsig (X:T.S) Sig Definition y End := T.G\n", ("functor", [], [])),
            ("Module T.F := Functor (X:T.S) Struct Definition y End\n", ("functor", [], [])),
            # Keywords of the listing are valid names of definitions.
            (
                "Module T.A := Struct Definition Module Module Module Definition End Definition Struct Module F End",
                (None, ["Module", "F"], []),
            ),
        ]:
            self.assertEqual(parse_print_module(text), parsed, text)

    def test_any_other_form_is_refused(self):
        for text in [
            "",
            "Module T.A := T.B\n",
            "Module T.A := NewForm Definition u End\n",
            "Module T.A := Struct Definition u : nat. End\n",
            "Module T.A := Struct Definition u ... End\n",
            "Module T.A := Struct Definition u\n",
            "Module T.A := Struct Definition End\n",
            "Module T.A := Struct NewKind u End\n",
            "Module T.A := Struct End Module F End\n",
            "Module T.A : Sig Definition u End\n",
            "Module T.A : Sig Definition u End := Struct Parameter bad End\n",
        ]:
            self.assertIsNone(parse_print_module(text), text)


class ParseContextSummaryTest(unittest.TestCase):
    TEXT = (
        "\nCONTEXT SUMMARY\n===============\n\n* Theory: Set is predicative\n  \n"
        "* Theory: Rewrite rules are not allowed\n  \n* Axioms:\n    P.a.N.inn\n    P.a.loc\n  \n"
        "* Constants/Inductives relying on type-in-type: <none>\n  \n"
        "* Constants/Inductives relying on unsafe (co)fixpoints:\n    P.a.loop\n  \n"
        "* Inductives whose positivity is assumed: <none>\n  \n"
    )

    def test_captured_output(self):
        summary = parse_context_summary(self.TEXT)
        self.assertEqual(summary["Axioms"], ["P.a.N.inn", "P.a.loc"])
        self.assertEqual(summary["Constants/Inductives relying on unsafe (co)fixpoints"], ["P.a.loop"])

    def test_anything_else_is_refused(self):
        for text in [
            "",
            self.TEXT.replace("* Inductives whose positivity is assumed: <none>", ""),
            self.TEXT.replace("* Inductives whose", "* Something new: <none>\n* Inductives whose"),
            self.TEXT.replace("    P.a.loc", "P.a.loc"),
            self.TEXT.replace("P.a.loc", "P.a.loc\u00a0"),
        ]:
            with self.assertRaises(UnreadableOutput):
                parse_context_summary(text)


class ParseAssumptionsTest(unittest.TestCase):
    def test_clean(self):
        self.assertEqual(parse_assumptions("Closed under the global context\n"), (True, []))

    def test_admitted_and_axiom(self):
        self.assertEqual(
            parse_assumptions("Axioms:\nsneaky_axiom : False\nadmitted_thm : 2 + 2 = 5\n"),
            (False, ["sneaky_axiom", "admitted_thm"]),
        )

    def test_long_type_on_the_next_line(self):
        text = "Axioms:\nfunext : a = b\ntable.bad :\n  Forall P\n    [1; 2]\nodd line:\n"
        self.assertEqual(parse_assumptions(text), (False, ["funext", "table.bad", "[Axioms] odd line:"]))

    def test_detail_line_is_no_entry(self):
        text = "Axioms:\nx.ok : False\nused in l to prove\n x.T\nx.other : 0 = 1\n"
        self.assertEqual(parse_assumptions(text), (False, ["x.ok", "x.other"]))

    def test_guard_assumption_is_not_allowlistable_by_name(self):
        clean, entries = parse_assumptions("Axioms:\nU.loop is assumed to be guarded.\n")
        self.assertFalse(clean)
        self.assertEqual(entries, ["[Axioms] U.loop is assumed to be guarded."])

    def test_empty_output_is_a_violation(self):
        clean, entries = parse_assumptions("")
        self.assertFalse(clean)
        self.assertTrue(entries)

    def test_unknown_output_is_a_violation(self):
        clean, entries = parse_assumptions("something unexpected\n")
        self.assertFalse(clean)
        self.assertTrue(entries)


_PLANTED = """\
Example ex1 : False. Admitted.
Definition d1 : 1 = 2. Admitted.
#[local] Lemma l1 : False. Admitted.
Local Theorem t1 : False. Admitted.
Axiom cheat : False.
"""

_CLEAN = """\
Theorem plus_n_O_example : forall n : nat, n + 0 = n.
Proof. intros n. induction n as [| n' IH]. - reflexivity. - simpl. rewrite IH. reflexivity. Qed.
"""

_CLEAN_PLUS_ONE_EXAMPLE = _CLEAN + "Example sneaky : False. Admitted.\n"


class RefusedWordsTest(unittest.TestCase):
    def test_refused(self):
        for text in [
            "Unset Universe Checking.",
            "Unset Universe (* x *) Checking.",
            "Global Unset Guard\nChecking.",
            'Declare ML Module "x".',
            "Elpi Command off.",
            "From elpi Require Import elpi.",
            'Load "sw".',
            "Load sw.",
            "Time Load sw.",
            "Timeout 5Load sw.",
            "Timeout 0x5Load sw.",
            "Timeout 1_0Load sw.",
            'Redirect "x" Load sw.',
            "(* | *)Load sw.",
            "(* = *) Load sw.",
            "Qed.\u00a0Load sw.",
            "Proof. { Load sw.",
            "Proof. * Load sw.",
            "Load(* x *)sw.",
        ]:
            self.assertTrue(refused_words(text), text)

    def test_accepted(self):
        for text in [
            "Inductive i := | Load (x : nat) | I32Load | Load' | Loads.",
            "Check (Load 1). (* Load *) Definition x := Load 2.",
            "match i with | Load _ => RW_Load end",
            "Definition BoundsChecking := HTML. #[bypass_check(guard)] Fixpoint f := 1.",
        ]:
            self.assertEqual(refused_words(text), [], text)

    def test_line_numbers(self):
        self.assertEqual(refused_words("a.\nb.\nUnset Universe Checking."), [(3, "Checking")])


_SIGNATURE = """\
Universes lo hi.
Constraint lo < hi.
Module Type S. Inductive box : Type@{hi} := Box : Type@{lo} -> box. End S.
Module G (X : S). Module In := X. End G.
"""

# Proves False: `Include G N0` takes N0.box for S.box, a large universe for a
# small one. Neither Print Assumptions nor rocqchk finds anything in the .vo.
_SWITCHED_OFF = """\
From Stdlib Require Import Hurkens.
Require Import P.Signature.
Universes mid big top.
Constraint hi < mid, mid < big, big < top.
Module N0. Inductive box : Type@{top} := Box : Type@{big} -> box. End N0.
OFF
Module A. Include G N0. End A.
ON
Definition down (T : Type@{big}) : Type@{lo} := match (N0.Box T : A.In.box) with A.In.Box t => t end.
Theorem bad : False.
Proof. exact (TypeNeqSmallType.paradox (down Type@{mid}) (eq_refl : Type@{mid} = down Type@{mid})). Qed.
"""


class RealCoqcTest(unittest.TestCase):
    def setUp(self):
        self.coqc = os.environ.get("COQC")
        if not self.coqc:
            if os.environ.get("ASSUMPTIONS_REQUIRE_COQC") == "1":
                self.fail("ASSUMPTIONS_REQUIRE_COQC=1 but COQC is not set")
            self.skipTest("COQC not set")
        self.tmp = tempfile.mkdtemp(prefix="assumptions_check_test_")

    def tearDown(self):
        if hasattr(self, "tmp"):
            shutil.rmtree(self.tmp, ignore_errors=True)

    def check(self, name, source, allowed=(), extra=(), logical="P", flags=(), subdir="M", coqc_flags=(), scan=True, undeclared=()):
        mdir = os.path.join(self.tmp, subdir)
        os.makedirs(mdir, exist_ok=True)
        deps = [(os.path.join(self.tmp, d), prefix) for d, prefix in flags]
        src = os.path.join(mdir, name + ".v")
        with open(src, "w", encoding="utf-8") as f:
            f.write(source)
        dep_flags = [x for d, prefix in deps for x in ("-Q", d, prefix)]
        subprocess.run([self.coqc, "-q", *coqc_flags, *dep_flags, "-Q", mdir, logical, src], check=True)
        out = os.path.join(self.tmp, name)
        cmd = [
            sys.executable, CHECKER, "--coqc", self.coqc,
            "--qflag", mdir + ":" + logical, "--module", src + "o:" + logical,
            "--driver-out", out + "_driver.v",
            "--report-out", out + ".json",
            "--marker-out", out + ".marker",
        ]
        # scan=False hides the sources, to test what finds a fault without them.
        sources = [src]
        for d in {mdir, *(d for d, _ in deps)}:
            sources += [os.path.join(p, f) for p, _, fs in os.walk(d) for f in fs if f.endswith(".v")]
        if not scan:
            sources = [os.path.join(self.tmp, "stand_in.v")]
            open(sources[0], "w").close()
        for i, s in enumerate(sorted(set(sources))):
            if os.path.basename(s)[: -len(".v")] not in undeclared:
                scan = "{}_{}.scan".format(out, i)
                subprocess.run([sys.executable, CHECKER, "--scan-source", s, scan], check=True)
                cmd += ["--scan", scan + ":" + s]
        for d in {mdir, *(d for d, _ in deps)}:
            for p, _, fs in os.walk(d):
                for f in fs:
                    if f.endswith(".vo") and f[: -len(".vo")] not in undeclared:
                        cmd += ["--compiled", os.path.join(p, f)]
        for a in allowed:
            cmd.append("--allowed-axiom=" + a)
        for d, prefix in deps:
            cmd += ["--qflag", d + ":" + prefix]
        cmd += extra
        proc = subprocess.run(cmd, capture_output=True, text=True)
        report = None
        if os.path.exists(out + ".json"):
            with open(out + ".json") as f:
                report = json.load(f)
        return proc, report

    def test_issue57_planted_file_fails(self):
        proc, report = self.check("Planted", _PLANTED)
        self.assertEqual(proc.returncode, 1, proc.stderr)
        self.assertEqual(report["declarations_checked"], 5)
        for name in ["ex1", "d1", "cheat"]:
            self.assertIn(name, proc.stderr)

    def test_check_switched_off_around_an_include_fails(self):
        source = _SWITCHED_OFF.replace("OFF", "Unset Universe Checking.").replace("ON", "Set Universe Checking.")
        proc, _ = self.check("Signature", _SIGNATURE)
        proc, _ = self.check("Switched", source)
        self.assertEqual(proc.returncode, 1, proc.stderr)
        self.assertIn("Switched.v:6: Checking", proc.stderr)

    def test_switch_in_an_indirect_dep_fails(self):
        source = _SWITCHED_OFF.replace("OFF", "Unset Universe Checking.").replace("ON", "Set Universe Checking.")
        self.check("Signature", _SIGNATURE)
        self.check("Switched", source)
        proc, _ = self.check(
            "User",
            "Require P.Switched.\nTheorem t : 0 = 1. Proof. destruct P.Switched.bad. Qed.\n",
            logical="Q",
            subdir="N",
            flags=[("M", "P")],
            extra=["--project-prefix", "P"],
        )
        self.assertEqual(proc.returncode, 1, proc.stderr)
        self.assertIn("Switched.v:6: Checking", proc.stderr)

    def test_library_that_no_dep_provides_fails(self):
        # Left in the output folder by another target; its source was never read.
        source = _SWITCHED_OFF.replace("OFF", "Unset Universe Checking.").replace("ON", "Set Universe Checking.")
        self.check("Signature", _SIGNATURE)
        self.check("Switched", source)
        user = "Require P.Switched.\nTheorem t : 0 = 1. Proof. destruct P.Switched.bad. Qed.\n"
        proc, _ = self.check("User", user, undeclared=["Switched", "Signature"])
        self.assertEqual(proc.returncode, 1, proc.stderr)
        self.assertIn("which no target in deps provides", proc.stderr)

    def test_missing_sources_fail(self):
        proc, _ = self.check("Clean", _CLEAN)
        self.assertEqual(proc.returncode, 0, proc.stderr)
        cmd = [a for a in proc.args]
        i = cmd.index("--scan")
        proc = subprocess.run(cmd[:i] + cmd[i + 2 :], capture_output=True, text=True)
        self.assertEqual(proc.returncode, 1, proc.stderr)
        self.assertIn("fewer --scan reports than modules", proc.stderr)

    def test_overwritten_scan_report_or_source_fails(self):
        proc, _ = self.check("Clean", _CLEAN)
        cmd = [a for a in proc.args]
        report, source = cmd[cmd.index("--scan") + 1].split(":")
        with open(report, encoding="utf-8") as f:
            good = f.read()
        for text in ["", "Set < u ;\n", good + "\n", good + "Set < u ;\n"]:
            with open(report, "w", encoding="utf-8") as f:
                f.write(text)
            proc = subprocess.run(cmd, capture_output=True, text=True)
            self.assertEqual(proc.returncode, 1, text)
            self.assertIn("Clean.v was changed after it was scanned", proc.stderr)
        with open(report, "w", encoding="utf-8") as f:
            f.write(good)
        with open(source, "a", encoding="utf-8") as f:
            f.write("\n")
        proc = subprocess.run(cmd, capture_output=True, text=True)
        self.assertEqual(proc.returncode, 1, proc.stderr)
        self.assertIn("Clean.v was changed after it was scanned", proc.stderr)

    def test_deprecated_lemma_passes(self):
        # Rocq's warning about it must not end up in what is parsed.
        proc, _ = self.check("Old", '#[deprecated(since="1", note="x")] ' + _CLEAN)
        self.assertEqual(proc.returncode, 0, proc.stderr)

    def test_no_temporary_files_are_left(self):
        os.makedirs(os.path.join(self.tmp, "tmp"))
        with unittest.mock.patch.dict(os.environ, TMPDIR=os.path.join(self.tmp, "tmp")):
            self.check("Clean", _CLEAN)
            self.check("Bad", _PLANTED)
        left = [f for f in os.listdir(os.path.join(self.tmp, "tmp")) if f.startswith("assumptions_check_")]
        self.assertEqual(left, [])

    def test_clean_theorem_passes(self):
        proc, report = self.check("Clean", _CLEAN)
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertEqual(report["theorems"], {"plus_n_O_example": {"clean": True, "axioms": []}})

    def test_admitted_example_beside_clean_theorem_fails(self):
        proc, _ = self.check("Mixed", _CLEAN_PLUS_ONE_EXAMPLE)
        self.assertEqual(proc.returncode, 1, proc.stderr)
        self.assertIn("sneaky", proc.stderr)

    def test_unicode_admitted_lemma_fails(self):
        proc, report = self.check(
            "Uni", _CLEAN + "Lemma α_bad : False. Admitted.\nLemma bad_λ : False. Admitted.\n"
        )
        self.assertEqual(proc.returncode, 1, proc.stderr)
        self.assertIn("α_bad", proc.stderr)
        self.assertIn("bad_λ", proc.stderr)
        self.assertEqual(report["declarations_checked"], 3)

    def test_empty_file_fails(self):
        proc, report = self.check("Empty", "(* nothing *)\n")
        self.assertEqual(proc.returncode, 1, proc.stderr)
        self.assertEqual(report["declarations_checked"], 0)

    def test_each_target_needs_a_declaration(self):
        # Next to a clean target, one that only re-exports an unproven file.
        self.check("Bad", "Theorem bad : 0 = 1. Admitted.\n")
        self.check("All", "Require Export P.Bad.\n")
        module = ["--module", os.path.join(self.tmp, "M", "All.vo") + ":P"]
        targets = ["--module-target", "//:clean", "--module-target", "//:all"]
        proc, _ = self.check("Clean", _CLEAN, extra=module + targets)
        self.assertEqual(proc.returncode, 1, proc.stderr)
        self.assertIn("found no declarations in //:all. ", proc.stderr)
        self.assertFalse(os.path.exists(os.path.join(self.tmp, "Clean.marker")))
        proc, _ = self.check("Clean", _CLEAN, extra=module + targets[:2])
        self.assertEqual(proc.returncode, 1, proc.stderr)
        self.assertIn("--module and --module-target differ in number", proc.stderr)

    def test_allowlist_lets_named_axioms_through(self):
        # Axioms declared in the project are allowed by full path only.
        allowed = ["project:P.Allowed." + n for n in ("ex1", "d1", "l1", "t1", "cheat")]
        proc, _ = self.check("Allowed", _PLANTED, allowed=allowed)
        self.assertEqual(proc.returncode, 0, proc.stderr)

    def test_short_name_does_not_allow_a_project_axiom(self):
        proc, _ = self.check("Short", _PLANTED, allowed=["cheat"])
        self.assertEqual(proc.returncode, 1, proc.stderr)
        self.assertIn("P.Short.cheat", proc.stderr)

    def test_added_axiom_fails(self):
        proc, _ = self.check(
            "Added", _CLEAN + "Axiom cheat : False.\nTheorem bad : 0 = 1. Proof. destruct cheat. Qed.\n"
        )
        self.assertEqual(proc.returncode, 1, proc.stderr)
        self.assertIn("  bad: cheat", proc.stderr)

    def test_axiom_named_like_an_allowed_stdlib_axiom_fails(self):
        name = "ClassicalDedekindReals.sig_forall_dec"
        proc, _ = self.check(
            "Forged",
            _CLEAN
            + "Module ClassicalDedekindReals. Axiom sig_forall_dec : False. End ClassicalDedekindReals.\n"
            + "Theorem bad : 0 = 1. Proof. destruct ClassicalDedekindReals.sig_forall_dec. Qed.\n",
            allowed=[name],
        )
        self.assertEqual(proc.returncode, 1, proc.stderr)
        self.assertIn("P.Forged." + name, proc.stderr)

    def test_stdlib_axiom_is_allowed_by_short_name(self):
        proc, _ = self.check(
            "Real",
            "Require Import Stdlib.Logic.Classical_Prop.\n"
            "Theorem em : forall P : Prop, P \\/ ~ P. Proof. exact classic. Qed.\n",
            allowed=["classic", "Classical_Prop.classic"],
        )
        self.assertEqual(proc.returncode, 0, proc.stderr)

    def test_admitted_inside_functor_fails(self):
        functor = "Module Type T. Parameter x : nat. End T.\n{}Module F (X : T). Lemma bad : False. Admitted. End F.\n{}"
        for name, pre, post in [("Functor", "", ""), ("Nested", "Module Outer.\n", "End Outer.\n")]:
            proc, _ = self.check(name, _CLEAN + functor.format(pre, post))
            self.assertEqual(proc.returncode, 1, proc.stderr)
            self.assertIn("P." + name + (".Outer.F" if pre else ".F"), proc.stderr)

    def test_admitted_inside_module_type_fails_unless_allowed(self):
        source = _CLEAN + "Module Type Spec. Parameter n : nat. Lemma bad : n = 1. Admitted. End Spec.\n"
        proc, _ = self.check("ModType", source)
        self.assertEqual(proc.returncode, 1, proc.stderr)
        self.assertIn("project:module-type:P.ModType.Spec", proc.stderr)
        proc, report = self.check("ModType", source, allowed=["project:module-type:P.ModType.Spec"])
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertEqual(report["not_checked"], [{"kind": "module type", "path": "P.ModType.Spec"}])

    def test_functor_with_a_misleading_name_fails(self):
        proc, _ = self.check(
            "TypeName",
            _CLEAN
            + "Module Type T. Parameter x : nat. End T.\n"
            + "Module Type' (X : T). Lemma bad : False. Admitted. End Type'.\n",
            allowed=["project:module-type:P.TypeName.T"],
        )
        self.assertEqual(proc.returncode, 1, proc.stderr)
        self.assertIn("project:functor:P.TypeName.Type'\n", proc.stderr)

    def test_things_named_functor_pass(self):
        proc, _ = self.check(
            "FunctorNames",
            "Class Functor (F : Type -> Type) := { fmap : forall A B, (A -> B) -> F A -> F B }.\n"
            "Definition use (H : Functor (fun A => A)) := 1.\n"
            "Module Functor. Definition a := 1. End Functor.\n",
        )
        self.assertEqual(proc.returncode, 0, proc.stderr)

    def test_hidden_submodule_and_implicit_arguments_pass(self):
        proc, _ = self.check(
            "Honest",
            "Module Type S. Parameter p : nat. End S.\n"
            "Module M : S. Module Inner. Definition q := 1. End Inner. Definition p := Inner.q. End M.\n"
            "Set Implicit Arguments. Definition inj (A B : Type) (f : A -> B) := forall x y, f x = f y -> x = y.\n"
            "Lemma S_inj : inj Nat.succ. Proof. intros x y H. injection H. trivial. Qed.\n",
            # Sealing with a Parameter makes M.p an axiom from the outside.
            allowed=["project:module-type:P.Honest.S", "project:sealed-module:P.Honest.M", "project:P.Honest.M.p"],
        )
        self.assertEqual(proc.returncode, 0, proc.stderr)

    def test_notations_of_the_audited_file_do_not_apply(self):
        proc, _ = self.check(
            "Notations",
            _CLEAN
            + "Lemma t : True. Proof. exact I. Qed.\nLemma bad : False. Admitted.\n"
            + "Notation \"x 'inside' y\" := (True) (at level 1, y global, only parsing).\n",
        )
        self.assertEqual(proc.returncode, 1, proc.stderr)
        self.assertIn("  bad: bad", proc.stderr)
        proc, _ = self.check(
            "Keyword", "Definition ret (n : nat) := Some n. Notation \"'ret' x\" := (Some x) (at level 60).\n"
        )
        self.assertEqual(proc.returncode, 0, proc.stderr)

    def test_admitted_hidden_by_a_signature_fails(self):
        sig = _CLEAN + "Module Type S. Parameter p : nat. End S.\n"
        for i, module in enumerate(
            [
                "Module M : S. Definition p := 1. Lemma bad : False. Admitted. End M.",
                "Module M : S. Definition p := 1. Module F (X : S). Lemma bad : False. Admitted. End F. End M.",
            ]
        ):
            name = "Sealed{}".format(i)
            allowed = ["project:module-type:P.{}.S".format(name), "project:P.{}.M.p".format(name)]
            proc, _ = self.check(name, sig + module + "\n", allowed=allowed)
            self.assertEqual(proc.returncode, 1, proc.stderr)
            self.assertIn("project:sealed-module:P.{}.M".format(name), proc.stderr)
        # `<:` only checks the signature; aliases hide nothing either.
        proc, _ = self.check(
            "Open", sig + "Module M <: S. Definition p := 1. End M.\nModule A := M.\n", allowed=["project:module-type:P.Open.S"]
        )
        self.assertEqual(proc.returncode, 0, proc.stderr)

    def test_universe_checking_left_off_fails(self):
        off = _CLEAN + "Global Unset Universe Checking.\n"
        proc, _ = self.check("Flag0", off, scan=False)
        self.assertEqual(proc.returncode, 1, proc.stderr)
        self.assertIn("P.Flag0 leaves universe checking off", proc.stderr)
        # Also when a later file switches it on again.
        proc, _ = self.check("Flag1", "Require Import P.Flag0.\n" + _CLEAN + "Global Set Universe Checking.\n", scan=False)
        self.assertEqual(proc.returncode, 1, proc.stderr)
        self.assertIn("P.Flag0 leaves universe checking off", proc.stderr)

    def test_project_files_under_a_library_root_are_checked_too(self):
        proc, _ = self.check("Honest", _CLEAN, logical="Stdlib.x", scan=False)
        self.assertEqual(proc.returncode, 0, proc.stderr)
        proc, _ = self.check("Off", _CLEAN + "Global Unset Universe Checking.\n", logical="Stdlib.x", scan=False)
        self.assertEqual(proc.returncode, 1, proc.stderr)
        self.assertIn("Stdlib.x.Off leaves universe checking off", proc.stderr)
        # As a dependency of the audited file, known by its --project-prefix.
        proc, _ = self.check(
            "User",
            "Require Import Stdlib.x.Off.\n" + _CLEAN + "Global Set Universe Checking.\n",
            extra=["--project-prefix", "Stdlib.x"],
            flags=[("M", "Stdlib.x")],
            subdir="N",
            scan=False,
        )
        self.assertEqual(proc.returncode, 1, proc.stderr)
        self.assertIn("Stdlib.x.Off leaves universe checking off", proc.stderr)

    def test_guard_check_off_around_abstract_fails(self):
        # Print Assumptions calls this proof of False closed.
        proc, _ = self.check(
            "Abstract",
            "Lemma bad : False.\nProof.\nUnset Guard Checking.\n"
            "assert (H : False) by abstract (exact ((fix loop (n : nat) : False := loop n) 0)).\n"
            "Set Guard Checking.\nexact H.\nQed.\n",
            scan=False,
        )
        self.assertEqual(proc.returncode, 1, proc.stderr)
        self.assertIn("rocqchk rejects P.Abstract", proc.stderr)

    def test_impredicative_set_must_be_allowed(self):
        flag = "-impredicative-set"
        source = "Definition T : Set := forall A : Set, A -> A.\n"
        proc, _ = self.check("Imp", source, coqc_flags=[flag])
        self.assertEqual(proc.returncode, 1, proc.stderr)
        self.assertIn("add that flag to allowed_axioms", proc.stderr)
        proc, report = self.check("Imp", source, coqc_flags=[flag], allowed=[flag])
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertTrue(report["impredicative_set"])
        proc, report = self.check("Pred", _CLEAN, coqc_flags=[flag], allowed=[flag])
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertFalse(report["impredicative_set"])

    def test_universe_check_off_around_abstract_fails(self):
        # -impredicative-set would hide this one, so it is not tried unasked.
        t = "forall A : Set, A -> A"
        iso = "exists T : Set, inhabited ((T -> {0}) * (({0}) -> T))".format(t)
        proc, _ = self.check(
            "AbstractUniverse",
            "Theorem bad : " + iso + ".\nProof.\nUnset Universe Checking.\n"
            "assert (H : " + iso + ") by abstract (exists (" + t + "); constructor; split; exact (fun x => x)).\n"
            "Set Universe Checking.\nexact H.\nQed.\n",
            scan=False,
        )
        self.assertEqual(proc.returncode, 1, proc.stderr)

    def test_unproven_lemma_of_a_project_dep_is_rechecked(self):
        proc, _ = self.check("Dep", _CLEAN, logical="", scan=False)
        self.assertEqual(proc.returncode, 0, proc.stderr)
        proc, _ = self.check(
            "DepBad",
            "Lemma bad : False.\nProof.\nUnset Guard Checking.\n"
            "assert (H : False) by abstract (exact ((fix loop (n : nat) : False := loop n) 0)).\n"
            "Set Guard Checking.\nexact H.\nQed.\n",
            logical="",
            scan=False,
        )
        self.assertEqual(proc.returncode, 1, proc.stderr)
        proc, _ = self.check(
            "UsesDep",
            "Require Import DepBad.\nTheorem t : 0 = 1.\nProof. destruct bad. Qed.\n",
            extra=["--project-prefix="],
            flags=[("M", "")],
            subdir="N",
            scan=False,
        )
        self.assertEqual(proc.returncode, 1, proc.stderr)
        self.assertIn("rocqchk rejects DepBad or P.UsesDep", proc.stderr)

    def test_no_break_space_in_a_name_fails(self):
        nbsp = "\u00a0"
        proof = "Proof. reflexivity. Qed.\n"
        for i, (source, allowed) in enumerate(
            [
                ("Theorem foo : 1 = 1. " + proof + "Theorem foo@: 0 = 1. Proof. Admitted.\n", []),
                (
                    "Module Type T. Parameter x : nat. End T.\nTheorem ok : 1 = 1. " + proof
                    + "Module F@(X : T). Lemma bad : 0 = 1. Proof. Admitted. End F@.\n",
                    ["project:module-type:P.Space1.T"],
                ),
                (
                    "Axiom foo : 1 = 1.\nAxiom foo@: 0 = 1.\nTheorem worse : 0 = 1. Proof. exact foo@. Qed.\n",
                    ["project:P.Space2.foo"],
                ),
            ]
        ):
            proc, _ = self.check("Space{}".format(i), source.replace("@", nbsp), allowed=allowed)
            self.assertEqual(proc.returncode, 1, proc.stderr)
            self.assertIn("unusual whitespace U+00A0", proc.stderr)

    def test_very_long_statement_is_reported_by_name(self):
        name = "n" * 1000
        claim = " /\\ ".join([name + " = 1"] * 110)  # more than 100000 characters
        source = (
            "Definition " + name + " := 0.\nAxiom aaa : 1 = 1.\n"
            "Lemma big : " + claim + ".\nProof. Admitted.\n"
        )
        proc, _ = self.check("Long", source, allowed=["project:P.Long.aaa"])
        self.assertEqual(proc.returncode, 1, proc.stderr)
        proc, _ = self.check("Long", source, allowed=["project:P.Long.aaa", "project:P.Long.big"])
        self.assertEqual(proc.returncode, 0, proc.stderr)
        proc, _ = self.check(
            "UsesLong",
            "Require Import P.Long.\nTheorem u : 1 = 1 /\\ True.\n"
            "Proof. pose proof big. split. exact aaa. exact I. Qed.\n",
            allowed=["project:P.Long.aaa"],
        )
        self.assertEqual(proc.returncode, 1, proc.stderr)
        self.assertIn("project:P.Long.big", proc.stderr)

    def test_allowing_a_functor_does_not_allow_a_theorem_of_that_name(self):
        source = (
            "Module Type T. Parameter x : nat. End T.\n"
            "Module Same (X : T). Definition y := X.x. End Same.\n"
            "Theorem Same : 0 = 1. Proof. Admitted.\n"
        )
        allowed = ["project:module-type:P.Kinds.T", "project:functor:P.Kinds.Same"]
        proc, _ = self.check("Kinds", source, allowed=allowed)
        self.assertEqual(proc.returncode, 1, proc.stderr)
        self.assertIn("project:P.Kinds.Same", proc.stderr)
        proc, _ = self.check("Kinds", source, allowed=allowed + ["project:P.Kinds.Same"])
        self.assertEqual(proc.returncode, 0, proc.stderr)

    def test_text_of_a_string_never_reaches_a_query(self):
        # The second line of the string looks like an axiom of its own.
        self.check(
            "Text",
            "Require Import Stdlib.Strings.PString.\n"
            'Axiom bad : "a\nfoo. Definition x := 1. Check x : b"%pstring = ""%pstring -> 0 = 1.\n',
        )
        proc, _ = self.check(
            "UsesText", "Require P.Text.\nTheorem t : True. Proof. pose proof Text.bad. exact I. Qed.\n"
        )
        self.assertEqual(proc.returncode, 1, proc.stderr)
        self.assertIn("not a name: 'foo. Definition x := 1. Check x'", proc.stderr)

    def test_the_word_module_in_names(self):
        proc, _ = self.check(
            "Word",
            _CLEAN
            + "Module Type Left'Module. Parameter x : nat. End Left'Module.\n"
            + "Module Theory (X : Left'Module). Lemma bad : 0 = 1. Admitted. End Theory.\n",
            allowed=["project:module-type:P.Word.Left'Module"],
        )
        self.assertEqual(proc.returncode, 1, proc.stderr)
        self.assertIn("project:functor:P.Word.Theory", proc.stderr)
        proc, _ = self.check("RecordModule", "Record Module (R : Type) := { carrier : Type; act : R -> carrier }.\n")
        self.assertEqual(proc.returncode, 0, proc.stderr)

    def test_hidden_axiom_is_not_mistaken_for_another(self):
        # Applying a sealed functor hides its lemma, which prints with a path
        # that is also the end of the path of an allowed axiom of the Stdlib.
        self.check(
            "Dep",
            "Module Type T. Parameter n : nat. End T.\n"
            "Module Type S (X : T). Parameter k : X.n = 0. End S.\n"
            "Module GS (X : T) : S X. Lemma eq_rect_eq : X.n = 0. Admitted. Definition k := eq_rect_eq. End GS.\n",
            logical="Logic",
        )
        proc, _ = self.check(
            "Eqdep",
            "Require Import Stdlib.Logic.Eqdep.\nRequire Import Logic.Dep.\n"
            "Module One. Definition n := 1. End One.\nModule Eq_rect_eq := GS One.\n"
            "Theorem bad : 1 = 0. Proof. exact Eq_rect_eq.k. Qed.\n",
            allowed=["eq_rect_eq"],
            logical="Logic",
        )
        self.assertEqual(proc.returncode, 1, proc.stderr)
        self.assertIn("bad: Eq_rect_eq.eq_rect_eq", proc.stderr)
        for name, text, libraries, path in [
            ("A.b", "Constant X.A.b\n", ["X.A"], "X.A.b"),
            ("A.b", "Constant X.A.b\n", ["X.A", "A"], None),
            ("X.A.b", "Constant X.A.b\n  (shorter name to refer to it in current context is A.b)\n", ["X.A"], "X.A.b"),
            ("Q.b", "Constant X.Q.b\n  (shorter name to refer to it in current context is b)\n", ["X"], None),
            ("b", "No object of basename b\n", ["X"], None),
            ("X.M.b", "Constant X.M.b\n", ["X"], "X.M.b"),
            ("X.M.b", "Constant X.M.b\n", ["X", "X.M"], None),
        ]:
            self.assertEqual(resolve_axiom(name, text, libraries), path)

    def test_functor_is_found_when_a_type_cannot_be_printed(self):
        # Rocq cannot print the type of `h` with this option set. The module
        # type is elsewhere: listed before F, it would hide a misreading.
        self.check("Sig", "Module Type S. Parameter x : nat. End S.\n")
        proc, _ = self.check(
            "Unprintable",
            "Require P.Sig.\nSet Primitive Projections. Record p := { a : nat }. Unset Primitive Projections.\n"
            "Record R := mk { T := (nat -> p) : Set ; x : T ; h : a (@id T x 0) = 0 }.\n"
            "Module Module. Definition two := 2. End Module.\nDefinition Module := 0.\n"
            "Module F (X : P.Sig.S). Theorem bad : 0 = 1. Proof. Admitted. End F.\n"
            "Global Set Printing Primitive Projection Parameters.\n",
        )
        self.assertEqual(proc.returncode, 1, proc.stderr)
        self.assertIn("project:functor:P.Unprintable.F", proc.stderr)

    def test_listing_keywords_as_names_pass(self):
        proc, _ = self.check(
            "Keywords",
            "Inductive kind := Module | Func.\nDefinition Struct := 1. Definition Sig := 1. Definition End := 2.\n"
            "Definition text := match Func with Module => 0 | Func => 1 end.\n",
        )
        self.assertEqual(proc.returncode, 0, proc.stderr)

    def test_module_must_be_loaded_from_the_file_named(self):
        # In `foo.bar/`, coqc names the module `x`; `foo/bar/x.v` is honest.
        os.makedirs(os.path.join(self.tmp, "M", "foo.bar"))
        self.check("x", _CLEAN, subdir="M/foo/bar", logical="P.foo.bar")
        bad = os.path.join(self.tmp, "M", "foo.bar", "x.v")
        with open(bad, "w") as f:
            f.write("Lemma bad : False. Admitted.\n")
        subprocess.run([self.coqc, "-q", bad], check=True)
        proc, _ = self.check("a", _CLEAN, extra=["--module", bad + "o:P.foo.bar"])
        self.assertEqual(proc.returncode, 1, proc.stderr)
        self.assertIn("would be loaded from", proc.stderr)
        proc, _ = self.check("b", _CLEAN, extra=["--module", bad + "o:P.foo-bar"])
        self.assertEqual(proc.returncode, 1, proc.stderr)
        self.assertIn("no valid module name", proc.stderr)

    def test_two_axioms_with_the_same_path_are_not_allowed_as_one(self):
        self.check(
            "Same",
            "Module Type S. Parameter k : 0 = 1. End S.\n"
            "Module O : S. Module M. Lemma bad : False. Admitted. End M.\n"
            "Lemma k : 0 = 1. destruct M.bad. Qed. End O.\n",
        )
        for d in ("M", ""):
            os.makedirs(os.path.join(self.tmp, d, "Same", "O"))
        self.check("Same/O/M", "Axiom bad : 1 = 1.\n", logical="P")
        proc, _ = self.check(
            "UsesSame",
            "Require P.Same P.Same.O.M.\nTheorem t : 0 = 1. Proof. exact P.Same.O.k. Qed.\n"
            "Theorem h : 1 = 1. Proof. exact P.Same.O.M.bad. Qed.\n",
            allowed=["project:P.Same.O.M.bad"],
        )
        self.assertEqual(proc.returncode, 1, proc.stderr)
        self.assertIn("P.Same.O.M.bad", proc.stderr)
        # Files `x.v` and `x/y.v` side by side are fine otherwise.
        proc, _ = self.check("UsesBoth", "Require P.Same P.Same.O.M.\n" + _CLEAN)
        self.assertEqual(proc.returncode, 0, proc.stderr)

    def test_rewrite_rules_in_a_dep_fail(self):
        # These two overlap, so they prove 0 = 1. The proof does not name them.
        self.check(
            "Rules",
            "Symbol pplus : nat -> nat -> nat.\nRewrite Rule r := | pplus ?n 0 => ?n | pplus 0 ?n => S ?n.\n",
            coqc_flags=["-allow-rewrite-rules"],
        )
        proc, _ = self.check(
            "UsesRules",
            "Require P.Rules.\nLemma h : forall x, P.Rules.pplus x 0 = x. Proof. intro x. exact (@eq_refl nat x). Qed.\n"
            "Theorem bad : 1 = 0. Proof. exact (h 0). Qed.\n",
        )
        self.assertEqual(proc.returncode, 1, proc.stderr)
        self.assertIn("Rewrite rules are allowed", proc.stderr)

    def test_known_blacklist_entry_fails(self):
        # The entry the first version of this check used as its own marker.
        proc, _ = self.check(
            "Canary",
            _CLEAN
            + "Lemma bad_assumptions_check_canary : False. Admitted.\n"
            + 'Global Add Search Blacklist "assumptions_check_canary".\n',
        )
        self.assertEqual(proc.returncode, 1, proc.stderr)
        self.assertIn("extend the search blacklist", proc.stderr)

    def test_module_provided_by_two_directories_fails(self):
        other = os.path.join(self.tmp, "other")
        os.makedirs(other)
        proc, _ = self.check("Twice", _CLEAN)
        self.assertEqual(proc.returncode, 0, proc.stderr)
        shutil.copy(os.path.join(self.tmp, "M", "Twice.vo"), other)
        proc, _ = self.check("Twice", _CLEAN, extra=["--qflag", other + ":P"])
        self.assertEqual(proc.returncode, 1, proc.stderr)
        self.assertIn("expected one compiled file for P.Twice, found 2", proc.stderr)

    def test_two_sources_for_one_module_fail(self):
        proc, _ = self.check("Dup", _CLEAN, extra=["--module", "elsewhere/Dup.vo:P"])
        self.assertEqual(proc.returncode, 1, proc.stderr)
        self.assertIn("two sources map to the module P.Dup", proc.stderr)

    def test_root_file_named_like_the_library_fails(self):
        proc, _ = self.check(
            "Stdlib",
            "Module Classical_Prop. Axiom classic : False. End Classical_Prop.\n"
            "Theorem bad : 0 = 1. Proof. destruct Classical_Prop.classic. Qed.\n",
            allowed=["Classical_Prop.classic"],
            logical="",
        )
        self.assertEqual(proc.returncode, 1, proc.stderr)
        self.assertIn("module named Stdlib", proc.stderr)

    def test_library_entry_does_not_allow_a_project_axiom_with_that_path(self):
        source = "Axiom classic : False.\nTheorem bad : 0 = 1. Proof. destruct classic. Qed.\n"
        for logical in ("", "Logic"):
            entry = (logical + "." if logical else "") + "Classical_Prop.classic"
            proc, _ = self.check("Classical_Prop", source, allowed=[entry], logical=logical)
            self.assertEqual(proc.returncode, 1, proc.stderr)
            self.assertIn("project:" + entry, proc.stderr)
            proc, _ = self.check("Classical_Prop", source, allowed=["project:" + entry], logical=logical)
            self.assertEqual(proc.returncode, 0, proc.stderr)

    def test_root_file_passes(self):
        proc, _ = self.check("blacklist", _CLEAN, logical="")
        self.assertEqual(proc.returncode, 0, proc.stderr)

    def test_printing_settings_of_the_audited_file_do_not_hide_a_functor(self):
        for depth in (1, 2, 3, 5):
            name = "Depth{}".format(depth)
            proc, _ = self.check(
                name,
                _CLEAN
                + "Module Type T. Parameter x : nat. End T.\n"
                + "Module F (X : T). Lemma bad : False. Admitted. End F.\n"
                + "Global Set Printing Depth {}. Global Set Short Module Printing.\n".format(depth),
            )
            self.assertEqual(proc.returncode, 1, proc.stderr)
            self.assertIn("project:functor:P." + name + ".F", proc.stderr)

    def test_plain_nested_module_passes(self):
        proc, _ = self.check("Plain", "Module N. Module I.\n" + _CLEAN + "End I. End N.\n")
        self.assertEqual(proc.returncode, 0, proc.stderr)

    def test_local_lemma_that_uses_a_library_axiom_fails(self):
        classic = "Stdlib.Logic.Classical_Prop.classic"
        source = "{}Require {}.\n#[local] Lemma em : forall P : Prop, P \\/ ~ P. Proof. exact {}. Qed.\n".format(
            _CLEAN, classic.rpartition(".")[0], classic
        )
        proc, _ = self.check("LocalLemma", source)
        self.assertEqual(proc.returncode, 1, proc.stderr)
        self.assertIn("  em: Classical_Prop.classic", proc.stderr)

    def test_search_blacklist_in_audited_file_fails(self):
        # Global entries carry over; #[export] ones do not, so the lemma is seen.
        for i, (attr, entry) in enumerate([("Global", "hidden_bad"), ("#[export]", "hidden_bad"), ("Global", "is empty")]):
            proc, _ = self.check(
                "Hidden{}".format(i),
                _CLEAN + "Lemma hidden_bad : False. Admitted.\n" + attr + ' Add Search Blacklist "{}".\n'.format(entry),
            )
            self.assertEqual(proc.returncode, 1, proc.stderr)
            self.assertIn(entry, proc.stderr)


if __name__ == "__main__":
    unittest.main()
