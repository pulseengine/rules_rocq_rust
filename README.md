<div align="center">

# rules_rocq_rust

<sup>Bazel rules for Rocq theorem proving and Rust formal verification</sup>

&nbsp;

![Bazel](https://img.shields.io/badge/Bazel-43A047?style=flat-square&logo=bazel&logoColor=white&labelColor=1a1b27)
![Rocq](https://img.shields.io/badge/Rocq-9.0-A44E9C?style=flat-square&labelColor=1a1b27)
![License: Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-blue?style=flat-square&labelColor=1a1b27)

</div>

&nbsp;

Bazel rules for Rocq theorem proving and Rust formal verification with hermetic toolchain support via [Nix](https://nixos.org/).

> [!NOTE]
> Part of the PulseEngine toolchain. Powers the mechanized proofs in Meld, Loom, and PulseEngine verification infrastructure.

## Features

- **Rust to Rocq to Proofs**: Complete pipeline from Rust code to verified proofs
- **rocq-of-rust Integration**: Translate Rust to Rocq via [rocq-of-rust](https://github.com/formal-land/rocq-of-rust)
- **Hermetic Toolchains**: Rocq 9.0, coqutil, Hammer, smpl via nixpkgs
- **Cross-Platform**: Linux, macOS (Intel and Apple Silicon)
- **Bazel 8 bzlmod**: Modern module system support

## Prerequisites

### Nix (Required)

Use the [Determinate Nix Installer](https://github.com/DeterminateSystems/nix-installer), not the
official NixOS installer. On macOS, Apple resets `/etc/zshrc` (and other global `/etc/*` config)
on every OS update as a matter of policy, which silently strips the Nix shell hook; the Determinate
installer ships a LaunchDaemon that detects and repairs this automatically on boot ("Nix Survival
Mode" -- see [issue #48](https://github.com/pulseengine/rules_rocq_rust/issues/48) for the
root-caused writeup). The official installer has no equivalent, so without it the hook silently
disappears after every macOS update and has to be rediscovered and repaired by hand.

```bash
curl --proto '=https' --tlsv1.2 -sSf -L https://install.determinate.systems/nix | sh -s -- install
```

CI deliberately uses [`cachix/install-nix-action`](https://github.com/cachix/install-nix-action)
instead (see `.github/workflows/ci.yml`): CI runners are fresh ephemeral VMs on every run, so the
self-healing daemon that matters on a long-lived dev machine has nothing to persist across and
nothing to repair.

Rocq and its libraries live in the Nix store. Links in Bazel's output base keep a Nix clean-up from
deleting them (up to 0.1.0, smpl and gappalib-coq had no such link). `bazel clean --expunge` or
deleting the output base removes the links, and the next clean-up may delete the packages. They are
then downloaded or built again on the next build. If the build reports `no ... files in @@...` or
`no coqc in @@...`, a package is missing: run the `bazel fetch` command from the message.

### Python 3 (Required)

The machine that runs the build needs `python3` in `/usr/bin`.

Rust is not needed on the host: rocq-of-rust is built with its own pinned nightly compiler.

## Quick Start

### 1. Add to MODULE.bazel

```starlark
bazel_dep(name = "rules_rocq_rust", version = "0.2.0")

git_override(
    module_name = "rules_rocq_rust",
    remote = "https://github.com/pulseengine/rules_rocq_rust.git",
    commit = "<latest-commit>",
)

# Configure Rocq toolchain
rocq = use_extension("@rules_rocq_rust//rocq:extensions.bzl", "rocq")
rocq.toolchain()
use_repo(rocq, "rocq_toolchains", "rocq_stdlib", "rocq_coqutil", "rocq_hammer", "rocq_hammer_tactics", "rocq_smpl")
register_toolchains("@rocq_toolchains//:all")

# Configure rocq-of-rust
rocq_of_rust = use_extension("@rules_rocq_rust//coq_of_rust:extensions.bzl", "rocq_of_rust")
rocq_of_rust.toolchain(use_real_library = True)
use_repo(rocq_of_rust, "rocq_of_rust_toolchains", "rocq_of_rust_build")
register_toolchains("@rocq_of_rust_toolchains//:toolchain")
```

### 2. Create a Rust file to verify

```rust
// point.rs
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Point { pub x: i32, pub y: i32 }

impl Point {
    pub fn origin() -> Self { Point { x: 0, y: 0 } }
    pub fn new(x: i32, y: i32) -> Self { Point { x, y } }
}
```

### 3. State and prove something about it

```coq
(* point_proofs.v *)
Require Import RocqOfRust.RocqOfRust.
Require Import point.

Theorem origin_succeeds :
  exists v : Value.t, Impl_point_Point.origin [] [] [] = LowM.Pure (inl v).
Proof. eexists. reflexivity. Qed.
```

### 4. Add BUILD.bazel

```starlark
load("@rules_rocq_rust//coq_of_rust:defs.bzl", "rocq_rust_verified_library")
load("@rules_rocq_rust//rocq:defs.bzl", "rocq_library")

rocq_rust_verified_library(
    name = "point_verified",
    rust_sources = ["point.rs"],
    extra_flags = ["-impredicative-set"],
)

rocq_library(
    name = "point_proofs",
    srcs = ["point_proofs.v"],
    deps = [":point_verified"],
    extra_flags = ["-impredicative-set"],
)
```

### 5. Build and verify

```bash
bazel build //:point_proofs
```

## API Reference

### rocq_library

Compiles Rocq `.v` files to `.vo`. With no registered Rocq toolchain, or a
toolchain without `coqc`, the build fails; there is no source-only fallback.

| Attribute | Description |
|-----------|-------------|
| `srcs` | Rocq source files (`.v`) |
| `deps` | Dependencies on other `rocq_library` targets |
| `include_path` | Logical path for this library (default: package path). If the files of a dep are in the same output directory, the path of that dep is used, of the last one if there are several |
| `extra_flags` | Extra flags passed to coqc |

### coq_of_rust_library

Translates Rust source files to Rocq.

| Attribute | Description |
|-----------|-------------|
| `rust_sources` | Rust source files to translate |
| `edition` | Rust edition (default: "2021") |

### rocq_rust_verified_library

Convenience macro: translates Rust to Rocq and compiles.

### rocq_proof_test

Test rule that verifies proofs compiled successfully. It fails at analysis if
it has no `deps`, if a dep provides no compiled `.vo` files, or if a file in
`srcs` is not compiled by any dep. The kernel check itself happens when the
deps compile.

## Toolchain Contents

| Component | Description |
|-----------|-------------|
| Rocq 9.0.1 | Core theorem prover |
| coqutil | Utility library |
| Hammer | Automated proof tactics |
| smpl | Simplification tactics |
| Flocq | Floating-point formalization library |
| Coq-Interval | Interval arithmetic / approximation-error bounds, usable via `rocq_interval_proof` (see `rocq:defs.bzl`) -- Coq-Interval's real dependency closure (mathcomp, bignums, hierarchy-builder, coq-elpi) is resolved by a dedicated `coq_9_0.withPackages(...)` environment, not the primary toolchain |
| Coquelicot | Real analysis library (Coq-Interval's dependency) |
| Gappa | Rounding-error prover binary, kernel-checked via `gappa_proof` (see `rocq:defs.bzl`) |
| gappalib-coq | Gappa's Rocq support library (built from source against Flocq) |
| rocq-of-rust | Rust-to-Rocq translator (pinned version) |

## Lockfiles

`MODULE.bazel.lock` (root and `examples/rust_to_rocq`) and
`coq_of_rust/cargo/Cargo.lock` are committed and authoritative. `.bazelrc` sets
`--lockfile_mode=error`, so a `MODULE.bazel` or `Cargo.toml` change the
committed lock does not record fails instead of re-resolving; without it,
crate_universe silently re-resolves a stale `Cargo.lock` and rewrites it. After
a dependency change, run `bazel mod deps --lockfile_mode=update` in the root
and in `examples/rust_to_rocq`, and commit the lockfiles.
`tools/lockfile_check.sh` (CI, Build Example (Linux)) fails if a lockfile is
missing, out of date with its manifests, or a `Cargo.lock` has a RustSec
vulnerability.

## Supported Platforms

| Platform | Status |
|----------|--------|
| Linux x86_64 | Supported |
| Linux aarch64 | Supported |
| macOS x86_64 | Supported |
| macOS aarch64 | Supported |

## Examples

See `examples/rust_to_rocq/` for a complete working example:

```bash
bazel build //examples/rust_to_rocq:point_proofs
bazel build //examples/rust_to_rocq:advanced_verified
bazel test //examples/rust_to_rocq:point_proofs_test
```

See `examples/gappa_proof/` for a machine-checked floating-point error-bound
proof (Gappa + Flocq), kernel-checked by Rocq:

```bash
bazel test //examples/gappa_proof:rounding_bound_test
```

See `examples/interval_proof/` for a smoke test proving Coq-Interval is
actually usable (`Require Import Interval.Tactic`), not just fetched:

```bash
bazel test //examples/interval_proof:smoke_test
```

See `examples/assumptions_check/` for the `Print Assumptions` gate (below) in
action:

```bash
bazel test //examples/assumptions_check:clean_assumptions_test
```

## Trust Boundary

**A green `rocq_proof_test` proves the Rocq kernel accepted a proof script —
it does not by itself prove that script is free of `Admitted` obligations or
project-local `Axiom`s.** A proof resting on either is a vacuous
verification: the guarantee is not enforced on the path that executes.

Use `rocq_assumptions_test` to close that gap. It runs Rocq's own
`Print Assumptions` on every declaration of a target and fails the build if
anything beyond an explicit `allowed_axioms` list is load-bearing — an
`Admitted` proof surfaces as an axiom named after the declaration itself, so it
cannot hide. Declarations are enumerated from the compiled module
(`Search _ inside`), so `Example`, `Definition … Admitted.`, `Local`/`#[local]`
forms, nested modules and top-level `Axiom`s are all checked, and the test fails
if any target in `deps` has no declarations, rather than passing it unmeasured:

```starlark
load("@rules_rocq_rust//rocq:defs.bzl", "rocq_assumptions_test")

rocq_assumptions_test(
    name = "my_lib_assumptions_test",
    deps = [":my_lib"],
    allowed_axioms = [],  # any axiom or Admitted proof fails the build
)
```

An allowlist entry matches a library axiom by its full path or any suffix of it
(`Classical_Prop.classic`). An axiom or `Admitted` proof declared in your own
code needs `project:` and its full path (`project:proofs.MyFile.helper`; the
failure message prints it), so it cannot pass by sharing a library axiom's name.

Neither `Print Assumptions` nor `rocqchk -o` sees an `Admitted` proof inside a
functor body or a module type, or one that the signature of a sealed module
(`Module M : S`) leaves out. The test therefore fails on each of these unless
`allowed_axioms` names it with its kind (`project:functor:`,
`project:module-type:` or `project:sealed-module:` and the full path); the report then lists it under
`not_checked`. It also fails if a file extends the search blacklist or leaves
universe checking off, or if a module is not backed by exactly one file.

The test also runs `rocqchk` on the same files, because `Print Assumptions` can
miss a kernel check that was switched off inside a proof. A proof that needs
`-impredicative-set` fails unless `allowed_axioms` contains that flag: it changes
the logic, and together with some classical axioms it proves `False`. Known limit: only the
files of the targets in `deps` are audited. A statement that mentions an
unproven constant from another target, while its proof does not use it, is not
reported. List that target in `deps` too. The same holds for a file that only
re-exports others: next to declarations of its own target it passes, and the
files it re-exports are not audited. A target that `select()` leaves out of
`deps` is not audited, and Bazel reports an incompatible test as skipped, not
as failed. Bazel also runs no audit, and exits 0, for a `manual` test behind a
wildcard, for one that a tag filter removes together with `--build_tests_only`,
and with `--output_groups=none`. If you write your own rule that returns `RocqInfo`, the test relies
on it to name all of its files and to scan the source that it really compiles.

A kernel check that is off while a module is included or applied leaves no trace
in the compiled file, and can prove `False`. So the test also reads the sources
of all project files behind `deps`, comments included, and fails on the words
`Checking` (as in `Unset Universe Checking`), `ML`, `Elpi` and `elpi`, and on
`Load` where it could be the command. It fails if one of these files was compiled
with `extra_flags` other than `-impredicative-set` and `-w`, or has changed since it
was scanned, just before it was compiled. To switch a check off
for one definition, use `#[bypass_check(...)]`: that is reported like an axiom.
Every project library that is loaded must come from a target in `deps`, also
indirectly.

The pinned Rocq 9.0.1 has publicly known kernel bugs that a deliberately written
proof can use to prove `False`
([upstream list](https://github.com/rocq-prover/rocq/blob/master/dev/doc/critical-bugs.md)).
`rocqchk` 9.0.1 has most of them too, so this test can miss such a proof. An update is
planned.

The test protects against mistakes. Against a deliberately deceptive project,
one independent attack on the Rocq side and two rounds on the Bazel side were made.
What they found is repaired or listed here, and the test has changed since. Still possible on purpose: a build action
that runs without a sandbox can replace a compiled file before the audit reads it.

A passing test says that a statement is proved. It does not say that the
statement describes your Rust code: read the statement, or prove it about code
that `coq_of_rust_library` translated.

Some honest setups fail as well, because the test cannot be sure of them:

- a package and its subpackage in one test, or two targets of one package with
  different `include_path`s, neither of which depends on the other: use one test for each;
- an axiom that a sealed module hides, or whose full path fits two files: it
  cannot be allowed;
- a functor applied to an alias or an `Include` copy of a module that declares an
  inductive type: `rocqchk` 9.0.1 can crash on it;
- a source that has one of the words above as a name or in a comment;
- a proof that relies on `Set Definitional UIP`: no `allowed_axioms` entry covers it;
- one target that `deps` reaches in two configurations (through a transition);
- a target that contains only notations or tactics: leave it out of `deps`.

`deps` may also be `rocq_interval_proof` targets. Those are audited under the
Coq-Interval environment's own coqc, so one test cannot mix them with
toolchain-compiled `rocq_library` targets; use two tests. An interval proof
rests on the Stdlib real-number axioms and on the kernel's primitive integer,
float and array operations; `examples/interval_proof/trusted_base.bzl` lists
the measured set (102 names for `sqrt2_bound`).

It emits `<name>.assumptions.json` — which declarations are clean and which
axioms each tainted one depends on — as machine-readable trusted-base
evidence, rather than a hand-maintained count that can drift across files.

**`rocq-of-rust`'s Rust-to-Rocq translation is trusted, not verified.** The
`coq_of_rust_library`/`rocq_rust_verified_library` rules translate Rust source
into a Rocq model and then prove properties *about that model*. A theorem
proved this way says nothing about the original Rust if the translation is
unfaithful — the translation step itself sits inside this toolchain's trusted
base, the same way an ISA semantics model sits inside the trusted base of a
hardware proof. `rocq_assumptions_test` and `rocq_proof_test` gate what
happens *after* translation; they do not, and cannot, validate the
translation step itself. Downstream honesty ledgers consuming proofs built
with `coq_of_rust_library` should record rocq-of-rust's translation as a
named trusted-base entry, not assume it away.

## License

Apache-2.0 &mdash; see [LICENSE](LICENSE).

---

<div align="center">

<sub>Part of <a href="https://github.com/pulseengine">PulseEngine</a> &mdash; Bazel rules powering the Rocq theorem-proving toolchain</sub>

</div>
