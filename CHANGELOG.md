# Changelog

## Unreleased

### Fixed

- If the Nix store path of a Rocq library is gone, the build fails and names the
  library and the command that fetches it again. Before, most libraries silently
  dropped out of the toolchain, and proofs failed later with a Rocq message.

## 0.2.0

All proofs are checked by Rocq 9.0.1.

### Known limits

- Rocq 9.0.1 has publicly known kernel bugs. Rocq 9.2.1 fixes many of them. The
  README says what that means for `rocq_assumptions_test`.
- `rocq_assumptions_test` protects against mistakes. One independent attack on
  the Rocq side failed, but it was made on an earlier version, and the test has
  changed since. Two rounds on the Bazel side found gaps, which are repaired or
  listed in the README.
- A passing test says that a statement is proved. It does not say that the
  statement describes your Rust code.

### Upgrade from 0.1.0 if you run proof tests

In 0.1.0, `rocq_library` and `rocq_proof_test` pass without compiling any proof
if the Rocq toolchain provides no `coqc`. Since 0.2.0 the build fails (#60).
`rocq_proof_test` also fails without `deps`, and if no dep compiles a file in
its `srcs`.

### Upgrade from 0.1.0: MODULE.bazel

- In `use_repo(rocq_of_rust, ...)`, replace `rocq_of_rust_source` with
  `rocq_of_rust_build`, and do the same in labels in your `BUILD` files.
- The Nix package set changed. If Rocq reports `inconsistent assumptions over
  library Corelib.Init.Prelude`, old libraries are still in the output base. Run
  `bazel fetch --force --repo=@rocq_stdlib --repo=@rocq_coqutil
  --repo=@rocq_hammer --repo=@rocq_hammer_tactics`.

### Upgrade from 0.1.0 if you have your own rule that reads `RocqInfo`

- A library whose output directory is a parent of a dep's directory now keeps
  its own prefix: a module that was compiled as `Correctness` is now
  `proofs.Correctness`. Pass all `include_paths` as `-Q`, parent directories
  first, because the last mapping of a directory wins.
- `RocqInfo.compiled` contains the files of all dependencies. The files of the
  target itself are in `own_compiled`.

### Upgrade if you already use `rocq_assumptions_test` from main

- An axiom or `Admitted` proof of your own code now needs its full path in
  `allowed_axioms`: `project:proofs.MyFile.helper`. Functors, module types and
  sealed modules that the test cannot look into need an entry with their kind,
  such as `project:functor:proofs.MyFile.F`. The failure message prints the
  entry.
- The test fails if a file behind `deps` was compiled with `extra_flags` other
  than `-impredicative-set` and `-w`. `-impredicative-set` itself has to be
  listed in `allowed_axioms` if a proof needs it, which includes every proof
  that uses the rocq-of-rust library.
- The test fails if a source behind `deps` contains the word `Checking`, `ML`,
  `Elpi` or `elpi`, or a `Load` command. Comments count.
- Every target in `deps` needs a declaration and sources of its own. Replace a
  target that only re-exports or groups others with the targets behind it.

### Added

- `rocq_assumptions_test`: fails if a theorem rests on an axiom or an `Admitted`
  proof that is not on its allowlist (#45). It refuses sources and compiler
  flags that switch kernel checks off, and libraries that are not declared.
- Floating-point error bounds with Flocq, Gappa and Coq-Interval
  (`gappa_proof`, `rocq_interval_proof`). `gappa_proof` refuses a rewriting hint
  that Gappa takes as given. The packages are switched on or off separately from the
  rocq-of-rust libraries by `with_fp_proof_deps` (#37, #51).

### Fixed

- rocq-of-rust builds in a workspace that registers its own Rust toolchain
  (#79). Consumers can drop their patch for this.
- The smpl and gappalib-coq builds are protected from Nix garbage collection,
  and fetching fails if the built library is incomplete (#88).
- rocq-of-rust builds from scratch on macOS 27.3, which refuses the stripped
  procedural-macro libraries of an optimized build (#88).
- The gappalib-coq and smpl sources are pinned by SHA-256, smpl by commit (#82).
- A `rocq_library` uses the `include_path` of a dep whose files are in the same
  output directory, and tells its dependents so. A dep that covers a parent
  directory no longer changes the prefix.
- The smpl and gappalib-coq sources build with Bazel 7, whose repository names
  contain a `~` that Nix refuses.
- `RocqInfo.compiled` contains the files of all dependencies (#53).

### Changed

- rocq-of-rust is built by rules_rust with a pinned nightly compiler. No Rust
  installation is needed on the host.
- `rocq.toolchain` accepts only `version = "9.0"`. The libraries are built for
  that version. An unknown version was replaced by 9.0 without a message.
- `rocq_library` needs `python3` in `/usr/bin` of the machine that runs the build.
