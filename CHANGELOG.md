# Changelog

## 0.2.0

All proofs are checked by Rocq 9.0.1.

### Known limits

- Rocq 9.0.1 has publicly known kernel bugs that Rocq 9.2.1 fixes. The README
  says what that means for `rocq_assumptions_test`.
- `rocq_assumptions_test` protects against mistakes. The final version resisted
  one independent attack on the Rocq side. One on the Bazel side found gaps,
  which are repaired or listed in the README; it was not repeated afterwards.
- A passing test says that a statement is proved. It does not say that the
  statement describes your Rust code.

### Upgrade from 0.1.0 if you run proof tests

In 0.1.0, `rocq_library` and `rocq_proof_test` pass without compiling any proof
if the Rocq toolchain provides no `coqc`. Since 0.2.0 the build fails (#60).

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
- Every target in `deps` needs a declaration and sources of its own. Replace a
  target that only re-exports or groups others with the targets behind it.

### Added

- `rocq_assumptions_test`: fails if a theorem rests on an axiom or an `Admitted`
  proof that is not on its allowlist (#45). It refuses sources and compiler
  flags that switch kernel checks off, and libraries that are not declared.
- Floating-point error bounds with Flocq, Gappa and Coq-Interval
  (`gappa_proof`, `rocq_interval_proof`), switched on or off separately from the
  rocq-of-rust libraries by `with_fp_proof_deps` (#37, #51).

### Fixed

- rocq-of-rust builds in a workspace that registers its own Rust toolchain
  (#79). Consumers can drop their patch for this.
- The smpl and gappalib-coq builds are protected from Nix garbage collection,
  and fetching fails if the built library is incomplete (#88).
- rocq-of-rust builds from scratch on macOS 27.3, which refuses the stripped
  procedural-macro libraries of an optimized build (#88).
- The gappalib-coq and smpl sources are pinned by SHA-256, smpl by commit (#82).
- `RocqInfo.compiled` contains the files of all dependencies (#53).

### Changed

- rocq-of-rust is built by rules_rust with a pinned nightly compiler. No Rust
  installation is needed on the host.
- `rocq_library` needs `python3` on the machine that runs the build.
