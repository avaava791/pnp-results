# Lean project: Ben-David–Halevi Theorem 4 (single-tape and multi-tape versions)

One Lake project with both instantiations of the characterization. See [../README.md](../README.md)
for the statements and what is (not) claimed.

## Dependencies

- `lean-toolchain`: `leanprover/lean4:v4.34.0`.
- `require` (pinned in `lakefile.toml` and `lake-manifest.json`): Foundation `33f9f685` and
  AlphaCentauri `a633ba63`. All 17 package versions in `lake-manifest.json` (Mathlib `5ed29652`, …)
  equal those of the lake manifest of goodstein-independence `cc0bfad5`.
- **goodstein-independence** ([cc0bfad5](https://github.com/FormalizedFormalLogic/goodstein-independence/tree/cc0bfad5a26d1fb134834352859e4be9cebfac68),
  Apache-2.0, [`LICENSE-goodstein-independence`](LICENSE-goodstein-independence)) is not required as
  a package. The 54 modules used by `GoodsteinPA.WainerGeneral` are included under `GoodsteinPA/`.
  51 files are identical to upstream. Three files (`Encoding.lean`, `OperatorZinfty/Basic.lean`,
  `Zef2TC/Embedding.lean`) differ only in their import lines: `Foundation.FirstOrder.Incompleteness.Second`
  is replaced by the modules actually used, `Foundation.Vorspiel.Computability` and
  `Foundation.FirstOrder.LK.Simplified`. Definitions and proofs are unchanged. Reason: requiring the
  whole package builds `Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Term.Basic`, which alone
  needs about 11.6 GiB, more than a standard GitHub-hosted runner (8 GB) has.
- **CSLib** ([8a8ad748](https://github.com/leanprover/cslib/tree/8a8ad7489cdccb007ad7279bfb9d03bbda2229ad),
  Apache-2.0, [`LICENSE-Apache-2.0.txt`](LICENSE-Apache-2.0.txt)) is not required as a package (it
  targets a newer toolchain). The eight files used by the multi-tape version are included under
  `Cslib/`. In `Cslib/Computability/Machines/Turing/MultiTape/Nondeterministic.lean`, lines 170 and
  171 use `by omega` instead of `by lia`; the other seven files are identical to upstream.
- Parts adapted from **AlphaCentauri** (Apache-2.0, [`LICENSE-AlphaCentauri`](LICENSE-AlphaCentauri)):
  see [PORT.md](PORT.md).
- The license headers of the included upstream files are kept. All other files were written for
  this project.

## Build and audit

```bash
lake exe cache get   # Mathlib build cache (optional; otherwise Mathlib is built from source)
lake build           # default targets GoodsteinPAVendored, BDH, CslibVendored, Multitape
for f in Axioms*.lean; do lake env lean "$f"; done
```

The `Axioms*.lean` files print `#print axioms` for the 250 theorems listed in
[`EXPECTED_THEOREMS.txt`](EXPECTED_THEOREMS.txt); every line must show a subset of
`[propext, Classical.choice, Quot.sound]`. Their types (`#check` output) are in
[`THEOREM_TYPES.txt`](THEOREM_TYPES.txt). The output of the axiom audit is in
[`axioms.log`](axioms.log).

Resources: with `LEAN_NUM_THREADS=1` and the Mathlib cache, `lake build` takes about 17–22 minutes on a
2-core, 8 GB runner (22 minutes when Foundation and AlphaCentauri are built too) and peaks at about
7 GiB of memory (the largest module is `GoodsteinPA.Internal`).

## Main files

| File | Content |
|---|---|
| `BDHTheorem4.lean` | Theorem 4 (a)–(c) for any primitive recursive error relation; `PA1Provable`, `BDHCondition` |
| `BDHEncoding.lean` | The 2-bit token decoder `cnf2` and `ErrSAT2` |
| `BDHCore.lean` | Single-tape machine model, clocked run, and the degenerate first encoding `cnfOfNat` |
| `BDHMain.lean` | (a)–(c) for `ErrSAT2`, classical and input-length forms of (b) |
| `InfinitePA.lean` | `PAall := 𝗣𝗔 ∪ {true Π₁ sentences}` and `infinite_iff` |
| `BDHTheorem4Wainer.lean` | (d), forward direction, using the upstream Wainer theorem as a proof term |
| `ReverseTotal.lean` | `pa_total`: PA proves totality of each `ONote.fastGrowing o` |
| `BDHOrdinal.lean` | `bdh_d_iff`, `epsilon_iff`, `epsilon_decision_iff` |
| `Questions.lean`, `Catalogue.lean`, `Clock.lean` | `PNP.Statement` over CSLib `MultiTapeTM`; enumeration of finite tables |
| `RawMachine.lean`, `MachineSemantics.lean`, `CatalogueBridge.lean` | Primitive recursive simulation; `fail`; `catalogue_exact` |
| `MultiLight.lean`, `MultiFull.lean` | `multiA`, `multi_meaning`, `positive_multi`, `negative_multi`, `decided_multi`, `independent_multi` |
