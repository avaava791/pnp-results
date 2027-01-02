# Reproducing the Lean verification

This note explains how to re-check the theorems tagged `[Lean: ...]` in
`paper/main.tex`. The Lean files are in `lean/src/`. The folder `lean/` is a
Lake project; run every command below from it.

## 0. One command

```sh
cd lean
bash scripts/verify.sh
```

`scripts/verify.sh` checks the SHA-256 sums (`SHA256SUMS`) and the common
prefix `Q.lean`, rejects forbidden tokens (`sorry`, `admit`, `axiom`,
`native_decide`, `implemented_by`, `extern`, `unsafe`; comments and strings
are ignored), fetches the Mathlib cache, type-checks the five files, and checks
that every `#print axioms` report uses only `propext`, `Classical.choice`,
`Quot.sound` and that every `#print axioms` command was reported. The
reports of our run are in `axioms.log`. Sections 1–5 describe the same checks
step by step.

## 1. Files

| File | Size | SHA-256 | Role |
|---|---|---|---|
| `Q.lean` | 2056 bytes | `40aca1a413eacb023bdab36f24804ec8d239ffa322fb738aa86fb80b8e4e7e16` | Fixed statement: `Cube`, `Cube.pts`, `IsPartition`, `Reducible`, `Tight` (Definitions 2.2, 2.3, 3.1 of Filmus et al.), `QPos`, `QNeg` |
| `SubcubeFour.lean` | 176810 bytes, 3840 lines | `dbc1cf0db66948353d146e99d013dfdd20df88152fe59b87bd8577dc8cfd5dd8` | `Q.lean` verbatim, followed by the proof; main theorem `APos : QPos`; after it, the section `SubcubeFour.Extra` (supplementary statements not used by `APos`: `nstar_add_two_le`, `planes_share_fixed`, `two_of_three`, `star_or_triangle_strong`) |
| `Upper.lean` | 44416 bytes, 1103 lines | `97e6328bf2de1d7c2ea1552e738aace946f332ffd8ae7d8d3bf02388a075bc91` | `Q.lean` verbatim, followed by the upper bound of FHK Theorem 3.3 for all n ≥ 3, q ≥ 2: `SubcubeFour.Upper.upper_bound_general`, and the case n = 4: `SubcubeFour.Upper.upper_bound` |
| `Exact.lean` | 219828 bytes, 4911 lines | `c2847a3dfba93b7c3b88bc98055488f048b57edff39ee3f587cea8db61353c5d` | `SubcubeFour.lean`, then `Upper.lean` after `Q.lean`, then the corollary `min_size_eq` (the minimum for n = 4 is exactly 3q(q−1)+1) |
| `Witness.lean` | 11220 bytes, 286 lines | `d2a26c6687e8d07e18cdd39a27af7bfd4bcaedff5375dad2a408bdf99721127d` | `Q.lean` verbatim, followed by two explicit extremal partitions: `QPos_sharp_at_two` (q = 2, 7 parts), `QPos_sharp_at_three` (q = 3, 19 parts), and their types `F2_type`, `F3_type` |

Each file is a single self-contained file (only `import Mathlib`).

## 2. Environment

- Lean toolchain: `leanprover/lean4:v4.34.1`
- Mathlib: tag `v4.34.1`, commit `d13f23b723b8a846827a245b89c10fc7d3f11612`
- The folder `lean/` is this Lake project: `lakefile.toml` (requires Mathlib
  `v4.34.1`), `lean-toolchain` (`leanprover/lean4:v4.34.1`), and
  `lake-manifest.json` (pins the commit above). Run `lake exe cache get` there
  (or build Mathlib in full).
- Resources: the check used at most about 1.45 GB of memory and took about
  80–120 s of wall-clock time after Mathlib was built (on a shared machine).

## 3. Checks

Run from the folder `lean/`:

```sh
# (a) integrity
sha256sum src/Q.lean src/SubcubeFour.lean src/Witness.lean src/Upper.lean src/Exact.lean
for f in SubcubeFour Witness Upper Exact; do cmp -n 2056 src/Q.lean src/$f.lean && echo "prefix ok: $f"; done

# (b) no forbidden constructs (expect no output)
grep -nE 'sorry|admit|native_decide|implemented_by|@\[extern|^\s*axiom ' src/SubcubeFour.lean src/Witness.lean src/Upper.lean src/Exact.lean

# (c) options (expect exactly one line, in SubcubeFour.lean:
#     2947:set_option maxHeartbeats 2000000 in)
grep -n 'set_option' src/SubcubeFour.lean src/Witness.lean

# (d) type-check
lake env lean src/SubcubeFour.lean; echo "exit $?"

# (e) type-check the extremal examples
lake env lean src/Witness.lean; echo "exit $?"

# (f) type-check the upper bound and the exact minimum
lake env lean src/Upper.lean; echo "exit $?"
lake env lean src/Exact.lean; echo "exit $?"
```

Expected output of (d): exit code 0, no errors. There are linter warnings of
the form `warning: Unused tactic linter: 'push_cast' does nothing` (20 warning
lines in our run); they do not affect the result. Apart from the warnings, the
output consists of exactly these lines, in this order:

```
'sq_le_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'bound_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'QPos_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'SubcubeFour.Structure.conflict' depends on axioms: [propext, Classical.choice, Quot.sound]
'SubcubeFour.Structure.share_fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
'SubcubeFour.Structure.share_other_fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
'SubcubeFour.Structure.slice_planes_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'SubcubeFour.Structure.star_or_triangle' depends on axioms: [propext, Classical.choice, Quot.sound]
'SubcubeFour.Structure.fiber_reducible' depends on axioms: [propext, Classical.choice, Quot.sound]
'SubcubeFour.Structure.pts_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'SubcubeFour.Structure.closed_subcube' depends on axioms: [propext, Classical.choice, Quot.sound]
'SubcubeFour.Bound.star_cnt_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'SubcubeFour.Bound.tri_cnt_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'SubcubeFour.Bound.a2_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'card_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'card_lower2' depends on axioms: [propext, Classical.choice, Quot.sound]
'SubcubeFour.Main.tri_case' depends on axioms: [propext, Classical.choice, Quot.sound]
'APos' depends on axioms: [propext, Classical.choice, Quot.sound]
APos : QPos
'card_lower2' depends on axioms: [propext, Classical.choice, Quot.sound]
'SubcubeFour.Main.tri_case' depends on axioms: [propext, Classical.choice, Quot.sound]
'SubcubeFour.Main.star_case' depends on axioms: [propext, Classical.choice, Quot.sound]
'APos' depends on axioms: [propext, Classical.choice, Quot.sound]
'SubcubeFour.Extra.nstar_add_two_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'SubcubeFour.Extra.planes_share_fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
'SubcubeFour.Extra.star_or_triangle_strong' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Expected output of (e): exit code 0, no errors, no warnings, and exactly

```
'SubcubeFour.Witness.witness_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'SubcubeFour.Witness.witness_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'QPos_sharp_at_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'QPos_sharp_at_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'SubcubeFour.Witness.F2_type' depends on axioms: [propext, Classical.choice, Quot.sound]
'SubcubeFour.Witness.F3_type' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`Witness.lean` uses the tactics `decide` and `decide +kernel` (kernel
evaluation; no `native_decide`, no extra axioms). In our run it took about
20 s and at most about 1.48 GB of memory.

The two partitions (`none` = `*`) are

- q = 2: `0*00, 00*1, *010, 0101, *11*, 1*0*, 1011`
- q = 3: `0000, 0**1, *010, 0020, *1*0, 1000, 1020, 200*, 2011, 202*, 21*1,
  0**2, 2012, 21*2, 02*0, 1**1, 12*0, 1**2, 22**`

The statements are

```lean
theorem QPos_sharp_at_two : ∃ F : Finset (Subcube.Cube 2 4),
    IsPartition F ∧ ¬ Reducible F ∧ Tight F ∧ F.card = 3 * 2 * (2 - 1) + 1
theorem QPos_sharp_at_three : ∃ F : Finset (Subcube.Cube 3 4),
    IsPartition F ∧ ¬ Reducible F ∧ Tight F ∧ F.card = 3 * 3 * (3 - 1) + 1
```

and `F2_type`, `F3_type` state that the q = 2 example is of star type (every
part with two free coordinates fixes coordinate 2) with a_0 = a_2 = 2, and the
q = 3 example is of triangle type (coordinate 2 is free in every part with two
free coordinates, and every coordinate is free in some such part) with
a_0 = a_2 = 6; in both, q·a_2 = a_0 + q(q−1)^2.

## 4. Checking that the statement is the one in the fixed file

The proof defines its own notions in the namespaces `SubcubeFour`, `SubcubeFour.Volume`, `SubcubeFour.Structure`,
`SubcubeFour.Bound`, `SubcubeFour.Main`, `SubcubeFour.Arith`. To make sure that the top-level `APos` refers to
the definitions of `Q.lean`, append to a copy of `SubcubeFour.lean`:

```lean
example : _root_.QPos := _root_.APos
#print QPos
#print Subcube.IsPartition
#print Subcube.Reducible
#print Subcube.Tight
#print Subcube.Cube.pts
#print Subcube.Cube
```

and check the copy as in 3(d). The `example` must be accepted, and the
printed definitions must be (up to line breaks):

```
def QPos : Prop :=
∀ (q : ℕ), 2 ≤ q → ∀ (F : Finset (Cube q 4)), IsPartition F → ¬Reducible F → Tight F → 3 * q * (q - 1) + 1 ≤ F.card
def Subcube.IsPartition : {q n : ℕ} → Finset (Cube q n) → Prop :=
fun {q n} F => (∀ s ∈ F, ∀ t ∈ F, s ≠ t → Disjoint s.pts t.pts) ∧ ∀ (x : Fin n → Fin q), ∃ s ∈ F, x ∈ s.pts
def Subcube.Reducible : {q n : ℕ} → Finset (Cube q n) → Prop :=
fun {q n} F => ∃ G ⊆ F, 1 < G.card ∧ G.card < F.card ∧ ∃ c, c.pts = ⋃ s ∈ G, s.pts
def Subcube.Tight : {q n : ℕ} → Finset (Cube q n) → Prop :=
fun {q n} F => ∀ (i : Fin n), ∃ s ∈ F, s i ≠ none
def Subcube.Cube.pts : {q n : ℕ} → Cube q n → Set (Fin n → Fin q) :=
fun {q n} s => {x | ∀ (i : Fin n), s i = none ∨ s i = some (x i)}
@[reducible] def Subcube.Cube : ℕ → ℕ → Type :=
fun q n => Fin n → Option (Fin q)
```

We ran exactly this check (2027-01-01 UTC, on the 3840-line file); the output
matched, with exit code 0 and no errors. We also ran check (e) on
`Witness.lean` (2027-01-01 UTC, 286-line file); the output matched. The axiom
reports of our run of `scripts/verify.sh` are in `axioms.log`.

Expected output of (f): exit code 0 for both, no errors. `Upper.lean` prints `#print axioms` lines for `upper_bound`, `upper_bound_general` and its lemmas, all `[propext, Classical.choice, Quot.sound]`. `Exact.lean` repeats the output of (d) (it contains `SubcubeFour.lean`, so the same 20 `push_cast` linter warnings appear), then the lines of `Upper.lean`, and ends with `'min_size_eq' depends on axioms: [propext, Classical.choice, Quot.sound]`. Checked on 2027-01-01, and again with `scripts/verify.sh` on 2027-01-02 (`axioms.log`).

## 5. Options used

Only `set_option maxHeartbeats 2000000 in` for the single theorem
`SubcubeFour.Main.coreK` (line 2947 of `SubcubeFour.lean`; the same line in
`Exact.lean`, which begins with `SubcubeFour.lean`). `Upper.lean` and
`Witness.lean` use no options. It does not affect the axioms used.

## 6. Not covered by the Lean check

The upper bound (FHK Theorem 3.3, for all n ≥ 3) and hence non-emptiness for every q ≥ 2 are covered by `Upper.lean`; the exact minimum for n = 4 by `Exact.lean`. What remains outside the Lean check:

- The faithfulness of `Q.lean` to the definitions of Filmus et al., argued in
  Section "Formal verification" of `main.tex`.
- The checks are local runs (by the author's tools and, independently, by a second AI system); no CI run is provided.
