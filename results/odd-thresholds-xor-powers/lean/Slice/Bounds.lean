import Slice.Catalogue
import Slice.Minimal
import Slice.PartChart
import Slice.Raw

/-!
Geometric inputs to the quantitative theorem. On the upper side each
datum concerns a single function or a single projection. In particular
there is no supplied decomposition rule for a joint witness, no rank
bound, no estimate on the size of a catalogue, and no assumed matching.
-/
namespace Slice.Bounds
open Slice.Block Slice.Certificate Slice.UpperIntrinsic Slice.ResidualParity

variable {D m k : Nat} {fixed : Bool} {f : Word D → Bool}

/-- The geometry of a catalogue for one optimum rate. Each projection
below is specified by its linear parametrization, which can have a
kernel. The affine offset is already included in b.f. -/
structure Local (f : Word D → Bool) (fixed : Bool) (k : Nat) where
  R : Type
  B : Type
  w : B → Nat
  tables : ∀ z, Word (w z) → Bool
  pool : List R
  distinct : pool.Nodup
  parts : R → List B
  chart : ∀ t, Chart f k fixed tables (parts t)
  disjoint : ∀ a ∈ pool, ∀ b ∈ pool, ∀ s t, graph (chart a) s = graph (chart b) t → a = b
  tag : ∀ d, (Word d → Bool) → B
  invariant : Catalogue.Invariant fixed tag
  split : ∀ {m} (b : Piece m), Copy f b → weightOfCopy b = 2*k →
    (fixed = true → ∀ v, Directions b.f (reach b []) v → b.f v = b.f (zero b.d)) →
    Slice.Minimal.Primitive fixed b →
    ∃ t ∈ pool, ∃ ys : List (Piece m), ys.map (Catalogue.label tag) = parts t ∧
      (∀ y ∈ ys, 0 < y.d ∧ (∀ z, ∃ x, y.h x = z) ∧ Coset.Indecomposable y.f ∧
        Nonempty (PartChart.Chart fixed b y)) ∧
      Equivalent fixed (fun x => b.f (b.h x)) (board ys) ∧
      Coset.width ys + 2*dimS (Directions b.f (reach b [])) = 2*k

variable (G : Local f fixed k)

theorem eligible_split (lim : Limit f (2*k)) {bs : List (Piece m)}
    (hw : Witness f fixed bs) (min : UpperIntrinsic.Minimal f fixed bs)
    (el : Eligible (2*k) fixed bs) :
    ∀ b ∈ bs, Catalogue.Split fixed k G.pool G.parts G.tag b := by
  intro b hb
  have copy := hw.1 b hb
  have prim := Slice.Minimal.primitive_each hw min el b hb
  obtain ⟨xs,ys,rfl⟩ := List.append_of_mem hb
  obtain ⟨eq,_,slope⟩ := el b (xs++ys) List.perm_middle
  obtain ⟨t,mt,us,names,all,agreement,count⟩ := G.split b copy eq slope prim
  refine ⟨t,mt,us,names,?_,agreement,count⟩
  intro c hc
  obtain ⟨pos,onto,indec,⟨C⟩⟩ := all c hc
  exact PartChart.of_chart C (PartChart.copy_limit lim copy eq) prim slope pos onto indec

/-- Both steps of the structural transfer are derived, including
extraction from a minimum witness. The only remaining upper-side
geometric data are unary restrictions and charts of representatives. -/
def assembled (ref : Sharp.MaxAt f false 2 (2*k)) : Geometry f fixed k where
  R := G.R
  B := G.B
  w := G.w
  tables := G.tables
  pool := G.pool
  distinct := G.distinct
  parts := G.parts
  chart := G.chart
  disjoint := G.disjoint
  decompose := fun bs _ sz hw min el => Catalogue.extract bs
    (eligible_split G (limit_of_max ref) hw min el) G.invariant hw sz

theorem parity (ref : Sharp.MaxAt f false 2 (2*k)) (odd : m%2=1) :
    Sharp.Equality f fixed m ↔ RepeatAt G.pool G.parts m :=
  parity_iff (assembled G ref) ref odd

theorem finite [DecidableEq G.B] (ref : Sharp.MaxAt f false 2 (2*k)) :
    (∃ j, j%2=1 ∧ Sharp.Equality f fixed j) ↔
    let columns := G.pool.flatMap G.parts
    let matrix := (rows G.parts columns G.pool).map OddRank.tagged
    rowRank (OddRank.tagged (zero columns.length) :: matrix) = rowRank matrix :=
  @finite_rank _ _ _ _ (assembled G ref) (inferInstanceAs (DecidableEq G.B)) ref

theorem extremal {m₀ : Nat}
    (lower : CounterFamily.Geometry m₀) (hm₀ : 1 ≤ m₀)
    (hd : 65536 ≤ D) (hd₀ : 12*m₀ ≤ D)
    (localData : ∀ (f : Word D → Bool) k, Sharp.MaxAt f false 2 (2*k) →
      Nonempty (Local f fixed k)) :
    ∃ limit, CounterFamily.Maximum D fixed limit ∧
      2^((Interpolate.choose D)^2+1)-1 ≤ limit ∧
      D^2 / 36 ≤ limit.log2 + D * (21 + 7*(D+2).log2) ∧
      D^2 ≤ 144 * limit.log2 ∧ limit < 8*2^((D+1)^2 / 8) := by
  apply FlatCodes.maximum_bounds lower hm₀ hd hd₀
  intro g t ref
  obtain ⟨cat⟩ := localData g t ref
  exact ⟨assembled cat ref⟩

end Slice.Bounds
