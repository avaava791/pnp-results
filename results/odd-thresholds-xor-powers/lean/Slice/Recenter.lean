import Slice.Representatives

/-! A residual chart can use a different origin and parameterization
from a given occurrence. Recenter each part separately and absorb the
constant change in its complementary function. -/
namespace Slice.Recenter
open Slice.Block Slice.Certificate Slice.ResidualParity Slice.Representatives

variable {m r d : Nat} {fixed : Bool}

theorem shifted_split {L R : Word d → Prop} (hl : Block.Sub L) (hr : Block.Sub R)
    (span : ∀ x, ∃ u v, L u ∧ R v ∧ x = xorWord u v)
    (F : Word d → Bool) (split : ∀ u v, L u → R v → Diff F u v) (z : Word d) :
    ∀ u v, L u → R v → Diff (fun t => F (xorWord z t)) u v := by
  obtain ⟨a,b,ha,hb,rfl⟩ := span z
  intro u v hu hv
  unfold Diff
  dsimp only
  rw [shuffle a b u v,add0,assoc a b u,comm b u,← assoc a u b,
    assoc a b v,split _ _ (hl.add ha hu) (hr.add hb hv),
    split _ _ (hl.add ha hu) hb,split _ _ ha (hr.add hb hv),split _ _ ha hb]
  have bit : ∀ a b c d e : Bool, (a ^^ b ^^ c) =
      ((a ^^ d ^^ c) ^^ (e ^^ b ^^ c) ^^ (e ^^ d ^^ c)) := by decide
  exact bit _ _ _ _ _

theorem shifted_indec {F : Word d → Bool} (h : Coset.Indecomposable F) (z : Word d) :
    Coset.Indecomposable (fun x => F (xorWord z x)) := by
  intro L R hl hr span ind split
  apply h L R hl hr span ind
  simpa only [← assoc,selfAdd,zeroAdd] using
    shifted_split hl hr span (fun x => F (xorWord z x)) split z

theorem shifted_same (fixed : Bool) (F : Word d → Bool) (z : Word d) :
    Same fixed (fun x => F (xorWord z x)) F := by
  have ident : Lin (fun x : Word d => x) := ⟨rfl,fun _ _ => rfl⟩
  exact ⟨xorWord z,offset ident z,Raw.cancel_left z,
    fun y => ⟨xorWord z y,by rw [← assoc,selfAdd,zeroAdd]⟩,
    fun _ _ _ => rfl,fun _ _ => by simp⟩

def move (z : Word r) {v : Word m → Word r} (hv : Lin v) (y : Piece r) : Piece m :=
  ⟨y.d,y.units,fun x => y.h (v x),fun x => y.f (xorWord (y.h z) x),
    Realize.compose hv y.lin⟩

theorem shifted_chart {b : Piece m} {y : Piece r} (C : PartChart.Chart fixed b y)
    (z : Word r) {v : Word m → Word r} (hv : Lin v) :
    Nonempty (PartChart.Chart fixed b (move z hv y)) := by
  refine ⟨⟨C.W,C.sub,C.embed,C.lin,C.direct,C.cover,C.free,
    PartChart.origin C (y.h z), PartChart.origin_mem C (y.h z),
    fun w => C.change (y.h z) ^^ C.rest w, C.change,C.add,C.constant,?_⟩⟩
  intro x w hw
  change Word y.d at x
  change b.f (xorWord (xorWord (xorWord C.a (C.embed (y.h z))) (C.embed x)) w) =
    (y.f (xorWord (y.h z) x) ^^ C.change x ^^ (C.change (y.h z) ^^ C.rest w))
  rw [assoc C.a,← C.lin.add,C.value _ _ hw,C.add]
  have bit : ∀ a b c d : Bool, (a ^^ (b ^^ c) ^^ d) =
    (a ^^ c ^^ (b ^^ d)) := by decide
  exact bit _ _ _ _

theorem transport {m r : Nat} {b : Piece m} {fixed : Bool} {β : Type}
    (tag : ∀ d, (Word d → Bool) → β)
    (inv : ∀ d (f g : Word d → Bool), Same fixed f g → tag d f = tag d g)
    (ys : List (Piece r))
    (all : ∀ y ∈ ys, 0 < y.d ∧ (∀ z, ∃ x, y.h x = z) ∧ Coset.Indecomposable y.f)
    (charts : ∀ y ∈ ys, Nonempty (PartChart.Chart fixed b y))
    (z : Word r) {v : Word m → Word r} (hv : Lin v) (onto : ∀ t, ∃ x, v x = t) :
    ∃ us : List (Piece m), us.map (Catalogue.label tag) = ys.map (Catalogue.label tag) ∧
      (∀ y ∈ us, 0 < y.d ∧ (∀ t, ∃ x, y.h x = t) ∧ Coset.Indecomposable y.f ∧
        Nonempty (PartChart.Chart fixed b y)) ∧
      (∀ x, board us x = board ys (xorWord z (v x))) ∧ Coset.width us = Coset.width ys := by
  refine ⟨ys.map (move z hv),?_,?_,?_,?_⟩
  · rw [List.map_map]
    apply List.map_congr_left
    intro y _
    exact inv _ _ y.f (shifted_same fixed y.f (y.h z))
  · intro c hc
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hc
    obtain ⟨pos,surj,irr⟩ := all _ hy
    obtain ⟨C⟩ := charts _ hy
    refine ⟨pos,?_,shifted_indec irr (y.h z),shifted_chart C z hv⟩
    intro t
    obtain ⟨u,rfl⟩ := surj t
    obtain ⟨x,rfl⟩ := onto u
    exact ⟨x,rfl⟩
  · clear all charts
    intro x
    induction ys with
    | nil => rfl
    | cons y ys ih => simp only [List.map_cons,board,move,ih,y.lin.add]
  · simp only [Coset.width,List.map_map]
    rfl

end Slice.Recenter

