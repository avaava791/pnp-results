import LiftSpec
import SixExample

/- The 0x588e core. Each two-dimensional face is nonconstant, so a
   one-bit message sufficient on that face must equal the output up to
   complement. The complement bit depends on only two visible inputs. -/
namespace LiftFour
open List HalfFamily Cone LiftSpec

def f : Bits → Bool := MaskSpec.q

theorem upper : TailMin.solo 4 f ≤ 6 := ThinJump.upper

private def same (i j : Nat) (x y : Bits) : Bool :=
  (range 4).all fun a => a == i || a == j || x[a]? == y[a]?

private theorem same_ok {i j : Nat} {x y : Bits} (h : same i j x y = true) :
    Agree i j x y := by
  intro a lt ai aj
  have e := all_eq_true.mp h a (mem_range.mpr lt)
  simpa [ai,aj] using e

set_option maxHeartbeats 1500000 in
private theorem diff (i j : Nat) (hi : i < 4) (hj : j < 4) (ne : i ≠ j)
    (x : Bits) (hx : x ∈ cube 4) :
    ∃ y ∈ cube 4, Agree i j x y ∧ f x ≠ f y := by
  have t : ((range 4).all fun u => (range 4).all fun v => u == v ||
    (cube 4).all fun s => (cube 4).any fun w => same u v s w && (f s != f w)) = true := by
    decide +kernel
  simp only [all_eq_true, any_eq_true, mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.and_eq_true, bne_iff_ne] at t
  obtain ⟨y, hy, a, b⟩ := (t i hi j hj).resolve_left ne x hx
  exact ⟨y, hy, same_ok a, b⟩

private def triples (i j : Nat) : List (Bits × Bits × Bits) :=
  let x := [false,false,false,false]
  let y := flip x i
  let z := flip x j
  let w := flip y j
  [(x,y,z), (x,y,w), (x,z,w), (y,z,w)]

private instance (a : Nat) (x y z : Bits) : Decidable (Three f a x y z) := by
  unfold Three
  infer_instance

set_option maxHeartbeats 1500000 in
theorem three (i j a : Nat) (hi : i < 4) (hj : j < 4) (ne : i ≠ j) (ha : a < 4) :
    ∃ x ∈ cube 4, ∃ y ∈ cube 4, ∃ z ∈ cube 4,
      Agree i j x y ∧ Agree i j x z ∧ Three f a x y z := by
  have t : ((range 4).all fun u => (range 4).all fun v => u == v ||
    (range 4).all fun b => (triples u v).any fun p =>
      p.1.length == 4 && p.2.1.length == 4 && p.2.2.length == 4 &&
        same u v p.1 p.2.1 && same u v p.1 p.2.2 && decide (Three f b p.1 p.2.1 p.2.2))
      = true := by decide +kernel
  simp only [all_eq_true, any_eq_true, mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.and_eq_true, decide_eq_true_eq] at t
  obtain ⟨⟨x, y, z⟩, _, ⟨⟨⟨⟨hx, hy⟩, hz⟩, xy⟩, xz⟩, r⟩ := (t i hi j hj).resolve_left ne a ha
  exact ⟨x, (cube_mem _ _).mpr hx, y, (cube_mem _ _).mpr hy, z, (cube_mem _ _).mpr hz,
    same_ok xy, same_ok xz, r⟩


private theorem complement (i j : Nat) (hi : i < 4) (hj : j < 4) (ne : i ≠ j) :
    ∃ u v : Nat, ∀ a < 4, a ≠ i → a ≠ j → a = u ∨ a = v := by
  have t : ((range 4).all fun r => (range 4).all fun s => r == s ||
      (range 4).any fun u => (range 4).any fun v =>
        (range 4).all fun a => a == r || a == s || a == u || a == v) = true := by
    decide +kernel
  simp only [all_eq_true,any_eq_true,mem_range,Bool.or_eq_true,beq_iff_eq] at t
  obtain ⟨u,_,v,_,h⟩ := (t i hi j hj).resolve_left ne
  refine ⟨u,v,?_⟩
  intro a lt ai aj
  simpa [ai,aj] using h a lt

private theorem read_ok {a : Nat} {x y : Bits}
    (hx : x ∈ cube 4) (hy : y ∈ cube 4) (lt : a < 4)
    (h : x[a]?.getD false = y[a]?.getD false) : x[a]? = y[a]? := by
  have ax : a < x.length := by rwa [(cube_mem _ _).mp hx]
  have ay : a < y.length := by rwa [(cube_mem _ _).mp hy]
  rw [getElem?_eq_getElem ax, getElem?_eq_getElem ay] at h ⊢
  exact congrArg some h

private theorem xor_const : ∀ a b c u v w : Bool, a ≠ c →
    (u = v → a = b) → (u = w → a = c) → (v = w → b = c) → (a ^^ u) = (b ^^ v) := by
  decide +kernel

/-- Even an unrestricted decoder cannot skip two raw inputs if the
    message costs strictly fewer gates than the six-gate core. -/
theorem separation (E : Circuit) (c : E.gates.length < 6) (i j : Nat)
    (hi : i < 4) (hj : j < 4) (ne : i ≠ j) :
    ∃ x ∈ cube 4, ∃ y ∈ cube 4, Agree i j x y ∧
      eval E x [] = eval E y [] ∧ f x ≠ f y := by
  classical
  apply Classical.byContradiction
  intro no
  have det (x : Bits) (hx : x ∈ cube 4) (y : Bits) (hy : y ∈ cube 4)
      (a : Agree i j x y) (e : eval E x [] = eval E y []) : f x = f y :=
    Classical.byContradiction fun n => no ⟨x,hx,y,hy,a,e,n⟩
  let g := fun x => f x ^^ eval E x []
  have fixed (x : Bits) (hx : x ∈ cube 4) (y : Bits) (hy : y ∈ cube 4)
      (xy : Agree i j x y) : g x = g y := by
    obtain ⟨z,hz,xz,neq⟩ := diff i j hi hj ne x hx
    have yz : Agree i j y z := fun a lt ai aj =>
      (xy a lt ai aj).symm.trans (xz a lt ai aj)
    exact xor_const _ _ _ _ _ _ neq (det x hx y hy xy) (det x hx z hz xz) (det y hy z hz yz)
  obtain ⟨u,v,cover⟩ := complement i j hi hj ne
  let op := fun s t : Bool => decide (∃ y ∈ cube 4,
    y[u]?.getD false = s ∧ y[v]?.getD false = t ∧ g y = true)
  have op_ok (x : Bits) (hx : x ∈ cube 4) :
      op (x[u]?.getD false) (x[v]?.getD false) = g x := by
    apply Bool.eq_iff_iff.mpr
    simp only [op, decide_eq_true_eq]
    constructor
    · rintro ⟨y,hy,yu,yv,gy⟩
      have xy : Agree i j x y := by
        intro a lt ai aj
        rcases cover a lt ai aj with rfl|rfl
        · exact read_ok hx hy lt yu.symm
        · exact read_ok hx hy lt yv.symm
      exact (fixed x hx y hy xy).trans gy
    · intro gx
      exact ⟨x,hx,rfl,rfl,gx⟩
  apply SixExample.no52
  refine ⟨E,⟨[⟨Bool.xor,.gate 0,.message 0⟩,⟨op,.input u,.input v⟩],.gate 0⟩,
    by omega, Nat.le_refl _, ?_⟩
  intro x hx
  change (op (x[u]?.getD false) (x[v]?.getD false) ^^ eval E x []) = f x
  rw [op_ok x hx]
  simp [g]

end LiftFour
