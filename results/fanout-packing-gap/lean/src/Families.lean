module
public import EvenLower
@[expose] public section
namespace Families
open Enumeration LocalTree Tree
open scoped Classical
noncomputable section
variable {k r b : Nat}
abbrev Box (k r b : Nat) := Fin (k+1) → Finset (Sig (k+1) r b)
def inside (A : Panel k r b) (X : Box k r b) := ∀ i, A i ∈ X i
def admitted (A : Panel k r b) := floorOK A ∧ ¬pack (fun i => (A i).2.2)
def viable (X : Box k r b) :=
  (∀ i, (X i).Nonempty ∧ X i ⊆ pool i) ∧ ∀ A, inside A X → admitted A
def localRules (X : Box k r b) :=
  (∀ v : Bits (k+1), v (Fin.last k) = false →
    ∃ d : Fin (k+1) → Nat, b ≤ ∑ i, d i ∧
      ∀ i, ∀ x ∈ X i, d i ≤ if v i then 0 else (x.1 v).val) ∧
  ∀ w : Fin (r+1) → Bits (k+1), (∀ j, w j (Fin.last k) = true) →
    ∃ i, ∀ x ∈ X i, ¬ x.2.2 w (fun j => w j i)
theorem factor (X : Box k r b) (live : ∀ i, (X i).Nonempty) :
    (∀ A, inside A X → admitted A) ↔ localRules X := by
  constructor
  · intro all
    constructor
    · intro v hv
      let f (i : Fin (k+1)) (x : Sig (k+1) r b) := if v i then 0 else (x.1 v).val
      choose A mem best using fun i => (X i).exists_min_image (f i) (live i)
      exact ⟨fun i => f i (A i),(all A mem).1 v hv,best⟩
    · intro w hw
      by_contra! fail
      choose A ha useA using fail
      exact (all A ha).2 ⟨w,hw,useA⟩
  · rintro ⟨cuts,block⟩ A ha
    constructor
    · intro v hv
      obtain ⟨d,lb,ok⟩ := cuts v hv
      exact lb.trans (Finset.sum_le_sum fun i _ => ok i _ (ha i))
    · rintro ⟨w,hw,ok⟩
      obtain ⟨i,bad⟩ := block w hw
      exact bad _ (ha i) (ok i)

local instance (n p c : Nat) : Fintype (Box n p c) := Fintype.ofFinite _
def atlas (k r b : Nat) : Finset (Box k r b) :=
  Finset.univ.filter (Maximal viable)

theorem cover (A : Panel k r b) (h : ∀ i, A i ∈ pool i) :
    admitted A ↔ ∃ X ∈ atlas k r b, inside A X := by
  constructor
  · intro ok
    let Y : Box k r b := fun i => {A i}
    have good : viable Y := by
      refine ⟨fun i => ⟨Finset.singleton_nonempty _,Finset.singleton_subset_iff.mpr (h i)⟩,?_⟩
      intro B hb
      have e : B = A := funext fun i => Finset.mem_singleton.mp (hb i)
      exact e.symm ▸ ok
    obtain ⟨X,le,mx⟩ := Finite.exists_le_maximal good
    exact ⟨X,Finset.mem_filter.mpr ⟨Finset.mem_univ _,mx⟩,
      fun i => le i (Finset.mem_singleton_self _)⟩
  · rintro ⟨X,hx,ha⟩
    exact (Finset.mem_filter.mp hx).2.1.2 A ha

theorem automatic (A : Panel k r (M k r)) (mem : ∀ i, A i ∈ pool i)
    (ok : admitted A) : pack (fun i => (A i).2.1) := by
  choose T enc using fun i => reconstruct Fin.val (mem i)
  have validT : valid T := fun i => changeSize (enc i) 0 0
  have inj : Function.Injective (@Fin.val (k+1)) := fun _ _ => Fin.ext
  have low := protection ((priceOK inj enc).mp ok.1)
  have no := mt (exactPack (order validT) (p:=r+1)).mp
    (mt (transport inj (fun i => (tests (enc i)).2)).mpr ok.2)
  obtain ⟨n,cl⟩ := Lower.raise_to validT no
  have ub := universal cl (Lower.boost_strong validT low n)
  have zero : n = 0 := by omega
  rw [zero,Lower.boost_zero] at cl
  exact (transport inj (fun i => (tests (enc i)).1)).mpr ((exactPack (order validT)).mp cl.2.1)

theorem classification (G : DAG.Graph) (r : Nat) :
    let k := G.shared.card
    let b := M k r
    (G.Packed r ∧ ¬G.Packed (r+1) ∧ G.Exact b) ↔
      ∃ X ∈ atlas k r b, ∀ i, ∃ x ∈ X i, Enc G.index i (G.parts i) x := by
  intro k b
  constructor
  · rintro ⟨yes,no,_,low⟩
    choose A enc using G.encoded r b
    have ok : admitted A := by
      refine ⟨(priceOK G.index.injective enc).mpr ((G.high_iff b).mpr low),?_⟩
      exact mt ((transport G.index.injective (fun i => (tests (enc i)).2)).trans
        (G.many_iff _)).mp no
    obtain ⟨X,hX,ha⟩ := (cover A (fun i => complete (enc i))).mp ok
    exact ⟨X,hX,fun i => ⟨_,ha i,enc i⟩⟩
  · rintro ⟨X,hX,h⟩
    choose A mem enc using h
    have poolA := fun i => complete (enc i)
    have ok := (cover A poolA).mpr ⟨X,hX,mem⟩
    have yes := (G.many_iff r).mp ((transport G.index.injective
        (fun i => (tests (enc i)).1)).mp (automatic A poolA ok))
    have no := mt ((transport G.index.injective (fun i => (tests (enc i)).2)).trans
        (G.many_iff _)).mpr ok.2
    exact ⟨yes,no,G.finite_upper yes no,(G.high_iff b).mp ((priceOK G.index.injective enc).mp ok.1)⟩


/-- Every independent choice, including arbitrary tree realizations, compiles
    to an extremizer. Compilation may prune unused gates and pad shared count. -/
theorem assemble {X : Box k r (M k r)} (hx : X ∈ atlas k r (M k r))
    (T : Grove k) (within : ∀ i, ∃ x ∈ X i, Enc Fin.val i (T i) x) :
    ∃ G : DAG.Graph, G.shared.card = k ∧ G.Packed r ∧ ¬G.Packed (r+1) ∧
      G.Exact (M k r) ∧ (∀ p, G.Packed p ↔ successful T p) := by
  choose A mem enc using within
  have inj : Function.Injective (@Fin.val (k+1)) := fun _ _ => Fin.ext
  have ok := (Finset.mem_filter.mp hx).2.1.2 A mem
  have va : valid T := fun i => changeSize (enc i) 0 0
  have y := automatic A (fun i => complete (enc i)) ok
  obtain ⟨G,c,pg,sg⟩ := Build.compile T va
  have yes := (pg r).mpr ((exactPack (order va)).mpr
    ((transport inj (fun i => (tests (enc i)).1)).mp y))
  have no := mt ((pg (r+1)).trans ((exactPack (order va)).trans
    (transport inj (fun i => (tests (enc i)).2)).symm)).mp ok.2
  have stop := G.finite_upper yes no
  rw [c] at stop
  refine ⟨G,c,yes,no,⟨stop,?_⟩,pg⟩
  intro n lt hn
  obtain ⟨a,v,s,o,d⟩ := (sg n).mp hn
  exact lt.not_ge ((protection ((priceOK inj enc).mp ok.1) a v s o).trans d)

/-- Each excluded legal replacement has a concrete antagonistic context
    among the other factors, even when it occurs in another maximal family. -/
theorem obstruction {X : Box k r b} (hx : X ∈ atlas k r b) (i : Fin (k+1))
    (x : Sig (k+1) r b) (legal : x ∈ pool i) (out : x ∉ X i) :
    ∃ A : Panel k r b, A i = x ∧ (∀ j, j ≠ i → A j ∈ X j) ∧ ¬ admitted A := by
  have mx := (Finset.mem_filter.mp hx).2
  let Y : Box k r b := fun j => if j = i then insert x (X j) else X j
  have le : X ≤ Y := by
    intro j
    unfold Y
    split
    · exact Finset.subset_insert _ _
    · exact le_rfl
  have bad : ¬viable Y := by
    intro good
    have back := mx.2 good le
    exact out (back i (by simp [Y]))
  have ok : ∀ j, (Y j).Nonempty ∧ Y j ⊆ pool j := by
    intro j
    refine ⟨(mx.1.1 j).1.mono (le j),?_⟩
    unfold Y
    split
    · subst j
      exact Finset.insert_subset legal (mx.1.1 i).2
    · exact (mx.1.1 j).2
  have fail : ¬∀ A, inside A Y → admitted A := fun h => bad ⟨ok,h⟩
  push Not at fail
  obtain ⟨A,ha,rej⟩ := fail
  have other (j) (ne : j ≠ i) : A j ∈ X j := by simpa [Y,ne] using ha j
  refine ⟨A,?_,other,rej⟩
  by_contra ne
  apply rej
  apply mx.1.2
  intro j
  by_cases e : j = i
  · subst j
    simpa [Y,ne] using ha i
  exact other j e

#print axioms factor
#print axioms cover
#print axioms automatic
#print axioms classification
#print axioms assemble
#print axioms obstruction
end
end Families
