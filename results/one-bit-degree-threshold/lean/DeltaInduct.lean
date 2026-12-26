import DeltaSlice
import DeltaRigid
import DeltaFinite

/- An unconditional reduction of every sufficiently large encoder
   counterexample to eight triples and two specified omissions. -/
namespace DeltaInduct
open Cone DeltaSpec DeltaCore DeltaForm DeltaFloor DeltaReduce DeltaFinite

theorem rigid (C : Circuit) (t : Nat) (pos : 1 ≤ t) (ok : Omits C t) :
    DeltaRank.NoPeriod C (3*(t+2)) :=
  DeltaRigid.rigid C t pos ok (DeltaSlice.zero ok)

theorem restrict (C K : Circuit) (t j : Nat) (hj : j < t+1)
    (ok : Omits C (t+1)) (x : Vec) (b : Bool)
    (one : term j 1 x = false) (two : term j 2 x = false)
    (val : ∀ z, value K (3*(t+1+2)) z =
      (value C (3*(t+1+2)) (put (3*j) x z) ^^ b)) :
    ∃ D : Circuit, Omits D t ∧ D.gates.length = K.gates.length := by
  obtain ⟨D,r,l,v⟩ := route K (3*(t+1+2)) (3*(t+2)) (clip j)
    (fun _ => false) (fun i hi => by unfold clip; split <;> omega)
  have lift (z : Vec) : value D (3*(t+2)) z =
      ((value C (3*(t+1+2)) (insertAt j x z) ^^ b) ^^ r) := by
    rw [v,val]
    simp only [Bool.xor_false,insertAt]
  have recover (z : Vec) : target (t+1+2) (insertAt j x z) = target (t+2) z := by
    have h : j < t+2+1 := by omega
    unfold target
    rw [sum_eq h _ _ 1 (by decide), sum_eq h _ _ 2 (by decide), one, two, Bool.xor_false, Bool.xor_false]
  refine ⟨D,?_,l⟩
  intro u w agree same
  rw [lift,lift,Bool.xor_left_inj,Bool.xor_left_inj] at same
  rw [← recover u,← recover w]
  apply ok _ _ _ same
  intro i hi h1 h2
  unfold insertAt put
  split
  · rfl
  · apply agree <;> unfold clip <;> split <;> omega

theorem step : Step := by
  intro C n hn ok
  obtain ⟨t,rfl⟩ : ∃ t, n = t+1 := ⟨n-1,by omega⟩
  by_cases used : ∃ g ∈ C.gates, nl g = true ∧ ∃ i < 3*(t+1),
      g.left = .input i ∨ g.right = .input i
  · obtain ⟨g,hg,gn,i,hi,inp⟩ := used
    let j := i/3
    have hj : j < t+1 := by unfold j;omega
    obtain ⟨K,x,b,le,one,two,val⟩ := DeltaErase.erase_neutral C (3*(t+1+2)) (3*j) (by omega)
      ⟨g,hg,gn,i,by unfold j;omega,by unfold j;omega,inp⟩
      (DeltaSlice.sep ok hj) (DeltaSlice.non ok hj)
    obtain ⟨D,h,l⟩ := restrict C K t j hj ok x b one two val
    exact ⟨D,Or.inl ⟨h,by omega⟩⟩
  · have no := rigid C _ (by omega) ok
    have avoid : ∀ g ∈ C.gates, nl g = true → ∀ i < 3*(t+1),
        g.left ≠ .input i ∧ g.right ≠ .input i := by
      intro g hg h i l
      exact ⟨fun e => used ⟨g,hg,h,i,l,Or.inl e⟩,fun e => used ⟨g,hg,h,i,l,Or.inr e⟩⟩
    have a := DeltaRank.bound C _ no
    have r := DeltaRank.affine_bound_no_out C _ _ avoid no (by omega)
    have s := DeltaReduce.balance C.gates
    exact ⟨C,Or.inr (by omega)⟩

theorem from_eight (base : Exact 6) (t : Nat) (large : 6 ≤ t) : Exact t :=
  propagate step base t large

theorem pair_from_small (small : ∀ t : Nat, 1 ≤ t → t ≤ 6 → Exact t) :
    DeltaSharp.PairBound := pairBound step small

theorem square_from_eight (base : Exact 6) (H : Nat) (pos : 1 ≤ H) :
    (H-MaxAffine.rate H)^2 < 12*H := square step base H pos

/-- This is precisely the strict inequality g(H) < 2 √(3(H+1)) - 2. -/
theorem shifted_from_eight (base : Exact 6) (H : Nat) :
    (H-MaxAffine.rate H+2)^2 < 12*(H+1) := shifted step base H

/-- Formulate the remaining problem using just a fixed finite list of
    possible encoders. This theorem does not enumerate the list. -/
theorem finite_iff : Exact 6 ↔ ∀ C ∈ CircuitList.programs 24 30, ¬ Omits C 6 := by
  constructor
  · intro ex C mem ok
    have h := ex C ok
    have b := CircuitList.sound mem
    omega
  · intro test C ok
    by_cases b : 31 ≤ C.gates.length
    · exact b
    obtain ⟨D,mem,z⟩ := CircuitList.represent 24 C (b:=30) (by omega)
    exfalso
    apply test D mem
    intro x y same eq
    have e (u : Vec) : value D (3*(6+2)) u = value C (3*(6+2)) u :=
      z _ (DeltaCore.inside 24 u) [] (by decide)
    rw [e,e] at eq
    exact ok x y same eq

end DeltaInduct
