import DeltaQuadForest
import DeltaQuadFinish

namespace DeltaQuad.Forest
open List HalfFamily Cone DeltaBase DeltaRecipe DeltaDerivative
variable {N H b : Nat} {u v : Node} {ts us : List Node} {i j : Nat} {x : Bits}
  {X : List Nat} {F f : Bits → Bool}

def charge (j : Nat) (X : List Nat) (v : Node) : UnitCost :=
  (v.1, v.2.length + if j ∈ v.2 then X.length else 0)

theorem budget (h : Clean N ts) (X : List Nat) (j : Nat) :
    (((ts.map (charge j X)).map Prod.snd).sum) ≤
      (leaves ts).length + if j ∈ leaves ts then X.length else 0 := by
  induction ts with
  | nil => simp
  | cons u ts ih =>
    have a := ih h.tail
    rw [map_map] at a
    simp only [map_cons,sum_cons,cons,length_append,mem_append,charge]
    by_cases b : j ∈ u.2
    · have c := h.head.2.2 _ b
      rw [ite_eq_right c] at a
      simp [b];omega
    · simp [b];omega

theorem provide (h : Clean N ts) (away : i ∉ leaves ts) (hj : j < N)
    (a : Bool) (X : List Nat) :
    ∀ t ∈ ts.map (charge j X), Supply N (twist X a i j) t := by
  induction ts with
  | nil => simp
  | cons v ts ih =>
    rw [cons,mem_append,not_or] at away
    intro t ht
    rcases mem_cons.mp ht with rfl|l
    · obtain ⟨c,eq⟩ := h.ok v mem_cons_self
      by_cases nil : v.2 = []
      · exact .inl ⟨c,fun x hx => by
          change v.1 _ = _
          rw [eq _ (stays _ _ _ _ hx),nil,parity,Bool.false_xor]⟩
      have len := length_pos_iff.mpr nil
      by_cases jm : j ∈ v.2
      · refine .inr ⟨_,_,a ^^ c,?_,realize (v.2++X),?_⟩
        · simp only [length_append,charge,ite_eq_left jm];omega
        intro x hx
        change v.1 _ = _
        rw [eq _ (stays _ _ _ _ hx),cat]
        have r : parity v.2 (twist X a i j x) =
            (parity v.2 x ^^ (parity X x ^^ a)) := by
          unfold twist
          cases e : parity X x ^^ a
          · simp
          · rw [ite_eq_left rfl,toggle (flip_cube hx i) hj h.head.1 jm,outside away.1,
              Bool.xor_true]
        rw [r,Bool.xor_assoc,Bool.xor_assoc,Bool.xor_assoc]
      · refine .inr ⟨_,_,c,?_,realize v.2,?_⟩
        · simp only [charge,ite_eq_right jm];omega
        intro x hx
        change v.1 _ = _
        rw [eq _ (stays _ _ _ _ hx)]
        unfold twist
        split
        · rw [outside jm,outside away.1]
        · rfl
    exact ih h.tail away.2 _ l

theorem charged (j : Nat) (X : List Nat) (ts : List Node) :
    (ts.map (charge j X)).map Prod.fst = ts.map Prod.fst := by
  rw [map_map];rfl

end DeltaQuad.Forest
