module
public import Second
public import First
public import Bridge
@[expose] public section
namespace Pairing
open Enumeration

theorem game {p h : Nat} (size : p ≤ 2*h) : Game p h := by
  intro c d
  obtain ⟨a,u,ca,off,inj,small,bill⟩ := first size c
  let D := fun i => d i (a i)
  let inflated := fun i => if D i < p then D i else 2*h
  obtain ⟨b,f,⟨w,iw,ok⟩,no,fi,fl,fb⟩ := second inflated u inj small
  obtain ⟨z,zi,zl,zw⟩ := compress w iw
  have falseLow (i) (hi : b i = false) : D i < p := by
    have := no i hi
    unfold inflated at this
    split at this <;> omega
  refine ⟨a,b,f,ca,⟨z,fun _ _ eq => zi eq,?_⟩,off,falseLow,fi,fl,?_⟩
  · intro i hi
    change z i < D i
    have := ok i hi
    have := zw i
    have := zl i
    unfold inflated at *
    split at * <;> omega
  · intro i
    have x := bill i
    have y := fb i
    change (if a i then 0 else c i) + (if b i then 0 else D i) + f i ≤ h+i.val
    cases e : b i with
    | true => simp only [e,ite_true] at y; simp only [ite_true]; omega
    | false =>
      have eq : inflated i = D i := ite_eq_left (falseLow i e)
      rw [e,eq] at y
      simp only [Bool.false_eq_true,ite_false] at y ⊢
      omega

theorem odd (G : DAG.Graph) {r m : Nat} (card : G.shared.card = 2*m+1)
    (no : ¬G.Packed (r+1)) : G.Stop (m*((r+2)/2)+r) :=
  odd_upper G (game (by omega)) card no

theorem odd_bound (m r : Nat) (pos : 0 < r) :
    M (2*m+1) r ≤ m*((r+2)/2)+r := by
  obtain ⟨G,card,_,no,_,lb⟩ := Build.sharp (2*m+1) r pos
  exact le_of_not_gt fun lt => lb _ lt (odd G card no)

#print axioms game
#print axioms odd
#print axioms odd_bound
end Pairing
