import DeltaEightDefs
import DeltaAll

/- Relabel the two omitted triples and the two output factors.
   Any of the four zero coefficients then gives the same eight-input
   problem, without a change to the circuit or its gate count. -/
namespace DeltaEight
open Cone DeltaBase DeltaForm DeltaSpec DeltaCore

private def address (i a : Nat) : Nat :=
  let p : List Nat := match i with
    | 4 => [0,1,2,3,8,4,5,6,7]
    | 5 => [0,2,1,3,4,8,5,7,6]
    | 7 => [0,1,2,5,6,7,3,8,4]
    | _ => [0,2,1,5,7,6,3,4,8]
  p[a]?.getD 8

private def fill (i x a : Nat) : Bool :=
  if address i a < 8 then raw (address i a) x else false

private theorem isInput (i k : Nat) :
    Allowed raw 8 (fun x => ((List.range 9).map (fill i x))[k]?.getD false) := by
  by_cases hk : k < 9
  · simp only [List.getElem?_map,List.getElem?_range hk,Option.map_some,Option.getD_some]
    by_cases h : address i k < 8
    · exact .inl ⟨address i k,h,by funext x; simp [fill,h]⟩
    · exact .inr ⟨false,by funext x; simp [fill,h]⟩
  · exact .inr ⟨false,by
      funext x
      rw [List.getElem?_eq_none (by simp; omega)]
      rfl⟩

private theorem visible :
    ∀ i a : Fin 9, (i.val = 4 ∨ i.val = 5 ∨ i.val = 7 ∨ i.val = 8) →
      a.val ≠ 3 → a.val ≠ 6 →
      address i.val a.val < 8 → Nat.testBit 215 (address i.val a.val) = true := by
  decide +kernel

variable {i x y : Nat}

private theorem agrees (hi : i = 4 ∨ i = 5 ∨ i = 7 ∨ i = 8)
    (eq : x &&& 215 = y &&& 215) :
    ∀ a < 9, a ≠ 3 → a ≠ 6 → fill i x a = fill i y a := by
  intro a ha h3 h6
  unfold fill
  by_cases h : address i a < 8
  · have vt := visible ⟨i,by omega⟩ ⟨a,ha⟩ hi h3 h6 h
    have z := congrArg (fun w : Nat => w.testBit (address i a)) eq
    simp only [Nat.testBit_and] at z
    simp only [vt,Bool.and_true] at z
    simpa only [ite_eq_left h,raw] using z
  · simp [h]

private theorem pinned (hi : i = 4 ∨ i = 5 ∨ i = 7 ∨ i = 8) (x : Nat) :
    fill i x i = false := by
  rcases hi with rfl|rfl|rfl|rfl <;> rfl

private theorem face (hi : i = 4 ∨ i = 5 ∨ i = 7 ∨ i = 8) (x : Nat) :
    target 3 (fill i x) = goal x := by
  rcases hi with rfl|rfl|rfl|rfl <;>
    simp [target,sum,term,fill,address,goal,Bool.and_comm,
      Bool.xor_left_comm,Bool.xor_comm]

theorem lower_of_estimate
    (estimate : ∀ (C : Circuit) (inp : Nat → List Bool),
      (∀ k : Nat, Allowed raw 8 (fun x => (inp x)[k]?.getD false)) →
      Faces (fun x => eval C (inp x) []) → 9 ≤ C.gates.length) :
    DeltaAll.Eight := by
  intro C i hi ok
  apply estimate C (fun x => (List.range 9).map (fill i x)) (isInput i)
  intro x y same eq
  rw [← face hi x, ← face hi y]
  exact ok _ _ (pinned hi x) (pinned hi y) (agrees hi same) eq

end DeltaEight
