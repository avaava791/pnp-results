import DeltaMixedFace
import DeltaBasePair

/- A five-input read-once tree must first merge two raw inputs.
   For each pair and gate table a short signed cycle refutes this.
   Each step either preserves the encoder by the hypothesized merge
   or toggles it by keeping the visible bits while changing the target. -/
namespace DeltaMixed
open Cone DeltaSpec DeltaForm DeltaBase List

private def witnesses : Nat → Nat → List (List Nat)
  | 0,1 => [[2,3,51,18,58,34],[4,5,45,61,28,36],[6,4,60,30,46,38],[7,4,60,31,47,39]]
  | 0,2 => [[2,3,51,18,58,34],[4,5,45,61,28,36],[6,2,58,42,14,38],[7,2,58,42,15,39]]
  | 0,3 => [[4,12,36],[5,13,37],[2,3,51,18,58,34],[4,44,5,53,28,36]]
  | 0,4 => [[3,19,35],[10,26,42],[14,54,7,47,30,46],[2,3,51,18,58,34]]
  | 1,2 => [[2,4,44,10,58,34],[6,2,58,42,14,38],[21,37,7,47,55,21]]
  | 1,3 => [[4,12,36],[6,14,38],[4,6,46,62,28,36],[4,44,52,30,46,4]]
  | 1,4 => [[3,19,35],[5,21,37],[20,6,46,62,12,52],[4,6,46,62,28,36]]
  | 2,3 => [[4,12,36],[18,26,50],[14,2,58,50,30,46],[2,6,46,10,58,34]]
  | 2,4 => [[3,19,35],[5,21,37],[2,6,46,10,58,34],[3,51,7,47,55,3]]
  | 3,4 => [[2,26,34],[3,19,35],[18,26,50]]
  | _,_ => []

private def row (x : Nat) : Vec := x.testBit
private def agrees (i j x y : Nat) : Bool :=
  (range 5).all fun k => k == i || k == j || row x k == row y k

private theorem agrees_of {i j x y : Nat} (h : agrees i j x y = true) :
    ∀ k < 5, k ≠ i → k ≠ j → row x k = row y k := by
  intro k hk ki kj
  have a := all_eq_true.mp h k (mem_range.mpr hk)
  simpa [ki,kj] using a

private def path (i j : Nat) (g : Op) (first : Nat) : Nat → Bool → List Nat → Bool
  | x,s,[] => (x == first && s)
  | x,s,y :: ys =>
    if y < 32 then
      agrees i j x y && (g (row x i) (row x j) == g (row y i) (row y j)) &&
        path i j g first y s ys
    else
      agrees 3 4 x (y-32) && (target 0 (row x) != target 0 (row (y-32))) &&
        path i j g first (y-32) (!s) ys

private def loop (i j : Nat) (g : Op) : List Nat → Bool
  | [] => false
  | x :: xs => path i j g x x false xs

private def op4 (a b c d : Bool) : Op :=
  fun x y => if x then (if y then d else c) else (if y then b else a)

private theorem op4_eq (f : Op) : op4 (f false false) (f false true) (f true false) (f true true) = f := by
  funext x y
  cases x <;> cases y <;> rfl

set_option maxHeartbeats 3000000 in
private theorem verified : ∀ i j : Fin 5, i.val < j.val → ∀ a b c d : Bool,
    (witnesses i.val j.val).any (loop i.val j.val (op4 a b c d)) = true := by
  decide +kernel

variable {C : Circuit} {i j : Nat} {g : Op}

private theorem path_sound (ok : Omits C 0)
    (merge : Compress 5 (value C 5) i j (fun x => g (x i) (x j)))
    (first x : Nat) (s : Bool) (xs : List Nat)
    (pass : path i j g first x s xs = true) :
    value C 5 (row x) = if s then value C 5 (row first) else !value C 5 (row first) := by
  induction xs generalizing x s with
  | nil =>
    simp only [path,Bool.and_eq_true,beq_iff_eq] at pass
    rw [pass.1,pass.2]; rfl
  | cons y ys ih =>
    rw [path] at pass
    split at pass
    · simp only [Bool.and_eq_true,beq_iff_eq] at pass
      exact (merge _ _ (agrees_of pass.1.1) pass.1.2).trans (ih y s pass.2)
    · simp only [Bool.and_eq_true,bne_iff_ne] at pass
      have ne : value C 5 (row x) ≠ value C 5 (row (y-32)) := by
        intro eq
        exact pass.1.2 (ok _ _ (fun k hk => agrees_of pass.1.1 k
          (by omega) (by omega) (by omega)) eq)
      rw [Bool.eq_not_of_ne ne,ih (y-32) (!s) pass.2]
      cases s <;> simp

private theorem impossible (ok : Omits C 0) (lt : i < j) (hj : j < 5) (g : Op) :
    ¬ Compress 5 (value C 5) i j (fun x => g (x i) (x j)) := by
  intro merge
  have v := verified ⟨i,by omega⟩ ⟨j,hj⟩ lt (g false false) (g false true) (g true false) (g true true)
  rw [op4_eq] at v
  obtain ⟨xs,_,pass⟩ := any_eq_true.mp v
  cases xs with
  | nil => contradiction
  | cons x xs =>
    have h := path_sound ok merge x x false xs pass
    exact (by decide +kernel : ∀ b : Bool, b = (!b) → False) _ h

private theorem ordered (ok : Omits C 0) (hi : i < 5) (hj : j < 5) (ne : i ≠ j) (g : Op) :
    ¬ Compress 5 (value C 5) i j (fun x => g (x i) (x j)) := by
  by_cases lt : i < j
  · exact impossible ok lt hj g
  intro merge
  apply impossible ok (by omega : j < i) hi (fun b a => g a b)
  intro x y eq
  exact merge x y (fun k hk ki kj => eq k hk kj ki)

private theorem tree (ok : Omits C 0) {b : Nat} {fs : List Column}
    (r : Recipe (value C 5) b fs) (hb : b = 0) (p : fs.Perm ((range 5).map bit)) :
    False := by
  induction r with
  | terminal _ =>
    have h := p.length_eq
    simp at h
  | duplicate _ _ => contradiction
  | perm s _ ih => exact ih hb (s.symm.trans p)
  | @merge _ g u v rest r _ =>
    have nd : ((range 5).map bit).Nodup := by
      apply pairwise_map.mpr
      apply pairwise_iff_getElem.mpr
      intro i j hi hj lt
      rw [getElem_range,getElem_range]
      intro eq
      have clash := congrFun eq (fun k => decide (k = i))
      simp [bit,show j ≠ i by omega] at clash
    have no := nodup_cons.mp (p.nodup_iff.mpr nd)
    obtain ⟨i,hi,rfl⟩ := mem_map.mp (p.mem_iff.mp mem_cons_self)
    obtain ⟨j,hj,rfl⟩ := mem_map.mp (p.mem_iff.mp (mem_cons_of_mem _ mem_cons_self))
    have ne : i ≠ j := fun e => no.1 (by simp [e])
    apply ordered ok (mem_range.mp hi) (mem_range.mp hj) ne g
    intro x y agree h
    apply r.based
    intro f hf
    rcases mem_cons.mp hf with rfl | mem
    · exact h
    obtain ⟨k,hk,rfl⟩ := mem_map.mp (p.mem_iff.mp (mem_cons_of_mem _ (mem_cons_of_mem _ mem)))
    exact agree k (mem_range.mp hk)
      (fun e => no.1 (by subst k; simp [mem]))
      (fun e => (nodup_cons.mp no.2).1 (by subst k; exact mem))

private theorem needs (ok : Omits C 0) : Needs (value C 5) bit 5 := by
  intro i hi
  let j := if i = 0 then 1 else 0
  have hj : j < 5 := by unfold j; split <;> omega
  have ne : i ≠ j := by unfold j; split <;> omega
  apply Classical.byContradiction
  intro fail
  apply ordered ok hi hj ne (fun _ b => b)
  intro x y same eq
  apply Classical.byContradiction
  intro diff
  apply fail
  refine ⟨x,y,?_,diff⟩
  intro k hk ki
  by_cases kj : k = j
  · subst k; exact eq
  · exact same k hk ki kj

theorem base (C : Circuit) (ok : Omits C 0) : 5 ≤ C.gates.length := by
  obtain ⟨b,extra,bound,_,r⟩ := start C (DeltaRank.word 5) bit 5 (by
    intro i
    by_cases h : i < 5
    · exact .inl ⟨i,h,funext fun x => by simp [DeltaRank.raw,h,bit]⟩
    · exact .inr ⟨false,funext fun x => by simp [DeltaRank.raw,h]⟩)
    (fun _ => rfl) (needs ok)
  by_cases h : 5 ≤ C.gates.length
  · exact h
  have e : extra = [] := eq_nil_of_length_eq_zero (by omega)
  rw [e,append_nil] at r
  exact False.elim (tree ok r (by omega) (Perm.refl _))

end DeltaMixed
