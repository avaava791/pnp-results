import Reduce
namespace Four
open List

/- A polynomial in the number of extra all-pass rows, in ascending order.
We keep every coefficient. No interpolation is used. -/
def plus : List Nat → List Nat → List Nat
  | [], q => q
  | p, [] => p
  | a::p, b::q => (a+b)::plus p q

def ev (t : Nat) : List Nat → Nat
  | [] => 0
  | a::p => a + t * ev t p

theorem ev_plus (t : Nat) (p q : List Nat) :
    ev t (plus p q) = ev t p + ev t q := by
  induction p generalizing q with
  | nil => simp [plus,ev]
  | cons a p ih =>
    cases q with
    | nil => simp [plus,ev]
    | cons b q => simp only [plus,ev,ih,Nat.mul_add]; omega

def addAll : List (List Nat) → List Nat
  | [] => []
  | a :: r => plus a (addAll r)

theorem ev_sum (xs : List Nat) (f : Nat → List Nat) (t : Nat) :
    ev t (addAll (xs.map f)) = (xs.map fun x => ev t (f x)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [map_cons,sum_cons,addAll,ev_plus,ih]

def poly (b : Nat) : List Nat → Nat → List Nat
  | [], m => [if m = 0 then 1 else 0]
  | i::ids, m =>
    plus (addAll ((axis b i).map (fun x => poly b ids (m &&& x)))) (0 :: poly b ids m)

theorem replicate_add (a b : Nat) : replicate (a+b) 15 = replicate a 15 ++ replicate b 15 := by
  induction a with
  | zero => simp
  | succ a ih => simp only [Nat.succ_add,replicate_succ,ih,cons_append]

theorem pad_extra (b i t : Nat) (len : (base i).length ≤ b) :
    axis (b+t) i = axis b i ++ replicate t 15 := by
  unfold axis pad
  rw [show b+t-(base i).length = (b-(base i).length)+t by omega,replicate_add,append_assoc]

theorem eval_poly (b t : Nat) (ids : List Nat) (ok : ∀ i ∈ ids, (base i).length ≤ b)
    (m : Nat) (hm : m < 16) :
    ev t (poly b ids m) = loss (ids.map (axis (b+t))) m := by
  induction ids generalizing m with
  | nil => simp [ev,loss,poly]
  | cons i ids ih =>
    have g := ih (fun j h => ok j (by simp [h]))
    rw [poly,ev_plus,ev_sum,map_cons,loss,pad_extra b i t (ok i (by simp)),
      map_append,sum_append]
    congr 1
    · apply congrArg List.sum
      apply map_congr_left
      exact fun x _ => g _ (Nat.lt_of_le_of_lt Nat.and_le_left hm)
    · rw [ev,Nat.zero_add,g m hm]
      symm
      rw [Sharing.const_sum _ _ (loss (map (axis (b+t)) ids) m) _,length_replicate]
      intro x h
      have hx : x = 15 := (mem_replicate.mp h).2
      rw [hx,full _ hm]

theorem lengths : ∀ i ∈ range 12, (base i).length ≤ 4 ∧ (i < 8 → (base i).length ≤ 3) := by
  decide +kernel

theorem fits {n i : Nat} (hn : 3 ≤ n) (hi : i < allowed n) : (base i).length ≤ n := by
  unfold allowed at hi
  have a := lengths i (mem_range.mpr (by split at hi <;> omega))
  split at hi <;> omega

theorem axis_len {n i : Nat} (hn : 3 ≤ n) (hi : i < allowed n) : (axis n i).length = n := by
  have a := fits hn hi
  simp only [axis,pad,length_append,length_replicate]
  omega

def subs : List Nat → List (List Nat)
  | [] => [[]]
  | x::xs => subs xs ++ (subs xs).map (x :: ·)

theorem sub_mem {t xs : List Nat} (h : t.Sublist xs) : t ∈ subs xs := by
  induction h with
  | slnil => simp [subs]
  | cons _ _ ih => rw [subs]; exact mem_append_left _ ih
  | cons_cons a _ ih => rw [subs]; exact mem_append_right _ (mem_map.mpr ⟨_,ih,rfl⟩)

theorem base_ok : ∀ i ∈ range 12, (∀ x ∈ base i, x < 16) ∧
    ∀ t ∈ subs cols, 0 < t.length → ∃ x ∈ base i, 2*(t.filter (pass x)).length ≤ t.length := by
  decide +kernel

theorem valid_axis (n i : Nat) (hi : i < 12) : Valid (axis n i) := by
  have h := base_ok i (mem_range.mpr hi)
  refine ⟨?_,?_⟩
  · intro x hx
    rcases mem_append.mp hx with a|b
    · exact h.1 x a
    · rw [(mem_replicate.mp b).2]; decide
  · intro t ht ne
    obtain ⟨x,hx,e⟩ := h.2 t (sub_mem ht) ne
    exact ⟨x,mem_append_left _ hx,e⟩

end Four
