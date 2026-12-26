import Classify

namespace Four
open List

def loss : List (List Nat) → Nat → Nat
  | [], m => if m = 0 then 1 else 0
  | xs :: ys, m => (xs.map (fun x => loss ys (m &&& x))).sum

theorem add_sum {α : Type} (xs : List α) (f g : α → Nat) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [map_cons,sum_cons,ih]; omega

theorem cross (xs ys : List Nat) (f : Nat → Nat → Nat) :
    (xs.map fun x => (ys.map (f x)).sum).sum =
    (ys.map fun y => (xs.map fun x => f x y).sum).sum := by
  induction xs with
  | nil => simp only [map_nil,sum_nil]; rw [Sharing.const_sum _ _ 0 (by simp),Nat.mul_zero]
  | cons x xs ih => simp only [map_cons,sum_cons]; rw [add_sum,ih]

theorem loss_perm {as bs : List (List Nat)} (h : as.Perm bs) (m : Nat) :
    loss as m = loss bs m := by
  induction h generalizing m with
  | nil => rfl
  | cons x _ ih => simp only [loss,ih]
  | swap x y l =>
    simp only [loss]
    rw [cross]
    simp only [Nat.and_assoc]
    simp only [Nat.and_comm]
  | trans _ _ ih jh => exact (ih _).trans (jh _)

theorem combine {m n x y : Nat} (h : m &&& n = m) (g : x &&& y = x) :
    (m &&& x) &&& (n &&& y) = m &&& x := by
  rw [Nat.and_assoc,← Nat.and_assoc x,Nat.and_comm x n,Nat.and_assoc n,g,← Nat.and_assoc,h]

theorem mono (as : List (List Nat)) {m n : Nat} (h : m &&& n = m) :
    loss as n ≤ loss as m := by
  induction as generalizing m n with
  | nil =>
    by_cases z : n = 0
    · subst n; simp at h; simp [loss,← h]
    · simp [loss,z]
  | cons xs ys ih =>
    simp only [loss]
    apply Sharing.sum_mono
    exact fun x _ => ih (combine h (Nat.and_self x))

theorem row_mono (ys : List (List Nat)) (m : Nat) {a b : List Nat} (h : leRows a b = true) :
    loss (b :: ys) m ≤ loss (a :: ys) m := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [leRows]
  | cons x a ih =>
    cases b with
    | nil => simp [leRows] at h
    | cons y b =>
      simp only [leRows,Bool.and_eq_true,beq_iff_eq] at h
      have g := ih h.2
      simp only [loss,map_cons,sum_cons] at g ⊢
      exact Nat.add_le_add (mono _ (combine (Nat.and_self _) h.1)) g

theorem extract {xs ys : List Nat} (h : xs ⊆ ys) (nd : xs.Nodup) :
    ∃ r, ys.Perm (xs ++ r) := by
  induction xs generalizing ys with
  | nil => exact ⟨ys,.refl _⟩
  | cons x xs ih =>
    obtain ⟨a,b,eq⟩ := mem_iff_append.mp (cons_subset.mp h).1
    have hp : ys.Perm (x :: (a++b)) := by rw [eq]; exact perm_middle
    have sub : xs ⊆ a++b := by
      intro y hy
      have g := mem_cons.mp (hp.mem_iff.mp ((cons_subset.mp h).2 hy))
      exact g.resolve_left (fun e => (nodup_cons.mp nd).1 (e ▸ hy))
    obtain ⟨r,hr⟩ := ih sub (nodup_cons.mp nd).2
    exact ⟨r,hp.trans (hr.cons _)⟩

theorem full (m : Nat) (h : m < 16) : m &&& 15 = m := by
  exact (Nat.and_two_pow_sub_one_eq_mod m 4).trans (Nat.mod_eq_of_lt h)

theorem extend {a b : List Nat} (h : leRows a b = true) (r : List Nat)
    (ok : ∀ x ∈ r, x < 16) : leRows (a ++ r) (b ++ replicate r.length 15) = true := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil =>
      simp only [nil_append]
      clear h
      induction r with
      | nil => rfl
      | cons x r ih =>
        simp only [length_cons,replicate_succ,leRows,full x (ok x (by simp)),
          beq_self_eq_true,Bool.true_and]
        exact ih (fun y hy => ok y (by simp [hy]))
    | cons => simp [leRows] at h
  | cons x a ih =>
    cases b with
    | nil => simp [leRows] at h
    | cons y b =>
      simp only [leRows,Bool.and_eq_true] at h
      simp only [cons_append,leRows,h.1,ih h.2,Bool.and_self]

def axis (n i : Nat) := pad n (base i)

end Four
