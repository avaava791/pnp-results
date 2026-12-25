import Std

namespace Slice.Deletion

variable {P : Type} {T : Type} [BEq T]

/-- Each entry represents a projection and contributes a list of part types.
    Equal projections use identical choices. -/
def balanced (parts : P → List T) (xs : List P) : Prop :=
  ∀ t : T, (xs.flatMap parts).count t % 2 = 0

theorem remove_pair {parts : P → List T} (a : P) (l m r : List P)
    (h : balanced parts (l ++ a :: (m ++ a :: r))) :
    balanced parts (l ++ m ++ r) := by
  intro t
  specialize h t
  simp only [List.flatMap_append,List.flatMap_cons,List.count_append] at h ⊢
  have step (u v w z : Nat) : (u + (v + (w + (v + z)))) % 2 =
      (u + w + z) % 2 := by
    rw [show u + (v + (w + (v + z))) = (u + w + z) + 2*v by omega]
    simp
  rw [step] at h
  exact h

theorem duplicate_cut {xs : List P} (hn : ¬xs.Nodup) :
    ∃ a l m r, xs = l ++ a :: (m ++ a :: r) := by
  induction xs with
  | nil => simp at hn
  | cons x xs ih =>
    by_cases hx : x ∈ xs
    · obtain ⟨l,r,e⟩ := List.mem_iff_append.mp hx
      exact ⟨x,[],l,r,by simp [e]⟩
    · obtain ⟨a,l,m,r,e⟩ := ih (fun h => hn (List.nodup_cons.mpr ⟨hx,h⟩))
      exact ⟨a,x::l,m,r,by simp [e]⟩

/-- The numerical step of Theorem C. The geometric argument on paper
    supplies a balanced list and the reconstruction for balanced sublists.
    This lemma assumes only reconstruction for the deletion of two entries. -/
theorem first_odd_bound (pool xs : List P) (parts : P → List T)
    (attains : Nat → Prop) (legal : xs ⊆ pool)
    (h : balanced parts xs) (odd : xs.length % 2 = 1)
    (first : ∀ n, n % 2 = 1 → attains n → xs.length ≤ n)
    (restore : ∀ a l m r, xs = l ++ a :: (m ++ a :: r) →
      balanced parts (l ++ m ++ r) → attains (l ++ m ++ r).length) :
    xs.Nodup ∧ xs.length ≤ pool.length := by
  have nd : xs.Nodup := by
    apply Classical.byContradiction
    intro neg
    obtain ⟨a,l,m,r,eq⟩ := duplicate_cut neg
    have b := restore a l m r eq (remove_pair a l m r (eq ▸ h))
    have len : xs.length = (l ++ m ++ r).length + 2 := by
      simp only [eq,List.length_cons,List.length_append]
      omega
    have := first _ (by rw [len] at odd; omega) b
    omega
  exact ⟨nd,nd.length_le_of_subset legal⟩

/-- Nonnegative residual widths. In an odd list of occurrences, at least
    one needs two parts if each contributes at least one and all are paired. -/
theorem two_parts_needed (counts : List Nat)
    (odd : counts.length % 2 = 1) (even : counts.sum % 2 = 0)
    (nonempty : ∀ n ∈ counts, 0 < n) : ∃ n ∈ counts, 2 ≤ n := by
  apply Classical.byContradiction
  intro h
  have aux (xs : List Nat) (ok : ∀ n ∈ xs, n = 1) : xs.sum = xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have e := ok x (by simp)
      have hxs := ih (fun n hn => ok n (List.mem_cons_of_mem x hn))
      simp [e,hxs,Nat.add_comm]
  have he := aux counts (by
    intro n hn
    have g := nonempty n hn
    have : ¬2 ≤ n := fun he => h ⟨n,hn,he⟩
    omega)
  omega

theorem two_parts_width {a b extra c alpha : Nat}
    (ha : 7 ≤ a) (hb : 7 ≤ b) (hw : a+b+extra+2*c = alpha)
    (small : alpha ≤ 14) :
    a = 7 ∧ b = 7 ∧ extra = 0 ∧ c = 0 ∧ alpha = 14 := by
  omega

end Slice.Deletion
