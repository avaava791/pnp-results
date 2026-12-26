import Std

/- Rows are local inputs, columns are distinct names for common messages.
A sublist selects arbitrary column positions without replacement.
All sums and all subtractions in this development are in Nat. -/
namespace Sharing
open List

variable {X W : Type}

/-- Every nonempty selection has a row on which at most half survive. -/
def Hard (pass : X → W → Bool) (xs : List X) (ws : List W) : Prop :=
  ∀ t : List W, t.Sublist ws → 0 < t.length →
    ∃ x ∈ xs, 2 * (t.filter (pass x)).length ≤ t.length

theorem Hard.restrict {pass : X → W → Bool} {xs : List X} {ws vs : List W}
    (h : Hard pass xs ws) (s : vs.Sublist ws) : Hard pass xs vs :=
  fun _ hsub => h _ (hsub.trans s)

/-- Retain all passing columns while shrinking to exactly n positions. -/
theorem trim (p : W → Bool) (ws : List W) (n : Nat)
    (a : (ws.filter p).length ≤ n) (b : n ≤ ws.length) :
    ∃ t : List W, t.Sublist ws ∧ t.length = n ∧ (t.filter p).length = (ws.filter p).length := by
  induction ws generalizing n with
  | nil =>
    have : n = 0 := by simpa using b
    subst n
    exact ⟨[], .refl _, rfl, rfl⟩
  | cons w ws ih =>
    simp only [length_cons] at b
    cases h : p w with
    | true =>
      simp [h] at a
      obtain ⟨t, ht, hl, he⟩ := ih (n-1) (by omega) (by omega)
      refine ⟨w :: t, ht.cons_cons _, ?_, ?_⟩
      · simp only [length_cons]; omega
      · simp [h,he]
    | false =>
      by_cases hn : n ≤ ws.length
      · simp [h] at a
        obtain ⟨t, ht, hl, he⟩ := ih n a hn
        exact ⟨t, ht.cons _, hl, by simpa [h] using he⟩
      · exact ⟨w :: ws, .refl _, by simp only [length_cons]; omega, rfl⟩

theorem retained (p : W → Bool) {vs ws : List W} (sub : vs.Sublist ws) :
    (ws.filter p).length + vs.length ≤ (vs.filter p).length + ws.length := by
  induction sub with
  | slnil => simp
  | cons a _ ih => cases e : p a <;> simp [e] <;> omega
  | cons_cons a _ ih => cases e : p a <;> simp [e] <;> omega

/-- Two different row positions suffice. The rows may depend on the surviving
columns. Their success sets need not be disjoint. -/
theorem two_rows (pass : X → W → Bool) (xs : List X) (ws : List W)
    (len : 2 ≤ xs.length) (hard : Hard pass xs ws) :
    ∃ x y r, xs.Perm (x :: y :: r) ∧
      (ws.filter (pass x)).length + (ws.filter (pass y)).length ≤ ws.length := by
  by_cases z : ws.length = 0
  · obtain _ | ⟨x, _ | ⟨y,r⟩⟩ := xs
    · simp at len
    · simp at len
    · exact ⟨x,y,r,.refl _,by simp [length_eq_zero_iff.mp z]⟩
  obtain ⟨x,hx,hhalf⟩ := hard ws (.refl _) (by omega)
  obtain ⟨l,r,e⟩ := mem_iff_append.mp hx
  have pr : xs.Perm (x :: (l ++ r)) := by rw [e]; exact perm_middle
  let a := (ws.filter (pass x)).length
  by_cases za : a = 0
  · have sz := pr.length_eq
    have ne : 0 < (l++r).length := by simp only [length_cons] at sz; omega
    obtain ⟨y,hy⟩ := exists_mem_of_ne_nil _ (length_pos_iff.mp ne)
    obtain ⟨l',r',eq⟩ := mem_iff_append.mp hy
    have q : (l++r).Perm (y :: (l'++r')) := by rw [eq]; exact perm_middle
    refine ⟨x,y,_,pr.trans (q.cons _),?_⟩
    change a + _ ≤ _
    rw [za, Nat.zero_add]
    exact length_filter_le _ _
  change 2*a ≤ ws.length at hhalf
  obtain ⟨t,ht,hl,he⟩ := trim (pass x) ws (2*a-1) (show a ≤ _ by omega) (by omega)
  change (t.filter (pass x)).length = a at he
  obtain ⟨y,hy,hylen⟩ := hard t ht (by omega)
  have yne : y ≠ x := by intro eq; subst y; omega
  have yy := mem_cons.mp (pr.mem_iff.mp hy) |>.resolve_left yne
  obtain ⟨u,v,eq⟩ := mem_iff_append.mp yy
  have q : (l++r).Perm (y :: (u++v)) := by rw [eq]; exact perm_middle
  refine ⟨x,y,_,pr.trans (q.cons _),?_⟩
  have h := retained (pass y) ht
  change a + _ ≤ _
  omega

end Sharing
