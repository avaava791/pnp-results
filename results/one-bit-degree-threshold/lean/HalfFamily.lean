/- A binary success table meeting both the distinct-subset
   halving constraint and a-fold intersection, for every a. -/
import Std

namespace HalfFamily
abbrev Bits := List Bool

def cube : Nat → List Bits
  | 0 => [[]]
  | n+1 => (cube n).map (false :: ·) ++ (cube n).map (true :: ·)

theorem cube_length (n : Nat) : (cube n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [cube, ih, Nat.pow_succ, Nat.mul_two]

theorem cube_mem (n : Nat) (x : Bits) : x ∈ cube n ↔ x.length = n := by
  induction n generalizing x with
  | zero => simp [cube]
  | succ n ih =>
    cases x with
    | nil => simp [cube]
    | cons x xs => cases x <;> simp [cube, ih]

theorem cube_nodup (n : Nat) : (cube n).Nodup := by
  induction n with
  | zero => simp [cube]
  | succ n ih =>
    rw [cube, List.nodup_append]
    refine ⟨?_,?_,?_⟩
    · rw [List.Nodup, List.pairwise_map]
      exact List.Pairwise.imp (by simp) ih
    · rw [List.Nodup, List.pairwise_map]
      exact List.Pairwise.imp (by simp) ih
    · rintro x hx y hy
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp hy
      simp

def nz (x : Bits) := x.any id

def dot : Bits → Bits → Bool
  | b :: x, c :: y => (b && c) ^^ dot x y
  | _, _ => false

def hits (c x : Bits) : Bool := if nz c then !(dot c x) else nz x

theorem eq_zero {x : Bits} (hz : nz x = false) :
    x = List.replicate x.length false := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    cases b with
    | false =>
      simp only [List.length_cons, List.replicate_succ, List.cons.injEq, true_and]
      exact ih (by simpa [nz] using hz)
    | true => simp [nz] at hz

theorem dot_zero_left (n : Nat) (x : Bits) :
    dot (List.replicate n false) x = false := by
  induction n generalizing x with
  | zero => simp [dot]
  | succ n ih => cases x <;> simp [List.replicate_succ, dot,ih]

theorem dot_zero_right (c : Bits) (n : Nat) :
    dot c (List.replicate n false) = false := by
  induction n generalizing c with
  | zero => cases c <;> simp [dot]
  | succ n ih => cases c <;> simp [List.replicate_succ, dot,ih]

theorem count_neg (S : List Bits) (f : Bits → Bool) :
    S.countP (fun t => !(f t)) + S.countP f = S.length := by
  induction S with
  | nil => rfl
  | cons b t ih =>
    simp only [List.countP_cons, List.length_cons]
    cases f b <;> simp <;> omega

theorem half_dot (m : Bits) (hm : nz m = true) :
    2 * (cube m.length).countP (fun c => dot c m) = (cube m.length).length := by
  induction m with
  | nil => contradiction
  | cons b t ih =>
    rw [List.length_cons, cube, List.countP_append, List.countP_map, List.countP_map]
    cases b with
    | false =>
      have ht := ih (by simpa [nz] using hm)
      simp [Function.comp_def, dot]
      rw [Nat.mul_add,ht]
    | true =>
      have ht := count_neg (cube t.length) (fun c => dot c t)
      simp [Function.comp_def, dot]
      rw [Nat.add_comm (List.countP _ _),ht,Nat.two_mul]

theorem half_nonzero (x : Bits) (hx : nz x = true) :
    2 * (cube x.length).countP (fun c => hits c x) = (cube x.length).length := by
  have h : (fun c => hits c x) = fun c => !(dot c x) := by
    funext c
    by_cases h : nz c = true
    · simp [hits, h]
    · have hc := eq_zero (x:=c) (by simp_all)
      have z : dot c x = false := by rw [hc, dot_zero_left]
      simp [hits, h, z, hx]
  rw [h]
  have := count_neg (cube x.length) (fun c => dot c x)
  have := half_dot x hx
  omega

private def tot (C U : List Bits) : Nat :=
  (C.map (fun c => U.countP (hits c))).sum

theorem tot_cons (C U : List Bits) (x : Bits) :
    tot C (x::U) = tot C U + C.countP (fun c => hits c x) := by
  unfold tot
  induction C with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih, List.countP_cons, List.countP_cons]
    omega

theorem row_lower (C U : List Bits)
    (h : ∀ c ∈ C, U.length < 2 * U.countP (hits c)) :
    C.length * U.length + C.length ≤ 2 * tot C U := by
  induction C with
  | nil => simp
  | cons c cs ih =>
    have h' := ih (fun d hd => h d (List.mem_cons_of_mem _ hd))
    have h'' := h c (by simp)
    unfold tot at *
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

theorem not_zero_count (n : Nat) (x : Bits) (h : nz x = false) :
    (cube n).countP (fun c => hits c x) < (cube n).length := by
  have h' : (cube n).countP (fun c => hits c x) ≤ (cube n).length := List.countP_le_length
  have hn : (cube n).countP (fun c => hits c x) ≠ (cube n).length := by
    intro he
    have bad := List.countP_eq_length.mp he (List.replicate n false) (by simp [cube_mem])
    simp [hits, nz, show x.any id = false from h] at bad
  omega

theorem column_upper (n : Nat) (U : List Bits)
    (s : U ⊆ cube n) :
    2 * tot (cube n) U ≤ (cube n).length * U.length +
      ((cube n).length-1) * U.countP (fun x => !(nz x)) := by
  induction U with
  | nil => induction cube n <;> simp_all [tot]
  | cons x xs ih =>
    have hx := (cube_mem _ _).mp (s (List.mem_cons_self ..))
    have t := ih (fun _ h => s (List.mem_cons_of_mem _ h))
    rw [tot_cons, List.length_cons, Nat.mul_succ, List.countP_cons]
    cases hz : nz x with
    | true =>
      have h := half_nonzero x hz
      rw [hx] at h
      simp
      omega
    | false =>
      have h := not_zero_count n x hz
      simp only [Bool.not_false, ite_true, Nat.mul_succ]
      omega

theorem zeros (n : Nat) (U : List Bits) (s : U ⊆ cube n) (nd : U.Nodup) :
    U.countP (fun x => !(nz x)) ≤ 1 := by
  rw [List.countP_eq_length_filter]
  have sub : U.filter (fun x => !(nz x)) ⊆ [List.replicate n false] := by
    intro x hx
    obtain ⟨hu,hz⟩ := List.mem_filter.mp hx
    rw [List.mem_singleton]
    have hlen := (cube_mem _ _).mp (s hu)
    exact (eq_zero (x:=x) (by simpa using hz)).trans (by rw [hlen])
  exact List.Nodup.length_le_of_subset (nd.filter _) sub

/-- Every subset of the distinct messages is halved by some allowed row.
    Empty lists are allowed. Repetitions in U are *not* allowed. -/
theorem halve (n : Nat) (U : List Bits) (s : U ⊆ cube n) (nd : U.Nodup) :
    ∃ c ∈ cube n, 2 * U.countP (hits c) ≤ U.length := by
  apply Classical.byContradiction
  intro no
  have r := row_lower (cube n) U (fun c h => Nat.lt_of_not_ge (fun he => no ⟨c,h,he⟩))
  have b := column_upper n U s
  have z := Nat.mul_le_mul_left ((cube n).length-1) (zeros n U s nd)
  have pos : 0 < (cube n).length := by rw [cube_length]; exact Nat.pow_pos (by decide)
  rw [Nat.mul_one] at z
  omega

private def plus : Bits → Bits → Bits
  | a::x,b::y => (a ^^ b) :: plus x y
  | _,_ => []

theorem plus_length {x y : Bits} (h : x.length = y.length) :
    (plus x y).length = x.length := by
  induction x generalizing y with
  | nil => rfl
  | cons u x ih => cases y <;> simp_all [plus]

theorem plus_nz {x y : Bits} (h : x.length = y.length)
    (e : nz (plus x y) = false) : x = y := by
  induction x generalizing y with
  | nil => cases y <;> simp_all
  | cons b x ih =>
    cases y with
    | nil => simp at h
    | cons d y =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      cases b <;> cases d <;> simp [nz,plus] at e ⊢
      · exact ih h (by simpa [nz] using e)
      · exact ih h (by simpa [nz] using e)

theorem plus_dot {x y : Bits} (h : x.length = y.length) (c : Bits) :
    dot c (plus x y) = (dot c x ^^ dot c y) := by
  induction x generalizing c y with
  | nil => cases y <;> cases c <;> simp_all [dot,plus]
  | cons b x ih =>
    cases y with
    | nil => simp at h
    | cons d y =>
      simp only [List.length_cons,Nat.succ.injEq] at h
      cases c with
      | nil => simp [dot]
      | cons e c =>
        simp only [plus, dot, ih h]
        cases b <;> cases d <;> cases e <;> simp

theorem map_nd {α β : Type} (f : α → β) (l : List α) (h : l.Nodup)
    (inj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) : (l.map f).Nodup := by
  rw [List.Nodup,List.pairwise_map]
  exact List.pairwise_iff_getElem.mpr (fun i j hi hj lt eq =>
    (List.pairwise_iff_getElem.mp h i j hi hj lt)
     (inj _ (List.getElem_mem hi) _ (List.getElem_mem hj) eq))

theorem annihilator (n : Nat) (rs : List Bits) (h : rs.length < n) :
    ∃ m ∈ cube n, nz m = true ∧ ∀ c ∈ rs, dot c m = false := by
  let test (x : Bits) := rs.map fun c => dot c x
  apply Classical.byContradiction
  intro no
  have inj : ∀ x ∈ cube n, ∀ y ∈ cube n, test x = test y → x = y := by
    intro x hx y hy e
    rw [cube_mem] at hx hy
    have hxy := hx.trans hy.symm
    cases a : nz (plus x y) with
    | false => exact plus_nz hxy a
    | true =>
      have hp : plus x y ∈ cube n := (cube_mem _ _).mpr ((plus_length hxy).trans hx)
      exfalso
      apply no
      refine ⟨_,hp,a,fun c hc => ?_⟩
      have htest : dot c x = dot c y := List.map_eq_map_iff.mp e c hc
      rw [plus_dot hxy, htest]
      simp
  have sub : (cube n).map test ⊆ cube rs.length := by
    intro t ht
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ht
    simp [cube_mem, test]
  have hle := (map_nd test _ (cube_nodup n) inj).length_le_of_subset sub
  rw [List.length_map, cube_length, cube_length] at hle
  exact Nat.not_le.mpr (Nat.pow_lt_pow_right (by decide : 1 < 2) h) hle

/-- Up to n rows, allowing repeated rows, always have a common successful message. -/
theorem compatible (n : Nat) (rows : List Bits) (h : rows.length ≤ n) :
    ∃ m ∈ cube n, ∀ c ∈ rows, hits c m = true := by
  by_cases hn : ∀ c ∈ rows, nz c = true
  · refine ⟨List.replicate n false, by simp [cube_mem], fun c hc => ?_⟩
    simp [hits, hn c hc, dot_zero_right]
  · have lt : (rows.filter nz).length < rows.length :=
      Nat.lt_of_le_of_ne (List.length_filter_le _ _)
        (fun e => hn (List.length_filter_eq_length_iff.mp e))
    obtain ⟨m,hm,nzm,hh⟩ := annihilator n (rows.filter nz) (Nat.lt_of_lt_of_le lt h)
    refine ⟨m,hm,fun c hc => ?_⟩
    cases hnc : nz c with
    | true => simp [hits, hnc, hh c (List.mem_filter.mpr ⟨hc,hnc⟩)]
    | false => simp [hits, hnc, nzm]

end HalfFamily

