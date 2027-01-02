module
public import Growth

/- Pull a prefix of the final ordering back to a subset of the original
   ordering. Equal-cost rows remain distinct positions. -/
@[expose] public section
namespace Upper

theorem pull_perm {xs ys : List Nat} (perm : xs.Perm ys)
    (a : Marked) (h : values a = ys) :
    ∃ b, values b = xs ∧ yes b = yes a ∧ weight b = weight a := by
  induction perm generalizing a with
  | nil => exact ⟨a,h,rfl,rfl⟩
  | cons x _ ih =>
    cases a with
    | nil => contradiction
    | cons e as =>
      obtain ⟨v,t⟩ := e
      have eq := List.cons.inj h
      obtain ⟨b,same,num,w⟩ := ih as eq.2
      have vx : v = x := eq.1
      subst v
      exact ⟨(x,t)::b,congrArg (List.cons x) same,by simp [yes,num],by simp [weight,w]⟩
  | swap x y l =>
    cases a with
    | nil => contradiction
    | cons e as =>
      cases as with
      | nil => simp [values] at h
      | cons f as =>
        obtain ⟨v,s⟩ := e
        obtain ⟨w,t⟩ := f
        have eq := List.cons.inj h
        have rem := List.cons.inj eq.2
        have vx : v = x := eq.1
        have wy : w = y := rem.1
        subst v w
        exact ⟨(y,t)::(x,s)::as,congrArg (List.cons y) (congrArg (List.cons x) rem.2),
          by simp [yes]; omega,by simp [weight]; omega⟩
  | trans _ _ left right =>
    obtain ⟨b,same,num,w⟩ := right a h
    obtain ⟨c,same',num',w'⟩ := left b same
    exact ⟨c,same',num'.trans num,w'.trans w⟩

theorem pull_map (f : Row → Nat) (rs : List Row) (a : Marked)
    (h : values a = rs.map f) :
    ∃ b : Choices, b.map Prod.fst = rs ∧ costs f b = a := by
  induction rs generalizing a with
  | nil =>
    have eq : a = [] := by simpa [values] using h
    exact ⟨[],rfl,eq.symm⟩
  | cons r rs ih =>
    cases a with
    | nil => contradiction
    | cons e as =>
      obtain ⟨x,t⟩ := e
      have eq := List.cons.inj h
      obtain ⟨b,rows,cs⟩ := ih as eq.2
      have xr : x = f r := eq.1
      subst x
      exact ⟨(r,t)::b,congrArg (List.cons r) rows,congrArg (List.cons (f r,t)) cs⟩

theorem pull_prefix {rs : List Row} {ys : List Nat} (perm : (rs.map Row.next).Perm ys)
    (h : Nat) (le : h ≤ ys.length) :
    ∃ b : Choices, b.map Prod.fst = rs ∧ yes (costs Row.next b) = h ∧
      weight (costs Row.next b) = (ys.take h).sum := by
  have val : values (tag true (ys.take h) ++ tag false (ys.drop h)) = ys := by
    simp [values,tag,Function.comp_def]
  obtain ⟨a,e,n,t⟩ := pull_perm perm _ val
  obtain ⟨b,rows,cs⟩ := pull_map Row.next rs a e
  obtain ⟨h₁,h₂,_,_⟩ := mark_all (ys.take h)
  obtain ⟨g₁,g₂,_⟩ := mark_none (ys.drop h)
  exact ⟨b,rows,by rw [cs,n,yes_append,h₁,g₁,Nat.add_zero,List.length_take_of_le le],
    by rw [cs,t,weight_append,h₂,g₂,Nat.add_zero]⟩

variable {p m : Nat} {rs : List Row} {ys : List Nat}

theorem after_sort (sorted : Desc (rs.map Row.old))
    (bound : PrefixBound p (cap p m) (rs.map Row.old))
    (ok : Legal 0 rs) (perm : (rs.map Row.next).Perm ys)
    (h : Nat) (le : h ≤ ys.length) :
    p * ((ys.take h).sum + h*h) ≤ cap p m * h + p * H h := by
  obtain ⟨b,rows,num,w⟩ := pull_prefix perm h le
  have same : values (costs Row.old b) = rs.map Row.old := by
    rw [←rows]
    simp [values,costs,Function.comp_def]
  rw [←same] at sorted bound
  rw [←rows] at ok
  have e := before_sort p m b sorted bound ok
  dsimp only at e
  rwa [num,w] at e

theorem cap_step (p m : Nat) : cap p (m+1) = cap p m + H p := by
  simp [cap,Nat.add_mul,Nat.add_assoc]

theorem update (size : rs.length = p) (sorted : Desc (rs.map Row.old))
    (bound : PrefixBound p (cap p m) (rs.map Row.old))
    (ok : Legal 0 rs) (perm : (rs.map Row.next).Perm ys) :
    PrefixBound p (cap p (m+1)) ys := by
  intro h le
  apply Nat.le_trans (after_sort sorted bound ok perm h le)
  have len := perm.length_eq
  rw [List.length_map,size] at len
  rw [cap_step,Nat.add_mul,Nat.mul_comm (H p)]
  exact Nat.add_le_add_left (ratio (by omega)) _

theorem update_strict (sorted : Desc (rs.map Row.old))
    (bound : PrefixBound p (cap p m) (rs.map Row.old))
    (ok : Legal 0 rs) (perm : (rs.map Row.next).Perm ys)
    {h : Nat} (le : h ≤ ys.length) (pos : 0 < h) (lt : h < p) :
    p * ((ys.take h).sum + h*h) < cap p (m+1) * h := by
  have e := after_sort sorted bound ok perm h le
  have gap := strict_ratio pos lt
  rw [cap_step,Nat.add_mul,Nat.mul_comm (H p)]
  omega

#print axioms pull_prefix
#print axioms after_sort
#print axioms update
#print axioms update_strict

end Upper
