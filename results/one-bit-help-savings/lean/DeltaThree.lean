import DeltaCore

/- For every coordinate a, find three equal-visible inputs whose pairs
   of answers before and after flipping a are distinct. The message can
   be completely arbitrary on constant sections of the target. -/
namespace DeltaThree
open HalfFamily Cone DeltaSpec DeltaForm DeltaCore LiftMap LiftSpec
open DeltaRank (word)

variable {n a i j k r s : Nat} {S : List Nat} {F : Bits → Bool} {V : Nat → Bool}

theorem two (x : Vec) (c : Nat) (b h : Bool) (ne : i ≠ j)
    (shape : ∀ t : Nat, term t c x = if t = i then b else if t = j then h else false)
    (hi : i < n) (hj : j < n) : DeltaForm.sum n c x = (b ^^ h) := by
  suffices ∀ u : Nat, DeltaForm.sum u c x =
      ((if i < u then b else false) ^^ (if j < u then h else false)) by
    simpa [hi,hj] using this n
  intro u
  induction u with
  | zero => simp [DeltaForm.sum]
  | succ t ih =>
    rw [DeltaForm.sum,ih,shape]
    by_cases ei : t = i
    · subst t
      have eq : (j < i+1) = (j < i) := propext (by omega)
      simp [eq,Bool.xor_comm]
    by_cases ej : t = j
    · subst t
      have eq : (i < j+1) = (i < j) := propext (by omega)
      simp [eq,Ne.symm ne]
    have h₁ : (i < t+1) = (i < t) := propext (by omega)
    have h₂ : (j < t+1) = (j < t) := propext (by omega)
    simp [h₁,h₂,ei,ej]

/-- The selected coordinate is either the multiplier or one coefficient
    of block i. The two other blocks supply independent unit columns. -/
private def row (a i j k r s : Nat) (b h l : Bool) (p : Nat) : Bool :=
  if p = a then b else
  if p = 3*i ∨ p = 3*i+r then true else
  if p = 3*j then h else if p = 3*k then l else
  decide (p = 3*j+r ∨ p = 3*k+s)

private theorem at_row (hi : i < n) (hj : j < n) (hk : k < n)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (hr : 1 ≤ r ∧ r ≤ 2) (hs : 1 ≤ s ∧ s ≤ 2) (rs : r ≠ s)
    (loc : a = 3*i ∨ a = 3*i+r) (b h l : Bool) :
    target n (row a i j k r s b h l) = ((b ^^ h) && l) := by
  let x := row a i j k r s b h l
  have left : DeltaForm.sum n r x = (b ^^ h) := by
    apply two x r b h ij _ hi hj
    intro t
    by_cases d : t = i
    · subst t
      rcases loc with e|e <;> simp [term,x,row,e,show r ≠ 0 by omega]
    by_cases e : t = j
    · subst t
      simp [term,x,row,d,show 3*j ≠ 3*i by omega,show 3*j ≠ a by omega,show 3*j+r ≠ a by omega,
        show 3*j ≠ 3*i+r by omega,show 3*j+r ≠ 3*i by omega,show r ≠ 0 by omega,
        show 3*j+r ≠ 3*k by omega]
    have z : x (3*t+r) = false := by
      simp [x,row,show 3*t ≠ 3*i by omega,show 3*t ≠ 3*j by omega,show 3*t+r ≠ a by omega,show 3*t+r ≠ 3*i by omega,
        show 3*t+r ≠ 3*j by omega,show 3*t+r ≠ 3*k by omega,show 3*t+r ≠ 3*k+s by omega]
    rw [term,z,Bool.and_false,ite_eq_right d,ite_eq_right e]
  have right : DeltaForm.sum n s x = l := by
    have u : DeltaForm.sum n s x = (false ^^ l) := by
      apply two x s false l ik _ hi hk
      intro t
      by_cases e : t = k
      · subst t
        simp [term,x,row,Ne.symm ik,show 3*k ≠ 3*i by omega,show 3*k ≠ 3*j by omega,show 3*k ≠ a by omega,
          show 3*k+s ≠ a by omega,show 3*k ≠ 3*i+r by omega,show 3*k+s ≠ 3*i by omega,
          show 3*k+s ≠ 3*i+r by omega,show 3*k+s ≠ 3*j by omega,show s ≠ 0 by omega]
      have z : x (3*t+s) = false := by
        simp [x,row,show 3*t ≠ 3*k by omega,show 3*t+s ≠ a by omega,show 3*t+s ≠ 3*i by omega,
          show 3*t+s ≠ 3*j by omega,show 3*t+s ≠ 3*k by omega,
          show 3*t+s ≠ 3*i+r by omega,show 3*t+s ≠ 3*j+r by omega]
      simp [term,z,e]
    simpa using u
  change target n x = _
  unfold target
  rcases show r = 1 ∧ s = 2 ∨ r = 2 ∧ s = 1 by omega with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    simp [left,right,Bool.and_comm]

private theorem two_other {T : List Nat} (valid : Valid n T) (len : 3 ≤ T.length)
    (i : Nat) :
    ∃ j < n, ∃ k < n, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ 3*j ∈ T ∧ 3*k ∈ T := by
  obtain ⟨nd,v⟩ := valid
  have l : 2 ≤ (T.erase (3*i)).length := by
    by_cases h : 3*i ∈ T
    · rw [List.length_erase_of_mem h];omega
    · rw [List.erase_of_not_mem h];omega
  have b (a : Nat) (h : a ∈ T.erase (3*i)) : a ≠ 3*i ∧ a ∈ T := by
    exact (List.Nodup.mem_erase_iff nd).mp h
  have d := nd.erase (3*i)
  generalize T.erase (3*i) = U at l b d
  match U with
  | [] => simp at l
  | [_] => simp at l
  | a::b'::xs =>
    obtain ⟨ne,ha⟩ := b a (by simp)
    obtain ⟨ne',hb⟩ := b b' (by simp)
    have ab : a ≠ b' := fun e => (List.nodup_cons.mp d).1 (by simp [e])
    obtain ⟨j,hj,rfl⟩ := v a ha
    obtain ⟨k,hk,rfl⟩ := v b' hb
    exact ⟨j,hj,k,hk,by omega,by omega,by omega,ha,hb⟩

theorem three_from (ok : Carries n S F) (a : Nat) (ha : a < 3*n)
    (others : ∃ j < n, ∃ k < n, a/3 ≠ j ∧ a/3 ≠ k ∧ j ≠ k ∧
      3*j ∈ S.filter (fun i => !V i) ∧ 3*k ∈ S.filter (fun i => !V i)) :
    ∃ x ∈ cube (3*n), ∃ y ∈ cube (3*n), ∃ z ∈ cube (3*n),
      Same (3*n) V x y ∧ Same (3*n) V x z ∧ Three F a x y z := by
  let i := a/3
  have hi : i < n := by unfold i;omega
  obtain ⟨r,s,hr,hs,rs,loc⟩ :
      ∃ r s : Nat, (1 ≤ r ∧ r ≤ 2) ∧ (1 ≤ s ∧ s ≤ 2) ∧ r ≠ s ∧
      (a = 3*i ∨ a = 3*i+r) := by
    by_cases e : a = 3*i+2
    · exact ⟨2,1,by omega,by omega,by omega,by omega⟩
    · exact ⟨1,2,by omega,by omega,by omega,by unfold i at *;omega⟩
  obtain ⟨j,hj,k,hk,ij,ik,jk,mj,mk⟩ := others
  change i ≠ j at ij
  change i ≠ k at ik
  obtain ⟨sj,vj⟩ := List.mem_filter.mp mj
  obtain ⟨sk,vk⟩ := List.mem_filter.mp mk
  let X := row a i j k r s
  let w := fun h l => word (3*n) (X false h l)
  have fixed (b h l u v : Bool) (p : Nat) (pj : p ≠ 3*j) (pk : p ≠ 3*k) :
      X b h l p = X b u v p := by simp only [X,row,ite_eq_right pj,ite_eq_right pk]
  have same (h l u v : Bool) : Same (3*n) V (w h l) (w u v) := by
    intro p hp vp
    have z := fixed false h l u v p
      (by intro e;subst p;simp [vp] at vj) (by intro e;subst p;simp [vp] at vk)
    simp [w,word,hp,z]
  have tgl (h l : Bool) : flip (w h l) a = word (3*n) (X true h l) := by
    have len : (w h l).length = 3*n := by simp [w,word]
    apply LiftMap.bits_eq (n:=3*n) (by rw [flip_length,len]) (by simp [word])
    intro p hp
    by_cases e : a = p
    · subst p
      rw [flip_get _ _ (by omega)]
      change (!pack (word (3*n) (X false h l)) a) = pack (word (3*n) (X true h l)) a
      rw [get _ ha,get _ ha]
      simp [X,row]
    · rw [flip_other _ _ _ e]
      simp [w,word,hp,X,row,Ne.symm e]
  have diff (h l u v : Bool) (eq : response F a (w h l) = response F a (w u v))
      (b : Bool) : ((b ^^ h) && l) = ((b ^^ u) && v) := by
    have e : F (word (3*n) (X b h l)) = F (word (3*n) (X b u v)) := by
      cases b with
      | false => exact congrArg Prod.fst eq
      | true =>
        have t := congrArg Prod.snd eq
        simp only [response,tgl] at t
        exact t
    have q := ok _ _ (fun p _ out => fixed b h l u v p
      (fun t => out (t.symm ▸ sj)) (fun t => out (t.symm ▸ sk))) e
    rw [at_row hi hj hk ij ik jk hr hs rs loc,at_row hi hj hk ij ik jk hr hs rs loc] at q
    exact q
  refine ⟨w false false,inside _ _,w true true,inside _ _,w false true,inside _ _,
    same _ _ _ _,same _ _ _ _,?_,?_,?_⟩
  · exact fun e => Bool.false_ne_true (diff _ _ _ _ e false)
  · exact fun e => Bool.false_ne_true (diff _ _ _ _ e true)
  · exact fun e => Bool.false_ne_true (diff _ _ _ _ e false).symm

theorem three (ok : Carries n S F) (valid : Valid n S)
    (big : 3 ≤ (S.filter (fun i => !V i)).length) (a : Nat) (ha : a < 3*n) :
    ∃ x ∈ cube (3*n), ∃ y ∈ cube (3*n), ∃ z ∈ cube (3*n),
      Same (3*n) V x y ∧ Same (3*n) V x z ∧ Three F a x y z := by
  have sub : Valid n (S.filter (fun i => !V i)) :=
    ⟨valid.1.filter _,fun a h => valid.2 a (List.mem_filter.mp h).1⟩
  exact three_from ok a ha (two_other sub big (a/3))

end DeltaThree
