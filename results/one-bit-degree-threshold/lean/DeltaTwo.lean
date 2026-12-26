import DeltaDescent

/- For the original target, two hidden multipliers give three
   distinguishable responses even when the coordinate being flipped
   belongs to one of those same blocks. -/
namespace DeltaTwo
open HalfFamily Cone DeltaSpec DeltaForm DeltaCore LiftMap LiftSpec DeltaDescent
open DeltaRank (word)
variable {n a i j r s : Nat} {V : Nat → Bool}

private def row (a i j r s : Nat) (b h l : Bool) (p : Nat) : Bool :=
  if p = 3*i then (if a = 3*i then h ^^ b else h) else
  if p = 3*i+r then (if a = 3*i then false else b) else
  if p = 3*j then l else decide (p = 3*i+s ∨ p = 3*j+r)

private theorem at_row (hi : i < n) (hj : j < n) (ij : i ≠ j)
    (hr : 1 ≤ r ∧ r ≤ 2) (hs : 1 ≤ s ∧ s ≤ 2) (rs : r ≠ s)
    (b h l : Bool) :
    target n (row a i j r s b h l) =
      ((if a = 3*i then h ^^ b else h) && ((if a = 3*i then false else (h && b)) ^^ l)) := by
  let x := row a i j r s b h l
  let u := if a = 3*i then h ^^ b else h
  let v := if a = 3*i then false else h && b
  have mul (t : Nat) (ti : t ≠ i) (tj : t ≠ j) : x (3*t) = false := by
    simp [x,row,show 3*t ≠ 3*i by omega,show 3*t ≠ 3*j by omega,show 3*t ≠ 3*i+r by omega,show 3*t ≠ 3*i+s by omega,
      show 3*t ≠ 3*j+r by omega]
  have left : DeltaForm.sum n r x = (v ^^ l) := by
    apply DeltaThree.two x r v l ij _ hi hj
    intro t
    by_cases d : t = i
    · subst t
      by_cases e : a = 3*i <;> simp [term,x,row,e,v,show r ≠ 0 by omega]
    by_cases e : t = j
    · subst t
      simp [term,x,row,d,show 3*j ≠ 3*i by omega,show 3*j ≠ 3*i+r by omega,show 3*j+r ≠ 3*i by omega,show r ≠ 0 by omega]
    simp [term,mul t d e,d,e]
  have right : DeltaForm.sum n s x = (u ^^ false) := by
    apply DeltaThree.two x s u false ij _ hi hj
    intro t
    by_cases d : t = i
    · subst t
      simp [term,x,row,u,show s ≠ 0 by omega,show 3*i+s ≠ 3*j by omega,Ne.symm rs]
    by_cases e : t = j
    · subst t
      have z : x (3*j+s) = false := by
        simp [x,row,show 3*j ≠ 3*i by omega,show 3*j+s ≠ 3*i by omega,show 3*j+s ≠ 3*i+r by omega,
          show s ≠ 0 by omega,Ne.symm rs]
      simp [term,z,d]
    simp [term,mul t d e,d,e]
  change target n x = (u && (v ^^ l))
  unfold target
  rcases show r = 1 ∧ s = 2 ∨ r = 2 ∧ s = 1 by omega with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    simp [left,right,Bool.and_comm]


private theorem inside_block (hi : i < n) (hj : j < n) (ij : i ≠ j)
    (hr : 1 ≤ r ∧ r ≤ 2) (hs : 1 ≤ s ∧ s ≤ 2) (rs : r ≠ s)
    (ha : a < 3*n) (loc : a = 3*i ∨ a = 3*i+r) (vi : V (3*i) = false) (vj : V (3*j) = false) :
    ∃ x ∈ cube (3*n), ∃ y ∈ cube (3*n), ∃ z ∈ cube (3*n),
      Same (3*n) V x y ∧ Same (3*n) V x z ∧ Three (Q n) a x y z := by
  let X := row a i j r s
  let w := fun h l => word (3*n) (X false h l)
  have same (h l u v : Bool) : Same (3*n) V (w h l) (w u v) := by
    intro p hp vp
    have pi : p ≠ 3*i := by intro e;subst p; rw [vi] at vp; contradiction
    have pj : p ≠ 3*j := by intro e;subst p; rw [vj] at vp; contradiction
    simp [w,word,hp,X,row,pi,pj]
  have tgl (h l : Bool) : flip (w h l) a = word (3*n) (X true h l) := by
    have len : (w h l).length = 3*n := by simp [w,word]
    apply LiftMap.bits_eq (n:=3*n) (by rw [flip_length,len]) (by simp [word])
    intro p hp
    by_cases e : a = p
    · subst p
      rw [flip_get _ _ (by omega)]
      change (!pack (word (3*n) (X false h l)) a) = pack (word (3*n) (X true h l)) a
      rw [get _ ha,get _ ha]
      rcases loc with e|e <;> subst a <;> simp [X,row,show r ≠ 0 by omega]
    · rw [flip_other _ _ _ e]
      rcases loc with ea|ea
      · subst a
        simp [w,word,hp,X,row,Ne.symm e]
      · subst a
        simp [w,word,hp,X,row,Ne.symm e,show r ≠ 0 by omega]
  have ans (h l : Bool) :
      response (Q n) a (w h l) =
      ((h && l), (if a = 3*i then !h else h) &&
        ((if a = 3*i then false else h) ^^ l)) := by
    rw [response,tgl]
    unfold w X
    rw [project,project,at_row hi hj ij hr hs rs,at_row hi hj ij hr hs rs]
    simp
  refine ⟨w false false,inside _ _,w true true,inside _ _,
    w (decide (a ≠ 3*i)) (decide (a = 3*i)),inside _ _,same _ _ _ _,same _ _ _ _,?_⟩
  simp only [Three,ans]
  by_cases e : a = 3*i <;> simp [e]


theorem three (big : 2 ≤ (miss (all n) V).length) (a : Nat) (ha : a < 3*n) :
    ∃ x ∈ cube (3*n), ∃ y ∈ cube (3*n), ∃ z ∈ cube (3*n),
      Same (3*n) V x y ∧ Same (3*n) V x z ∧ Three (Q n) a x y z := by
  have v := (DeltaCore.init n).1
  have valid : Valid n (miss (all n) V) :=
    ⟨v.1.filter _,fun i h => v.2 _ (List.mem_filter.mp h).1⟩
  obtain ⟨j,k,jk,hk,mj,mk⟩ := DeltaFloor.choose valid big
  have vj : V (3*j) = false := by simpa using (List.mem_filter.mp mj).2
  have vk : V (3*k) = false := by simpa using (List.mem_filter.mp mk).2
  obtain ⟨r,s,hr,hs,rs,loc⟩ :
      ∃ r s : Nat, (1 ≤ r ∧ r ≤ 2) ∧ (1 ≤ s ∧ s ≤ 2) ∧ r ≠ s ∧
      (a = 3*(a/3) ∨ a = 3*(a/3)+r) := by
    by_cases e : a = 3*(a/3)+2
    · exact ⟨2,1,by omega,by omega,by omega,by omega⟩
    · exact ⟨1,2,by omega,by omega,by omega,by omega⟩
  by_cases ej : a/3 = j
  · rw [ej] at loc
    exact inside_block (by omega) hk (by omega) hr hs rs ha loc vj vk
  by_cases ek : a/3 = k
  · rw [ek] at loc
    exact inside_block hk (by omega) (by omega) hr hs rs ha loc vk vj
  exact DeltaThree.three_from (DeltaCore.self n (all n)) a ha
    ⟨j,by omega,k,hk,ej,ek,by omega,mj,mk⟩

end DeltaTwo

