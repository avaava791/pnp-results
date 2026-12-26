import DeltaQuadSpec
import DeltaQuadDecoder

/- For two adjacent variables, the simultaneous difference uses precisely
   the symmetric difference of their affine supports. One whole class
   of equal differences is available inside this symmetric difference. -/
namespace DeltaQuad
open List HalfFamily Cone DeltaCone DeltaDerivative TailMin

variable {N H d i j k : Nat} {f : Bits → Bool} {A B X : List Nat} {a b : Bool}

private theorem flip_mem {x : Bits} (hx : x ∈ cube N) (k : Nat) :
    Cone.flip x k ∈ cube N :=
  (cube_mem _ _).mpr ((flip_length x k).trans ((cube_mem _ _).mp hx))

private theorem parity_switch {x : Bits} (hk : k < x.length) (na : A.Nodup) :
    parity A (Cone.flip x k) = (parity A x ^^ decide (k ∈ A)) := by
  induction A with
  | nil => simp [parity]
  | cons i A ih =>
    obtain ⟨out,nd⟩ := nodup_cons.mp na
    by_cases e : k = i
    · subst i
      simp [parity,flip_get x k hk,ih nd,out]
    · simp [parity,flip_other x k i e,ih nd,e]

private theorem entry {x : Bits} (hx : x ∈ cube N) (hk : k < N) (na : A.Nodup)
    (ha : ∀ y ∈ cube N, diff f i y = (parity A y ^^ a)) :
    diff (diff f i) k x = decide (k ∈ A) := by
  have bound : k < x.length := by rw [(cube_mem _ _).mp hx];exact hk
  rw [diff,ha x hx,ha _ (flip_mem hx k),parity_switch bound na]
  cases parity A x <;> cases a <;> cases decide (k ∈ A) <;> rfl

private theorem commute (f : Bits → Bool) (i j : Nat) (x : Bits) :
    diff (diff f i) j x = diff (diff f j) i x := by
  by_cases e : i = j
  · rw [e]
  have same : Cone.flip (Cone.flip x i) j = Cone.flip (Cone.flip x j) i := by
    unfold Cone.flip
    rw [getElem?_set_ne e,getElem?_set_ne (Ne.symm e),List.set_comm _ _ e]
  unfold diff
  rw [same,Bool.xor_assoc,Bool.xor_assoc,Bool.xor_left_comm (f (Cone.flip x i))]

/-- The k-th entry of row j is the j-th entry of row i if rows i and k agree. -/
private theorem reflect_entry (hk : k < N) (hj : j < N)
    (same : ∀ x ∈ cube N, diff f i x = diff f k x)
    (na : A.Nodup) (ha : ∀ x ∈ cube N, diff f i x = (parity A x ^^ a))
    (nb : B.Nodup) (hb : ∀ x ∈ cube N, diff f j x = (parity B x ^^ b)) :
    k ∈ B ↔ j ∈ A := by
  let x := replicate N false
  have hx : x ∈ cube N := (cube_mem _ _).mpr (length_replicate ..)
  have e : decide (k ∈ B) = decide (j ∈ A) := by
    rw [← entry hx hk nb hb,commute,← entry hx hj na ha]
    change (diff f k x ^^ diff f k (Cone.flip x j)) = (diff f i x ^^ diff f i (Cone.flip x j))
    rw [← same x hx,← same _ (flip_mem hx j)]
  simpa using Bool.eq_iff_iff.mp e

private theorem p_append (A B : List Nat) (x : Bits) :
    parity (A ++ B) x = (parity A x ^^ parity B x) := by
  induction A with
  | nil => simp [parity]
  | cons i A ih => rw [cons_append,parity,parity,ih,Bool.xor_assoc]

private theorem p_perm (p : A.Perm B) (x : Bits) : parity A x = parity B x := by
  induction p with
  | nil => rfl
  | cons _ _ ih => rw [parity,parity,ih]
  | swap => rw [parity,parity,parity,parity,Bool.xor_left_comm]
  | trans _ _ ih kg => exact ih.trans kg

private theorem rearrange (na : A.Nodup) (nb : B.Nodup) (e : ∀ k, k ∈ A ↔ k ∈ B) :
    A.Perm B := by
  apply perm_iff_count.mpr
  intro k
  rw [na.count,nb.count]
  simp [e k]

private def missing (A B : List Nat) := A.filter (fun k => !decide (k ∈ B))

private theorem omitted : k ∈ missing A B ↔ k ∈ A ∧ k ∉ B := by
  simp [missing]

private theorem combine_set (na : A.Nodup) (nb : B.Nodup)
    (ha : ∀ k ∈ A, k < N) (hb : ∀ k ∈ B, k < N) :
    A.length + (missing B A).length ≤ N := by
  have nd : (A ++ missing B A).Nodup := by
    apply nodup_append.mpr
    exact ⟨na,nb.sublist filter_sublist,fun i hi _ h e => (omitted.mp h).2 (e ▸ hi)⟩
  rw [← length_append,← length_range (n := N)]
  apply nd.length_le_of_subset
  intro k hk
  apply mem_range.mpr
  rcases mem_append.mp hk with h|h
  · exact ha k h
  · exact hb k (omitted.mp h).1

private theorem cancel_common (na : A.Nodup) (nb : B.Nodup) (x : Bits) :
    parity (missing A B ++ missing B A) x = (parity A x ^^ parity B x) := by
  let I (P Q : List Nat) := P.filter fun k => decide (k ∈ Q)
  have cut (P Q : List Nat) : parity P x = (parity (I P Q) x ^^ parity (missing P Q) x) :=
    (p_perm (filter_append_perm (fun k => decide (k ∈ Q)) P) x).symm.trans (p_append _ _ x)
  have perm : (I A B).Perm (I B A) := by
    apply rearrange (na.sublist filter_sublist) (nb.sublist filter_sublist)
    intro k
    simp [and_comm]
  rw [p_append,cut A B,cut B A,p_perm perm x]
  cases parity (I B A) x <;> cases parity (missing A B) x <;> cases parity (missing B A) x <;> rfl

/-- List Z is the part of the symmetric difference outside X.
    Both its length and its parity matter to the decoder. -/
private theorem partition_support (na : A.Nodup) (nb : B.Nodup)
    (ha : ∀ k ∈ A, k < N) (hb : ∀ k ∈ B, k < N)
    (nx : X.Nodup) (inside : ∀ k ∈ X, k ∈ B ∧ k ∉ A)
    (ja : j ∈ A) (jb : j ∉ B) :
    ∃ Z : List Nat, Z ≠ [] ∧ X.length + Z.length + A.length + B.length ≤ 2*N ∧
      ∀ x, parity (X ++ Z) x = (parity A x ^^ parity B x) := by
  let U := missing A B ++ missing B A
  have nd : U.Nodup := by
    apply nodup_append.mpr
    exact ⟨na.sublist filter_sublist,nb.sublist filter_sublist,
      fun i hi _ h e => (omitted.mp h).2 (e ▸ (omitted.mp hi).1)⟩
  have sub : X ⊆ U := fun k hk => mem_append.mpr (.inr (omitted.mpr (inside k hk)))
  let Z := missing U X
  have zd : (X ++ Z).Nodup := by
    apply nodup_append.mpr
    exact ⟨nx,nd.sublist filter_sublist,fun i hi _ h e => (omitted.mp h).2 (e ▸ hi)⟩
  have e : (X ++ Z).Perm U := by
    apply rearrange zd nd
    intro k
    rw [mem_append,show Z = missing U X from rfl,omitted]
    by_cases h : k ∈ X
    · simp [h,sub h]
    · simp [h]
  have jz : j ∈ Z := omitted.mpr
    ⟨mem_append.mpr (.inl (omitted.mpr ⟨ja,jb⟩)),fun h => jb (inside _ h).1⟩
  refine ⟨Z,fun h => by rw [h] at jz; contradiction,?_,
    fun x => (p_perm e x).trans (cancel_common na nb x)⟩
  have sum := e.length_eq
  rw [length_append,show U = _ ++ _ from rfl,length_append] at sum
  have l := combine_set na nb ha hb
  have r := combine_set nb na hb ha
  omega

/-- The constant includes the correction from evaluating the second row
    after the first flip, even though the linear supports simply cancel. -/
private theorem simultaneous (hi : i < N)
    (ha : ∀ x ∈ cube N, diff f i x = (parity A x ^^ a))
    (nb : B.Nodup) (hb : ∀ x ∈ cube N, diff f j x = (parity B x ^^ b))
    (p : ∀ x, parity X x = (parity A x ^^ parity B x)) :
    ∃ r : Bool, ∀ x ∈ cube N,
      (parity X x ^^ r) = (f x ^^ f (Cone.flip (Cone.flip x i) j)) := by
  refine ⟨a ^^ (decide (i ∈ B) ^^ b),fun x hx => ?_⟩
  have e : (diff f i x ^^ diff f j (Cone.flip x i)) =
      (f x ^^ f (Cone.flip (Cone.flip x i) j)) := by
    unfold diff
    rw [Bool.xor_assoc,← Bool.xor_assoc (f (Cone.flip x i)),Bool.xor_self,Bool.false_xor]
  have ix : i < x.length := by rw [(cube_mem _ _).mp hx];exact hi
  rw [← e,ha x hx,hb _ (flip_mem hx i),parity_switch ix nb,p]
  simp only [Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm]

/-- This bound uses one gate to combine the two parity totals and
    one final gate to combine with the message. -/
theorem algebra_sharp (hard : Hard N H d f) (essential : Essential N f)
    (quad : Quadratic N f) (hn : 2 ≤ N) (pos : 0 < H) (gain : Gain N H f) :
    3*d ≤ 2*N+2 := by
  by_cases small : d ≤ 2
  · omega
  obtain ⟨X,b,nx,non,rangeX,rows,enc⟩ := gain
  obtain ⟨i,ix⟩ := exists_mem_of_ne_nil X non
  have hi := rangeX i ix
  obtain ⟨A,u,na,ia,rangeA,ha⟩ := quad i hi
  have costA := affine hard pos hi essential A u ha
  have nonA : A ≠ [] := by
    intro h
    rw [h,length_nil] at costA
    omega
  obtain ⟨j,ja⟩ := exists_mem_of_ne_nil A nonA
  have hj := rangeA j ja
  obtain ⟨B,v,nb,jb,rangeB,hb⟩ := quad j hj
  have costB := affine hard pos hj essential B v hb
  have inside (k) (hk : k ∈ X) : k ∈ B ∧ k ∉ A := by
    have eq := rows i ix k hk
    exact ⟨(reflect_entry (rangeX k hk) hj eq na ha nb hb).mpr ja,
      fun h => ia ((reflect_entry (rangeX k hk) hi eq na ha na ha).mp h)⟩
  obtain ⟨Z,nz,budget,p⟩ := partition_support na nb rangeA rangeB nx inside ja jb
  obtain ⟨E,cheap,c,ok⟩ := enc i ix j hj (fun h => (inside j h).2 ja)
  obtain ⟨r,h⟩ := simultaneous hi ha nb hb p
  have cost : d ≤ X.length + Z.length := by
    apply decode_sharp (b:=b) (c:=c) (r:=r) hard cheap non nz
    intro x hx
    rw [ok x hx,twist]
    cases e : parity X x ^^ b with
    | false => simp
    | true =>
      rw [ite_eq_left rfl,Bool.true_and,h x hx,Bool.xor_left_comm,Bool.xor_self,Bool.xor_false]
  omega

theorem algebra (hard : Hard N H d f) (essential : Essential N f)
    (quad : Quadratic N f) (hn : 2 ≤ N) (pos : 0 < H) (dense : 2*N+3 < 3*d)
    (gain : Gain N H f) : False := by
  have h := algebra_sharp hard essential quad hn pos gain
  omega

end DeltaQuad
