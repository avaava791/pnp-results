import DeltaQuadSpec

/- Follow the computation until a nonempty parity is duplicated
   or controls a nonlinear merge. No quotient circuit is assumed. -/
namespace DeltaQuad.Forest
open List HalfFamily Cone DeltaBase DeltaRecipe DeltaDerivative

abbrev Node := (Bits → Bool) × List Nat
def leaves (ts : List Node) := ts.flatMap Prod.snd
def Signed (N : Nat) (u : Node) :=
  ∃ c : Bool, ∀ x ∈ cube N, u.1 x = (parity u.2 x ^^ c)

structure Clean (N : Nat) (ts : List Node) : Prop where
  nd : (leaves ts).Nodup
  inside : ∀ i ∈ leaves ts, i < N
  ok : ∀ u ∈ ts, Signed N u

variable {N H b : Nat} {u v : Node} {ts us : List Node} {i j : Nat} {x : Bits}
  {L : List Nat} {F f : Bits → Bool}

@[simp] theorem cons (u : Node) (ts : List Node) :
    leaves (u::ts) = u.2 ++ leaves ts := by simp [leaves]

theorem member (hu : u ∈ ts) (hi : i ∈ u.2) : i ∈ leaves ts :=
  mem_flatMap.mpr ⟨u,hu,hi⟩

theorem Clean.perm (h : Clean N ts) (p : ts.Perm us) : Clean N us :=
  ⟨(p.flatMap_right Prod.snd).nodup_iff.mp h.nd,
    fun _ m => h.inside _ ((p.flatMap_right Prod.snd).mem_iff.mpr m),
    fun _ k => h.ok _ (p.mem_iff.mpr k)⟩

theorem Clean.tail (h : Clean N (u::ts)) : Clean N ts :=
  ⟨(nodup_append.mp (by rw [← cons];exact h.nd : (u.2 ++ leaves ts).Nodup)).2.1,
    fun i m => h.inside _ (by rw [cons];exact mem_append_right _ m),
    fun v k => h.ok _ (mem_cons_of_mem _ k)⟩

theorem Clean.head (h : Clean N (u::ts)) :
    u.2.Nodup ∧ (∀ i ∈ u.2, i < N) ∧ ∀ i ∈ u.2, i ∉ leaves ts := by
  have a := h.nd
  rw [cons,nodup_append] at a
  exact ⟨a.1,fun _ m => h.inside _ (member mem_cons_self m),
    fun _ m n => a.2.2 _ m _ n rfl⟩

theorem flip_cube (hx : x ∈ cube N) (i : Nat) : flip x i ∈ cube N :=
  (cube_mem _ _).mpr ((flip_length _ _).trans ((cube_mem _ _).mp hx))

theorem outside (h : i ∉ L) : parity L (flip x i) = parity L x := by
  induction L with
  | nil => rfl
  | cons a l ih =>
    simp only [mem_cons,not_or] at h
    rw [parity,parity,flip_other _ _ _ h.1,ih h.2]

theorem toggle (hx : x ∈ cube N) (hi : i < N) (nd : L.Nodup) (h : i ∈ L) :
    parity L (flip x i) = !parity L x := by
  induction L with
  | nil => contradiction
  | cons a l ih =>
    obtain ⟨d,n⟩ := nodup_cons.mp nd
    rw [parity,parity]
    rcases mem_cons.mp h with rfl|m
    · rw [flip_get _ _ (by rw [(cube_mem _ _).mp hx];exact hi),outside d,Bool.not_xor]
    · have ne : i ≠ a := by intro e;subst i;contradiction
      rw [flip_other _ _ _ ne,ih n m,Bool.xor_not]

theorem cat (X Y : List Nat) (x : Bits) :
    parity (X++Y) x = (parity X x ^^ parity Y x) := by
  induction X with
  | nil => simp [parity]
  | cons a l ih => rw [cons_append,parity,parity,ih,Bool.xor_assoc]

theorem stays (X : List Nat) (a : Bool) (i j : Nat) (hx : x ∈ cube N) :
    twist X a i j x ∈ cube N := by
  unfold twist
  split
  · exact flip_cube (flip_cube hx _) _
  · exact hx

theorem pinned (h : Clean N (u::ts)) (hi : i ∈ u.2) (hj : j ∉ u.2)
    (a : Bool) (hx : x ∈ cube N) : parity u.2 (twist u.2 a i j x) = a := by
  unfold twist
  split
  · rw [outside hj,toggle hx (h.head.2.1 _ hi) h.head.1 hi]
    revert ‹(parity u.2 x ^^ a) = true›
    cases parity u.2 x <;> cases a <;> decide
  · revert ‹¬(parity u.2 x ^^ a) = true›
    cases parity u.2 x <;> cases a <;> decide

theorem twins (s : Steps F b ((u::ts).map Prod.fst)) (h : Clean N (u::ts))
    (eq : ∀ x ∈ cube N, F x = f x) (hi : i ∈ u.2) (hj : j ∈ u.2)
    (hx : x ∈ cube N) : diff f i x = diff f j x := by
  rw [diff,diff,← eq _ (flip_cube hx i),← eq _ (flip_cube hx j)]
  apply congrArg (fun z => f x ^^ z)
  apply s.based
  intro g m
  obtain ⟨r,hr,rfl⟩ := mem_map.mp m
  obtain ⟨c,k⟩ := h.ok _ hr
  rw [k _ (flip_cube hx i),k _ (flip_cube hx j)]
  rcases mem_cons.mp hr with e|l
  · subst r
    rw [toggle hx (h.head.2.1 _ hi) h.head.1 hi,toggle hx (h.head.2.1 _ hj) h.head.1 hj]
  · rw [outside (fun p => h.head.2.2 _ hi (member l p)),
        outside (fun p => h.head.2.2 _ hj (member l p))]

end DeltaQuad.Forest
