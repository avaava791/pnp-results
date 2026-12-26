import Slice.SeedGuard

/-!
Linear representatives of a quotient of binary subspaces. Extend a list
of representatives by a vector outside the current sum. The dimension
calculation uses the finite-fiber count for the map to cosets.
-/
namespace Slice.Section
open Slice.Block Slice.TagScore Slice.SeedGuard

variable {m d : Nat} {P Q : Word m → Prop}

def extendBy (u : Word d → Word m) (z : Word m) : Word (d+1) → Word m
  | .cons false x => u x
  | .cons true x => xorWord z (u x)

theorem linear_extension {u : Word d → Word m} (hu : Lin u) (z : Word m) :
    Lin (extendBy u z) := by
  constructor
  · exact hu.z
  · intro x y
    cases x with
    | cons a x =>
      cases y with
      | cons b y =>
        cases a <;> cases b <;> simp only [xorWord,Bool.false_xor,
          Bool.xor_false,Bool.xor_self,extendBy,hu.add]
        · rw [← assoc,comm z (u x),assoc]
        · rw [assoc]
        · rw [shuffle,selfAdd,zeroAdd]

theorem transversal_rank (hp : Sub P) {u : Word d → Word m} (hu : Lin u)
    (ind : ∀ x, P (u x) → x = zero d) :
    dimS (grow P u) = dimS P + d := by
  have h0 : (fun x => P (u x)) = (fun x => zero d = x) := by
    funext x
    apply propext
    refine ⟨fun hx => (ind x hx).symm,?_⟩
    intro he
    rw [← he,hu.z]
    exact hp.z
  have h1 : sizeOfSet (fun x => P (u x)) = 1 := by rw [h0]; exact singleton _
  have h := grow_count hp hu
  rw [h1,Nat.mul_one,(dimS_spec (sub_grow hp hu)).2,(dimS_spec hp).2,
    ← Nat.pow_add] at h
  simpa only [Nat.log2_two_pow] using congrArg Nat.log2 h

theorem grow_contained (hq : Sub Q) (inc : ∀ x, P x → Q x) {u : Word d → Word m}
    (inside : ∀ x, Q (u x)) :
    ∀ y, grow P u y → Q y := by
  rintro y ⟨x,hx⟩
  exact (sub_translate hq (inside x) y).mp (inc _ hx)

/-- Any desired number of independent vectors modulo P, up to the
    codimension of P inside Q. -/
theorem partial_section (hp : Sub P) (hq : Sub Q)
    (d : Nat) (bound : d + dimS P ≤ dimS Q) :
    ∃ u : Word d → Word m, Lin u ∧ (∀ x, Q (u x)) ∧
      (∀ x, P (u x) → x = zero d) := by
  induction d with
  | zero =>
    refine ⟨fun _ => zero m,⟨rfl,fun _ _ => (selfAdd _).symm⟩,fun _ => hq.z,?_⟩
    intro x _
    cases x
    rfl
  | succ d ih =>
    obtain ⟨u,hu,inside,ind⟩ := ih (by omega)
    have hspan := transversal_rank hp hu ind
    have fresh : ∃ z, Q z ∧ ¬grow P u z := by
      apply Classical.byContradiction
      intro neg
      have him : ∀ z, Q z → grow P u z :=
        fun z hz => Classical.byContradiction fun h => neg ⟨z,hz,h⟩
      have := dim_subset hq (sub_grow hp hu) him
      omega
    obtain ⟨z,hz,out⟩ := fresh
    refine ⟨extendBy u z,linear_extension hu z,?_,?_⟩
    · intro x
      cases x with
      | cons a x =>
        cases a
        · exact inside x
        · exact hq.add hz (inside x)
    · intro x hx
      cases x with
      | cons a x =>
        cases a
        · exact congrArg (Word.cons false) (ind x hx)
        · exact (out ⟨x,hx⟩).elim

theorem quotient (hp : Sub P) (hq : Sub Q) (inc : ∀ x, P x → Q x) :
    ∃ (r : Nat) (u : Word r → Word m), Lin u ∧ r + dimS P = dimS Q ∧
      (∀ x, P (u x) → x = zero r) ∧ (∀ x, Q (u x)) ∧
      ∀ y, Q y → ∃ x, P (xorWord y (u x)) := by
  let r := dimS Q - dimS P
  have size : r + dimS P = dimS Q := Nat.sub_add_cancel (dim_subset hp hq inc)
  obtain ⟨u,hu,inside,ind⟩ := partial_section hp hq r (Nat.le_of_eq size)
  have eq : dimS (grow P u) = dimS Q := by
    rw [transversal_rank hp hu ind,Nat.add_comm,size]
  exact ⟨r,u,hu,size,ind,inside,
    same_space (sub_grow hp hu) hq (grow_contained hq inc inside) eq⟩

theorem complement (hp : Sub P) :
    ∃ (r : Nat) (u : Word r → Word m), Lin u ∧ r + dimS P = m ∧
      (∀ x, P (u x) → x = zero r) ∧ ∀ y, ∃ x, P (xorWord y (u x)) := by
  obtain ⟨r,u,hu,size,ind,_,cover⟩ := quotient hp (all_sub m) (fun _ _ => trivial)
  rw [all_dim] at size
  exact ⟨r,u,hu,size,ind,fun y => cover y trivial⟩

theorem basis (hp : Sub P) :
    ∃ (r : Nat) (u : Word r → Word m), Lin u ∧ r = dimS P ∧
      (∀ x, u x = zero m → x = zero r) ∧ (∀ y, P y ↔ ∃ x, y = u x) := by
  let Z := fun x => zero m = x
  have hz : Sub Z := ⟨rfl,by rintro _ _ rfl rfl; exact (selfAdd _).symm⟩
  have dimz : dimS Z = 0 := by
    have hs : sizeOfSet Z = 1 := singleton _
    rw [dimS,hs]
    rfl
  obtain ⟨r,u,hu,size,ind,inside,cover⟩ :=
    quotient hz hp (by rintro _ rfl; exact hp.z)
  rw [dimz,Nat.add_zero] at size
  refine ⟨r,u,hu,size,fun x hx => ind x hx.symm,?_⟩
  intro y
  constructor
  · intro hy
    obtain ⟨x,hx⟩ := cover y hy
    exact ⟨x,(xor_zero _ _).mp (Eq.symm hx)⟩
  · rintro ⟨x,rfl⟩
    exact inside x

end Slice.Section

