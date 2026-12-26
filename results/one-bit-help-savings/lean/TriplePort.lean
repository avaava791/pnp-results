import TripleTouch
import SmallMixed

/- Count only the raw coordinates on which the private circuit actually
   depends with the incoming bit fixed. The bit itself also consumes one
   source whenever the private circuit is smaller than the target. -/
namespace TriplePort
open List HalfFamily Cone SmallFace Rows TripleTouch TripleMix TailMin TailTable
variable {n i j k : Nat} {A B C S : List Nat} {D E : Circuit} {f : Bits → Bool}

def data (E : Circuit) (x : Bits) := eval E x []
def out (D : Circuit) (x : Bits) := eval (change expose D) x []

theorem unpack (D : Circuit) (b : Bool) (x : Bits) : out D (b::x) = eval D x [b] :=
  expose_ok D x b

theorem up {x : Bits} (hx : x ∈ cube n) (b : Bool) : b::x ∈ cube (n+1) := by
  simpa only [cube_mem,length_cons,Nat.succ.injEq] using hx

theorem port (ok : Realizes n f D E) (sm : D.gates.length < solo n f) :
    ∃ x ∈ cube n, eval D x [true] ≠ eval D x [false] := by
  apply Classical.byContradiction
  intro none
  have l : solo n f ≤ D.gates.length := by
    apply solo_le (D:=D)
    intro x hx
    have e : eval D x [true] = eval D x [false] :=
      Classical.byContradiction fun w => none ⟨x,hx,w⟩
    have t : eval D x [] = eval D x [false] := by
      have r := TailTable.change_ok (fun w => w) D x [] x [false] (by
        intro s w
        cases w with
        | message j => cases j <;> rfl
        | _ => rfl)
      have a : change (fun w => w) D = D := by
        obtain ⟨gs,y⟩ := D
        simp [change]
      rwa [a] at r
    rw [t,← ok x hx]
    cases eval E x [] <;> simp [e]
  omega

def more (S : List Nat) := 0 :: S.map Nat.succ

theorem more_nd (nd : S.Nodup) : (more S).Nodup := by
  simp only [more,nodup_cons]
  exact ⟨by simp,nd.map Nat.succ (fun _ _ ne eq => ne (Nat.succ.inj eq))⟩

theorem exposed (ok : Realizes n f D E) (sm : D.gates.length < solo n f) (all : All n D S) :
    ∀ i ∈ more S, ∃ y ∈ cube (n+1), out D (flip y i) ≠ out D y := by
  intro i hi
  rcases mem_cons.mp hi with rfl|h
  · obtain ⟨x,hx,v⟩ := port ok sm
    refine ⟨_,up hx false,?_⟩
    change out D (true::x) ≠ out D (false::x)
    rw [unpack,unpack]; exact v
  · obtain ⟨j,hj,rfl⟩ := mem_map.mp h
    obtain ⟨x,hx,b,v⟩ := all _ hj
    refine ⟨_,up hx b,?_⟩
    change out D (b::flip x j) ≠ out D (b::x)
    rw [unpack,unpack]; exact v

theorem limit (ok : Realizes n f D E) (sm : D.gates.length < solo n f)
    (nd : S.Nodup) (all : All n D S) : S.length ≤ D.gates.length := by
  have v : ∀ i ∈ more S, Depends (change expose D) i := by
    intro i hi
    obtain ⟨y,_,w⟩ := exposed ok sm all _ hi
    exact ⟨y,[],w⟩
  have b := Cone.bound _ _ (more_nd nd) v
  simpa [length_eq,more] using b

theorem size (s : Shape n f A B C) : A.length + B.length + C.length ≤ solo n f := by
  obtain ⟨J,e,v⟩ := solo_optimal n f
  simpa only [length_append,e] using SmallMixed.obstruction s.nd s.live s.tri v

def Absent (n : Nat) (E : Circuit) (j : Nat) :=
  ∀ x ∈ cube n, data E (flip x j) = data E x

theorem bit_changes (ok : Realizes n f D E) (mi : ¬Touch n D i)
    (mj : Absent n E j) (cross : Mixed n f i j) {x : Bits} (hx : x ∈ cube n) :
    data E (flip x i) = !(data E x) := by
  have a : data E (flip x i) ≠ data E x := by
    intro eq
    have b := cross x hx
    unfold Edge at b
    have v (y : Bits) (hy : y ∈ cube n) : f y = eval D y [data E y] := (ok _ hy).symm
    rw [v x hx,v _ (flip_mem hx i),v _ (flip_mem hx j),v _ (flip_mem (flip_mem hx j) i),
      TripleTouch.off mi hx,TripleTouch.off mi (flip_mem hx j),commute x i j,
      mj _ (flip_mem hx i),mj _ hx,eq] at b
    simp at b
  revert a
  cases data E (flip x i) <;> cases data E x <;> decide

theorem side (ok : Realizes n f D E) (mi : ¬Touch n D i)
    (mj : Absent n E j) (cross : Mixed n f i j) {x : Bits} (hx : x ∈ cube n) :
    Edge (out D) (data E x :: x) 0 (j+1) := by
  have v (y : Bits) (hy : y ∈ cube n) : f y = eval D y [data E y] := (ok _ hy).symm
  have b := cross x hx
  unfold Edge at b
  rw [v x hx,v _ (flip_mem hx i),v _ (flip_mem hx j),v _ (flip_mem (flip_mem hx j) i),
    TripleTouch.off mi hx,TripleTouch.off mi (flip_mem hx j),
    bit_changes ok mi mj cross hx,bit_changes ok mi mj cross (flip_mem hx j),mj _ hx] at b
  change (out D (data E x::x) ^^ out D ((!data E x)::x)) ≠
    (out D (data E x::flip x j) ^^ out D ((!data E x)::flip x j))
  simpa only [unpack] using b

theorem cap_square (ok : Realizes n f D E) (mj : Absent n E j) (mk : Absent n E k)
    (cross : Mixed n f j k) {x : Bits} (hx : x ∈ cube n) :
    Edge (out D) (data E x :: x) (j+1) (k+1) := by
  have v (y : Bits) (hy : y ∈ cube n) : f y = eval D y [data E y] := (ok _ hy).symm
  have b := cross x hx
  unfold Edge at b
  rw [v x hx,v _ (flip_mem hx j),v _ (flip_mem hx k),v _ (flip_mem (flip_mem hx k) j),
    mj _ (flip_mem hx k),mj _ hx,mk _ hx] at b
  change (out D (data E x::x) ^^ out D (data E x::flip x j)) ≠
    (out D (data E x::flip x k) ^^ out D (data E x::flip (flip x k) j))
  simpa only [unpack] using b

theorem face (ok : Realizes n f D E) (mi : ¬Touch n D i)
    (mj : Absent n E j) (mk : Absent n E k)
    (ij : Mixed n f i j) (ik : Mixed n f i k) (jk : Mixed n f j k) :
    Face (n+1) (out D) 0 (j+1) (k+1) := by
  let x := CenterPlan.base n
  have hx : x ∈ cube n := by simp [x,cube_mem,CenterPlan.base]
  refine ⟨_,up hx (data E x),side ok mi mj ij hx,?_,side ok mi mk ik hx,?_,
    cap_square ok mj mk jk hx,?_⟩
  · have b := side ok mi mj ij (flip_mem hx k)
    rw [mk _ hx] at b
    exact b
  · have b := side ok mi mk ik (flip_mem hx j)
    rw [mj _ hx] at b
    exact b
  · have b := cap_square ok mj mk jk (flip_mem hx i)
    rw [bit_changes ok mi mj ij hx] at b
    let u := !data E x
    change (out D (u::flip x i) ^^ out D (u::flip (flip x i) j)) ≠
      (out D (u::flip (flip x i) k) ^^ out D (u::flip (flip (flip x i) k) j)) at b
    change (out D (u::x) ^^ out D (u::flip x j)) ≠
      (out D (u::flip x k) ^^ out D (u::flip (flip x k) j))
    simp only [unpack] at b ⊢
    rw [commute x j i,commute x k i,commute (flip x k) j i,
      TripleTouch.off mi hx,TripleTouch.off mi (flip_mem hx j),TripleTouch.off mi (flip_mem hx k),
      TripleTouch.off mi (flip_mem (flip_mem hx k) j)] at b
    exact b

end TriplePort
