import TailMin
import JointGain

/- Two distinct outputs f and its complement. An ordinary Boolean
   gate can complement its output by changing its truth table. A
   gate-free wire, by contrast, cannot do this unconditionally. -/
namespace PairFlip
open List HalfFamily Cone Cut TailMin JointGain Ports

def neg (f : Bits → Bool) (x : Bits) := !(f x)
def pair (f : Bits → Bool) : Bool → Bits → Bool
  | false => f
  | true => neg f

def inv (w : Wire) : Circuit :=
  ⟨[⟨fun b _ => !b,w,w⟩],.gate 0⟩

theorem mirror (D : Circuit) :
    ∃ D' : Circuit, D'.gates.length ≤ max 1 D.gates.length ∧
      ∀ x m, eval D' x m = !(eval D x m) := by
  obtain ⟨gs,w⟩ := D
  induction gs generalizing w with
  | nil => exact ⟨inv w,Nat.le_refl 1,fun _ _ => rfl⟩
  | cons g gs ih =>
    have l : 1 ≤ max 1 (g::gs).length := Nat.le_max_left _ _
    cases w with
    | gate i =>
      cases i with
      | zero =>
        exact ⟨⟨⟨fun a b => !(g.op a b),g.left,g.right⟩ :: gs,.gate 0⟩,
          Nat.le_max_right _ _,fun _ _ => rfl⟩
      | succ j =>
        obtain ⟨C,c,v⟩ := ih (.gate j)
        exact ⟨C,Nat.le_trans c (Nat.max_le.mpr ⟨l,Nat.le_trans (Nat.le_succ gs.length) (Nat.le_max_right _ _)⟩),v⟩
    | input i => exact ⟨inv (.input i),l,fun _ _ => rfl⟩
    | fixed a => exact ⟨inv (.fixed a),l,fun _ _ => rfl⟩
    | message i => exact ⟨inv (.message i),l,fun _ _ => rfl⟩

variable {n a b t h : Nat} {f : Bits → Bool}

theorem solo_neg (pos : 0 < solo n f) (other : 0 < solo n (neg f)) :
    solo n (neg f) = solo n f := by
  obtain ⟨C,c,v⟩ := solo_optimal n f
  obtain ⟨K,k,l⟩ := mirror C
  have x1 : solo n (neg f) ≤ K.gates.length :=
    solo_le (fun x hx => (l x []).trans (congrArg Bool.not (v x hx)))
  obtain ⟨D,d,w⟩ := solo_optimal n (neg f)
  obtain ⟨J,j,r⟩ := mirror D
  have x2 : solo n f ≤ J.gates.length :=
    solo_le (D:=J) (fun x hx => by rw [r,w x hx,neg,Bool.not_not])
  omega

theorem neg_pos (big : 1 < solo n f) : 0 < solo n (neg f) := by
  obtain ⟨D,d,w⟩ := solo_optimal n (neg f)
  obtain ⟨J,j,r⟩ := mirror D
  have x2 : solo n f ≤ J.gates.length :=
    solo_le (D:=J) (fun x hx => by rw [r,w x hx,neg,Bool.not_not])
  omega

theorem port_only {D E : Circuit} (pos : 0 < solo n f) (empty : D.gates.length = 0)
    (ok : ∀ x ∈ cube n, eval D x [eval E x []] = f x) :
    ∀ x ∈ cube n, eval E x [] = f x := by
  obtain ⟨gs,w⟩ := D
  have no : gs = [] := length_eq_zero_iff.mp empty
  subst gs
  by_cases is : w = .message 0
  · subst w
    exact ok
  have cheap : solo n f ≤ 0 := by
    apply solo_le (D:=⟨[],w⟩)
    intro x hx
    rw [← ok x hx]
    cases w with
    | message i => cases i with
      | zero => contradiction
      | succ _ => rfl
    | _ => rfl
  omega

theorem direct {D E : Circuit} (ok : ∀ x ∈ cube n, eval D x [eval E x []] = f x) :
    solo n f ≤ E.gates.length + D.gates.length := by
  let u := fun x => eval E x []
  have eu : solo n u ≤ E.gates.length := solo_le (fun _ _ => rfl)
  have du : fee n u f ≤ D.gates.length := iff_le.mp ⟨D,Nat.le_refl _,ok⟩
  exact Nat.le_trans (lower n u f) (Nat.add_le_add eu du)

theorem extract (cut : WithCap [false,true] n (pair f) 1 h t) :
    ∃ E D J : Circuit, E.gates.length ≤ h ∧
      E.gates.length + D.gates.length + J.gates.length ≤ t ∧
      (∀ x ∈ cube n, eval D x [eval E x []] = f x) ∧
      ∀ x ∈ cube n, eval J x [eval E x []] = neg f x := by
  obtain ⟨P,w,e,c,ok⟩ := cut
  let gs := fun i => (P.localD i).gates.length
  have cap : Front.Can [false,true] n (pair f) 1 gs P.gates.length :=
    ⟨P,w,Nat.le_refl _,fun _ _ => Nat.le_refl _,ok⟩
  obtain ⟨E,l,each⟩ := Front.one_bank cap
  obtain ⟨D,d,r⟩ := each false (by simp)
  obtain ⟨J,j,u⟩ := each true (by simp)
  simp [cost] at c
  unfold gs at d j
  exact ⟨E,D,J,by omega,by omega,r,u⟩

theorem build {E D J : Circuit} (l : E.gates.length ≤ h)
    (c : E.gates.length + D.gates.length + J.gates.length ≤ t)
    (r : ∀ x ∈ cube n, eval D x [eval E x []] = f x)
    (u : ∀ x ∈ cube n, eval J x [eval E x []] = neg f x) :
    WithCap [false,true] n (pair f) 1 h t := by
  let P : Plan Bool := ⟨E.gates,[E.out],fun i => if i then J else D⟩
  refine ⟨P,Nat.le_refl _,l,by simpa [cost,P,Nat.add_assoc] using c,?_⟩
  intro x hx i _
  cases i
  · exact r x hx
  · exact u x hx

theorem full (pos : 0 < solo n f) (other : 0 < solo n (neg f)) (high : solo n f ≤ h) :
    WithCap [false,true] n (pair f) 1 h t ↔ solo n f + 1 ≤ t := by
  constructor
  · intro cut
    obtain ⟨E,D,J,_,l,r,u⟩ := extract cut
    have a := direct r
    have b := direct u
    have c := solo_neg pos other
    by_cases z : D.gates.length = 0 ∧ J.gates.length = 0
    · let x := replicate n true
      have hx : x ∈ cube n := (cube_mem _ _).mpr (length_replicate ..)
      have eq := (port_only pos z.1 r x hx).symm.trans (port_only other z.2 u x hx)
      unfold neg at eq
      cases e : f x <;> simp_all
    · omega
  · intro le
    obtain ⟨E,l,v⟩ := solo_optimal n f
    exact build (E:=E) (D:=⟨[],.message 0⟩) (J:=inv (.message 0)) (by omega)
      (show E.gates.length + 0 + 1 ≤ t by omega) v
      (fun x hx => congrArg Bool.not (v x hx))

theorem below (pos : 0 < solo n f) (other : 0 < solo n (neg f)) (low : h < solo n f) :
    WithCap [false,true] n (pair f) 1 h t ↔
      ∃ a b, a ≤ h ∧ a + 2*b ≤ t ∧ One n f b a := by
  constructor
  · intro cut
    obtain ⟨E,D,J,e,l,r,u⟩ := extract cut
    by_cases comp : D.gates.length ≤ J.gates.length
    · exact ⟨_,_,e,by omega, E,D,Nat.le_refl _,Nat.le_refl _,r⟩
    · have a := direct u
      have b := solo_neg pos other
      obtain ⟨K,k,v⟩ := mirror J
      have good : ∀ x ∈ cube n, eval K x [eval E x []] = f x :=
        fun x hx => by rw [v,u x hx,neg,Bool.not_not]
      exact ⟨E.gates.length,J.gates.length,e,by omega,E,K,Nat.le_refl _,by omega,good⟩
  · rintro ⟨a,b,cap,le,E,D,e,d,r⟩
    have l := direct r
    obtain ⟨J,j,v⟩ := mirror D
    exact build (E:=E) (D:=D) (J:=J) (by omega) (by omega) r
      (fun x hx => (v _ _).trans (congrArg Bool.not (r x hx)))

end PairFlip
