import DeltaQuadRate
import DeltaVisibleOpt

/- Upper degree certificates over F₂. Coordinates have degree one.
   XOR takes the maximum of its input bounds, AND takes their sum.
   Replacing a polynomial by a cube-equivalent function is allowed. -/
namespace DeltaDegree
open HalfFamily DeltaForm DeltaCore DeltaCone DeltaExpand MaxAffine
open TailMin (solo fee)

inductive AtMost (N : Nat) : Nat → (Bits → Bool) → Prop where
  | const (c : Bool) : AtMost N 0 (fun _ => c)
  | input (i : Nat) (hi : i < N) : AtMost N 1 (fun x => pack x i)
  | raise {d e f} (a : AtMost N d f) (h : d ≤ e) : AtMost N e f
  | add {d f g} (a : AtMost N d f) (b : AtMost N d g) :
      AtMost N d (fun x => f x ^^ g x)
  | product {d e f g} (a : AtMost N d f) (b : AtMost N e g) :
      AtMost N (d+e) (fun x => f x && g x)
  | agree {d f g} (a : AtMost N d f) (b : ∀ x ∈ cube N, f x = g x) : AtMost N d g

variable {n k N H : Nat} {w : Nat → Nat} {P : Bits → Bits}

theorem linear (path : Path n k w P) (i : Nat) (hi : i < n) :
    AtMost (n+k) 1 (fun x => pack (P x) i) := by
  induction path generalizing i with
  | done => exact .input i hi
  | @splitAt n k w P a ha wa next ih =>
    rw [show n+(k+1) = n+1+k by omega]
    by_cases e : i = a
    · refine .agree (.add (ih 0 (by omega)) (ih (i+1) (by omega))) ?_
      intro x _
      simp only [pack,LiftMap.look hi,ite_eq_left e]
    · refine .agree (ih (i+1) (by omega)) ?_
      intro x _
      simp only [pack,LiftMap.look hi,ite_eq_right e]

theorem factors (path : Path (3*n+2) k w P) (c : Nat) (hc : c ≤ 2) (a : Nat)
    (ha : a < 3*n+2) : AtMost (3*n+2+k) 2
      (fun x => sum n c (pack (P x)) ^^ pack (P x) a) := by
  have step (m : Nat) (hm : m ≤ n) : AtMost (3*n+2+k) 2 (fun x => sum m c (pack (P x))) := by
    induction m with
    | zero => exact .raise (.const false) (by omega)
    | succ m ih =>
      exact .add (ih (by omega)) (.product (linear path (3*m) (by omega))
        (linear path (3*m+c) (by omega)))
  exact .add (step n (by omega)) (.raise (linear path a ha) (by omega))

theorem product (path : Path (3*n+2) k w P) :
    AtMost (3*n+2+k) 4 (fun x => DeltaBias.fn n (P x)) :=
  .product (factors path 1 (by omega) (3*n) (by omega))
    (factors path 2 (by omega) (3*n+1) (by omega))

theorem witness (H : Nat) (room : 2 ≤ H) : ∃ N F v, Essential N F ∧
    AtMost N 4 F ∧ Hard N H v F ∧ DeltaVisibility.Requires N H v F ∧
    v ≤ H ∧ (H-v)*(H-v+18) ≤ 12*H := by
  obtain ⟨e,P,p,path,bd⟩ := DeltaBias.path_witness H room
  obtain ⟨ess,c,vis⟩ := DeltaBias.construction p path
  have deg := product path
  rw [show 3*e+2+(H-(4*e+1))=H+1-e by omega] at deg
  have eq := (DeltaBias.range p).2
  refine ⟨_,_,_,ess,deg,c,vis,by omega,?_⟩
  rw [show H-DeltaBias.required H e=DeltaBias.saving H e by omega]
  simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add] at bd ⊢
  omega

def Optimal (H d : Nat) :=
  (∃ N F, Essential N F ∧ AtMost N 4 F ∧ Hard N H d F) ∧
  ∀ N F, Essential N F → AtMost N 4 F → solo N F = H →
    ∃ E, solo N E < H ∧ fee N E F ≤ d

theorem unique {d d' : Nat} (a : Optimal H d) (b : Optimal H d') : d = d' := by
  obtain ⟨⟨N,F,full,q,h⟩,lo⟩ := a
  obtain ⟨⟨M,G,live,z,k⟩,up⟩ := b
  obtain ⟨E,c,u⟩ := up _ _ full q h.1
  obtain ⟨A,s,t⟩ := lo _ _ live z k.1
  exact Nat.le_antisymm (Nat.le_trans (h.2 E c) u) (Nat.le_trans (k.2 A s) t)

theorem bounds (H : Nat) (room : 2 ≤ H) :
    ∃ d, Optimal H d ∧ d ≤ rate H ∧ rate H ≤ H ∧ (H-d)*(H-d+18) ≤ 12*H := by
  let P := fun s => ∃ N F, Essential N F ∧ AtMost N 4 F ∧ Hard N H (H-s) F
  obtain ⟨N,F,v,full,q,hard,_,le,bd⟩ := witness H room
  have init : P (H-v) := by
    unfold P
    rw [show H-(H-v)=v by omega]
    exact ⟨_,_,full,q,hard⟩
  obtain ⟨s,⟨M,G,live,z,k⟩,best⟩ := DeltaProfile.first P _ init
  have m := best _ init
  obtain ⟨A,c,l⟩ := (LimitRate.minimax (H:=H) (by omega)).1 M G k.1
  have low := k.2 A c
  refine ⟨H-s,⟨⟨_,_,live,z,k⟩,?_⟩,by omega,(coefficients H (by omega)).2.2.1,
    Nat.le_trans (Nat.mul_le_mul (by omega) (by omega)) bd⟩
  intro n f ess deg size
  by_cases small : s=0
  · obtain ⟨E,p,r⟩ := (LimitRate.minimax (H:=H) (by omega)).1 n f size
    exact ⟨E,p,Nat.le_trans r (by rw [small,Nat.sub_zero];exact (coefficients H (by omega)).2.2.1)⟩
  apply Classical.byContradiction
  intro no
  have bad : P (s-1) := by
    refine ⟨n,f,ess,deg,size,?_⟩
    intro E cheap
    have lt : ¬ fee n E f ≤ H-s := fun w => no ⟨E,cheap,w⟩
    omega
  have := best _ bad
  omega

theorem modulus (j H : Nat) (room : 2 ≤ H) (large : 12*j^2 < H+18*j) :
    ∃ d, Optimal H d ∧ d ≤ H ∧ j*(H-d) < H := by
  obtain ⟨d,ok,low,le,bd⟩ := bounds H room
  refine ⟨d,ok,by omega,?_⟩
  apply Nat.lt_of_not_ge
  intro bad
  have h := Nat.mul_le_mul bad (Nat.add_le_add_right bad (18*j))
  have eq : j*(H-d)*(j*(H-d)+18*j) = j^2*((H-d)*(H-d+18)) := by
    rw [Nat.mul_comm 18 j,← Nat.mul_add,Nat.pow_two];ac_rfl
  rw [eq] at h
  have m := Nat.le_trans h (Nat.mul_le_mul_left _ bd)
  have t : j^2*(12*H) = H*(12*j^2) := by ac_rfl
  rw [t] at m
  exact Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_left large (by omega : 0 < H)) m

end DeltaDegree
