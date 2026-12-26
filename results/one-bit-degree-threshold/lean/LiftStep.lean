import LiftMap

/- Erase one coordinate at a time. Even if the encoder ignores one
   of the two XOR inputs, its *two* truth tables obtained by fixing
   that input must still be distinguishable by the same bit. -/
namespace LiftStep
open List HalfFamily Cone LiftSpec LiftMap ShrinkCore TailMin

variable {n H a : Nat} {W : Nat → Bool} {f : Bits → Bool}

private theorem collision : ∀ x y z : Bool, x = y ∨ x = z ∨ y = z := by decide +kernel

theorem preserve (ha : a < n) (rb : Robust n H f (parent a W)) (j : Nat) (hj : j < n+1) :
    ∃ x ∈ cube (n+1), ∃ y ∈ cube (n+1), ∃ z ∈ cube (n+1),
      Same (n+1) W x y ∧ Same (n+1) W x z ∧ Three (fun y => f (merge n a y)) j x y z := by
  have lt : origin a j < n := by unfold origin; split <;> omega
  obtain ⟨x,hx,y,hy,z,hz,xy,xz,r⟩ := rb.2 _ lt
  refine ⟨_,mem n a W false x,_,mem n a W false y,_,mem n a W false z,
    agree ha xy _,agree ha xz _,?_⟩
  have p (u) (hu : u ∈ cube n) :
      response (fun y => f (merge n a y)) j (sectionAt n a W false u) =
        response f (origin a j) u := by
    simp [response,on_flip a hj (mem n a W false u),section_eq ha W hu]
  rwa [Three,p _ hx,p _ hy,p _ hz]

def Answers (n a : Nat) (W : Nat → Bool) (K : Circuit) (f : Bits → Bool) :=
  ∀ (b : Bool) x, x ∈ cube n → ∀ y, y ∈ cube n → Same n (parent a W) x y →
  eval K (b::x) [] = eval K (b::y) [] →
    f (if b then flip x a else x) = f (if b then flip y a else y)

theorem active (ha : a < n) (rb : Robust n H f (parent a W))
    {K : Circuit} (ok : Answers n a W K f) :
    ∃ u ∈ cube (n+1), eval K (flip u 0) [] ≠ eval K u [] := by
  apply Classical.byContradiction
  intro no
  have same (x) (hx : x ∈ cube n) : eval K (true::x) [] = eval K (false::x) [] :=
    Classical.byContradiction fun bad => no ⟨_,TriplePort.up hx false,bad⟩
  have pair (x) (hx : x ∈ cube n) (y) (hy : y ∈ cube n)
      (xy : Same n (parent a W) x y)
      (e : eval K (false::x) [] = eval K (false::y) []) : response f a x = response f a y :=
    Prod.ext (ok false x hx y hy xy e) (ok true x hx y hy xy
      ((same x hx).trans (e.trans (same y hy).symm)))
  obtain ⟨x,hx,y,hy,z,hz,xy,xz,p,q,r⟩ := rb.2 a ha
  have yz : Same n (parent a W) y z :=
    fun i hi v => (xy i hi v).symm.trans (xz i hi v)
  rcases collision (eval K (false::x) []) (eval K (false::y) []) (eval K (false::z) []) with
    exy|exz|eyz
  · exact p (pair _ hx _ hy xy exy)
  · exact q (pair _ hx _ hz xz exz)
  · exact r (pair _ hy _ hz yz eyz)

theorem pay (pos : 0 < H) (ha : a < n) (rb : Robust n H f (parent a W))
    {K : Circuit} (ok : Answers n a W K f) : H+1 ≤ K.gates.length := by
  have non : ∃ x ∈ cube n, ∃ y ∈ cube n,
      eval K (SevenShrink.put 0 x) [] ≠ eval K (SevenShrink.put 0 y) [] := by
    obtain ⟨x,hx,y,hy,xy,_,ne⟩ := rb.1 ⟨[],.fixed false⟩ pos
    refine ⟨x,hx,y,hy,?_⟩
    simp only [SevenShrink.put,take_zero,drop_zero,nil_append,cons_append]
    exact fun e => ne (ok false x hx y hy xy e)
  obtain ⟨L,lt,eq⟩ := SevenShrink.shrink K (Nat.zero_le n) (active ha rb ok) non
  apply Nat.le_of_not_lt
  intro small
  obtain ⟨x,hx,y,hy,xy,e,ne⟩ := rb.1 L (by omega)
  rw [eq x hx,eq y hy] at e
  have p : ∀ b c d : Bool, (b ^^ d) = (c ^^ d) → b = c := by decide +kernel
  apply ne
  apply ok false x hx y hy xy
  simpa [SevenShrink.put] using p _ _ _ e

theorem split_robust (pos : 0 < H) (ha : a < n) :
    ∀ W, Robust n H f (parent a W) →
      Robust (n+1) (H+1) (fun y => f (merge n a y)) W := by
  intro W rb
  refine ⟨?_,preserve ha rb⟩
  intro E lt
  apply Classical.byContradiction
  intro no
  let K := TailTable.change (rename (n+1) (perm a W)) E
  have ok : Answers n a W K f := by
    intro b x hx y hy xy eq
    rw [← section_eq ha W hx b,← section_eq ha W hy b]
    apply Classical.byContradiction
    intro ne
    apply no
    refine ⟨_,mem n a W b x,_,mem n a W b y,agree ha xy b,?_,ne⟩
    unfold K at eq
    rw [eval_eq,eval_eq] at eq
    exact eq
  have e := pay pos ha rb ok
  rw [show K.gates.length = E.gates.length from TailTable.length_eq _ _] at e
  omega

theorem step (n H : Nat) (f : Bits → Bool) (a : Nat)
    (pos : 0 < H) (ha : a < n) (cost0 : solo n f ≤ H) :
    ∃ g, solo (n+1) g ≤ H+1 ∧ ∀ W,
      Robust n H f (parent a W) → Robust (n+1) (H+1) g W := by
  refine ⟨fun y => f (merge n a y),Nat.le_trans (cost n a f) (Nat.succ_le_succ cost0),split_robust pos ha⟩

end LiftStep
