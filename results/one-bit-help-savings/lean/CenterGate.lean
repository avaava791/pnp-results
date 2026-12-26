import TotalMin
import TailTable

/- Project one input to zero. Each compiled wire gives the old value
   XOR its value at a common base point. Unless some gate disappears,
   every signal that changes with the deleted input is constant on
   the projected slice. This implication composes across a bank. -/
namespace CenterGate
open List HalfFamily Cone Cut
variable {X : Type}

structure Scene (X : Type) where
  raw : X → Bits
  msg : X → Bits

def val (A : Scene X) (gs : List Gate) (w : Wire) (x : X) : Bool :=
  Cone.read (A.raw x) (A.msg x) (run (A.raw x) (A.msg x) gs) w

def norm (z : X) (f : X → Bool) (x : X) := f x ^^ f z

def Good (z : X) (f g : X → Bool) :=
  (∀ x, f x = f z) ∨ (∀ x, f x = g x)

def At (A : Scene X) (g : Gate) (gs : List Gate) (x : X) :=
  g.op (val A gs g.left x) (val A gs g.right x)

theorem head (A : Scene X) (g : Gate) (gs : List Gate) :
    val A (g::gs) (.gate 0) = At A g gs := rfl

theorem before (A : Scene X) (g : Gate) (gs : List Gate) (w : Wire) (e : w ≠ .gate 0) :
    val A (g::gs) w = val A gs (older w) := by
  funext x
  exact read_older _ _ _ _ _ e

theorem strip (z : X) (f : X → Bool) (u : Bool → Bool) :
    norm z (fun x => u (f x)) = (fun _ => false) ∨
    norm z (fun x => u (f x)) = norm z f := by
  by_cases h : u false = u true
  · left
    funext x
    unfold norm
    cases fx : f x <;> cases fz : f z <;> simp [h,fx,fz]
  · right
    funext x
    unfold norm
    cases fx : f x <;> cases fz : f z <;> cases e : u false <;> cases t : u true <;> simp_all

theorem flatten (A D : Scene X) (z : X) (g : Gate) (gs qs : List Gate)
    (tr : Wire → Wire) (map : ∀ w, val D qs (tr w) = norm z (val A gs w))
    (h : (∀ x, val A gs g.left x = val A gs g.left z) ∨
      (∀ x, val A gs g.right x = val A gs g.right z)) :
    ∃ w, val D qs w = norm z (At A g gs) := by
  rcases h with l|r
  · have eq : At A g gs = fun x => g.op (val A gs g.left z) (val A gs g.right x) :=
      funext (fun x => congrArg (fun t => g.op t (val A gs g.right x)) (l x))
    rw [eq]
    rcases strip z (val A gs g.right) (g.op (val A gs g.left z)) with e|e
    · exact ⟨.fixed false,by rw [e]; rfl⟩
    · exact ⟨_,(map g.right).trans e.symm⟩
  · have eq : At A g gs = fun x => g.op (val A gs g.left x) (val A gs g.right z) :=
      funext (fun x => congrArg (g.op (val A gs g.left x)) (r x))
    rw [eq]
    rcases strip z (val A gs g.left) (fun t => g.op t (val A gs g.right z)) with e|e
    · exact ⟨.fixed false,by rw [e]; rfl⟩
    · exact ⟨_,(map g.left).trans e.symm⟩

theorem compile (A B D : Scene X) (z : X) (H : Prop)
    (start : ∀ w, ∃ y, val D [] y = norm z (val A [] w))
    (unchanged : H → ∀ w, Good z (val A [] w) (val B [] w)) (gs : List Gate) :
    ∃ (qs : List Gate) (tr : Wire → Wire), qs.length ≤ gs.length ∧
      (∀ w, val D qs (tr w) = norm z (val A gs w)) ∧
      (H → qs.length = gs.length → ∀ w, Good z (val A gs w) (val B gs w)) := by
  induction gs with
  | nil =>
    exact ⟨[],fun w => Classical.choose (start w),Nat.le_refl _,
      fun w => Classical.choose_spec (start w),fun p _ => unchanged p⟩
  | cons g gs ih =>
    obtain ⟨qs,tr,le,map,good⟩ := ih
    by_cases free : ∃ w, val D qs w = norm z (At A g gs)
    · obtain ⟨w,hw⟩ := free
      refine ⟨qs,fun a => if a = .gate 0 then w else tr (older a),by simp; omega,?_,?_⟩
      · intro a
        dsimp only
        split
        · rename_i eq
          subst a
          exact hw
        · rename_i eq
          rw [before A g gs a eq,map]
      · intro _ eq
        rw [length_cons] at eq
        omega
    · let op := fun x y => g.op (x ^^ val A gs g.left z) (y ^^ val A gs g.right z)
          ^^ At A g gs z
      let next := Gate.mk op (tr g.left) (tr g.right)
      refine ⟨next :: qs,fun a => if a = .gate 0 then .gate 0 else
        Aggregate.push 1 (tr (older a)),Nat.succ_le_succ le,?_,?_⟩
      · intro a
        dsimp only
        split
        · rename_i eq
          subst a
          funext x
          rw [head,head]
          change op (val D qs (tr g.left) x) (val D qs (tr g.right) x) = _
          rw [map,map]
          simp only [op,norm,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]
          rfl
        · rename_i eq
          rw [before A g gs a eq,← map]
          funext x
          exact Aggregate.carry qs [next] (D.raw x) (D.msg x) (tr (older a))
      · intro p eq a
        have ok := good p (Nat.succ.inj eq)
        by_cases top : a = .gate 0
        · subst a
          have diff : ¬((∀ x, val A gs g.left x = val A gs g.left z) ∨
                (∀ x, val A gs g.right x = val A gs g.right z)) :=
            fun h => free (flatten A D z g gs qs tr map h)
          have hl := (ok g.left).resolve_left (fun l => diff (Or.inl l))
          have hr := (ok g.right).resolve_left (fun r => diff (Or.inr r))
          right
          intro x
          rw [head,head,At,At,hl,hr]
        · rw [before A g gs a top,before B g gs a top]
          exact ok _

end CenterGate
