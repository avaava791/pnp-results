import Slice.Representatives

/-!
Independent coordinates for a finite list of parts. A change of affine
coordinates can be made separately on each part, even for repeated
labels. Joint injectivity and the sum of widths are the only conditions
required of the original linear maps.
-/
namespace Slice.Normalize
open Slice.Block Slice.ResidualParity Slice.Representatives
open Slice.SeedGuard

variable {d : Nat} {fixed : Bool}

theorem product {a b m n : Nat}
    {F : Word a → Bool} {G : Word b → Bool}
    {U : Word m → Bool} {V : Word n → Bool}
    (first : Same fixed F G) (rest : Same fixed U V) :
    Same fixed (fun x : Word (m+a) => F (front m a x) ^^ U (back a x))
      (fun y : Word (n+b) => G (front n b y) ^^ V (back b y)) := by
  obtain ⟨C,hC,iC,sC,eC⟩ := first
  obtain ⟨E,hE,iE,sE,eE⟩ := rest
  let T := fun x : Word (m+a) => join (C (front m a x)) (E (back a x))
  have unique {s t : Nat} {x y : Word (s+t)}
      (l : front s t x = front s t y) (r : back t x = back t y) : x = y := by
    calc
      _ = join (front s t x) (back t x) := (rejoin _ _).symm
      _ = y := by rw [l,r,rejoin]
  refine ⟨T,?_,?_,?_,?_⟩
  · intro x y z
    apply unique
    · simp only [T,(Realize.front_lin _ _).add,front_join]
      exact hC _ _ _
    · simp only [T,(Realize.back_lin _ _).add,back_join]
      exact hE _ _ _
  · intro x y h
    apply unique
    · apply iC
      simpa only [T,front_join] using congrArg (front n b) h
    · apply iE
      simpa only [T,back_join] using congrArg (back b) h
  · intro y
    obtain ⟨x,hx⟩ := sC (front n b y)
    obtain ⟨z,hz⟩ := sE (back b y)
    exact ⟨join x z,by simp only [T,front_join,back_join,hx,hz,rejoin]⟩
  · simpa only [T,front_join,back_join] using combine
      (pull eC (Realize.front_lin m a)) (pull eE (Realize.back_lin m a))

theorem separate {β : Type} {w : β → Nat}
    (A : ∀ b, Word (w b) → Bool) (tag : ∀ n, (Word n → Bool) → β)
    (normal : ∀ n (f : Word n → Bool), Same fixed (A (tag n f)) f)
    (ys : List (Piece d)) :
    Same fixed (observe A (ys.map (Catalogue.label tag))) (observe Piece.f ys) := by
  induction ys with
  | nil =>
    exact ⟨fun x => x,fun _ _ _ => rfl,fun _ _ h => h,fun x => ⟨x,rfl⟩,
      fun _ _ _ => rfl, fun _ _ => rfl⟩
  | cons y ys ih => exact product (normal y.d y.f) ih

def gather : (ys : List (Piece d)) → Word d → Word (width Piece.d ys)
  | [], _ => .nil
  | y::ys,x => join (y.h x) (gather ys x)

theorem gather_lin (ys : List (Piece d)) : Lin (gather ys) := by
  induction ys with
  | nil => exact ⟨rfl,fun _ _ => rfl⟩
  | cons y ys ih => exact join_lin y.lin ih

theorem gather_vanish (ys : List (Piece d)) (x : Word d) (h : gather ys x = zero _) :
    vanish ys x := by
  induction ys with
  | nil => simp [vanish]
  | cons y ys ih =>
    change join (y.h x) (gather ys x) = zero _ at h
    obtain ⟨a,b⟩ := (join_zero _ _).mp h
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · exact a
    · exact ih b _ hz

theorem gather_value (ys : List (Piece d)) (x : Word d) :
    observe Piece.f ys (gather ys x) = board ys x := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    change (y.f (front _ _ (join (y.h x) (gather ys x))) ^^
      observe Piece.f ys (back _ (join (y.h x) (gather ys x)))) = _
    rw [front_join,back_join,ih]
    rfl

theorem gather_size (ys : List (Piece d)) : width Piece.d ys = Coset.width ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    rw [ResidualParity.width,ih]
    simp only [Coset.width,List.map_cons,List.sum_cons,Nat.add_comm]

theorem canonical {d : Nat} {fixed : Bool} {β : Type} {w : β → Nat}
    (A : ∀ b, Word (w b) → Bool) (tag : ∀ n, (Word n → Bool) → β)
    (normal : ∀ n (f : Word n → Bool), Same fixed (A (tag n f)) f)
    (ys : List (Piece d)) (faith : faithful ys) (hw : Coset.width ys = d) :
    Same fixed (observe A (ys.map (Catalogue.label tag))) (board ys) := by
  obtain ⟨u,hu,iu,su,e⟩ := separate A tag normal ys
  have l := gather_lin ys
  have zeroed (x) (h : gather ys x = zero _) := faith x (gather_vanish ys x h)
  have fill := Layers.image_dim l zeroed (all_sub d)
  rw [all_dim] at fill
  have dim := fill.trans ((gather_size ys).trans hw).symm
  have onto := TagScore.same_space (project_sub (all_sub d) l) (all_sub _)
    (fun _ _ => trivial) (dim.trans (all_dim _).symm)
  refine common (f:=observe Piece.f ys) hu (v:=gather ys)
    (fun x y z => by rw [l.add,l.add]) iu ?_ ?_ ?_ ?_
  · intro x y eq
    exact (xor_zero _ _).mp (zeroed _ (by rw [l.add,eq,selfAdd]))
  · intro z
    obtain ⟨x,hx⟩ := su z
    obtain ⟨y,_,hy⟩ := onto z trivial
    exact ⟨fun _ => ⟨y,hy⟩,fun _ => ⟨x,hx.symm⟩⟩
  · apply merge e
    exact ⟨fun _ _ _ => rfl,fun _ _ => by simp⟩
  · simp only [gather_value]
    exact ⟨fun _ _ _ => rfl,fun _ _ => by simp⟩

end Slice.Normalize

