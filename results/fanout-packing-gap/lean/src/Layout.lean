module
public import Decode
@[expose] public section
namespace Build
open LocalTree Tree Enumeration
open scoped Classical
noncomputable section
variable {k : Nat} (T : Grove k)

def off : Nat → Nat
  | 0 => 0
  | i+1 => if h : i < k+1 then top (T ⟨i,h⟩) (off i) + 1 else off i + 1

def root (i : Nat) := off T (i+1) - 1
theorem next (i : Fin (k+1)) :
    off T (i.val+1) = top (T i) (off T i.val) + 1 := by
  rw [off,dite_eq_left i.isLt]
theorem root_eq (i : Fin (k+1)) :
    root T i.val = top (T i) (off T i.val) := by rw [root,next]; omega

theorem increasing : StrictMono (off T) := by
  apply strictMono_nat_of_lt_succ
  intro i
  conv => rhs; rw [off]
  split
  · exact Nat.lt_succ_of_le (start _ _)
  · omega

def within (j : Nat) (i : Fin (k+1)) := off T i.val ≤ j ∧ j ≤ top (T i) (off T i.val)

theorem locate {j : Nat} (hj : j < off T (k+1)) : ∃ i, within T j i := by
  have aux (n : Nat) (hn : n ≤ k+1) (small : j < off T n) : ∃ i, within T j i := by
    induction n with
    | zero => simp [off] at small
    | succ n ih =>
      by_cases l : j < off T n
      · exact ih (by omega) l
      let i : Fin (k+1) := ⟨n,hn⟩
      change j < off T (i.val+1) at small
      rw [next] at small
      exact ⟨i,le_of_not_gt l,Nat.le_of_lt_succ small⟩
  exact aux _ le_rfl hj

theorem bound {j : Nat} {i : Fin (k+1)} (h : within T j i) : j < off T (k+1) := by
  apply lt_of_lt_of_le _ ((increasing T).monotone (show i.val+1 ≤ k+1 from i.isLt))
  rw [next]
  exact Nat.lt_succ_of_le h.2

theorem unique {j : Nat} {i l : Fin (k+1)} (hi : within T j i) (hl : within T j l) :
    i = l := by
  have f (a b : Fin (k+1)) (u : within T j a) (v : within T j b) : b ≤ a := by
    by_contra! lt
    have m := (increasing T).monotone (show a.val+1 ≤ b.val from lt)
    rw [next] at m
    exact (Nat.not_succ_le_self _) (m.trans (v.1.trans u.2))
  exact le_antisymm (f l i hl hi) (f i l hi hl)

def stitch {α : Type} (z : Fin (k+1) → Nat → α) (other : α) (j : Nat) : α :=
  if h : j < off T (k+1) then z (locate T h).choose j else other

theorem stitched {α : Type} (z : Fin (k+1) → Nat → α) (other : α)
    {j : Nat} {i : Fin (k+1)} (h : within T j i) : stitch T z other j = z i j := by
  rw [stitch,dite_eq_left (bound T h),unique T (locate T (bound T h)).choose_spec h]

def tape : Tape :=
  stitch T (fun i => (emit (root T) (T i) (off T i.val)).choose) (∅,false)

theorem program (i : Fin (k+1)) :
    Writes (root T) (tape T) (T i) (off T i.val) :=
  change (emit _ _ _).choose_spec (fun _ lo hi => stitched T _ _ ⟨lo,hi⟩)


def hubs := (Finset.range k).image (root T)

theorem refMap {a b : Nat → Prop} (t : Tree) (l : ∀ u, a u → b u) (h : refs a t) :
    refs b t := by
  induction t with
  | leaf => trivial
  | tap j => exact l j h
  | both _ _ ih il | either _ _ ih il => exact ⟨ih h.1,il h.2⟩

variable {T} (v : valid T)
include v

theorem localShape (i : Fin (k+1)) :
    Edge (· ∈ hubs T) (tape T) (off T i.val) (top (T i) (off T i.val)) ∧
    Single (· ∈ hubs T) (tape T) (off T i.val) (top (T i) (off T i.val)) := by
  apply shape (program T i) _ _ le_rfl
  apply refMap _ _ (validRefs v i)
  intro j hj
  have hi := (increasing T).monotone (show j+1 ≤ i.val from hj)
  have pos := increasing T (show 0 < j+1 by omega)
  rw [off] at pos
  exact ⟨Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (by omega),rfl⟩,by unfold root; omega⟩

def raw (v : valid T) : DAG.Raw where
  out := root T k
  pred i := (tape T i).1
  isAnd i := (tape T i).2
  earlier := by
    intro i j hj
    by_cases h : i < off T (k+1)
    · obtain ⟨u,lo,hi⟩ := locate T h
      exact ((localShape v u).1 i lo hi j hj).1
    · simp [tape,stitch,h] at hj

theorem nodes : (raw v).nodes = Finset.range (off T (k+1)) := by
  have pos := increasing T (show 0 < k+1 by omega)
  rw [off] at pos
  change Finset.range (off T (k+1)-1+1) = _
  rw [Nat.sub_add_cancel pos]

theorem count : (raw v).shared.card ≤ k := by
  suffices (raw v).shared ⊆ hubs T from (Finset.card_le_card this).trans
    (Finset.card_image_le.trans (Finset.card_range k).le)
  intro j hj
  by_contra notHub
  obtain ⟨inside,big⟩ := Finset.mem_filter.mp hj
  rw [nodes v] at inside
  obtain ⟨u,hu⟩ := locate T (Finset.mem_range.mp inside)
  obtain ⟨y,hy⟩ := (localShape v u).2 j notHub
  have one (i) (hi : i ∈ (raw v).nodes) (he : j ∈ (raw v).pred i) : i = y := by
    rw [nodes v] at hi
    obtain ⟨w,hw⟩ := locate T (Finset.mem_range.mp hi)
    obtain ⟨lt,prev⟩ := (localShape v w).1 i hw.1 hw.2 j he
    have eq := unique T hu (show within T j w from
      ⟨prev.resolve_left notHub,lt.le.trans hw.2⟩)
    subst w
    exact hy i hw.1 hw.2 he
  have small : (raw v).degree j ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    obtain ⟨aa,ab⟩ := Finset.mem_filter.mp ha
    obtain ⟨ba,bb⟩ := Finset.mem_filter.mp hb
    exact (one a aa ab).trans (one b ba bb).symm
  omega

#print axioms program
#print axioms count
end
end Build
