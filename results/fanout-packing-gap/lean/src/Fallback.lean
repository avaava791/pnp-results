module
public import Rank
@[expose] public section
namespace Fallback
open Rank

/-- Ordinary true rows retain slots n,...,t-1. The increasing row has cost t+v. -/
def Legal (t n u v : Nat) (a b : Bool) : Prop :=
  n ≤ t ∧ (a = true → n ≤ u) ∧ (a = false → u < 16) ∧
  (b = true → (a = false ∨ n ≤ v)) ∧ (b = false → t+v < 16)

def left (u : Nat) (a : Bool) : Int := if a then 0 else u
def right (t v : Nat) (b : Bool) : Int := if b then -(t:Int) else v

inductive Game
| last (w : Nat)
| ask (t u v : Nat) (range : 8 ≤ t ∧ t ≤ 9) (next : Bool → Bool → Game)

inductive Play (n : Nat) : Game → Int → Int → Nat → Prop
| last (w) : Play n (.last w) 0 0 w
| ask {t u v range} {next : Bool → Bool → Game} {a b x y w}
    (ok : Legal t n u v a b)
    (tail : Play n (next a b) x y w) :
    Play n (.ask t u v range next) (left u a + x) (right t v b + y) w

theorem single (g : Game) : ∃ x y w, Play 1 g x y w ∧ x ≤ 0 ∧ y ≤ 0 := by
  induction g with
  | last w => exact ⟨_,_,_, .last w, le_rfl, le_rfl⟩
  | ask t u v hr f ih =>
    obtain ⟨x,y,w,h,hx,hy⟩ := ih (decide (0 < u)) (decide (0 < v))
    refine ⟨_,_,_, .ask ?_ h, ?_, ?_⟩
    · simp [Legal]; omega
    · simp [left]; split <;> omega
    · simp [right]; split <;> omega

def Choice (g : Game) : Prop :=
  (∃ x y w, Play 1 g x y w ∧ Play 2 g x y w ∧ x ≤ 0 ∧ y ≤ 0) ∨
  (∃ x y w, Play 1 g x y w ∧ x ≤ 1 ∧ y ≤ -8)

theorem prepend {t u v range} {f : Bool → Bool → Game} {a b}
    (ok : Legal t 1 u v a b) (ok' : Legal t 2 u v a b)
    (hl : left u a ≤ 0) (hr : right t v b ≤ 0) (tail : Choice (f a b)) :
    Choice (.ask t u v range f) := by
  rcases tail with ⟨x,y,w,h,h',hx,hy⟩ | ⟨x,y,w,h,hx,hy⟩
  · exact .inl ⟨_,_,_, .ask ok h, .ask ok' h', by omega, by omega⟩
  · exact .inr ⟨_,_,_, .ask ok h, by omega, by omega⟩

theorem fallback (g : Game) : Choice g := by
  induction g with
  | last w => exact .inl ⟨_,_,_,.last w,.last w,le_rfl,le_rfl⟩
  | ask t u v hr f ih =>
    by_cases h : (u = 0 ∨ 2 ≤ u) ∧ v = 0
    · apply prepend _ _ _ _ (ih (decide (0 < u)) false)
      · simp [Legal]; omega
      · simp [Legal]; omega
      · simp [left]; split <;> omega
      · simp [right]; omega
    · obtain ⟨x,y,w,hp,hx,hy⟩ := single (f (decide (2 ≤ u)) true)
      refine .inr ⟨_,_,_, .ask ?_ hp, ?_, ?_⟩
      · simp [Legal]; omega
      · simp [left]; split <;> omega
      · simp [right]; omega

#print axioms single
#print axioms fallback
end Fallback

namespace Fallback
open Rank Rank.Examples
abbrev Row := Fin 16

def low (n : Nat) (i : Row) : Prop := i.val < n
def high (n : Nat) (i : Row) : Prop :=
  if n = 1 then i.val = 15 else 3 ≤ i.val ∧ i.val < 5
instance (n : Nat) (i : Row) : Decidable (low n i) := by unfold low; infer_instance
instance (n : Nat) (i : Row) : Decidable (high n i) := by unfold high; split <;> infer_instance

/-- V finished with fourteen rows at 1 and two at -8 before the transfer.
The initial exchange changes the moved rows by ±8. -/
def before (n : Nat) (x y : Int) (i : Row) : Int :=
  if low n i then 9+x else if high n i then -7+y else
  if 12+n ≤ i.val then -8 else 1

def price (n l w : Nat) (i : Row) : Nat :=
  if low n i then l else if high n i then 9+w else 9

def onW (n w : Nat) (i : Row) : Bool :=
  decide (3+n ≤ i.val ∧ i.val < 12+n ∨ (high n i ∧ 0 < w))

def bill (n l w : Nat) (x y : Int) (i : Row) : Int :=
  before n x y i - 4 + if onW n w i then 0 else (price n l w i : Int)

def doubleD (i : Row) : Int :=
  if i.val < 2 then 14 else if i.val = 2 then 6 else if i.val < 5 then -2 else -3

theorem fitD : Fits doubleD
    (lookup [1,0,7,2,3,15,14,4,13,5,12,6,11,10,8,9])
    (lookup [15,14,13,0,1,12,11,2,10,3,9,4,8,7,5,6]) := by
  unfold Fits Separate
  exact ⟨by decide, by decide, by decide⟩

def slot (n : Nat) (i : Row) :=
  if 3+n ≤ i.val ∧ i.val < 12+n then i.val-(3+n)
  else if i.val = 15 then 9 else i.val+10

theorem seats {n l w : Nat} (h : n=1 ∨ (n=2 ∧ w=0)) (hl : l ≤ 9) :
    Assigned (price n l w) (onW n w) ∧
    (∀ i, onW n w i = false → price n l w i < 16) := by
  have sep : Separate (slot n) := by
    rcases h with rfl | ⟨rfl,_⟩ <;> unfold Separate <;> decide
  refine ⟨⟨slot n,sep,?_⟩,?_⟩ <;> intro i hi <;>
    rcases h with rfl | ⟨rfl,rfl⟩ <;> simp [onW,high] at hi <;> simp [slot,price,low,high] <;> split_ifs <;> omega

theorem small_one {x y : Int} {w l : Nat}
    (hx : x ≤ 1) (hy : y ≤ -8 ∨ (y ≤ 0 ∧ w > 0)) (hl : l ≤ 9) :
    ∀ i, bill 1 l w x y i ≤ d1 i := by
  intro i
  simp [bill,before,price,onW,high,low,d1]
  split_ifs <;> omega

theorem small_two {x y : Int} {l : Nat}
    (hx : x ≤ 0) (hy : y ≤ 0) (hl : l ≤ 9) :
    ∀ i, bill 2 l 0 x y i ≤ doubleD i := by
  intro i
  simp [bill,before,price,onW,high,low,doubleD]
  split_ifs <;> omega
end Fallback

namespace Fallback
open Rank Rank.Examples

/-- An end-to-end implication for the reduced game. D is the total payment
after W. No particular costs at Z or at the output are assumed. -/
def Finish (n w : Nat) (x y : Int) : Prop :=
  ∀ l, l ≤ 9 →
    Assigned (price n l w) (onW n w) ∧
    (∀ i, onW n w i = false → price n l w i < 16) ∧
    ∀ (base : Nat) (D c : Row → Nat) (z : Row → Bool → Nat),
      (∀ i, (D i : Int) ≤ (base : Int) + bill n l w x y i) →
      ¬Packed c z → Stop D c z (base+15)

theorem finish_one {x y : Int} {w : Nat}
    (hx : x ≤ 1) (hy : y ≤ -8 ∨ (y ≤ 0 ∧ w > 0)) : Finish 1 w x y := by
  intro l hl
  have h := seats (n:=1) (w:=w) (.inl rfl) hl
  refine ⟨h.1,h.2,?_⟩
  intro base D c z hd absent
  exact last_bound (fun i => (hd i).trans (Int.add_le_add_left (small_one hx hy hl i) _))
    fit1 absent

theorem complete_game (g : Game) :
    ∃ n x y w, (n=1 ∨ n=2) ∧ Play n g x y w ∧ Finish n w x y := by
  rcases fallback g with ⟨x,y,w,h,h',hx,hy⟩ | ⟨x,y,w,h,hx,hy⟩
  · cases w with
    | succ w => exact ⟨_,_,_,_,.inl rfl,h,finish_one (by omega) (.inr ⟨hy,by omega⟩)⟩
    | zero =>
      refine ⟨_,_,_,_,.inr rfl,h',?_⟩
      intro l hl
      have s := seats (n:=2) (w:=0) (.inr ⟨rfl,rfl⟩) hl
      refine ⟨s.1,s.2,?_⟩
      intro base D c z hd absent
      exact last_bound (fun i => (hd i).trans (Int.add_le_add_left (small_two hx hy hl i) _))
        fitD absent
  · exact ⟨_,_,_,_,.inl rfl,h,finish_one hx (.inl hy)⟩

#print axioms fitD
#print axioms seats
#print axioms small_one
#print axioms small_two
#print axioms complete_game
end Fallback
