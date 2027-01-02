module
public import Attach
@[expose] public section
namespace Seven

def row {α : Type} (a b c d e f g : α) (i : Fin 7) : α :=
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | 5 => f
  | _ => g

def Bad (v : Fin 7 → Int) : Prop :=
  v = row 2 2 2 2 (-2) (-3) (-3) ∨
  v = row 3 2 2 2 (-3) (-3) (-3) ∨
  v = row 3 3 2 (-2) (-2) (-2) (-2) ∨
  v = row 3 3 3 (-2) (-2) (-2) (-3) ∨
  v = row 2 2 2 2 (-3) (-3) (-3)

def Covered (a b c d e f g : Int) : Prop :=
  ∀ A B C D E F G : Int, (A ≥ B ∧ B ≥ C ∧ C ≥ D ∧ D ≥ E ∧ E ≥ F ∧ F ≥ G) → (A ≤ a ∧ B ≤ b ∧ C ≤ c ∧ D ≤ d ∧ E ≤ e ∧ F ≤ f ∧ G ≤ g) →
    (∃ s t, Rank.Fits (row A B C D E F G) s t) ∨ Bad (row A B C D E F G)

theorem down {a b c d e f g A B C D E F G : Int} (ok : Covered A B C D E F G)
    (le : a ≤ A ∧ b ≤ B ∧ c ≤ C ∧ d ≤ D ∧ e ≤ E ∧ f ≤ F ∧ g ≤ G) : Covered a b c d e f g := by
  intro h i j k l m n ord bound
  exact ok _ _ _ _ _ _ _ ord (by omega)

theorem certify {a b c d e f g : Int} (s t : Fin 7 → Nat)
    (ok : Rank.Fits (row a b c d e f g) s t) : Covered a b c d e f g := by
  intro A B C D E F G _ bound
  obtain ⟨hs,ht,h⟩ := ok
  refine Or.inl ⟨s,t,hs,ht,?_⟩
  intro i
  obtain ⟨l,r,cost⟩ := h i
  refine ⟨l,r,?_⟩
  have small : row A B C D E F G i ≤ row a b c d e f g i := by
    unfold row
    split <;> omega
  omega

def Range (P : Int → Prop) (lo hi : Int) : Prop :=
  ∀ x, lo ≤ x → x ≤ hi → P x

theorem prepend {P : Int → Prop} {lo hi : Int} (h : P lo)
    (rest : Range P (lo+1) hi) : Range P lo hi := by
  intro x l u
  by_cases eq : lo = x
  · exact eq ▸ h
  · exact rest x (by omega) u

theorem last {P : Int → Prop} {lo hi : Int} (h : P lo)
    (eq : lo = hi) : Range P lo hi := by
  intro x l u
  exact (show lo = x by omega) ▸ h

theorem empty {P : Int → Prop} {lo hi : Int} (h : hi < lo) : Range P lo hi := by
  intro x l u
  omega
def C0 : Prop :=
  ∀ a b c d e f g : Int, (a ≥ b ∧ b ≥ c ∧ c ≥ d ∧ d ≥ e ∧ e ≥ f ∧ f ≥ g) → (a ≤ 5 ∧ a+b ≤ 9 ∧ a+b+c ≤ 11 ∧ a+b+c+d ≤ 11 ∧ a+b+c+d+e ≤ 9 ∧ a+b+c+d+e+f ≤ 5 ∧ a+b+c+d+e+f+g ≤ 0) →
    a+b+c+d+e+f+g = 0 → Covered a b c d e f g

def C1 (a : Int) : Prop :=
  ∀ b c d e f g : Int, (a ≥ b ∧ b ≥ c ∧ c ≥ d ∧ d ≥ e ∧ e ≥ f ∧ f ≥ g) → (a ≤ 5 ∧ a+b ≤ 9 ∧ a+b+c ≤ 11 ∧ a+b+c+d ≤ 11 ∧ a+b+c+d+e ≤ 9 ∧ a+b+c+d+e+f ≤ 5 ∧ a+b+c+d+e+f+g ≤ 0) →
    a+b+c+d+e+f+g = 0 → Covered a b c d e f g

def C2 (a b : Int) : Prop :=
  ∀ c d e f g : Int, (a ≥ b ∧ b ≥ c ∧ c ≥ d ∧ d ≥ e ∧ e ≥ f ∧ f ≥ g) → (a ≤ 5 ∧ a+b ≤ 9 ∧ a+b+c ≤ 11 ∧ a+b+c+d ≤ 11 ∧ a+b+c+d+e ≤ 9 ∧ a+b+c+d+e+f ≤ 5 ∧ a+b+c+d+e+f+g ≤ 0) →
    a+b+c+d+e+f+g = 0 → Covered a b c d e f g

def C3 (a b c : Int) : Prop :=
  ∀ d e f g : Int, (a ≥ b ∧ b ≥ c ∧ c ≥ d ∧ d ≥ e ∧ e ≥ f ∧ f ≥ g) → (a ≤ 5 ∧ a+b ≤ 9 ∧ a+b+c ≤ 11 ∧ a+b+c+d ≤ 11 ∧ a+b+c+d+e ≤ 9 ∧ a+b+c+d+e+f ≤ 5 ∧ a+b+c+d+e+f+g ≤ 0) →
    a+b+c+d+e+f+g = 0 → Covered a b c d e f g

def C4 (a b c d : Int) : Prop :=
  ∀ e f g : Int, (a ≥ b ∧ b ≥ c ∧ c ≥ d ∧ d ≥ e ∧ e ≥ f ∧ f ≥ g) → (a ≤ 5 ∧ a+b ≤ 9 ∧ a+b+c ≤ 11 ∧ a+b+c+d ≤ 11 ∧ a+b+c+d+e ≤ 9 ∧ a+b+c+d+e+f ≤ 5 ∧ a+b+c+d+e+f+g ≤ 0) →
    a+b+c+d+e+f+g = 0 → Covered a b c d e f g

def C5 (a b c d e : Int) : Prop :=
  ∀ f g : Int, (a ≥ b ∧ b ≥ c ∧ c ≥ d ∧ d ≥ e ∧ e ≥ f ∧ f ≥ g) → (a ≤ 5 ∧ a+b ≤ 9 ∧ a+b+c ≤ 11 ∧ a+b+c+d ≤ 11 ∧ a+b+c+d+e ≤ 9 ∧ a+b+c+d+e+f ≤ 5 ∧ a+b+c+d+e+f+g ≤ 0) →
    a+b+c+d+e+f+g = 0 → Covered a b c d e f g

def C6 (a b c d e f : Int) : Prop :=
  ∀ g : Int, (a ≥ b ∧ b ≥ c ∧ c ≥ d ∧ d ≥ e ∧ e ≥ f ∧ f ≥ g) → (a ≤ 5 ∧ a+b ≤ 9 ∧ a+b+c ≤ 11 ∧ a+b+c+d ≤ 11 ∧ a+b+c+d+e ≤ 9 ∧ a+b+c+d+e+f ≤ 5 ∧ a+b+c+d+e+f+g ≤ 0) →
    a+b+c+d+e+f+g = 0 → Covered a b c d e f g

theorem join6 (a b c d e f g : Int) (h : Covered a b c d e f g)
    (eq : a+b+c+d+e+f+g = 0) : C6 a b c d e f := by
  intro x _ _ sum
  rwa [show x = g by omega]

theorem join0 (lo hi : Int)
    (bounds : 0+7*(lo-1) < 0 ∧ (0+hi ≥ 5))
    (rows : Range (C1 ) lo hi) : C0  := by
  intro a b c d e f g hd hp total
  exact rows a (by omega) (by omega) b c d e f g hd hp total

theorem join1 (a : Int) (lo hi : Int)
    (bounds : a+6*(lo-1) < 0 ∧ (a+hi ≥ 9 ∨ hi ≥ a))
    (rows : Range (C2 a) lo hi) : C1 a := by
  intro b c d e f g hd hp total
  exact rows b (by omega) (by omega) c d e f g hd hp total

theorem join2 (a b : Int) (lo hi : Int)
    (bounds : a+b+5*(lo-1) < 0 ∧ (a+b+hi ≥ 11 ∨ hi ≥ b))
    (rows : Range (C3 a b) lo hi) : C2 a b := by
  intro c d e f g hd hp total
  exact rows c (by omega) (by omega) d e f g hd hp total

theorem join3 (a b c : Int) (lo hi : Int)
    (bounds : a+b+c+4*(lo-1) < 0 ∧ (a+b+c+hi ≥ 11 ∨ hi ≥ c))
    (rows : Range (C4 a b c) lo hi) : C3 a b c := by
  intro d e f g hd hp total
  exact rows d (by omega) (by omega) e f g hd hp total

theorem join4 (a b c d : Int) (lo hi : Int)
    (bounds : a+b+c+d+3*(lo-1) < 0 ∧ (a+b+c+d+hi ≥ 9 ∨ hi ≥ d))
    (rows : Range (C5 a b c d) lo hi) : C4 a b c d := by
  intro e f g hd hp total
  exact rows e (by omega) (by omega) f g hd hp total

theorem join5 (a b c d e : Int) (lo hi : Int)
    (bounds : a+b+c+d+e+2*(lo-1) < 0 ∧ (a+b+c+d+e+hi ≥ 5 ∨ hi ≥ e))
    (rows : Range (C6 a b c d e) lo hi) : C5 a b c d e := by
  intro f g hd hp total
  exact rows f (by omega) (by omega) g hd hp total

#print axioms certify
end Seven
