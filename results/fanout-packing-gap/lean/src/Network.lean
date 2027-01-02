module
public import Local
public import Fallback
@[expose] public section
namespace Network
open LocalTree LocalTree.Tree Fallback
open scoped Classical

def push (s : Reading) (b : Bool) : Reading
  | 0 => b
  | n+1 => s n

theorem compatible {s r : Reading} {b c : Bool} (h : Below s r)
    (hb : b = true → c = true) : Below (push s b) (push r c) := by
  intro k
  cases k with
  | zero => exact hb
  | succ n => exact h n

structure Net where
  Input : Type
  disj : Input → Input → Prop
  removed : Input → Nat
  eval : Input → Reading

def start : Net where
  Input := Unit
  disj := fun _ _ => True
  removed := fun _ => 0
  eval := fun _ _ => false

noncomputable def add (A : Net) (t : Tree) : Net where
  Input := A.Input × t.Input
  disj := fun a b => A.disj a.1 b.1 ∧ t.disj a.2 b.2
  removed := fun a => A.removed a.1 + t.removed a.2
  eval := fun a => push (A.eval a.1) (decide (t.holds (A.eval a.1) a.2))

def Realized {p : Nat} (A : Net) (v : Fin p → Reading) (D : Fin p → Nat) :=
  (∃ a : Fin p → A.Input, (∀ i j, i ≠ j → A.disj (a i) (a j)) ∧
    ∀ i, Below (v i) (A.eval (a i))) ∧
  ∀ i, ∃ b : A.Input, Below (A.eval b) (v i) ∧ A.removed b ≤ D i

theorem initial (p : Nat) :
    Realized start (fun _ : Fin p => fun _ => false) (fun _ => 0) :=
  ⟨⟨fun _ => (),fun _ _ _ => trivial,fun _ _ => id⟩,fun _ => ⟨(),fun _ => id, le_rfl⟩⟩

def pay (d c : Nat) (b : Bool) := d + if b then 0 else c

theorem extend {p : Nat} {A : Net} {v : Fin p → Reading} {D : Fin p → Nat}
    (h : Realized A v D) (t : Tree) (on : Fin p → Bool)
    (seats : Rank.Assigned (fun i => t.price p (v i)) on)
    (off : ∀ i, on i = false → t.price p (v i) < p) :
    Realized (add A t) (fun i => push (v i) (on i))
      (fun i => pay (D i) (t.price p (v i)) (on i)) := by
  obtain ⟨⟨a,da,ha⟩,hb⟩ := h
  obtain ⟨x,hx,dx⟩ := t.assigned_witnesses v on seats
  constructor
  · refine ⟨fun i => (a i,x i), fun i j ne => ⟨da i j ne,dx i j ne⟩, fun i => ?_⟩
    exact compatible (ha i) (fun hi => decide_eq_true (t.mono_holds (ha i) _ (hx i hi)))
  · intro i
    obtain ⟨b,hb',db⟩ := hb i
    cases e : on i with
    | true =>
      refine ⟨(b,t.full),compatible hb' (fun _ => e),?_⟩
      change A.removed b + t.removed t.full ≤ _
      simpa [pay,full_cost,e] using db
    | false =>
      obtain ⟨y,hy,dy⟩ := t.deletion p (v i) (off i e)
      refine ⟨(b,y),compatible hb' (fun he => (hy (t.mono_holds hb' _ (of_decide_eq_true he))).elim),?_⟩
      change A.removed b + t.removed y ≤ _
      simp [dy,pay,db,e]

def Many (p : Nat) (A : Net) (out : Tree) :=
  ∃ a : Fin p → A.Input, ∃ b : Fin p → out.Input,
    (∀ i j, i ≠ j → A.disj (a i) (a j)) ∧ out.DisjointRows b ∧
    ∀ i, out.holds (A.eval (a i)) (b i)

def Cut (A : Net) (out : Tree) (limit : Nat) :=
  ∃ a : A.Input, ∃ b : out.Input, ¬out.holds (A.eval a) b ∧
    A.removed a + out.removed b ≤ limit

theorem packing {p : Nat} {A : Net} {v : Fin p → Reading} {D : Fin p → Nat}
    (h : Realized A v D) (t o : Tree)
    (ok : Rank.Packed (fun i => t.price p (v i))
      (fun i b => o.price p (push (v i) b))) : Many p (add A t) o := by
  obtain ⟨a,da,ha⟩ := h.1
  obtain ⟨flag,ht,ho⟩ := ok
  obtain ⟨x,hx,dx⟩ := t.assigned_witnesses v flag ht
  obtain ⟨y,hy,dy⟩ := o.assigned_witnesses (fun i => push (v i) (flag i)) (fun _ => true) ho
  refine ⟨fun i => (a i,x i), y,fun i j ne => ⟨da i j ne,dx i j ne⟩,dy,fun i => ?_⟩
  exact o.mono_holds (compatible (ha i) (fun he =>
    decide_eq_true (t.mono_holds (ha i) _ (hx i he)))) _ (hy i rfl)

theorem cutting {p : Nat} {A : Net} {v : Fin p → Reading} {D : Fin p → Nat}
    (h : Realized A v D) (t o : Tree) {limit : Nat}
    (ok : Rank.Stop D (fun i => t.price p (v i))
      (fun i b => o.price p (push (v i) b)) limit) : Cut (add A t) o limit := by
  obtain ⟨i,b,hb,hz,hs⟩ := ok
  obtain ⟨a,ha,da⟩ := h.2 i
  obtain ⟨y,hy,dy⟩ := o.deletion p (push (v i) b) hz
  have mid : ∃ x : t.Input, (t.holds (A.eval a) x → b = true) ∧
      t.removed x = if b then 0 else t.price p (v i) := by
    cases b with
    | true => exact ⟨t.full,fun _ => rfl,t.full_cost⟩
    | false =>
      obtain ⟨x,hx,dx⟩ := t.deletion p (v i) (hb rfl)
      exact ⟨x,fun he => (hx (t.mono_holds ha _ he)).elim,dx⟩
  obtain ⟨x,hx,dx⟩ := mid
  refine ⟨(a,x),y,fun he => hy (o.mono_holds
    (compatible ha (fun hh => hx (of_decide_eq_true hh))) _ he),?_⟩
  change A.removed a + t.removed x + o.removed y ≤ _
  rw [dx,dy]
  exact le_trans (Nat.add_le_add_right (Nat.add_le_add_right da _) _) hs

def Implements (A : Net) (W : Tree) (base : Nat) (g : Game) :=
  ∀ n x y w, (n=1 ∨ n=2) → Play n g x y w →
    ∃ (v : Row → Reading) (D : Row → Nat) (l : Nat),
      Realized A v D ∧ l ≤ 9 ∧
      (∀ i, W.price 16 (v i) = Fallback.price n l w i) ∧
      ∀ i, (D i : Int) + 4 ≤ (base : Int) + before n x y i

theorem bound {A : Net} {W : Tree} (Z out : Tree) {base : Nat} {g : Game}
    (real : Implements A W base g)
    (no : ¬Many 16 (add (add A W) Z) out) :
    Cut (add (add A W) Z) out (base+15) := by
  obtain ⟨n,x,y,w,hn,play,win⟩ := complete_game g
  obtain ⟨v,D,l,h,hl,hw,hd⟩ := real n x y w hn play
  obtain ⟨ha,hf,stop⟩ := win l hl
  have next := extend h W (onW n w) (by simp_rw [hw]; exact ha) (by simp_rw [hw]; exact hf)
  apply cutting next Z out
  apply stop
  · intro i
    have hi := hd i
    simp only [pay,hw,bill]
    split <;> omega
  · exact fun hp => no (packing next Z out hp)

#print axioms initial
#print axioms extend
#print axioms packing
#print axioms cutting
#print axioms bound
end Network
