module
public import Rank
@[expose] public section
namespace LocalTree
open scoped Classical

variable {p : Nat}

def Slots (a : Fin p → Nat) (q : Fin p → Prop) : Prop :=
  ∃ s : Fin p → Nat, (∀ i, q i → s i < a i) ∧
    ∀ i j, q i → q j → s i = s j → i = j

theorem weaken {a b : Fin p → Nat} {q : Fin p → Prop}
    (ha : Slots a q) (h : ∀ i, a i ≤ b i) : Slots b q := by
  obtain ⟨s,u,v⟩ := ha
  exact ⟨s,fun i hi => (u i hi).trans_le (h i),v⟩

/-- Count the slots before n sent to either child. Unclaimed ranks may be sent right. -/
noncomputable def tally (select : Nat → Nat → Prop) : Nat → Nat × Nat
  | 0 => (0,0)
  | n+1 =>
    let z := tally select n
    if select n z.1 then (z.1+1,z.2) else (z.1,z.2+1)

theorem tally_sum (select : Nat → Nat → Prop) (n : Nat) :
    (tally select n).1 + (tally select n).2 = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tally]
    split <;> dsimp only <;> omega

theorem tally_step (select : Nat → Nat → Prop) {i j : Nat} (lt : i < j) :
    (tally select i).1 + (if select i (tally select i).1 then 1 else 0) ≤ (tally select j).1 ∧
    (tally select i).2 + (if select i (tally select i).1 then 0 else 1) ≤ (tally select j).2 := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [tally]
    by_cases h : i = j
    · subst j
      split <;> dsimp only <;> omega
    · obtain ⟨hl,hr⟩ := ih (by omega)
      by_cases e : select j (tally select j).1
      · rw [ite_eq_left e]
        dsimp only
        omega
      · rw [ite_eq_right e]
        dsimp only
        omega

theorem divide {a b : Fin p → Nat} {q : Fin p → Prop}
    (h : Slots (fun i => a i + b i) q) :
    ∃ side : Fin p → Prop, Slots a (fun i => q i ∧ side i) ∧
      Slots b (fun i => q i ∧ ¬side i) := by
  obtain ⟨s,hbound,hinj⟩ := h
  let sel (n k : Nat) := ∃ i, q i ∧ s i = n ∧ k < a i
  let side (i : Fin p) := sel (s i) (tally sel (s i)).1
  have incL (i j : Fin p) (hi : side i) (lt : s i < s j) :
      (tally sel (s i)).1 < (tally sel (s j)).1 := by
    have h := (tally_step sel lt).1
    rw [ite_eq_left hi] at h
    exact h
  have incR (i j : Fin p) (hi : ¬side i) (lt : s i < s j) :
      (tally sel (s i)).2 < (tally sel (s j)).2 := by
    have h := (tally_step sel lt).2
    rw [ite_eq_right hi] at h
    exact h
  refine ⟨side, ⟨fun i => (tally sel (s i)).1,?_,?_⟩, ⟨fun i => (tally sel (s i)).2,?_,?_⟩⟩
  · rintro i ⟨hi,j,hj,e,u⟩
    have := hinj j i hj hi e
    subst j
    exact u
  · rintro i j ⟨hi,si⟩ ⟨hj,sj⟩ e
    exact hinj i j hi hj (le_antisymm (le_of_not_gt (fun lt => (incL j i sj lt).ne e.symm))
      (le_of_not_gt (fun lt => (incL i j si lt).ne e)))
  · rintro i ⟨hi,si⟩
    have hu : ¬ (tally sel (s i)).1 < a i := fun hh => si ⟨i,hi,rfl,hh⟩
    have hb : s i < a i + b i := hbound i hi
    have := tally_sum sel (s i)
    change (tally sel (s i)).2 < b i
    omega
  · rintro i j ⟨hi,si⟩ ⟨hj,sj⟩ e
    exact hinj i j hi hj (le_antisymm (le_of_not_gt (fun lt => (incR j i sj lt).ne e.symm))
      (le_of_not_gt (fun lt => (incR i j si lt).ne e)))

inductive Tree where
  | leaf
  | tap (k : Nat)
  | both (a b : Tree)
  | either (a b : Tree)

namespace Tree
abbrev Reading := Nat → Bool

def Input : Tree → Type
  | leaf => Bool
  | tap _ => Unit
  | both a b | either a b => Input a × Input b

def full : (t : Tree) → t.Input
  | leaf => true
  | tap _ => ()
  | both a b | either a b => (a.full,b.full)

def disj : (t : Tree) → t.Input → t.Input → Prop
  | leaf, x, y => ¬(x = true ∧ y = true)
  | tap _, _, _ => True
  | both a b, x, y | either a b, x, y => a.disj x.1 y.1 ∧ b.disj x.2 y.2

def holds : (t : Tree) → Reading → t.Input → Prop
  | leaf, _, x => x = true
  | tap k, v, _ => v k = true
  | both a b, v, x => a.holds v x.1 ∧ b.holds v x.2
  | either a b, v, x => a.holds v x.1 ∨ b.holds v x.2

def leafDebt (x : Bool) : Nat := if x then 0 else 1

def removed : (t : Tree) → t.Input → Nat
  | leaf, x => leafDebt x
  | tap _, _ => 0
  | both a b, x | either a b, x => a.removed x.1 + b.removed x.2

def price (cap : Nat) : Tree → Reading → Nat
  | leaf, _ => min cap 1
  | tap k, v => if v k then cap else 0
  | both a b, v => min (a.price cap v) (b.price cap v)
  | either a b, v => min cap (a.price cap v + b.price cap v)

theorem allocate (t : Tree) (cap : Nat) (v : Fin p → Reading)
    (q : Fin p → Prop) (hs : Slots (fun i => t.price cap (v i)) q) :
    ∃ input : Fin p → t.Input,
      (∀ i, q i → t.holds (v i) (input i)) ∧
      ∀ i j, i ≠ j → t.disj (input i) (input j) := by
  induction t generalizing q with
  | leaf =>
    obtain ⟨s,u,w⟩ := hs
    refine ⟨fun i => decide (q i), fun _ hi => decide_eq_true hi,?_⟩
    rintro i j ne ⟨hi,hj⟩
    have a := of_decide_eq_true hi
    have b := of_decide_eq_true hj
    have h1 : s i < min cap 1 := u i a
    have h2 : s j < min cap 1 := u j b
    exact ne (w i j a b (by omega))
  | tap k =>
    obtain ⟨s,u,_⟩ := hs
    refine ⟨fun _ => (), ?_, fun _ _ _ => True.intro⟩
    intro i hi
    have h1 : s i < (if v i k then cap else 0) := u i hi
    change v i k = true
    split at h1
    · assumption
    · omega
  | both a b la lb =>
    obtain ⟨x,hx,dx⟩ := la q (weaken hs (fun i => min_le_left _ _))
    obtain ⟨y,hy,dy⟩ := lb q (weaken hs (fun i => min_le_right _ _))
    exact ⟨fun i => (x i,y i),fun i hi => ⟨hx i hi,hy i hi⟩,
           fun i j h => ⟨dx i j h,dy i j h⟩⟩
  | either a b la lb =>
    have u : Slots (fun i => a.price cap (v i) + b.price cap (v i)) q :=
      weaken hs (fun i => min_le_right _ _)
    obtain ⟨side,hl,hr⟩ := divide (a := fun i => a.price cap (v i))
      (b := fun i => b.price cap (v i)) u
    obtain ⟨x,hx,dx⟩ := la _ hl
    obtain ⟨y,hy,dy⟩ := lb _ hr
    refine ⟨fun i => (x i,y i),?_,fun i j h => ⟨dx i j h,dy i j h⟩⟩
    intro i hi
    by_cases h : side i
    · exact Or.inl (hx i ⟨hi,h⟩)
    · exact Or.inr (hy i ⟨hi,h⟩)

theorem assigned_witnesses (t : Tree) (v : Fin p → Reading) (on : Fin p → Bool)
    (h : Rank.Assigned (fun i => t.price p (v i)) on) :
    ∃ input : Fin p → t.Input,
      (∀ i, on i = true → t.holds (v i) (input i)) ∧
      ∀ i j, i ≠ j → t.disj (input i) (input j) := by
  obtain ⟨s,sep,ok⟩ := h
  exact allocate t p v (fun i => on i = true) ⟨s,ok,fun i j _ _ => sep i j⟩

theorem full_cost (t : Tree) : t.removed t.full = 0 := by
  induction t with
  | leaf => rfl
  | tap => rfl
  | both a b ha hb | either a b ha hb =>
    change a.removed a.full + b.removed b.full = 0
    rw [ha,hb]

theorem min_cost (t : Tree) (cap : Nat) (v : Reading)
    (x : t.Input) (h : ¬t.holds v x) : t.price cap v ≤ t.removed x := by
  induction t with
  | leaf =>
    change ¬(x = true) at h
    change min cap 1 ≤ leafDebt x
    unfold leafDebt
    split
    · contradiction
    omega
  | tap k =>
    change ¬(v k = true) at h
    change (if v k then cap else 0) ≤ 0
    rw [ite_eq_right h]
  | both a b ha hb =>
    change min (a.price cap v) (b.price cap v) ≤ a.removed x.1 + b.removed x.2
    by_cases e : a.holds v x.1
    · have := hb x.2 (fun y => h ⟨e,y⟩)
      omega
    · have := ha x.1 e
      omega
  | either a b ha hb =>
    change min cap (a.price cap v + b.price cap v) ≤ a.removed x.1 + b.removed x.2
    have := ha x.1 (fun y => h (Or.inl y))
    have := hb x.2 (fun y => h (Or.inr y))
    omega

theorem deletion (t : Tree) (cap : Nat) (v : Reading) (h : t.price cap v < cap) :
    ∃ x : t.Input, ¬t.holds v x ∧ t.removed x = t.price cap v := by
  induction t with
  | leaf =>
    change min cap 1 < cap at h
    refine ⟨false,by change ¬ (false = true); decide,?_⟩
    change 1 = min cap 1
    omega
  | tap k =>
    change (if v k then cap else 0) < cap at h
    refine ⟨(),?_,?_⟩
    · change ¬ (v k = true)
      intro e
      simp [e] at h
    · change 0 = if v k then cap else 0
      split <;> simp_all
  | both a b ha hb =>
    change min (a.price cap v) (b.price cap v) < cap at h
    by_cases e : a.price cap v ≤ b.price cap v
    · obtain ⟨x,hx,dx⟩ := ha (by omega)
      refine ⟨(x,b.full),fun y => hx y.1,?_⟩
      change a.removed x + b.removed b.full = min (a.price cap v) (b.price cap v)
      rw [dx,b.full_cost]
      omega
    · obtain ⟨x,hx,dx⟩ := hb (by omega)
      refine ⟨(a.full,x),fun y => hx y.2,?_⟩
      change a.removed a.full + b.removed x = min (a.price cap v) (b.price cap v)
      rw [dx,a.full_cost]
      omega
  | either a b ha hb =>
    change min cap (a.price cap v + b.price cap v) < cap at h
    obtain ⟨x,hx,dx⟩ := ha (by omega)
    obtain ⟨y,hy,dy⟩ := hb (by omega)
    refine ⟨(x,y),fun z => Or.elim z hx hy,?_⟩
    change a.removed x + b.removed y = min cap (a.price cap v + b.price cap v)
    rw [dx,dy]
    omega

def Below (a b : Reading) := ∀ k, a k = true → b k = true

theorem mono_holds (t : Tree) {a b : Reading} (ab : Below a b) (x : t.Input) :
    t.holds a x → t.holds b x := by
  induction t with
  | leaf => exact id
  | tap k => exact ab k
  | both s r hs hr => exact fun h => ⟨hs x.1 h.1,hr x.2 h.2⟩
  | either s r hs hr => exact fun h => Or.imp (hs x.1) (hr x.2) h

theorem mono_price (t : Tree) (cap : Nat) {a b : Reading} (ab : Below a b) :
    t.price cap a ≤ t.price cap b := by
  by_cases h : t.price cap b < cap
  · obtain ⟨x,hx,dx⟩ := t.deletion cap b h
    rw [← dx]
    exact t.min_cost cap a x (fun e => hx (t.mono_holds ab x e))
  · have hu : t.price cap a ≤ cap := by
      clear h
      induction t with
      | leaf => exact min_le_left _ _
      | tap k =>
        change (if a k then cap else 0) ≤ cap
        split <;> omega
      | both s r hs _ => exact le_trans (min_le_left _ _) hs
      | either s r _ _ => exact min_le_left _ _
    omega

noncomputable def linked (t u : Tree) (v : Reading) (w : Bool → Reading)
    (a : t.Input) (b : u.Input) : Prop := u.holds (w (decide (t.holds v a))) b

def DisjointRows (t : Tree) (x : Fin p → t.Input) :=
  ∀ i j, i ≠ j → t.disj (x i) (x j)

def Together (t u : Tree) (v : Fin p → Reading) (w : Fin p → Bool → Reading) :=
  ∃ a : Fin p → t.Input, ∃ b : Fin p → u.Input,
    t.DisjointRows a ∧ u.DisjointRows b ∧ ∀ i, t.linked u (v i) (w i) (a i) (b i)

theorem together_of_packed (t u : Tree) (v : Fin p → Reading) (w : Fin p → Bool → Reading)
    (mono : ∀ i, Below (w i false) (w i true))
    (h : Rank.Packed (fun i => t.price p (v i)) (fun i f => u.price p (w i f))) :
    t.Together u v w := by
  obtain ⟨on,hc,hz⟩ := h
  obtain ⟨a,ha,da⟩ := t.assigned_witnesses v on hc
  obtain ⟨b,hb,db⟩ := u.assigned_witnesses (fun i => w i (on i)) (fun _ => true) hz
  refine ⟨a,b,da,db,fun i => ?_⟩
  have hu : u.holds (w i (on i)) (b i) := hb i rfl
  unfold linked
  by_cases ht : t.holds (v i) (a i)
  · rw [decide_eq_true ht]
    cases he : on i <;> rw [he] at hu
    · exact u.mono_holds (mono i) _ hu
    · exact hu
  · rw [decide_eq_false ht]
    have he : on i = false := Bool.eq_false_iff.mpr (fun e => ht (ha i e))
    rw [he] at hu
    exact hu

theorem local_bound (t u : Tree) (v : Fin p → Reading) (w : Fin p → Bool → Reading)
    (mono : ∀ i, Below (w i false) (w i true))
    {D : Fin p → Nat} {x : Nat} {d : Fin p → Int} {s r : Fin p → Nat}
    (upper : ∀ i, (D i : Int) ≤ (x : Int) + d i)
    (fit : Rank.Fits d s r) (absent : ¬t.Together u v w) :
    ∃ i, ∃ a : t.Input, ∃ b : u.Input,
      ¬ t.linked u (v i) (w i) a b ∧ D i + t.removed a + u.removed b ≤ x + (p-1) := by
  have no := mt (t.together_of_packed u v w mono) absent
  obtain ⟨i,flag,clip,hz,bound⟩ := Rank.last_bound upper fit no
  obtain ⟨b,hb,db⟩ := u.deletion p (w i flag) hz
  refine ⟨i,?_⟩
  cases flag with
  | false =>
    obtain ⟨a,ha,da⟩ := t.deletion p (v i) (clip rfl)
    refine ⟨a,b,?_,?_⟩
    · unfold linked
      rw [decide_eq_false ha]
      exact hb
    · rw [da,db]
      exact bound
  | true =>
    refine ⟨t.full,b,?_,?_⟩
    · unfold linked
      cases decide (t.holds (v i) t.full)
      · exact fun h => hb (u.mono_holds (mono i) _ h)
      · exact hb
    · rw [t.full_cost,db]
      exact bound

theorem price_le_iff (t : Tree) (v : Reading) {cap k : Nat} (small : k < cap) :
    t.price cap v ≤ k ↔ ∃ x : t.Input, ¬t.holds v x ∧ t.removed x ≤ k := by
  constructor
  · intro h
    obtain ⟨x,hx,e⟩ := t.deletion cap v (h.trans_lt small)
    exact ⟨x,hx,e.le.trans h⟩
  · rintro ⟨x,hx,h⟩
    exact (t.min_cost cap v x hx).trans h

end Tree
end LocalTree
#print axioms LocalTree.weaken
#print axioms LocalTree.tally_sum
#print axioms LocalTree.tally_step
#print axioms LocalTree.divide
#print axioms LocalTree.Tree.allocate
#print axioms LocalTree.Tree.assigned_witnesses
#print axioms LocalTree.Tree.full_cost
#print axioms LocalTree.Tree.min_cost
#print axioms LocalTree.Tree.deletion
#print axioms LocalTree.Tree.mono_holds
#print axioms LocalTree.Tree.mono_price
#print axioms LocalTree.Tree.together_of_packed
#print axioms LocalTree.Tree.local_bound
#print axioms LocalTree.Tree.price_le_iff
