module
public import Mathlib.Data.Fintype.EquivFin
@[expose] public section

namespace Rank

variable {p : Nat}

def Separate (s : Fin p → Nat) : Prop :=
  ∀ i j, s i = s j → i = j

/-- Zero-based, distinct slots in the initial segments of the selected rows. -/
def Assigned (cost : Fin p → Nat) (on : Fin p → Bool) : Prop :=
  ∃ s : Fin p → Nat, Separate s ∧ ∀ i, on i = true → s i < cost i

/-- c is the last shared column; z is the output after fixing that column. -/
def Packed (c : Fin p → Nat) (z : Fin p → Bool → Nat) : Prop :=
  ∃ on, Assigned c on ∧ Assigned (fun i => z i (on i)) (fun _ => true)

/-- Both charges used by the stop are below p, even with p-clipped prices. -/
def Stop (D c : Fin p → Nat) (z : Fin p → Bool → Nat) (b : Nat) : Prop :=
  ∃ (i : Fin p) (flag : Bool), (flag = false → c i < p) ∧ z i flag < p ∧
    D i + (if flag then 0 else c i) + z i flag ≤ b

def Fits (d : Fin p → Int) (s t : Fin p → Nat) : Prop :=
  Separate s ∧ Separate t ∧ ∀ i, s i < p ∧ t i < p ∧ d i + (s i : Int) ≤ (t i : Int)

theorem reverse_separate (t : Fin p → Nat) (ht : Separate t) (small : ∀ i, t i < p) :
    Separate (fun i => p - 1 - t i) := by
  intro i j he
  change p - 1 - t i = p - 1 - t j at he
  have := small i
  have := small j
  apply ht
  omega

theorem last_bound {D c : Fin p → Nat} {z : Fin p → Bool → Nat}
    {x : Nat} {d : Fin p → Int} {s t : Fin p → Nat}
    (upper : ∀ i, (D i : Int) ≤ (x : Int) + d i)
    (fit : Fits d s t) (absent : ¬Packed c z) : Stop D c z (x + (p-1)) := by
  obtain ⟨hs,ht,h⟩ := fit
  let on : Fin p → Bool := fun i => decide (s i < c i)
  have chosen : Assigned c on := by
    exact ⟨s, hs, fun _ hi => of_decide_eq_true hi⟩
  have fail : ∃ i, z i (on i) ≤ p - 1 - t i := by
    by_contra hn
    refine absent ⟨on,chosen,_,reverse_separate t ht (fun i => (h i).2.1),?_⟩
    intro i _
    exact lt_of_not_ge (fun he => hn ⟨i,he⟩)
  obtain ⟨i,hi⟩ := fail
  obtain ⟨hs',ht',hfit⟩ := h i
  specialize upper i
  have off : on i = false → c i ≤ s i := by
    intro hf
    exact le_of_not_gt (fun hlt => Bool.false_ne_true (hf.symm.trans (decide_eq_true hlt)))
  refine ⟨i,on i, fun hf => (off hf).trans_lt hs', by omega, ?_⟩
  split
  · omega
  · rename_i hno
    have hpay := off (Bool.eq_false_iff.mpr hno)
    omega

/-- Two slots per row, one copy in each orientation. -/
theorem directed_fit {d : Fin p → Int} {a b : Fin p → Nat}
    (ha : Separate a) (hb : Separate b)
    (small : ∀ i, a i < p ∧ b i < p)
    (cover : ∀ i, ((p-1 : Nat) : Int) + d i ≤ (a i : Int) + (b i : Int)) :
    Fits d (fun i => p - 1 - a i) b := by
  refine ⟨reverse_separate a ha (fun i => (small i).1),hb,?_⟩
  intro i
  obtain ⟨hai,hbi⟩ := small i
  specialize cover i
  dsimp only
  exact ⟨by omega,hbi,by omega⟩

namespace Examples

def lookup (v : List Nat) (i : Fin 16) := v[i.val]?.getD 16

def d1 (i : Fin 16) : Int :=
  if i.val = 0 then 15 else if i.val < 4 then 6 else if i.val < 15 then -3 else -10

def d2 (i : Fin 16) : Int :=
  if i.val < 2 then 7 else if i.val = 2 then 6 else if i.val = 3 then -1 else -2

def s1 := lookup [0,1,2,3,4,5,6,7,8,9,11,12,13,14,15,10]
def t1 := lookup [15,7,8,9,1,2,3,4,5,6,10,11,12,13,14,0]
def s2 := lookup [0,1,9,10,2,3,4,5,6,7,8,11,12,13,14,15]
def t2 := lookup [7,8,15,9,0,1,2,3,4,5,6,10,11,12,13,14]

theorem fit1 : Fits d1 s1 t1 := by
  unfold Fits Separate
  exact ⟨by decide, by decide, by decide⟩

theorem fit2 : Fits d2 s2 t2 := by
  unfold Fits Separate
  exact ⟨by decide, by decide, by decide⟩

theorem two_tails {D c : Fin 16 → Nat} {z : Fin 16 → Bool → Nat} {x : Nat}
    (bound : (∀ i, (D i : Int) ≤ (x : Int) + d1 i) ∨
             (∀ i, (D i : Int) ≤ (x : Int) + d2 i))
    (absent : ¬Packed c z) : Stop D c z (x+15) := by
  rcases bound with h|h
  · exact last_bound h fit1 absent
  · exact last_bound h fit2 absent

end Examples
end Rank

#print axioms Rank.reverse_separate
#print axioms Rank.last_bound
#print axioms Rank.directed_fit
#print axioms Rank.Examples.fit1
#print axioms Rank.Examples.fit2
#print axioms Rank.Examples.two_tails

namespace Rank
open scoped Classical

/-- A price table on a prefix type A and a suffix type B. -/
def IsTable {A B : Type} [Preorder A] [Preorder B] (q : Nat) (c : A → B → Nat) :=
  (∀ a b, c a b ≤ q) ∧
  ∀ a a' b b', a ≤ a' → b ≤ b' → c a b ≤ c a' b'

/-- Prescribe the exchanged values on two incomparable prefixes, extending
    monotonically to all prefixes. Outside these two, the old prices need not survive. -/
theorem exchange_prefix {A B : Type} [Preorder A] [Preorder B] {q : Nat}
    {c : A → B → Nat} (hc : IsTable q c) {u v : A} (hu : ¬u ≤ v) (hv : ¬v ≤ u) :
    ∃ c' : A → B → Nat, IsTable q c' ∧
      (∀ b, c' u b = c v b) ∧ (∀ b, c' v b = c u b) := by
  let g (a : A) (b : B) := max (if u ≤ a then c v b else 0) (if v ≤ a then c u b else 0)
  refine ⟨g, ⟨?_,?_⟩, ?_, ?_⟩
  · intro a b
    have h1 := hc.1 u b
    have h2 := hc.1 v b
    unfold g
    split <;> split <;> omega
  · intro a a' b b' ha hb
    have h1 := hc.2 u u b b' (le_refl u) hb
    have h2 := hc.2 v v b b' (le_refl v) hb
    unfold g
    apply max_le_max
    · by_cases h : u ≤ a
      · simp only [ite_eq_left h, ite_eq_left (h.trans ha),h2]
      · simp [h]
    · by_cases h : v ≤ a
      · simp only [ite_eq_left h, ite_eq_left (h.trans ha),h1]
      · simp [h]
  · intro b
    simp [g,hv]
  · intro b
    simp [g,hu]

variable {p : Nat}

def charge (f : Bool) (n : Nat) := if f then 0 else n

/-- Transfer two histories in opposite directions. A decreasing row formerly
    true is protected by slot zero. An increasing row formerly false can use
    its original price as a spare slot. All other rows keep their original flags. -/
theorem transfer {price next slot : Fin p → Nat} {on : Fin p → Bool}
    {l h : Fin p} (distinct : l ≠ h) (sep : Separate slot)
    (ok : ∀ i, on i = true → slot i < price i)
    (down : next l ≤ price l) (up : price h ≤ next h)
    (same : ∀ i, i ≠ l → i ≠ h → next i = price i)
    (low : on l = true → slot l = 0)
    (high : on h = false → slot h ≤ price h) :
    ∃ f, Assigned next f ∧
      (f l = true → on l = true) ∧ (on h = true → f h = true) ∧
      (∀ i, i ≠ l → i ≠ h → f i = on i) ∧
      ∀ i, charge (f i) (next i) ≤ charge (on i) (price i) := by
  let f (i : Fin p) := if i = l then on i && decide (0 < next i)
    else if i = h then decide (slot i < next i) else on i
  have fl : f l = (on l && decide (0 < next l)) := by simp [f]
  have fh : f h = decide (slot h < next h) := by simp [f,Ne.symm distinct]
  have stable (i : Fin p) (a : i ≠ l) (b : i ≠ h) : f i = on i := by simp [f,a,b]
  refine ⟨f, ⟨slot,sep,?_⟩,?_,?_,stable,?_⟩
  · intro i hfi
    by_cases a : i = l
    · subst i
      rw [fl,Bool.and_eq_true] at hfi
      rw [low hfi.1]
      exact of_decide_eq_true hfi.2
    by_cases b : i = h
    · subst i
      rw [fh] at hfi
      exact of_decide_eq_true hfi
    rw [same i a b]
    exact ok i ((stable i a b).symm.trans hfi)
  · rw [fl,Bool.and_eq_true]
    exact And.left
  · intro ho
    rw [fh]
    exact decide_eq_true ((ok h ho).trans_le up)
  · intro i
    by_cases a : i = l
    · subst i
      rw [fl]
      cases e : on l <;> simp [charge]
      · exact down
    by_cases b : i = h
    · subst i
      rw [fh]
      cases e : on h
      · have := high e
        simp [charge]
        split <;> omega
      · have := ok h e
        simp [charge,this.trans_le up]
    rw [stable i a b,same i a b]

end Rank
#print axioms Rank.exchange_prefix
#print axioms Rank.transfer

namespace Rank
variable {p : Nat} {S : Type} [Preorder S]

def Moved (l h : Fin p) (old new : Fin p → S) :=
  new l ≤ old l ∧ old h ≤ new h ∧ ∀ i, i ≠ l → i ≠ h → new i = old i

/-- A single propagation step, including the prefix order for the next call. -/
theorem propagate {old new : Fin p → S} {l h : Fin p}
    (distinct : l ≠ h) (m : Moved l h old new)
    {price : S → Nat} (mono : Monotone price)
    {step : S → Bool → S}
    (extend : ∀ a b u v, a ≤ b → (u = true → v = true) → step a u ≤ step b v)
    {slot : Fin p → Nat} {on : Fin p → Bool} (sep : Separate slot)
    (ok : ∀ i, on i = true → slot i < price (old i))
    (low : on l = true → slot l = 0)
    (high : on h = false → slot h ≤ price (old h)) :
    ∃ f, Assigned (fun i => price (new i)) f ∧
      Moved l h (fun i => step (old i) (on i)) (fun i => step (new i) (f i)) ∧
      ∀ i, charge (f i) (price (new i)) ≤ charge (on i) (price (old i)) := by
  obtain ⟨f,hf,fl,fh,same,hcost⟩ := transfer
    (price := fun i => price (old i)) (next := fun i => price (new i))
    distinct sep ok (mono m.1) (mono m.2.1)
    (fun i a b => congrArg price (m.2.2 i a b)) low high
  refine ⟨f,hf,⟨extend _ _ _ _ m.1 fl,extend _ _ _ _ m.2.1 fh,?_⟩,hcost⟩
  intro i a b
  dsimp only
  rw [m.2.2 i a b,same i a b]

end Rank
#print axioms Rank.propagate
