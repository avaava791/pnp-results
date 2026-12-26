import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bits
import Mathlib.Logic.Encodable.Pi

/- Binary CNF convention of Complexitylib 6a5fb39b1da3, formal abstracts
   Encoding and CookLevinAbstract (Samuel Schlesinger, Apache-2.0).
   The injectivity and finite search proofs below are local. -/
namespace PNP

abbrev Literal := ℕ × Bool
abbrev Clause := List Literal
abbrev Formula := List Clause

def Satisfiable (φ : Formula) : Prop :=
  ∃ τ : ℕ → Bool, ∀ c ∈ φ, ∃ l ∈ c, τ l.1 = l.2

def frame (w : List Bool) : List Bool := w.flatMap (fun b => [true,b]) ++ [false]
def many {α : Type} (e : α → List Bool) (xs : List α) : List Bool :=
  xs.flatMap (frame ∘ e)
def lit (p : Literal) := frame p.1.bits ++ [p.2]
def encodeCNF : Formula → List Bool := many (many lit)

theorem split {a b x y : List Bool} (h : frame a ++ x = frame b ++ y) :
    a = b ∧ x = y := by
  induction a generalizing b with
  | nil => cases b <;> simp [frame] at h ⊢; exact h
  | cons u a ih =>
    cases b with
    | nil => simp [frame] at h
    | cons v b =>
      change true :: u :: (frame a ++ x) = true :: v :: (frame b ++ y) at h
      have h' := (List.cons.inj h).2
      obtain ⟨rfl,h''⟩ := List.cons.inj h'
      obtain ⟨rfl,rfl⟩ := ih h''
      exact ⟨rfl,rfl⟩

theorem many_inj {α : Type} {e : α → List Bool} (he : Function.Injective e) :
    Function.Injective (many e) := by
  intro a b h
  induction a generalizing b with
  | nil => cases b <;> simp [many,frame] at h ⊢
  | cons u a ih =>
    cases b with
    | nil => simp [many,frame] at h
    | cons v b =>
      change frame (e u) ++ many e a = frame (e v) ++ many e b at h
      obtain ⟨hu,ha⟩ := split h
      rw [he hu, ih ha]

theorem bits_inj : Function.Injective Nat.bits := by
  intro n m
  induction n using Nat.strong_induction_on generalizing m with
  | h n ih =>
    intro h
    have hb : n.bodd = m.bodd := by rw [Nat.bodd_eq_bits_head, h, Nat.bodd_eq_bits_head]
    have ht : n.div2 = m.div2 := by
      by_cases hn : n = 0
      · have hm : m = 0 := by
          by_contra hp
          have e : m.bits = [] := h.symm.trans (by simp [hn])
          -- A nonzero natural has a nonempty bit list.
          have h2 : m.bits ≠ [] := by
            let k := m / 2
            have hm2 : m = 2*k ∨ m = 2*k+1 := by unfold k; omega
            rcases hm2 with hk|hk
            · rw [show m = 2*k by omega, Nat.bit0_bits k (by omega)]; simp
            · rw [show m = 2*k+1 by omega, Nat.bit1_bits]; simp
          exact h2 e
        rw [hm,hn]
      · apply ih n.div2 (by rw [Nat.div2_val]; omega)
        rw [Nat.div2_bits_eq_tail,h,Nat.div2_bits_eq_tail]
    exact (Nat.bodd_add_div2 n).symm.trans (by rw [hb,ht,Nat.bodd_add_div2])

theorem encode_inj : Function.Injective encodeCNF := by
  apply many_inj
  apply many_inj
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  obtain ⟨h₁,h₂⟩ := split (a:=i.bits) (b:=j.bits) (x:=[a]) (y:=[b]) h
  rw [bits_inj h₁,(List.cons.inj h₂).1]

def encCNF : Formula ↪ List Bool := ⟨encodeCNF, encode_inj⟩
def encBool : Bool ↪ List Bool := ⟨fun b => [b], by intro a b h; injection h⟩

def vars (φ : Formula) : List ℕ := φ.flatMap (fun c => c.map Prod.fst)

def satBit (φ : Formula) : Bool :=
  (vars φ).sublists.any fun t =>
    φ.all fun c => c.any fun l => decide ((decide (l.1 ∈ t)) = l.2)

theorem satBit_true (φ : Formula) : satBit φ = true ↔ Satisfiable φ := by
  unfold satBit
  simp only [List.any_eq_true, List.all_eq_true, decide_eq_true_iff]
  constructor
  · rintro ⟨t, _, h⟩
    exact ⟨fun i => decide (i ∈ t), h⟩
  · rintro ⟨τ,h⟩
    refine ⟨(vars φ).filter τ, List.mem_sublists.mpr List.filter_sublist, ?_⟩
    intro c hc
    obtain ⟨l,hl,e⟩ := h c hc
    have hm : l.1 ∈ vars φ := List.mem_flatMap.mpr ⟨c,hc,List.mem_map.mpr ⟨l,hl,rfl⟩⟩
    exact ⟨l,hl,by rw [← e]; cases hτ : τ l.1 <;> simp [List.mem_filter,hm,hτ]⟩

def formula (x : ℕ) : Formula := (Encodable.decode (α:=Formula) x).getD []
theorem formula_onto : Function.Surjective formula := by
  intro φ
  exact ⟨Encodable.encode φ,by simp [formula, Encodable.encodek]⟩

#print axioms encode_inj
#print axioms satBit_true
#print axioms formula_onto
end PNP
