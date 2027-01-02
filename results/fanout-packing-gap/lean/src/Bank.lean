module
public import Complete
@[expose] public section
namespace Lower
open LocalTree Tree Profile Enumeration
open scoped Classical

/-- Add n independent private leaves, each guarded by a fresh copy of g. -/
def bank (t g : Tree) : Nat → Tree
  | 0 => t
  | n+1 => .either (bank t g n) (.both .leaf g)

variable {k p : Nat} {t g : Tree}

def legal (k : Nat) (t : Tree) :=
  ∃ x : Sig (k+1) 0 0, Enc Fin.val (Fin.last k) t x

theorem bank_ok (ht : legal k t) (hg : legal k g) (n : Nat) : legal k (bank t g n) := by
  induction n with
  | zero => exact ht
  | succ n ih =>
    obtain ⟨_,a⟩ := ih
    obtain ⟨_,b⟩ := hg
    exact ⟨_,.step false a (.step true .base b)⟩

theorem bank_price (n cap : Nat) (v : Reading) (active : Prop)
    [Decidable active] (on : active → ∀ x, g.holds v x) :
    min cap (t.price cap v + if active then n else 0) ≤ (bank t g n).price cap v := by
  induction n with
  | zero => simp [bank]
  | succ n ih =>
    rw [bank,price,price,price]
    by_cases a : active
    · have high : cap ≤ g.price cap v := by
        by_contra! low
        obtain ⟨x,no,_⟩ := g.deletion _ _ low
        exact no (on a x)
      rw [ite_eq_left a] at ih ⊢
      omega
    · rw [ite_eq_right a] at ih ⊢
      omega

def debt (D : Fin p → Nat) (a : Fin p → Bool) :=
  ∑ i, if a i then D i else 0

theorem bank_charge {B w : Nat} (D : Fin p → Nat) (v : Fin p → Reading)
    (prev : ∀ a, Able t v a → debt D a ≤ B)
    (guarded : ∀ i x, g.holds (v i) x → D i ≤ w)
    (n : Nat) (a : Fin p → Bool) (ok : Able (bank t g n) v a) :
    debt D a ≤ B+n*w := by
  induction n generalizing a with
  | zero => simpa using prev _ ok
  | succ n ih =>
    obtain ⟨b,l,r⟩ := (either_iff _ _ _ _).mp ok
    let A := fun i => a i && b i
    let C := fun i => a i && !(b i)
    have ha := ih A l
    have eq : debt D a = debt D A + debt D C := by
      unfold debt
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      cases ai : a i <;> cases bi : b i <;> simp [A,C,ai,bi]
    obtain ⟨leaf,act⟩ := (both_iff _ _ _ _).mp r
    obtain ⟨x,_,yes⟩ := act
    have cnt : (Finset.univ.filter fun i => C i = true).card ≤ 1 := capacity 0 v _ leaf
    have hc : debt D C ≤ w := by
      rw [debt,← Finset.sum_filter]
      calc
        _ ≤ ∑ _i ∈ Finset.univ.filter (fun i => C i = true), w := by
          apply Finset.sum_le_sum
          exact fun i hi => guarded i _ (yes i (Finset.mem_filter.mp hi).2)
        _ ≤ w := by
          rw [Finset.sum_const]
          exact (Nat.mul_le_mul_right _ cnt).trans (Nat.one_mul _).le
    rw [Nat.succ_mul]
    omega

#print axioms bank_ok
#print axioms bank_price
#print axioms bank_charge
end Lower
