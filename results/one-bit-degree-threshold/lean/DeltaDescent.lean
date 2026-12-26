import DeltaThree
import DeltaFloor

/- Descend in ordinary circuit size while allowing the set of omitted
   inputs to shrink. This avoids assuming exact size for the first target. -/
namespace DeltaDescent
open List HalfFamily Cone DeltaCore TailMin LiftMap

variable {n s : Nat} {S : List Nat} {F : Bits → Bool}

def miss (S : List Nat) (V : Nat → Bool) := S.filter fun i => !V i

def Stable (n s : Nat) (S : List Nat) (F : Bits → Bool) :=
  ∀ V, S.length ≤ s*(miss S V).length → Robust (3*n) (solo (3*n) F) F V

def Found (n s : Nat) :=
  ∃ (S : List Nat) (F : Bits → Bool),
    Valid n S ∧ 3*s ≤ S.length ∧ S.length ≤ n ∧
    4*n ≤ solo (3*n) F + 3 ∧ solo (3*n) F + 1 ≤ 4*n ∧ Stable n s S F

theorem down (big : 3 ≤ n) (pos : 2 ≤ s) (d : Nat)
    (valid : Valid n S) (lo : s^d*(3*s) ≤ S.length) (hi : S.length ≤ n)
    (ok : Carries n S F) (top : solo (3*n) F + 1 ≤ 4*n)
    (cost : solo (3*n) F + 3 ≤ 4*n+d) : Found n s := by
  induction d using Nat.strongRecOn generalizing S F with
  | ind d ih =>
    have lower : 3*s ≤ S.length := by
      have l := Nat.mul_le_mul_right (3*s) (show 1 ≤ s^d from Nat.pow_pos (by omega))
      rw [Nat.one_mul] at l
      exact Nat.le_trans l lo
    have base := DeltaFloor.lower big valid (by omega) ok
    by_cases stop : Stable n s S F
    · exact ⟨S,F,valid,lower,hi,base,top,stop⟩
    apply Classical.byContradiction
    intro none
    apply stop
    intro V many
    have enough : 3 ≤ (miss S V).length :=
      Nat.le_of_mul_le_mul_left
        (Nat.le_trans (show s*3 ≤ S.length by rw [Nat.mul_comm];exact lower) many) (by omega)
    refine ⟨?_,DeltaThree.three ok valid enough⟩
    intro E less
    apply Classical.byContradiction
    intro no
    let G := fun x => eval E x []
    have next : Carries n (miss S V) G := by
      apply chain ok V E
      intro x hx y hy eq same
      exact Classical.byContradiction (fun bad => no ⟨x,hx,y,hy,eq,same,bad⟩)
    have hv : Valid n (miss S V) :=
      ⟨valid.1.filter _,fun a h => valid.2 a (List.mem_filter.mp h).1⟩
    have bound : solo (3*n) G ≤ E.gates.length := solo_le (D:=E) (fun _ _ => rfl)
    have floor := DeltaFloor.lower big hv (by omega) next
    have drop : 0 < d := by omega
    have step : s^(d-1)*(3*s) ≤ (miss S V).length := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < s by omega)
      rw [← Nat.mul_assoc,← Nat.pow_succ',show (d-1).succ = d by omega]
      exact Nat.le_trans lo many
    have small : (miss S V).length ≤ n := Nat.le_trans (List.length_filter_le _ _) hi
    exact none (ih (d-1) (by omega) hv step small next (by omega) (by omega))

theorem found (pos : 2 ≤ s) (eq : n = 3*s^3) : Found n s := by
  have size : 3 ≤ n := by have h : 1 ≤ s^3 := Nat.pow_pos (by omega); omega
  obtain ⟨v,l⟩ := init n
  have u := upper (show 0 < n by omega)
  have e : s^2*(3*s) = n := by rw [eq,Nat.pow_succ s 2];ac_rfl
  exact down size pos 2 v (by omega) (by omega) (self _ _) u (by omega)

end DeltaDescent
