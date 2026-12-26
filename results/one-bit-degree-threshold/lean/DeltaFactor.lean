import DeltaCore

/- One factor can be sent as the auxiliary bit. The private circuit
   recomputes the other factor, including all parity blocks, and uses
   one AND. No lower bound on the standalone cost is needed here. -/
namespace DeltaFactor
open Cone HalfFamily DeltaForm DeltaCore TailMin

theorem factor_cost (n c : Nat) (pos : 1 ≤ n) :
    solo (3*n) (fun x => sum n c (pack x)) ≤ 2*n-1 := by
  have build (t : Nat) (ht : 1 ≤ t) :
      Aggregate.Realizes (2*t-1) (fun x _ => sum t c (pack x)) := by
    induction t with
    | zero => omega
    | succ t ih =>
      have prod := Aggregate.join (Aggregate.raw (3*t)) (Aggregate.raw (3*t+c)) Bool.and
      by_cases small : t = 0
      · subst t
        simpa [sum,term,pack] using prod
      have step := Aggregate.join (ih (by omega)) prod Bool.xor
      rw [show 2*t-1+(0+0+1)+1 = 2*(t+1)-1 by omega] at step
      exact step
  obtain ⟨D,l,v⟩ := Aggregate.circuit (build n pos)
  exact Nat.le_trans (solo_le (D:=D) (fun x _ => v x [])) (Nat.le_of_eq l)

theorem fee_and (N : Nat) (u v : Bits → Bool) :
    fee N u (fun x => u x && v x) ≤ solo N v + 1 := by
  obtain ⟨C,len,ok⟩ := solo_optimal N v
  let D : Circuit := ⟨KeepChild.patch Bool.and C,.gate 0⟩
  apply TailMin.iff_le.mp
  refine ⟨D,by change (KeepChild.patch Bool.and C).length ≤ _; rw [KeepChild.patch_size,len]; exact Nat.le_refl _,?_⟩
  intro x hx
  have e : eval (TailTable.change KeepChild.clear C) x [u x] = eval C x [] := by
    apply TailTable.change_ok
    intro s w
    cases w <;> rfl
  exact congrArg (fun b => u x && b) (e.trans (ok x hx))

/-- Preprocessing can use k gates. This covers arbitrary sequences
    of parity splits, whether or not the block sizes are uniform. -/
theorem bound (n N k : Nat) (pos : 1 ≤ n) (P : Bits → Bits)
    (cost : ∀ f, solo N (fun x => f (P x)) ≤ solo (3*n) f + k) :
    solo N (fun x => sum n 1 (pack (P x))) < 4*n-1+k ∧
    fee N (fun x => sum n 1 (pack (P x))) (fun x => Q n (P x)) ≤
      (4*n-1+k)-(2*n-1) := by
  have cap (c : Nat) : solo N (fun x => sum n c (pack (P x))) ≤ 2*n-1+k :=
    Nat.le_trans (cost (fun x => sum n c (pack x)))
      (Nat.add_le_add_right (factor_cost n c pos) k)
  constructor
  · have h := cap 1; omega
  · have h := cap 2
    exact Nat.le_trans (fee_and N _ (fun x => sum n 2 (pack (P x)))) (by omega)

end DeltaFactor
