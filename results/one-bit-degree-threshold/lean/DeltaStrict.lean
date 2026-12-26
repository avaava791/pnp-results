import DeltaResponse

/- Strict rational thresholds let a surviving set of size r pass to
   more than r*t/H omitted multipliers at each step. The inequality
   is strict even when the ratio happens to be integral. -/
namespace DeltaStrict
open List HalfFamily Cone DeltaCore TailMin LiftMap DeltaDescent

variable {n H t : Nat} {S : List Nat} {F : Bits → Bool}

def StableAt (n H t : Nat) (S : List Nat) (F : Bits → Bool) :=
  ∀ V, S.length*t < (miss S V).length*H → Robust (3*n) (solo (3*n) F) F V

def FoundAt (n H t : Nat) :=
  ∃ (S : List Nat) (F : Bits → Bool),
    Valid n S ∧ 2 ≤ S.length ∧ S.length ≤ n ∧
    4*n ≤ solo (3*n) F + 3 ∧ solo (3*n) F + 1 ≤ 4*n ∧ StableAt n H t S F

private theorem mass {r d : Nat} (small : t < H)
    (bound : H^(d+1) ≤ r*t^(d+1)) : H ≤ r*t := by
  have pos : 0 < H^d := Nat.pow_pos (by omega)
  have b := Nat.mul_le_mul_left (r*t) (Nat.pow_le_pow_left (Nat.le_of_lt small) d)
  rw [Nat.pow_succ', Nat.pow_succ', ← Nat.mul_assoc] at bound
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans bound b) pos

private theorem next_mass {r q d : Nat} (small : t < H)
    (bound : H^(d+1) ≤ r*t^(d+1)) (cut : r*t < q*H) :
    H^d ≤ q*t^d := by
  rw [Nat.pow_succ',Nat.pow_succ',← Nat.mul_assoc] at bound
  have u := Nat.le_trans bound (Nat.mul_le_mul_right (t^d) (Nat.le_of_lt cut))
  rw [Nat.mul_comm q H,Nat.mul_assoc] at u
  exact Nat.le_of_mul_le_mul_left u (by omega)

theorem down (big : 3 ≤ n) (small : t < H) (d : Nat)
    (valid : Valid n S) (lo : H^(d+1) ≤ S.length*t^(d+1)) (hi : S.length ≤ n)
    (ok : Carries n S F) (top : solo (3*n) F + 1 ≤ 4*n)
    (cost : solo (3*n) F + 3 ≤ 4*n+d) : FoundAt n H t := by
  induction d using Nat.strongRecOn generalizing S F with
  | ind d ih =>
    have m := mass small lo
    have lower : 2 ≤ S.length := by
      apply Nat.le_of_not_lt
      intro fail
      have b := Nat.mul_le_mul_right t (show S.length ≤ 1 by omega)
      rw [Nat.one_mul] at b
      omega
    have base := DeltaFloor.lower big valid lower ok
    by_cases stop : StableAt n H t S F
    · exact ⟨S,F,valid,lower,hi,base,top,stop⟩
    apply Classical.byContradiction
    intro none
    apply stop
    intro V many
    have enough : 2 ≤ (miss S V).length := by
      apply Nat.le_of_not_lt
      intro fail
      have b := Nat.mul_le_mul_right H (show (miss S V).length ≤ 1 by omega)
      rw [Nat.one_mul] at b
      omega
    refine ⟨?_,DeltaResponse.three ok valid enough⟩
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
    have floor := DeltaFloor.lower big hv enough next
    have drop : 0 < d := by omega
    have step : H^(d-1+1) ≤ (miss S V).length*t^(d-1+1) := by
      rw [show d-1+1 = d by omega]
      exact next_mass small lo many
    have short : (miss S V).length ≤ n := Nat.le_trans (List.length_filter_le _ _) hi
    exact none (ih (d-1) (by omega) hv step short next (by omega) (by omega))

theorem found (big : 3 ≤ n) (small : t < H) (paid : H^3 ≤ n*t^3) :
    FoundAt n H t := by
  obtain ⟨v,l⟩ := DeltaCore.init n
  have u := upper (show 0 < n by omega)
  exact down big small 2 v (by rw [l];exact paid) (by omega) (self _ _) u (by omega)

end DeltaStrict
