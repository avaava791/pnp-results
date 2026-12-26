import Partition

namespace GatePartition
open List

theorem price_cons {V : Type} (g : List V) (p : List (List V)) (w : V → Nat) :
    price w (g :: p) = (g.length-1) * (g.map w).sum + price w p := rfl

/-- If another block is possible, detach the first element of a nonsingleton
    block. This preserves the exact flattened order and never increases cost. -/
theorem split_once {V : Type} (p : List (List V)) (w : V → Nat)
    (ne : ∀ g ∈ p, g ≠ []) (room : p.length < p.flatten.length) :
    ∃ z : List (List V), z.flatten = p.flatten ∧ z.length = p.length+1 ∧
      (∀ g ∈ z, g ≠ []) ∧ price w z ≤ price w p := by
  induction p with
  | nil => simp at room
  | cons g p ih =>
    have tail := fun h hh => ne h (mem_cons_of_mem _ hh)
    obtain ⟨a,g,rfl⟩ := List.exists_cons_of_ne_nil (ne g (by simp))
    cases g with
    | nil =>
      have smaller : p.length < p.flatten.length := by simpa using room
      obtain ⟨z,flat,len,valid,bound⟩ := ih tail smaller
      refine ⟨[a] :: z,by simp [flat],by simp [len],?_,?_⟩
      · exact forall_mem_cons.mpr ⟨by simp,valid⟩
      · rw [price_cons,price_cons]
        exact Nat.add_le_add_left bound _
    | cons b rest =>
      refine ⟨[a] :: (b :: rest) :: p,rfl,rfl,?_,?_⟩
      · exact forall_mem_cons.mpr ⟨by simp,forall_mem_cons.mpr ⟨by simp,tail⟩⟩
      · rw [price_cons,price_cons,price_cons]
        simp only [length_cons,length_nil,Nat.add_sub_cancel,Nat.sub_self,Nat.zero_mul,Nat.zero_add]
        apply Nat.add_le_add_right
        apply Nat.mul_le_mul (Nat.le_succ rest.length)
        conv => rhs; rw [map_cons,sum_cons]
        exact Nat.le_add_left _ _

theorem refine_price {V : Type} (p : List (List V)) (b : Nat) (w : V → Nat)
    (ne : ∀ g ∈ p, g ≠ []) (lo : p.length ≤ b) (hi : b ≤ p.flatten.length) :
    ∃ z : List (List V), z.flatten.Perm p.flatten ∧ z.length = b ∧
      (∀ g ∈ z, g ≠ []) ∧ price w z ≤ price w p := by
  by_cases eq : p.length = b
  · exact ⟨p,.refl _,eq,ne,Nat.le_refl _⟩
  obtain ⟨y,flat,len,valid,bound⟩ := split_once p w ne (by omega)
  have next : b ≤ y.flatten.length := by rw [flat]; exact hi
  obtain ⟨z,perm,sz,nonempty,cost⟩ := refine_price y b w valid (by omega) next
  rw [flat] at perm
  exact ⟨z,perm,sz,nonempty,Nat.le_trans cost bound⟩
termination_by b - p.length
decreasing_by omega

theorem uniform_sum {V : Type} (g : List V) (t : Nat) :
    (g.map (fun _ => t)).sum = t * g.length := by
  induction g with
  | nil => simp
  | cons a g ih => rw [map_cons,sum_cons,ih,length_cons,Nat.mul_succ,Nat.add_comm]

theorem uniform_block {V : Type} (g : List V) (q t : Nat) :
    t*(2*q*g.length) ≤ (g.length-1) * (g.map (fun _ => t)).sum + t*(q*(q+1)) := by
  rw [uniform_sum]
  cases g with
  | nil => simp
  | cons _ g =>
    have h := Nat.mul_le_mul_left t (GateTuran.quadratic g.length q)
    rw [Nat.mul_add t, Nat.mul_comm (g.length+1) g.length,
        ← Nat.mul_left_comm g.length t (g.length+1)] at h
    rw [length_cons,Nat.add_sub_cancel]
    exact h

/-- Sum the integer supporting-line inequality for every block. -/
theorem uniform {V : Type} (p : List (List V)) (q t : Nat) :
    t*(2*q*p.flatten.length) ≤ price (fun _ => t) p + t*(p.length*q*(q+1)) := by
  induction p with
  | nil => simp [price]
  | cons g p ih =>
    have h := uniform_block g q t
    rw [flatten_cons,length_append,Nat.mul_add (2*q) g.length p.flatten.length,
        Nat.mul_add t (2*q*g.length) _,price_cons,length_cons,
        Nat.succ_mul p.length q,Nat.add_mul (p.length*q) q (q+1),
        Nat.mul_add t (p.length*q*(q+1)) _]
    omega

end GatePartition
