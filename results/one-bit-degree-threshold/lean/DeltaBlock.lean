import DeltaFactor
import DeltaSharp

/- A costed substitution into every input of a circuit. Any one
   block can be supplied free to the tail via the message port. -/
namespace DeltaBlock
open List HalfFamily Cone TailMin Aggregate Rewire DeltaCore

def Blocks (n N : Nat) (w : Nat → Nat) (P : Bits → Bits) : Prop :=
  (∀ x ∈ cube N, P x ∈ cube n) ∧
  ∀ i < n, Realizes (w i-1) (fun x _ => pack (P x) i)

private def slots : Wire → Wire
  | .input i => .message i
  | .message _ => .fixed false
  | w => w

private theorem prepare (n : Nat) (w : Nat → Nat) (P : Bits → Bits)
    (r : ∀ i < n, Realizes (w i-1) (fun x _ => pack (P x) i))
    (a : Nat) (ha : a < n) (hw : ∀ i < n, 1 ≤ w i) :
    ∃ (gs : List Gate) (out : Nat → Wire),
      gs.length + (w a-1) + n = LiftWeight.total n w ∧
      Provides (fun x => [pack (P x) a]) (fun x => (P x).take n) gs out := by
  let src := fun x => [pack (P x) a]
  have aux (s : List Nat) (sub : ∀ i ∈ s, i < n) (nd : s.Nodup) :
      ∃ (gs : List Gate) (out : Nat → Wire),
        gs.length + (if a ∈ s then w a-1 else 0) + s.length = (s.map w).sum ∧
        ∀ x, ∀ i ∈ s, Cone.read x (src x) (run x (src x) gs) (out i) = pack (P x) i := by
    induction s with
    | nil => exact ⟨[],fun _ => .fixed false,by simp,by simp⟩
    | cons i is ih =>
      obtain ⟨ne,no⟩ := nodup_cons.mp nd
      obtain ⟨gs,out,len,ok⟩ := ih (fun j hj => sub _ (mem_cons_of_mem _ hj)) no
      have hi := sub i mem_cons_self
      have pos := hw _ hi
      by_cases e : i = a
      · subst i
        refine ⟨gs,fun j => if j = a then .message 0 else out j,?_,?_⟩
        · simp [ne] at len ⊢; omega
        · intro x j hj
          dsimp only
          split
          · rename_i eq; subst j; rfl
          · rename_i eq; exact ok x j ((mem_cons.mp hj).resolve_left eq)
      · obtain ⟨front,v,l,good⟩ := r i hi gs
        refine ⟨front ++ gs,fun j => if j=i then v else push front.length (out j),?_,?_⟩
        · simp [Ne.symm e,l]; omega
        · intro x j hj
          dsimp only
          split
          · rename_i eq; subst j; exact good x (src x)
          · rename_i eq; rw [carry]; exact ok x j ((mem_cons.mp hj).resolve_left eq)
  obtain ⟨gs,out,len,val⟩ := aux (range n) (fun _ h => mem_range.mp h) nodup_range
  refine ⟨gs,fun j => if j < n then out j else .fixed false,?_,?_⟩
  · simpa [ha,LiftWeight.total] using len
  · intro x j
    by_cases h : j < n
    · simp only [getElem?_take,h]; exact val x _ (mem_range.mpr h)
    · simp [h,Cone.read,getElem?_take]

theorem port (n N k : Nat) (w : Nat → Nat) (P : Bits → Bits) (f : Bits → Bool)
    (r : Blocks n N w P) (hw : ∀ i < n, 1 ≤ w i) (sum : LiftWeight.total n w = n+k)
    (a : Nat) (ha : a < n) :
    solo N (fun x => pack (P x) a) ≤ w a-1 ∧
    fee N (fun x => pack (P x) a) (fun x => f (P x)) + (w a-1) ≤ solo n f + k := by
  obtain ⟨C,len,v⟩ := circuit (r.2 a ha)
  refine ⟨Nat.le_trans (solo_le (D:=C) (fun x _ => v x [])) (Nat.le_of_eq len),?_⟩
  obtain ⟨gs,out,cost,ok⟩ := prepare n w P r.2 a ha hw
  obtain ⟨D,l,h⟩ := solo_optimal n f
  obtain ⟨K,size,eq⟩ := tail ok (TailTable.change slots D)
  rw [TailTable.length_eq,l] at size
  have hk : fee N (fun x => pack (P x) a) (fun x => f (P x)) ≤ K.gates.length := by
    refine TailMin.iff_le.mp ⟨K,Nat.le_refl _,?_⟩
    intro x hx
    have px := r.1 x hx
    have sz := (cube_mem _ _).mp px
    dsimp only
    rw [eq,← h _ px,take_of_length_le (by omega : (P x).length ≤ n)]
    apply TailTable.change_ok
    intro s z
    cases z <;> rfl
  omega


/-- A limit of the whole multiplier-block family, including nonuniform
    lengths. R is any guaranteed lower bound on the private cost. -/
theorem barrier {n N k R : Nat} {w : Nat → Nat} {P : Bits → Bits}
    (pos : 1 ≤ n) (r : Blocks (3*n) N w P)
    (hw : ∀ i < 3*n, 1 ≤ w i) (sum : LiftWeight.total (3*n) w = 3*n+k)
    (fixed : ∀ i < 3*n, i ∉ DeltaCore.all n → w i = 1)
    (h : ∀ E, solo N E < 4*n-1+k → R ≤ fee N E (fun x => Q n (P x))) :
    let g := 4*n-1+k-R
    2*(4*n+k) ≤ (g+1)*(g+4) := by
  let g := 4*n-1+k-R
  have cap (f : Bits → Bool) : solo N (fun x => f (P x)) ≤ solo (3*n) f + k := by
    obtain ⟨a,b⟩ := port _ _ _ _ _ f r hw sum 0 (by omega)
    have c := TailMin.lower N (fun x => pack (P x) 0) (fun x => f (P x))
    omega
  obtain ⟨a,b⟩ := DeltaFactor.bound n N k pos P cap
  have h₁ := h _ a
  have many : 2*n ≤ g+1 := by unfold g;omega
  have sizes (i : Nat) (hi : i < 3*n) : w i ≤ g+1 := by
    obtain ⟨u,v⟩ := port _ _ _ _ _ (Q n) r hw sum i hi
    have q := DeltaCore.upper (n:=n) pos
    obtain ⟨_,_,room,_⟩ := prepare _ _ _ r.2 _ hi hw
    have low := h _ (by omega : solo N (fun x => pack (P x) i) < 4*n-1+k)
    unfold g; omega
  have total : LiftWeight.total (3*n) w ≤
      LiftWeight.total (3*n) (DeltaWeight.weights (DeltaCore.all n) g) := by
    apply LiftWeight.total_mono
    intro i hi
    unfold DeltaWeight.weights
    split
    · exact sizes i hi
    · rename_i e;exact Nat.le_of_eq (fixed _ hi e)
  obtain ⟨valid,len⟩ := DeltaCore.init n
  rw [sum,DeltaWeight.sum_all valid,len,Nat.mul_comm g n] at total
  have e : 4*n+k ≤ n*(g+4) := by rw [Nat.mul_add, Nat.mul_comm n 4]; omega
  exact Nat.le_trans (Nat.mul_le_mul_left 2 e)
    (by rw [← Nat.mul_assoc];exact Nat.mul_le_mul_right _ many)

end DeltaBlock
