import DeltaResult

/- Read the statement of 'circuits' using only the objects in Cone.lean.
   A size-H target on H+1 bits resists every pair of circuits with
   a strictly cheaper first stage and a large enough proposed saving. -/
namespace DeltaPlain
open List HalfFamily Cone TailMin Ports

theorem circuits (H : Nat) (pos : 1 ≤ H) :
    ∃ C : Circuit, C.gates.length = H ∧
      (∀ A : Circuit, A.gates.length < H →
        ∃ x : List Bool, x.length = H+1 ∧ eval A x [] ≠ eval C x []) ∧
      (∀ E B : Circuit, E.gates.length < H → 972*H^3 ≤ (H-B.gates.length)^4 →
        ∃ x : List Bool, x.length = H+1 ∧ eval B x [eval E x []] ≠ eval C x []) := by
  obtain ⟨q,size,all⟩ := DeltaResult.witness H pos
  obtain ⟨C,l,ok⟩ := solo_optimal (H+1) q
  refine ⟨C,l.trans size,?_,?_⟩
  · intro A small
    apply Classical.byContradiction
    intro no
    have le : solo (H+1) q ≤ A.gates.length := by
      apply solo_le (D:=A)
      intro x hx
      rw [← ok x hx]
      exact Classical.byContradiction fun ne => no ⟨x,(cube_mem _ _).mp hx,ne⟩
    omega
  · intro E B small gain
    apply Classical.byContradiction
    intro no
    let e := fun x => eval E x []
    have bound : fee (H+1) e q ≤ B.gates.length := by
      refine TailMin.iff_le.mp ⟨B,Nat.le_refl _,?_⟩
      intro x hx
      rw [← ok x hx]
      exact Classical.byContradiction fun ne => no ⟨x,(cube_mem _ _).mp hx,ne⟩
    have le : solo (H+1) e ≤ E.gates.length := solo_le (D:=E) (fun _ _ => rfl)
    exact Nat.not_le_of_lt (all e (Nat.lt_of_le_of_lt le small))
      (Nat.le_trans gain (Nat.pow_le_pow_left (Nat.sub_le_sub_left bound H) 4))

/-- If we maximize the saving over both the target and the helper,
    the exact answer is H-1. The two quantifier orders are different. -/
theorem saving_cap {n H : Nat} {q E : Bits → Bool} (sz : solo n q = H)
    (sm : solo n E < H) : H - fee n E q ≤ H-1 := by
  have b := TailMin.lower n E q
  omega

theorem conjunction (H : Nat) (pos : 1 ≤ H) :
    let q := fun x => atom x (range (H+1))
    let E := fun x => atom x (range H)
    solo (H+1) q = H ∧ solo (H+1) E = H-1 ∧ fee (H+1) E q = 1 := by
  intro q E
  have s : Bundles.Family [range (H+1)] (H+1) := by
    refine ⟨by simp [nodup_range],fun i hi => ?_,by simp,?_,by simp⟩
    · simpa using hi
    · intro u hu
      have e : u = range (H+1) := by simpa using hu
      rw [e]
      exact range_ne_nil.mpr (by omega)
  have eq : target [range (H+1)] = q := by funext x; simp [q,target,mix]
  have size := PairBlocks.solo_size s
  rw [eq,Nat.add_sub_cancel] at size
  obtain ⟨A,la,va⟩ := Aggregate.circuit (Aggregate.leaf (s:=range H) (range_ne_nil.mpr (by omega)))
  have le : solo (H+1) E ≤ A.gates.length := solo_le (D:=A) (fun x _ => va x [])
  rw [length_range] at la
  let B : Circuit := ⟨[⟨Bool.and,.message 0,.input H⟩],.gate 0⟩
  have one : fee (H+1) E q ≤ 1 := by
    refine TailMin.iff_le.mp ⟨B,Nat.le_refl _,?_⟩
    intro x _
    change (atom x (range H) && x[H]?.getD false) = atom x (range (H+1))
    rw [range_succ,Aggregate.atom_join]
    simp [atom]
  have b := TailMin.lower (H+1) E q
  exact ⟨size,by omega,by omega⟩

#print axioms circuits
#print axioms saving_cap
#print axioms conjunction
end DeltaPlain
