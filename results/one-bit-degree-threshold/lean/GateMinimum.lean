import Inline

/- Intrinsic joint circuit size for an arbitrary finite tuple of
   Boolean functions. No feasibility hypothesis or default sentinel. -/
namespace GateMinimum
open List HalfFamily Cone Cut Inline Aggregate
variable {V : Type} {ids : List V} {n : Nat} {f : V → Bits → Bool}

theorem fixed (a : Bool) : Realizes 0 (fun _ _ => a) :=
  fun _ => ⟨[],.fixed a,rfl,fun _ _ => rfl⟩

theorem point (y : Bits) (s : List Nat) :
    ∃ (k : Nat) (r : Bits → Bool), Realizes k (fun x _ => r x) ∧
      ∀ x, r x = true ↔ ∀ j ∈ s, x[j]?.getD false = y[j]?.getD false := by
  induction s with
  | nil => exact ⟨0,fun _ => true,fixed true,by simp⟩
  | cons i s ih =>
    obtain ⟨k,r,t,h⟩ := ih
    let op := fun a b : Bool => decide (a = y[i]?.getD false) && b
    exact ⟨_,fun x => op (x[i]?.getD false) (r x),join (raw i) t op,by simp [op,h]⟩

theorem table (n : Nat) (ys : List Bits) (valid : ∀ y ∈ ys, y.length = n) :
    ∃ (k : Nat) (r : Bits → Bool), Realizes k (fun x _ => r x) ∧
      ∀ x : Bits, x.length = n → (r x = true ↔ x ∈ ys) := by
  induction ys with
  | nil => exact ⟨0,fun _ => false,fixed false,by simp⟩
  | cons y ys ih =>
    obtain ⟨k,r,t,h⟩ := ih (fun z hz => valid z (mem_cons_of_mem _ hz))
    obtain ⟨a,u,b,v⟩ := point y (range n)
    refine ⟨_,fun x => u x || r x,join b t Bool.or,?_⟩
    intro x hx
    have hy := valid y mem_cons_self
    have match_iff : u x = true ↔ x = y := by
      rw [v]
      refine ⟨fun e => ext_getElem (hx.trans hy.symm) ?_,by rintro rfl; simp⟩
      intro j lt jt
      have eq := e j (mem_range.mpr (by omega))
      simpa [getElem?_eq_getElem lt,getElem?_eq_getElem jt] using eq
    simp only [Bool.or_eq_true,match_iff,h x hx,mem_cons]

theorem single (n : Nat) (u : Bits → Bool) :
    ∃ C : Circuit, ∀ x ∈ cube n, eval C x [] = u x := by
  obtain ⟨_,r,t,v⟩ := table n ((cube n).filter u)
    (fun y hy => (cube_mem _ _).mp (mem_filter.mp hy).1)
  obtain ⟨C,_,val⟩ := circuit t
  refine ⟨C,fun x hx => ?_⟩
  rw [val,Bool.eq_iff_iff,v x ((cube_mem _ _).mp hx)]
  simp [hx]

theorem finite (ids : List V) (n : Nat) (f : V → Bits → Bool) : ∃ t, Fits ids n f t := by
  let P : Plan V := ⟨[],[],fun i => Classical.choose (single n (f i))⟩
  obtain ⟨gs,out,len,ok⟩ := Inline.compile P ids
  exact ⟨_,gs,out,Nat.le_refl _,fun x hx i hi =>
    (ok x i hi).trans (Classical.choose_spec (single n (f i)) x hx)⟩

theorem relax {a b : Nat} (t : Fits ids n f a) (le : a ≤ b) : Fits ids n f b := by
  obtain ⟨gs,out,h,ok⟩ := t
  exact ⟨gs,out,Nat.le_trans h le,ok⟩

theorem minimal (ids : List V) (n : Nat) (f : V → Bits → Bool) :
    ∃ m, ∀ s, Fits ids n f s ↔ m ≤ s := by
  obtain ⟨k,ok⟩ := finite ids n f
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases h : ∃ j, j < k ∧ Fits ids n f j
    · obtain ⟨j,lt,t⟩ := h
      exact ih j lt t
    exact ⟨k,fun s => ⟨fun t => Nat.le_of_not_lt (fun lt => h ⟨s,lt,t⟩),relax ok⟩⟩

noncomputable def size (ids : List V) (n : Nat) (f : V → Bits → Bool) :=
  Classical.choose (minimal ids n f)

theorem fits_iff {s : Nat} : Fits ids n f s ↔ size ids n f ≤ s :=
  Classical.choose_spec (minimal ids n f) s

theorem optimal (ids : List V) (n : Nat) (f : V → Bits → Bool) :
    ∃ (gs : List Gate) (out : V → Wire), gs.length = size ids n f ∧ DAG.Computes gs out ids n f := by
  obtain ⟨gs,out,l,ok⟩ := fits_iff.mpr (Nat.le_refl (size ids n f))
  exact ⟨gs,out,Nat.le_antisymm l (fits_iff.mp ⟨gs,out,Nat.le_refl _,ok⟩),ok⟩

theorem mono {r : V → Bits → Bool} (same : ∀ x ∈ cube n, ∀ i ∈ ids, f i x = r i x) :
    size ids n f ≤ size ids n r := by
  obtain ⟨gs,out,l,ok⟩ := optimal ids n r
  exact fits_iff.mp ⟨gs,out,Nat.le_of_eq l,fun x hx i hi => (ok x hx i hi).trans (same x hx i hi).symm⟩

theorem unchanged {r : V → Bits → Bool} (same : ∀ x ∈ cube n, ∀ i ∈ ids, f i x = r i x) :
    size ids n f = size ids n r :=
  Nat.le_antisymm (mono same) (mono (fun x hx i hi => (same x hx i hi).symm))

end GateMinimum
