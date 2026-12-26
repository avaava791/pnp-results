import Readers

/- Integral statement of a weighted directed Caro–Wei argument with a
   choice of representative per output. No distribution or graph library. -/
namespace Capacity
open List
variable {V : Type}

def payment (readBit : V → Nat → Bool) (w : V → Nat) (js : List V) (a : Nat) : Nat :=
  ((js.filter fun i => readBit i a).map w).sum

theorem double_count (readBit : V → Nat → Bool) (w : V → Nat)
    (js : List V) (bits : List Nat) :
    (bits.map (payment readBit w js)).sum =
      (js.map (fun i => (bits.filter (readBit i)).length * w i)).sum := by
  induction js with
  | nil => induction bits <;> simp_all [payment]
  | cons i js ih =>
    rw [map_cons,sum_cons,← ih]
    clear ih
    induction bits with
    | nil => simp
    | cons a bits h =>
      rw [map_cons,sum_cons,h,map_cons,sum_cons]
      unfold payment
      cases e : readBit i a <;> simp [e,Nat.add_mul] <;> omega

theorem sum_strict (js : List V) (ne : js ≠ []) (f g : V → Nat)
    (h : ∀ j ∈ js, f j < g j) : (js.map f).sum < (js.map g).sum := by
  cases js with
  | nil => contradiction
  | cons i js =>
    rw [map_cons,map_cons,sum_cons,sum_cons]
    exact Nat.add_lt_add_of_lt_of_le (h i mem_cons_self)
      (GateTuran.sum_mono js f g (fun j hj => Nat.le_of_lt (h j (mem_cons_of_mem _ hj))))

theorem pivot (miss : V → List Nat) (readBit : V → Nat → Bool)
    (w : V → Nat) (D : Nat) (js : List V) (ne : js ≠ [])
    (budget : ∀ i ∈ js, ((js.flatMap miss).filter (readBit i)).length * w i <
      (miss i).length * (D+1)) :
    ∃ i ∈ js, ∃ a ∈ miss i, payment readBit w js a ≤ D := by
  let xs := js.flatMap miss
  have up : (xs.map (payment readBit w js)).sum < xs.length * (D+1) := by
    rw [double_count]
    apply Nat.lt_of_lt_of_le (sum_strict js ne _ _ budget)
    change _ ≤ (js.flatMap miss).length * (D+1)
    clear ne budget xs
    induction js with
    | nil => simp
    | cons i js ih =>
      rw [map_cons,sum_cons,flatMap_cons,length_append,Nat.add_mul]
      exact Nat.add_le_add_left ih _
  apply Classical.byContradiction
  intro bad
  have low : ∀ z ∈ xs, D+1 ≤ payment readBit w js z := by
    intro z hz
    obtain ⟨j,hj,out⟩ := mem_flatMap.mp hz
    exact Nat.lt_of_not_ge (fun le => bad ⟨j,hj,z,out,le⟩)
  have bot := GateTuran.sum_min xs _ _ low
  exact Nat.not_le.mpr up bot

/-- The precise assumption only asks for a budget for each remaining set.
    A bit may be repeated in a list, assigning that bit an integer mass. -/
theorem bound [DecidableEq V] (ids : List V) (miss : V → List Nat)
    (readBit : V → Nat → Bool) (w : V → Nat) (D b : Nat)
    (self : ∀ i ∈ ids, ∀ a ∈ miss i, readBit i a = true)
    (budget : ∀ js : List V, js ⊆ ids → js.Nodup →
      ∀ i ∈ js, ((js.flatMap miss).filter (readBit i)).length * w i < (miss i).length * (D+1))
    (ord : ∀ (rep : V → Nat) (ys : List V), ys ⊆ ids → ys.Nodup →
      (∀ i ∈ ys, rep i ∈ miss i) →
      ys.Pairwise (fun i j => readBit i (rep j) = false) → ys.length ≤ b)
    (nd : ids.Nodup) :
    (ids.map w).sum ≤ b * D := by
  suffices go : ∀ (fuel : Nat) (js : List V), js.length ≤ fuel → js ⊆ ids → js.Nodup →
      ∃ (rep : V → Nat) (ys : List V), ys ⊆ js ∧ ys.Nodup ∧
        (∀ i ∈ ys, rep i ∈ miss i) ∧
        ys.Pairwise (fun i j => readBit i (rep j) = false) ∧
        (js.map w).sum ≤ ys.length * D by
    obtain ⟨rep,ys,sub,uniq,out,h,le⟩ := go ids.length ids (Nat.le_refl _) (fun _ a => a) nd
    exact Nat.le_trans le (Nat.mul_le_mul_right D (ord rep ys sub uniq out h))
  intro fuel
  induction fuel with
  | zero =>
    intro js le _ _
    have eq : js = [] := length_eq_zero_iff.mp (by omega)
    subst js
    exact ⟨fun _ => 0,[],by simp⟩
  | succ fuel ih =>
    intro js le sub uniq
    by_cases ne : js = []
    · subst js
      exact ⟨fun _ => 0,[],by simp⟩
    obtain ⟨i,hi,a,ha,low⟩ := pivot miss readBit w D js ne
      (budget js sub uniq)
    let rest := js.filter fun j => !(readBit j a)
    have no : ∀ j ∈ rest, readBit j a = false := by
      intro j hj
      simpa using (mem_filter.mp hj).2
    have restsub : rest ⊆ js := filter_sublist.subset
    have free : i ∉ rest := fun h => Bool.noConfusion ((self i (sub hi) a ha).symm.trans (no i h))
    have perm : js.Perm ((js.filter (fun j => readBit j a)) ++ rest) :=
      (filter_append_perm _ _).symm
    have steps : rest.length ≤ fuel := by
      have p := perm.length_eq
      rw [length_append] at p
      have q := length_pos_of_mem (show i ∈ js.filter (fun j => readBit j a) from
        mem_filter.mpr ⟨hi,self i (sub hi) a ha⟩)
      omega
    obtain ⟨r,ys,sb,un,hid,ord',fee⟩ := ih rest steps (fun _ h => sub (restsub h))
      (uniq.sublist filter_sublist)
    let rep := fun j => if j = i then a else r j
    have old : ∀ j ∈ ys, rep j = r j := by
      intro j hj
      exact ite_eq_right (fun eq : j = i => free (eq ▸ sb hj))
    have new : rep i = a := ite_eq_left (Eq.refl i)
    refine ⟨rep,ys ++ [i],?_,?_,?_,?_,?_⟩
    · exact append_subset.mpr ⟨fun _ h => restsub (sb h),by simp [hi]⟩
    · refine nodup_append.mpr ⟨un,by simp,?_⟩
      intro j hj k hk
      rw [mem_singleton.mp hk]
      exact fun eq => free (eq ▸ sb hj)
    · intro j hj
      rcases mem_append.mp hj with h|h
      · rw [old j h]
        exact hid j h
      · rw [mem_singleton.mp h,new]
        exact ha
    · refine pairwise_append.mpr ⟨?_,by simp,?_⟩
      · apply ord'.imp_of_mem
        intro j k _ hk prior
        rw [old k hk]
        exact prior
      · intro j hj k hk
        rw [mem_singleton.mp hk,new]
        exact no j (sb hj)
    · rw [(perm.map w).sum_nat,map_append,sum_append,length_append,length_singleton,
        Nat.add_mul,Nat.one_mul]
      rw [Nat.add_comm _ D]
      exact Nat.add_le_add low fee

end Capacity
