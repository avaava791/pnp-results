import TagList

/- Exact profiles for many distinct outputs, obtained from arbitrary
   nonempty disjoint blocks. Count d gates on d+1 essential inputs. -/
namespace TaggedBlocks
open List HalfFamily Cone CenterPlan TotalMin Ports Bundles PairBlocks TailMin Jump
variable {V : Type} [DecidableEq V] {ids : List V} {p : List (List Nat)} {n m : Nat}

theorem grounded (s : Family p n) : target p (base n) = false := by
  have aux (r : List (List Nat)) (good : ∀ t ∈ r, t ≠ []) : mix (base n) r = false := by
    induction r with
    | nil => rfl
    | cons u r ih =>
      have old := ih (fun t ht => good t (mem_cons_of_mem _ ht))
      obtain ⟨a,u,rfl⟩ := exists_cons_of_ne_nil (good u mem_cons_self)
      simp [mix,old,atom,base_bit]
  exact aux p s.pos

theorem responsive (s : Family p n) :
    ∀ a ∈ p.flatten, TagList.Sensitive n (target p) a :=
  fun a ha => ⟨replicate n true,(cube_mem _ _).mpr (length_replicate ..),
    (AtomCorners.general s.distinct s.inside).base a ha⟩

theorem active (s : Family p n) : ∃ x ∈ cube n, target p x = true := by
  obtain ⟨a,ha⟩ := exists_mem_of_ne_nil _
    (length_pos_iff.mp (by rw [s.full];exact nonempty s))
  obtain ⟨x,hx,l⟩ := responsive s a ha
  cases h : target p x with
  | true => exact ⟨_,hx,h⟩
  | false => exact ⟨_,Rows.flip_mem hx a,by rw [h] at l;cases eq : target p (Cone.flip x a) <;> simp_all⟩

theorem single_lower (s : Family p n) {i : V} (hi : i ∈ ids) :
    n ≤ solo (n+ids.length) (TagList.add (target p) ids i) := by
  obtain ⟨u,du,le,sens⟩ := TagList.support s.distinct (responsive s) hi
  obtain ⟨E,sz,ok⟩ := solo_optimal (n+ids.length) (TagList.add (target p) ids i)
  have l := Cone.bound E u du (fun a ha => by
    obtain ⟨x,hx,live⟩ := sens a ha
    exact ⟨x,[],by rw [ok _ (Rows.flip_mem hx a),ok _ hx];exact live⟩)
  rw [s.full] at le
  omega

theorem separate (s : Family p n) (nd : ids.Nodup) :
    Savings.separate ids (n+ids.length) (TagList.add (target p) ids) = ids.length*n := by
  have e := TagList.lift (grounded s) (active s) nd (List.Subset.refl ids) 1 0
  rw [TotalMin.zero,TotalMin.zero] at e
  have l : ids.map (Savings.solo n (fun _ => target p)) = ids.map (fun _ => n-1) :=
    map_congr_left (fun i _ => (Excess.same ..).trans (solo_size s))
  rw [show Savings.separate ids n (fun _ => target p) = (ids.map (Savings.solo n (fun _ => target p))).sum by rfl,l,map_const',sum_replicate_nat] at e
  have a := Nat.mul_le_mul_left ids.length (nonempty s)
  rw [Nat.mul_one] at a
  rw [Nat.mul_sub,Nat.mul_one] at e
  omega

theorem single (s : Family p n) (nd : ids.Nodup) {i : V} (hi : i ∈ ids) :
    solo (n+ids.length) (TagList.add (target p) ids i) = n := by
  let g := Savings.solo (n+ids.length) (TagList.add (target p) ids)
  have ge : ∀ j ∈ ids, n ≤ g j := fun j hj => by
    unfold g
    rw [Excess.same]
    exact single_lower s hj
  have total : (ids.map g).sum = ids.length*n := separate s nd
  have pr := perm_cons_erase hi
  have other := Inline.sum_le (ids:=ids.erase i) (a:=fun _ => n)
    (fun j hj => ge j (mem_of_mem_erase hj))
  rw [map_const',sum_replicate_nat] at other
  rw [(pr.map g).sum_nat,pr.length_eq,map_cons,sum_cons,length_cons,Nat.succ_mul] at total
  have same : g i = n := by have := ge i hi;omega
  exact (Excess.same ..).symm.trans same

theorem profile (s : Family p n) (nd : ids.Nodup) (ne : ids ≠ []) (h : Nat) :
    ∃ r, Allowed p r ∧ r ≤ h+1 ∧ (∀ j, Allowed p j → j ≤ h+1 → j ≤ r) ∧
      value ids (n+ids.length) (TagList.add (target p) ids) 1 h =
        n-1 + (ids.length-1)*(n-r) + ids.length := by
  obtain ⟨r,a,l,top,c⟩ := CopyBlocks.all_caps s ne h
  exact ⟨r,a,l,top,by rw [TagList.lift (grounded s) (active s) nd (List.Subset.refl ids),c]⟩

theorem tight (s : Family p n) (nd : ids.Nodup) (many : 2 ≤ ids.length) :
    Excess.Tight ids (n+ids.length) (TagList.add (target p) ids) (n-1) := by
  have ne := length_pos_iff.mp (show 0 < ids.length by omega)
  apply (tight_iff many).mp
  unfold slack
  rw [TagList.lift (grounded s) (active s) nd (List.Subset.refl ids),
    CopyBlocks.high s ne (Nat.le_refl _),separate s nd,Nat.sub_mul,Nat.one_mul]
  have a := Nat.mul_le_mul_right (n-1) (show 1 ≤ ids.length by omega)
  rw [Nat.one_mul] at a
  rw [Nat.mul_sub,Nat.mul_one] at a ⊢
  have l := Nat.mul_le_mul_left ids.length (nonempty s)
  rw [Nat.mul_one] at l
  omega

theorem terminal (s : Family p n) (nd : ids.Nodup) (ne : ids ≠ [])
    (many : 2 ≤ p.length) (mn : PairEnd.Shortest p m) :
    dropAt ids (n+ids.length) (TagList.add (target p) ids) 1 (n-2) = (ids.length-1)*m := by
  have lift := TagList.lift (grounded s) (active s) nd (List.Subset.refl ids)
  have l := CopyBlocks.terminal s many mn ne
  unfold dropAt at *
  rw [lift,lift]
  omega

end TaggedBlocks
