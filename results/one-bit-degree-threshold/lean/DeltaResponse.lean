import DeltaTwo

/- Enlarge the visible set by every coordinate outside S. The resulting
   response pairs for the target are determined by response pairs for
   the carrier, since flipping the same bit preserves this agreement. -/
namespace DeltaResponse
open HalfFamily Cone DeltaSpec DeltaForm DeltaCore LiftMap LiftSpec DeltaDescent
open DeltaRank (word)
variable {n : Nat} {S : List Nat} {F : Bits → Bool} {V : Nat → Bool}

private theorem unpack (x : Bits) (hx : x ∈ cube n) : word n (pack x) = x := by
  apply LiftMap.bits_eq (n:=n) (by simp [word]) ((cube_mem _ _).mp hx)
  intro i hi
  exact DeltaCore.get _ hi

theorem three (ok : Carries n S F) (valid : Valid n S)
    (big : 2 ≤ (miss S V).length) (a : Nat) (ha : a < 3*n) :
    ∃ x ∈ cube (3*n), ∃ y ∈ cube (3*n), ∃ z ∈ cube (3*n),
      Same (3*n) V x y ∧ Same (3*n) V x z ∧ Three F a x y z := by
  let W := fun i => V i || decide (i ∉ S)
  have sub : miss S V ⊆ miss (DeltaCore.all n) W := by
    intro i hi
    obtain ⟨mem,hidden⟩ := List.mem_filter.mp hi
    obtain ⟨j,hj,rfl⟩ := valid.2 i mem
    refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩,?_⟩
    simpa [W,mem] using hidden
  have many := Nat.le_trans big (List.Nodup.length_le_of_subset (valid.1.filter _) sub)
  obtain ⟨x,hx,y,hy,z,hz,xy,xz,p,q,r⟩ := DeltaTwo.three many a ha
  have old {u v : Bits} (same : Same (3*n) W u v) : Same (3*n) V u v :=
    fun i hi vi => same i hi (by simp [W,vi])
  have lift {u v : Bits} (hu : u ∈ cube (3*n)) (hv : v ∈ cube (3*n))
      (same : Same (3*n) W u v) (eq : F u = F v) : Q n u = Q n v := by
    apply ok (pack u) (pack v)
    · intro i hi out
      simp only [pack,same i hi (by simp [W,out])]
    · rwa [unpack _ hu,unpack _ hv]
  have diff {u v : Bits} (hu : u ∈ cube (3*n)) (hv : v ∈ cube (3*n))
      (same : Same (3*n) W u v) (ne : response (Q n) a u ≠ response (Q n) a v) :
      response F a u ≠ response F a v := by
    intro eq
    apply ne
    refine Prod.ext (lift hu hv same (congrArg Prod.fst eq))
      (lift (Rows.flip_mem hu a) (Rows.flip_mem hv a) ?_ (congrArg Prod.snd eq))
    intro i hi seen
    by_cases h : a = i
    · subst i
      have ulen := (cube_mem _ _).mp hu
      have vlen := (cube_mem _ _).mp hv
      simp only [Cone.flip,List.getElem?_set_self (show a < u.length by omega),
        List.getElem?_set_self (show a < v.length by omega),same a ha seen]
    · rw [flip_other _ _ _ h,flip_other _ _ _ h,same i hi seen]
  exact ⟨x,hx,y,hy,z,hz,old xy,old xz,diff hx hy xy p,diff hx hz xz q,
    diff hy hz (fun i hi s => (xy i hi s).symm.trans (xz i hi s)) r⟩

end DeltaResponse
