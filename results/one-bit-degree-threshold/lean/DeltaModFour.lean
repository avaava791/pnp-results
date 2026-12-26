import DeltaQuadGain

/- Every symmetric Boolean function of algebraic degree exactly three is
   a residue test modulo four or its complement. We handle both signs.
   The decoder needs at most one gate per raw input, with no external
   lower bound on the ordinary circuit size. -/
namespace DeltaModFour
open List HalfFamily Cone DeltaCone DeltaDerivative DeltaQuad DeltaQuad.Forest TailMin

def test (r : Nat) (s : Bool) (x : Bits) : Bool :=
  decide (x.count true % 4 = r % 4) ^^ s

private abbrev bit (x : Bits) (i : Nat) := x[i]?.getD false
private abbrev odd (r : Nat) := decide (r % 2 = 1)

variable {N H d i j : Nat} {x : Bits} {S : List Nat}

private theorem split (hi : i < N) (hj : j < N) (ne : i ≠ j) :
    ∃ S, (range N).Perm (i::j::S) := by
  have p := perm_cons_erase (mem_range.mpr hi)
  have q := (mem_erase_of_ne (Ne.symm ne)).mpr (mem_range.mpr hj)
  exact ⟨_,p.trans ((perm_cons_erase q).cons i)⟩

private theorem par (x : Bits) (S : List Nat) :
    parity S x = odd ((S.map (bit x)).count true) := by
  induction S with
  | nil => rfl
  | cons a S ih =>
    rw [parity,ih,map_cons,count_cons]
    change (bit x a ^^ _) = _
    cases bit x a <;> apply Bool.eq_iff_iff.mpr <;> simp [odd] <;> omega

private theorem weight (hx : x ∈ cube N) (p : (range N).Perm (i::j::S)) :
    x.count true = ((bit x i :: bit x j :: S.map (bit x)).count true) := by
  have len := (cube_mem _ _).mp hx
  have eq : (range N).map (bit x) = x := by
    apply List.ext_getElem (by simp [len])
    intro k _ h
    rw [getElem_map,getElem_range,bit,getElem?_eq_getElem h]
    rfl
  have k := (p.map (bit x)).count_eq true
  rw [eq] at k
  exact k

private theorem formula (u v s : Bool) (m r : Nat) :
    (((decide ((m + v.toNat + u.toNat) % 4 = r % 4)) ^^ s) ^^
      ((decide ((m + (!v).toNat + (!u).toNat) % 4 = r % 4)) ^^ s)) =
        ((u == v) && (odd m == odd r)) := by
  cases u <;> cases v <;> cases s <;> apply Bool.eq_iff_iff.mpr <;> simp [odd] <;> omega

private theorem response (r : Nat) (s : Bool) (hx : x ∈ cube N)
    (p : (range N).Perm (i::j::S)) :
    (test r s x ^^ test r s (flip (flip x i) j)) =
      ((bit x i == bit x j) && (parity S x == odd r)) := by
  obtain ⟨a,h⟩ := nodup_cons.mp (p.nodup_iff.mp nodup_range)
  have same : S.map (bit (flip (flip x i) j)) = S.map (bit x) := by
    apply map_congr_left
    intro k hk
    have ik : i ≠ k := fun e => a (mem_cons_of_mem _ (e ▸ hk))
    have jk : j ≠ k := fun e => (nodup_cons.mp h).1 (e ▸ hk)
    rw [bit,bit,flip_other _ _ _ jk,flip_other _ _ _ ik]
  have ne : i ≠ j := fun e => a (by rw [e]; exact mem_cons_self)
  have ix : i < x.length := by
    rw [(cube_mem _ _).mp hx]; exact mem_range.mp (p.mem_iff.mpr mem_cons_self)
  have jx : j < x.length := by
    rw [(cube_mem _ _).mp hx]
    exact mem_range.mp (p.mem_iff.mpr (mem_cons_of_mem _ mem_cons_self))
  have li : bit (flip (flip x i) j) i = !bit x i := by
    rw [bit,bit,flip_other _ _ _ (Ne.symm ne),flip_get _ _ ix]
  have lj : bit (flip (flip x i) j) j = !bit x j := by
    rw [bit,bit,flip_get _ _ (by rw [flip_length];exact jx),flip_other _ _ _ ne]
  rw [test,test,weight hx p,weight (flip_cube (flip_cube hx i) j) p,li,lj,same,par]
  have eq (b : Bool) : (if (b == true) = true then 1 else 0) = b.toNat := by cases b <;> rfl
  simp only [count_cons,eq]
  exact formula _ _ _ _ _

private theorem distinct (r : Nat) (s : Bool) (large : 3 ≤ N)
    (hi : i < N) (hj : j < N)
    (e : ∀ y ∈ cube N, diff (test r s) i y = diff (test r s) j y) : i = j := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨S,p⟩ := split hi hj ne
  have len := p.length_eq
  simp only [length_range,length_cons] at len
  obtain ⟨k,hk⟩ := exists_mem_of_ne_nil S (ne_nil_of_length_pos (by omega))
  have kn := mem_range.mp (p.mem_iff.mpr (mem_cons_of_mem _ (mem_cons_of_mem _ hk)))
  obtain ⟨a,h⟩ := nodup_cons.mp (p.nodup_iff.mp nodup_range)
  have ik : k ≠ i := fun q => a (mem_cons_of_mem _ (q ▸ hk))
  have jk : k ≠ j := fun q => (nodup_cons.mp h).1 (q ▸ hk)
  let z := replicate N false
  have hz : z ∈ cube N := (cube_mem _ _).mpr (length_replicate ..)
  have all (k : Nat) : bit z k = false := by simp [bit,z,getElem?_replicate];split <;> rfl
  have even (L : List Nat) : parity L z = false := by
    induction L with
    | nil => rfl
    | cons a L ih =>
      rw [parity,ih,Bool.xor_false];exact all a
  obtain ⟨x,hx,equal,pv⟩ : ∃ x ∈ cube N, bit x i = bit x j ∧ parity S x = odd r := by
    cases o : odd r with
    | false => exact ⟨z,hz,(all i).trans (all j).symm,even _⟩
    | true =>
      refine ⟨flip z k,flip_cube hz k,?_,?_⟩
      · rw [bit,bit,flip_other _ _ _ ik,flip_other _ _ _ jk]
        exact (all i).trans (all j).symm
      · rw [toggle hz kn (nodup_cons.mp h).2 hk,even];rfl
  have a := e _ (flip_cube hx i)
  rw [diff,diff,flip_involutive _ _ (by rw [(cube_mem _ _).mp hx];exact hi),
    Bool.xor_right_inj] at a
  have c := response r s hx p
  simp [a,equal,pv] at c

/-- The result applies at the actual ordinary size, without using
    asymptotic estimates for the complexity of symmetric functions. -/
theorem decode {r : Nat} {s : Bool} (hard : Hard N H d (test r s)) (pos : 0 < H)
    (large : 3 ≤ N) : d ≤ N := by
  obtain ⟨X,b,nd,ne,inside,twin,enc⟩ := DeltaQuad.Forest.gain hard.1 pos
  obtain ⟨i,T,rfl⟩ := exists_cons_of_ne_nil ne
  have hi := inside i mem_cons_self
  have tn : T = [] := by
    apply eq_nil_iff_forall_not_mem.mpr
    intro k hk
    have j := mem_cons_of_mem i hk
    have a := distinct r s large hi (inside k j) (twin i mem_cons_self k j)
    exact (nodup_cons.mp nd).1 (a ▸ hk)
  subst T
  obtain ⟨j,hj,ij⟩ : ∃ j < N, i ≠ j := by
    by_cases z : i=0
    · exact ⟨1,by omega,by omega⟩
    · exact ⟨0,by omega,z⟩
  obtain ⟨E,cheap,c,agree⟩ := enc i mem_cons_self j hj (by simp [Ne.symm ij])
  obtain ⟨S,p⟩ := split hi hj ij
  have len := p.length_eq
  simp only [length_range,length_cons] at len
  let first := fun u v => (u ^^ b) && (u == v)
  let next := fun a q => a && (q == odd r)
  have pair := Aggregate.join (Aggregate.raw i) (Aggregate.raw j) first
  have join := Aggregate.join pair (realize S) next
  obtain ⟨D,l,ok⟩ := Aggregate.circuit
    (Aggregate.join Aggregate.port join (fun a t => a ^^ c ^^ t))
  apply Nat.le_trans (hard.2 E cheap)
  refine TailMin.iff_le.mp ⟨D,by omega,?_⟩
  intro x hx
  rw [ok]
  change (E x ^^ c ^^ next (first (bit x i) (bit x j)) (parity S x)) = test r s x
  unfold next first
  rw [agree x hx,Bool.and_assoc,← response r s hx p]
  simp only [twist,parity,Bool.xor_false]
  unfold bit
  cases x[i]?.getD false ^^ b <;> simp [Bool.xor_left_comm]

end DeltaModFour
