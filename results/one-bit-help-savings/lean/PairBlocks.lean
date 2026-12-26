import PairFlip
import OneVsTwo

/- For XORs of conjunctions, the allowed prefix lengths (counted
   in input variables) are the small positive lengths in one block
   together with all sums of whole blocks. -/
namespace PairBlocks
open List HalfFamily Cone TailMin JointGain Ports PairFlip Bundles

variable {p : List (List Nat)} {n h t a b r : Nat}

def Allowed (p : List (List Nat)) (r : Nat) : Prop :=
  0 < r ∧ ((∃ u ∈ p, r ≤ u.length) ∨
    ∃ a b, (a ++ b : List (List Nat)).Perm p ∧ a.flatten.length = r)

theorem essential {f : Bits → Bool} (s : Family p n)
    (live : ∀ i ∈ p.flatten, f (flip (replicate n true) i) ≠ f (replicate n true)) :
    n-1 ≤ solo n f := by
  obtain ⟨C,l,w⟩ := solo_optimal n f
  have hy : replicate n true ∈ cube n := (cube_mem _ _).mpr (length_replicate ..)
  have each (i) (hi : i ∈ p.flatten) : Depends C i := by
    refine ⟨replicate n true,[],?_⟩
    rw [w _ (Rows.flip_mem hy i),w _ hy]
    exact live i hi
  have d := Cone.bound C p.flatten s.distinct each
  rw [s.full,l] at d
  omega

theorem solo_size (s : Family p n) : solo n (target p) = n-1 := by
  have lb := essential s (AtomCorners.general s.distinct s.inside).base
  obtain ⟨D,l,v⟩ := Aggregate.circuit (Aggregate.chunk s.ne s.pos)
  have le : solo n (target p) ≤ D.gates.length := solo_le (fun x _ => v x [])
  rw [s.full] at l
  omega

theorem both (s : Family p n) (nn : 2 ≤ n) :
    0 < solo n (target p) ∧ 0 < solo n (neg (target p)) := by
  have ne : n-1 ≤ solo n (neg (target p)) := by
    refine essential s ?_
    intro i hi
    exact fun eq => (AtomCorners.general s.distinct s.inside).base i hi (by simpa only [neg,Bool.not_not] using congrArg Bool.not eq)
  rw [solo_size s]
  omega

theorem criterion (s : Family p n) :
    One n (target p) b a ↔ ∃ r, Allowed p r ∧ r ≤ a+1 ∧ n ≤ r+b := by
  rw [exact_one s]
  constructor
  · rintro (⟨e,u,hu,l⟩|⟨L,R,pr,nl,ub,ua⟩)
    · have len := length_pos_iff.mpr (s.pos u hu)
      exact ⟨max 1 (n-b),⟨by omega,Or.inl ⟨u,hu,by omega⟩⟩,by omega,by omega⟩
    · have len := pr.flatten.length_eq
      rw [flatten_append,length_append,s.full] at len
      obtain ⟨u,hu⟩ := exists_mem_of_ne_nil _ nl
      obtain ⟨i,hi⟩ := exists_mem_of_ne_nil _ (s.pos u (pr.subset (mem_append_left _ hu)))
      have pos : 0 < L.flatten.length :=
        length_pos_of_mem (mem_flatten.mpr ⟨u,hu,hi⟩)
      exact ⟨_,⟨pos,Or.inr ⟨L,R,pr,rfl⟩⟩,ua,by omega⟩
  · rintro ⟨r,⟨pos,⟨u,hu,l⟩|⟨L,R,pr,eq⟩⟩,ua,ub⟩
    · exact Or.inl ⟨by omega,u,hu,by omega⟩
    · have len := pr.flatten.length_eq
      rw [flatten_append,length_append,s.full] at len
      have ne : L ≠ [] := by intro e; rw [e,flatten_nil,length_nil] at eq; omega
      exact Or.inr ⟨L,R,pr,ne,by omega,by omega⟩

theorem low (s : Family p n) (nn : 2 ≤ n) (small : h < n-1) :
    WithCap [false,true] n (pair (target p)) 1 h t ↔
    ∃ r, Allowed p r ∧ r ≤ h+1 ∧ 2*n-1-r ≤ t := by
  obtain ⟨a,b⟩ := both s nn
  rw [below a b (by rw [solo_size s]; exact small)]
  constructor
  · rintro ⟨e,d,cap,cost,ok⟩
    obtain ⟨r,good,hi,lo⟩ := (criterion s).mp ok
    exact ⟨r,good,by omega,by omega⟩
  · rintro ⟨r,good,hi,lo⟩
    have pos := good.1
    exact ⟨r-1,n-r,by omega,by omega,(criterion s).mpr ⟨r,good,by omega,by omega⟩⟩

theorem high (s : Family p n) (nn : 2 ≤ n) (large : n-1 ≤ h) :
    WithCap [false,true] n (pair (target p)) 1 h t ↔ n ≤ t := by
  obtain ⟨a,b⟩ := both s nn
  rw [full a b (by rw [solo_size s]; exact large),solo_size s]
  omega

theorem best (s : Family p n) (nn : 2 ≤ n) (small : h < n-1)
    (allow : Allowed p r) (fits : r ≤ h+1) (top : ∀ j, Allowed p j → j ≤ h+1 → j ≤ r) :
    WithCap [false,true] n (pair (target p)) 1 h t ↔ 2*n-1-r ≤ t := by
  rw [low s nn small]
  constructor
  · rintro ⟨j,c,l,v⟩
    have e := top j c l
    omega
  · exact fun v => ⟨r,allow,fits,v⟩

theorem exists_best (s : Family p n) (h : Nat) :
    ∃ r, Allowed p r ∧ r ≤ h+1 ∧ ∀ j, Allowed p j → j ≤ h+1 → j ≤ r := by
  induction h with
  | zero =>
    obtain ⟨u,hu⟩ := exists_mem_of_ne_nil _ s.ne
    exact ⟨1,⟨Nat.zero_lt_one,Or.inl ⟨u,hu,length_pos_iff.mpr (s.pos u hu)⟩⟩,
      Nat.le_refl _,fun _ _ l => l⟩
  | succ h ih =>
    by_cases e : Allowed p (h+1+1)
    · exact ⟨_,e,Nat.le_refl _,fun _ _ l => l⟩
    obtain ⟨r,c,l,up⟩ := ih
    refine ⟨r,c,by omega,?_⟩
    intro j hj sm
    exact up j hj (by by_cases eq : j = h+1+1; exact False.elim (e (eq ▸ hj)); omega)

/-- Below the final transition, each strict drop occurs precisely at a
    representable length. Its size is the distance to the preceding one. -/
theorem drop_iff (s : Family p n) (nn : 2 ≤ n) (small : h+1 < n-1) :
    (∃ t, WithCap [false,true] n (pair (target p)) 1 (h+1) t ∧
          ¬WithCap [false,true] n (pair (target p)) 1 h t) ↔ Allowed p (h+2) := by
  constructor
  · rintro ⟨t,c,no⟩
    obtain ⟨j,hj,cap,le⟩ := (low s nn small).mp c
    have gt : h+1 < j := Nat.lt_of_not_ge (fun bad =>
      no ((low s nn (by omega)).mpr ⟨j,hj,bad,le⟩))
    rw [show h+2=j by omega]
    exact hj
  · intro c
    refine ⟨2*n-1-(h+2), (low s nn small).mpr ⟨_,c,Nat.le_refl _,Nat.le_refl _⟩,?_⟩
    intro ok
    obtain ⟨j,_,cap,le⟩ := (low s nn (by omega)).mp ok
    omega

end PairBlocks
