import PairBlocks
import Jump

/- The last jump for a pair of complementary XORs of disjoint AND
   blocks is determined by the *smallest* block, for at least two
   blocks. The largest possible last jump forces a balanced pair. -/
namespace PairEnd
open List HalfFamily Cone TailMin JointGain Ports PairFlip Bundles PairBlocks

variable {p : List (List Nat)} {n m h : Nat}

def Shortest (p : List (List Nat)) (m : Nat) :=
  (∃ u ∈ p, u.length = m) ∧ ∀ v ∈ p, m ≤ v.length

theorem exists_min (ne : p ≠ []) : ∃ m, Shortest p m := by
  induction p with
  | nil => contradiction
  | cons u p ih =>
    by_cases hp : p = []
    · subst p
      exact ⟨u.length,by simp [Shortest]⟩
    obtain ⟨m,⟨v,hv,e⟩,l⟩ := ih hp
    by_cases le : u.length ≤ m
    · exact ⟨_,⟨u,mem_cons_self,rfl⟩,by
        simp only [forall_mem_cons]
        exact ⟨Nat.le_refl _,fun t ht => Nat.le_trans le (l t ht)⟩⟩
    · exact ⟨m,⟨v,mem_cons_of_mem _ hv,e⟩,by
        simp only [forall_mem_cons];exact ⟨by omega,l⟩⟩

theorem total_lower (q : List (List Nat)) (lo : ∀ u ∈ q, m ≤ u.length) :
    q.length * m ≤ q.flatten.length := by
  induction q with
  | nil => simp
  | cons u q ih =>
    have lb := ih (fun v hv => lo v (mem_cons_of_mem _ hv))
    have lu := lo u mem_cons_self
    rw [length_cons,Nat.succ_mul,flatten_cons,length_append]
    omega

theorem packing (s : Family p n) (many : 2 ≤ p.length) (mn : Shortest p m) :
    0 < m ∧ 2*m ≤ n := by
  obtain ⟨u,hu,e⟩ := mn.1
  have pos := length_pos_iff.mpr (s.pos u hu)
  have l := Nat.le_trans (Nat.mul_le_mul_right m many) (total_lower _ mn.2)
  rw [s.full] at l
  omega

theorem preceding (s : Family p n) (many : 2 ≤ p.length) (mn : Shortest p m) :
    Allowed p (n-m) ∧ ∀ j, Allowed p j → j < n → j ≤ n-m := by
  obtain ⟨pos,le⟩ := packing s many mn
  have apart (u) (hu : u ∈ p) : ((p.erase u) ++ [u]).Perm p := by
    exact (perm_append_comm.trans (by simpa using perm_cons_erase hu : p.Perm ([u] ++ p.erase u)).symm)
  constructor
  · obtain ⟨u,hu,e⟩ := mn.1
    have pr := apart u hu
    have sum := pr.flatten.length_eq
    simp only [flatten_append,length_append,flatten_cons,flatten_nil,append_nil,s.full] at sum
    exact ⟨by omega,Or.inr ⟨_,_,pr,by omega⟩⟩
  · rintro j ⟨_,⟨v,hv,lt⟩|⟨L,R,pr,eq⟩⟩ lim
    · have pr := apart v hv
      have len := pr.length_eq
      simp only [length_append,length_cons,length_nil] at len
      have sum := pr.flatten.length_eq
      simp only [flatten_append,length_append,flatten_cons,flatten_nil,append_nil,s.full] at sum
      have lb := total_lower (m:=m) (p.erase v) (fun u hu => mn.2 u (mem_of_mem_erase hu))
      have count := Nat.mul_le_mul_right m (show 1 ≤ (p.erase v).length by omega)
      rw [Nat.one_mul] at count
      omega
    · have sum := pr.flatten.length_eq
      rw [flatten_append,length_append,s.full,eq] at sum
      have nz : R ≠ [] := by intro e;rw [e,flatten_nil,length_nil] at sum;omega
      have lb := total_lower (m:=m) R (fun u hu => mn.2 u (pr.subset (mem_append_right _ hu)))
      have count := Nat.mul_le_mul_right m (show 1 ≤ R.length from length_pos_iff.mpr nz)
      rw [Nat.one_mul] at count
      omega

theorem plateau (s : Family p n) (many : 2 ≤ p.length) (mn : Shortest p m)
    (lo : n-m ≤ h+1) (hi : h < n-1) :
    TotalMin.value [false,true] n (pair (target p)) 1 h = n + m - 1 := by
  obtain ⟨pos,le⟩ := packing s many mn
  obtain ⟨fits,up⟩ := preceding s many mn
  refine (TotalMin.exact _).mpr (fun k => ?_)
  rw [best s (by omega) hi fits lo (fun j c cap => up j c (by omega))]
  omega

theorem terminal (s : Family p n) (many : 2 ≤ p.length) (mn : Shortest p m) :
    Jump.dropAt [false,true] n (pair (target p)) 1 (n-2) = m-1 := by
  obtain ⟨pos,le⟩ := packing s many mn
  have after : TotalMin.value [false,true] n (pair (target p)) 1 (n-2+1) = n :=
    (TotalMin.exact n).mpr (fun _ => high s (by omega) (by omega))
  unfold Jump.dropAt
  rw [plateau s many mn (h:=n-2) (by omega) (by omega),after]
  omega

theorem bound (s : Family p n) (many : 2 ≤ p.length) :
    Jump.dropAt [false,true] n (pair (target p)) 1 (n-2) ≤ n/2-1 := by
  obtain ⟨m,mn⟩ := exists_min s.ne
  obtain ⟨_,le⟩ := packing s many mn
  rw [terminal s many mn]
  omega

theorem maximal (s : Family p n) (many : 2 ≤ p.length) (big : 4 ≤ n) :
    Jump.dropAt [false,true] n (pair (target p)) 1 (n-2) = n/2-1 ↔
      ∃ u v, p = [u,v] ∧ u.length ≤ v.length+1 ∧ v.length ≤ u.length+1 := by
  obtain ⟨m,mn⟩ := exists_min s.ne
  obtain ⟨pos,le⟩ := packing s many mn
  rw [terminal s many mn]
  constructor
  · intro eq
    have len : p.length ≤ 2 := by
      apply Nat.le_of_not_lt
      intro no
      have l := Nat.le_trans (Nat.mul_le_mul_right m (show 3 ≤ p.length by omega))
        (total_lower _ mn.2)
      rw [s.full] at l
      omega
    obtain ⟨u,q,rfl⟩ := exists_cons_of_ne_nil s.ne
    rw [length_cons] at many len
    obtain ⟨v,r,rfl⟩ := exists_cons_of_ne_nil (show q ≠ [] from length_pos_iff.mp (by omega))
    rw [length_cons] at len
    have nil : r = [] := length_eq_zero_iff.mp (by omega)
    subst r
    have su := mn.2 u (by simp)
    have sv := mn.2 v (by simp)
    have sum := s.full
    simp only [flatten_cons,flatten_nil,append_nil,length_append] at sum
    exact ⟨u,v,rfl,by omega,by omega⟩
  · rintro ⟨u,v,rfl,a,b⟩
    have sum := s.full
    simp only [flatten_cons,flatten_nil,append_nil,length_append] at sum
    obtain ⟨w,hw,e⟩ := mn.1
    simp only [mem_cons,not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl <;> omega

end PairEnd
