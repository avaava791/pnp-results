import Bundles
import Budget

namespace Bundles
open List HalfFamily Cone Ports Cut
variable {p : List (List Nat)} {n h g d : Nat}

theorem exact_two (s : Family p n) :
    TwoPorts.Works n p g h ↔ n-1-g ≤ h := by
  constructor
  · rintro ⟨P,_,hp,lp,ok⟩
    have feasible : Budget.Can [()] n (fun _ => target p) (fun _ => g) h :=
      ⟨P,fun x hx _ _ => ok x hx,fun _ _ => lp,hp⟩
    have c := AtomCorners.general s.distinct s.inside
    have l := Budget.support_cut feasible [()] (by simp) p.flatten s.distinct
      (fun a ha => ⟨(),mem_cons_self,replicate n true,(cube_mem _ _).mpr (length_replicate ..),
        c.base a ha⟩)
    simp [s.full] at l
    omega
  · intro le
    obtain ⟨P,w,sz,b,ok⟩ := TwoPorts.arbitrary (n:=n) s.ne s.pos g
    rw [s.full] at sz
    exact ⟨P,w,Nat.le_trans sz le,b,ok⟩

/-- When blocks have equal size, one port rounds the number of
    required bank inputs up to a multiple of d above the first block. -/
theorem uniform_one (s : Shape p n d) (ne : p ≠ []) :
    One n (target p) g h ↔
      (if n-g ≤ d then n-1-g else ((n-g-1)/d+1)*d-1) ≤ h := by
  split
  · rename_i small
    constructor
    · exact fun w => (exact_two (of_shape s ne)).mp (TwoPorts.of_one w)
    · intro le
      obtain ⟨u,hu⟩ := exists_mem_of_ne_nil _ ne
      exact (exact_one (of_shape s ne)).mpr (Or.inl ⟨by omega,u,hu,by rw [s.size _ hu];exact small⟩)
  · rename_i large
    have total := s.full
    rw [Aggregate.size s.size] at total
    let L := (n-g-1)/d+1
    constructor
    · intro w
      rcases (exact_one (of_shape s ne)).mp w with ⟨_,u,hu,hi⟩|⟨a,b,pr,_,bb,aa⟩
      · rw [s.size _ hu] at hi
        contradiction
      have len := pr.flatten.length_eq
      rw [flatten_append,length_append,s.full] at len
      have eq := Aggregate.size (p:=a) (fun u hu => s.size _ (pr.subset (mem_append_left _ hu)))
      have below : L ≤ a.length :=
        (Nat.div_lt_iff_lt_mul s.pos).mpr (by omega)
      have mul := Nat.mul_le_mul_right d below
      change L*d-1 ≤ h
      omega
    · intro le
      have hi : L ≤ p.length := (Nat.div_lt_iff_lt_mul s.pos).mpr (by omega)
      have enough : n-g-1 < L*d := (Nat.div_lt_iff_lt_mul s.pos).mp (Nat.lt_succ_self _)
      apply relax (Aggregate.blocks s L (Nat.succ_pos _) hi) _ le
      rw [Nat.sub_mul,total]
      omega

end Bundles
