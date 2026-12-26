import Savings
import JointComplete

namespace JointGain
open List HalfFamily Cone Cut Savings GateMinimum Inline Front Joint
variable {V : Type} {n d : Nat} {u v : List Nat} {ids : List V} {leaf : V → Nat}

theorem total (s : Setting ids n d u v leaf) (ne : ids ≠ []) (nd : (ids.map leaf).Nodup) :
    size ids n (task u v leaf) = 2*d + ids.length - 1 := by
  obtain ⟨gs,out,len,ok⟩ := optimal ids n (task u v leaf)
  obtain ⟨gs',out',len',ok'⟩ := JointCircuit.upper s
  exact Nat.le_antisymm (fits_iff.mp ⟨gs',out',Nat.le_of_eq len',ok'⟩)
    (Nat.le_trans (JointCircuit.lower s ne nd ok) (Nat.le_of_eq len))

theorem individual (s : Setting ids n d u v leaf) {i : V} (hi : i ∈ ids) :
    solo n (task u v leaf) i = 2*d := by
  have one : Setting [i] n d u v leaf :=
    ⟨s.hu,s.hv,s.hd,fun j hj => s.nd j ((show [i] ⊆ ids by simp [hi]) hj),
      fun j hj => s.range j ((show [i] ⊆ ids by simp [hi]) hj)⟩
  simpa [solo] using total one (by simp) (by simp)

theorem apart (s : Setting ids n d u v leaf) :
    separate ids n (task u v leaf) = ids.length * (2*d) := by
  have eq : ids.map (solo n (task u v leaf)) = ids.map (fun _ => 2*d) :=
    map_congr_left (fun _ hi => individual s hi)
  rw [separate,eq,map_const',sum_replicate_nat]

theorem saved (s : Setting ids n d u v leaf) (ne : ids ≠ []) (nd : (ids.map leaf).Nodup) :
    gain ids n (task u v leaf) = (ids.length-1)*(2*d-1) := by
  have hd := s.hd
  have hl := length_pos_iff.mpr ne
  rw [gain,apart s,total s ne nd,Nat.sub_mul,Nat.one_mul,Nat.mul_sub,Nat.mul_one]
  have h := Nat.mul_le_mul_left ids.length (show 1 ≤ 2*d by omega)
  rw [Nat.mul_one] at h
  omega

theorem rigidity (s : Setting ids n d u v leaf) (many : 2 ≤ ids.length)
    (nd : (ids.map leaf).Nodup) {P : Plan V} (ok : Essential.Correct P ids n (task u v leaf))
    (best : cost P ids = 2*d + ids.length - 1) :
    2*d-1 ≤ P.gates.length := by
  have ne : ids ≠ [] := length_pos_iff.mp (by omega)
  have t := total s ne nd
  have h := forced ok (e:=0) (by omega)
  rw [saved s ne nd,Nat.add_zero] at h
  exact Nat.le_of_mul_le_mul_left h (by omega)

def WithCap (ids : List V) (n : Nat) (f : V → Bits → Bool) (b h t : Nat) :=
  ∃ P : Plan V, P.out.length ≤ b ∧ P.gates.length ≤ h ∧ cost P ids ≤ t ∧
    Essential.Correct P ids n f

/-- The unrestricted total optimum and the cost of computing separately
    while reusing no more than h gates are simultaneous lower bounds. -/
theorem constrained_lower (s : Setting ids n d u v leaf) (ne : ids ≠ [])
    (nd : (ids.map leaf).Nodup) {b h t : Nat}
    (budget : WithCap ids n (task u v leaf) b h t) :
    2*d + ids.length - 1 + (ids.length-1)*(2*d-1-h) ≤ t := by
  obtain ⟨P,_,cap,costLe,ok⟩ := budget
  obtain ⟨gs,out,l,v⟩ := Inline.compile P ids
  have sizeLe := JointCircuit.lower s ne nd (gs:=gs) (out:=out)
    (fun x hx i hi => (v x i hi).trans (ok x hx i hi))
  have excess := forced ok (e:=t-(2*d+ids.length-1)) (by rw [total s ne nd];omega)
  rw [saved s ne nd] at excess
  have m := Nat.mul_le_mul_left (ids.length-1) cap
  rw [Nat.mul_sub]
  omega

theorem constrained (s : Setting ids n d u v leaf) (ne : ids ≠ [])
    (nd : (ids.map leaf).Nodup) {b h t : Nat} (ports : 2 ≤ b) :
    WithCap ids n (task u v leaf) b h t ↔
      2*d + ids.length - 1 + (ids.length-1)*(2*d-1-h) ≤ t := by
  refine ⟨constrained_lower s ne nd,fun le => ?_⟩
  let g := 1 + (2*d-1-h)
  obtain ⟨P,w,e,p,ok⟩ := SharedRange.two ids n leaf s.hu s.hv s.hd g (by unfold g;omega)
  have hd := s.hd
  have hl := length_pos_iff.mpr ne
  refine ⟨P,Nat.le_trans w ports,by unfold g at e;omega,?_,ok⟩
  have sum := Inline.sum_le p
  rw [map_const',sum_replicate_nat] at sum
  unfold cost
  unfold g at sum e
  rw [Nat.mul_add,Nat.mul_one] at sum
  rw [Nat.sub_mul,Nat.one_mul] at le
  have l := Nat.mul_le_mul_right (2*d-1-h) (show 1 ≤ ids.length by omega)
  rw [Nat.one_mul] at l
  omega

end JointGain
