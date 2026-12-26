import MaskBatch
import MaskLift
import NoThree
import SixJump

/- Discharge both finite exclusions in the kernel. The two-stage
   lower bound and its transfer to distinct outputs are unconditional. -/
namespace SixExample
open List HalfFamily MaskSpec MaskShapes MaskSets Ports TotalMin TailMin Jump

theorem no52 : ¬ One 4 q 2 5 := by
  intro h
  obtain ⟨u,enc,dec⟩ := MaskBridge.bridge h
  have small : u < 2^16 :=
    MaskLift.low enc (by decide)
  have last := TwoMask.reduce_any small dec
  obtain ⟨a,⟨x,hx,y,hy,ha⟩,tail⟩ := enc
  have hs : a ∈ TwoMask.simple := of_decide_eq_true (by
    have p := all_eq_true.mp (all_eq_true.mp (all_eq_true.mp TwoMask.span.1 x hx) y hy) a ha
    simpa using p)
  have lt : a < 2^16 := (show ∀ t ∈ TwoMask.simple, t < 2^16 by decide) a hs
  obtain ⟨i,b,ea,et⟩ := MaskCheck.find_lane hs last
  have t := four tail
  rw [← et] at t
  have l := MaskLift.start hs lt
  have r := MaskLift.extend l l
  rcases t with t|t
  · exact MaskLift.close lt b ea l (MaskLift.stage3 l)
      (fun _ m => m) (fun _ h => cover3 h) MaskBatch.first t
  · exact MaskLift.close lt b ea r (MaskLift.extend l r)
      (fun _ h => cover1 h) (fun _ h => cover2 h) MaskBatch.second t

theorem two :
    solo 4 q = 6 ∧ Excess.Tight ThinJump.ids 6 ThinJump.F 6 ∧
    value ThinJump.ids 6 ThinJump.F 1 5 = 12 ∧
    value ThinJump.ids 6 ThinJump.F 1 6 = 8 ∧
    dropAt ThinJump.ids 6 ThinJump.F 1 5 = 4 ∧
    3 < dropAt ThinJump.ids 6 ThinJump.F 1 5 :=
  ThinJump.main NoThree.no33 no52

/-- For every k ≥ 2 the support-free extension fails even on
    k distinct functions. The jump is exactly one above the lost bound. -/
theorem counterexample (k : Nat) (many : 2 ≤ k) :
    let ids := range k
    let F := TagList.add q ids
    let n := 4+k
    SharpJump.Different ids n F ∧
    Excess.Tight ids n F 6 ∧
    value ids n F 1 5 = 4 + 4*k ∧
    value ids n F 1 6 = 6 + k ∧
    dropAt ids n F 1 5 = 3*(k-1)+1 ∧
    ¬ ∃ i ∈ ids, SharpJump.MinimalSupport n (F i) := by
  intro ids F n
  have large : 2 ≤ ids.length := by simpa [ids]
  obtain ⟨d,t,l,r,m⟩ := SixJump.family (ids:=ids) nodup_range large NoThree.no33 no52
  have size : ids.length = k := length_range
  rw [size] at d t l r m
  refine ⟨d,t,l,r,m,?_⟩
  intro hi
  have v := SharpJump.upper (h:=5) large t hi
  rw [size,m] at v
  omega

end SixExample
