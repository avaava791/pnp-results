import DeltaMixedFace
import DeltaFix
import DeltaAnchor

/- Freeze (a,b,y) with b=1. All three fixed positions are live,
   and one controlling value gives an extra gate. The remaining
   hidden translation and shear reduce to the anchored theorem. -/
namespace DeltaMixed
open Cone DeltaSpec DeltaForm DeltaCases DeltaFix

private def keys (t : Nat) := [3*t,3*t+1,3*t+2]
private def entry (t : Nat) (a y : Bool) : Vec := fun i =>
  if i = 3*t then a else if i = 3*t+1 then true else y
private def idx (t i : Nat) := if i < 3*t then i else i-3
private def panel (t : Nat) (M z : Vec) := DeltaFix.insert (keys t) M (idx t) z

variable {t i : Nat} {C : Circuit}

private theorem panelEq (C : Circuit) (t : Nat) (M z : Vec) (x h : Bool) :
    value C (3*t+5) (panel t M (pair t z x h)) =
    answer C t z (M (3*t)) (M (3*t+1)) (M (3*t+2)) x h := by
  unfold answer value
  apply congrArg (fun l => eval C l [])
  apply List.map_eq_map_iff.mpr
  intro j hj
  have bound := List.mem_range.mp hj
  rcases (show j < 3*t ∨ j = 3*t ∨ j = 3*t+1 ∨ j = 3*t+2 ∨ j = 3*t+3 ∨ j = 3*t+4 by omega)
    with l | rfl | rfl | rfl | rfl | rfl
  · have miss : j ∉ keys t := by simp [keys]; omega
    simp [panel,DeltaFix.insert,miss,idx,l,pair,face,show j ≠ 3*t by omega,
      show j ≠ 3*t+1 by omega,show j ≠ 3*t+2 by omega,show j ≠ 3*t+3 by omega,
      show j ≠ 3*t+4 by omega]
  all_goals simp +arith [panel,DeltaFix.insert,keys,idx,pair,face]

private theorem read (C : Circuit) (t : Nat) (a y : Bool) (z : Vec) (x h : Bool) :
    value C (3*t+5) (panel t (entry t a y) (pair t z x h)) =
    answer C t z a true y x h := by
  rw [panelEq]
  simp +arith [entry]

private def Clash (a y p q r : Bool) : Prop :=
  ∃ u x h l k : Bool, score u u a true y x h = score u u a true y l k ∧
    score u u p q r x h ≠ score u u p q r l k

private theorem essential : ∀ a y : Bool,
    Clash a y (!a) true y ∧ Clash a y a false y ∧ Clash a y a true (!y) := by
  unfold Clash
  decide +kernel

private theorem seed (t : Nat) (pos : 1 ≤ t) (r : Bool) :
    ∃ x, sum t 1 x = r ∧ sum t 2 x = r := by
  let x : Vec := fun i => if i < 3 then r else false
  refine ⟨x,?_⟩
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases h : t = 0
    · subst t
      simp [sum,term,x]
    have e : x (3*t) = false := by simp [x,show ¬ (3*t < 3) by omega]
    have w := ih (by omega)
    rw [sum,sum]
    simp [term,e,w]


private theorem live (pos : 1 ≤ t) (ok : Omits C t) (a y : Bool)
    (i : Nat) (mem : i ∈ keys t) :
    ∃ z, value C (3*t+5) (panel t (entry t a y) z) ≠
      value C (3*t+5) (panel t (toggle (entry t a y) i) z) := by
  let M := entry t a y
  let N := toggle M i
  have test : Clash a y (N (3*t)) (N (3*t+1)) (N (3*t+2)) := by
    obtain ⟨p,q,r⟩ := essential a y
    simp [keys] at mem
    rcases mem with rfl|rfl|rfl <;> simp +arith [N,M,toggle,entry] <;> assumption
  obtain ⟨u,x,h,l,k,e,q⟩ := test
  obtain ⟨z,hx,hy⟩ := seed t pos u
  obtain ⟨r,g⟩ := signs ok z a y
  have same : answer C t z a true y x h = answer C t z a true y l k := by
    rw [g,g,hx,hy,e]
  apply Classical.byContradiction
  intro fail
  have v (s w : Bool) : answer C t z a true y s w =
      answer C t z (N (3*t)) (N (3*t+1)) (N (3*t+2)) s w := by
    rw [← read,← panelEq]
    exact Classical.byContradiction fun ne => fail ⟨pair t z s w,ne⟩
  have bad := determines ok z _ _ _ x h l k ((v _ _).symm.trans (same.trans (v _ _)))
  rw [hx,hy] at bad
  exact q bad

private def bias (t : Nat) (a y : Bool) : Vec := fun i =>
  if i = 3*t then y && a else if i = 3*t+1 then y else false

private theorem addBias (t : Nat) (a y : Bool) (z : Vec) (x h : Bool) :
    (fun i => pair t z x h (id i) ^^ bias t a y i) =
      pair t z (x ^^ (y && a)) (h ^^ y) := by
  funext i
  simp only [pair,bias,id_eq]
  repeat' first | rfl | exact Bool.xor_false _ | split

private theorem linear : ∀ u v a y x h : Bool,
    score u v a true y (x ^^ (y && a)) (h ^^ y) =
      (((u ^^ (x && true)) ^^ (h && a)) && ((v ^^ (x && false)) ^^ (h && true))) := by
  decide +kernel

private theorem freeze (pos : 1 ≤ t) (ok : Omits C t)
    (a y : Bool) (hi : i ∈ keys t) (ci : ctrl C i (entry t a y i)) :
    4*t+5 ≤ C.gates.length := by
  let M := entry t a y
  let O : Vec := fun _ => false
  obtain ⟨x,h,l,k,ne⟩ := varied (sum t 1 O) (sum t 2 O) a y
  have non : ∃ z w, value C (3*t+5) (panel t M z) ≠ value C (3*t+5) (panel t M w) := by
    refine ⟨pair t O x h,pair t O l k,fun eq => ne ?_⟩
    unfold M at eq
    rw [read,read] at eq
    exact determines ok O _ _ _ _ _ _ _ eq
  have nd : (keys t).Nodup := by simp +arith [keys]
  obtain ⟨K,len,r,w⟩ := DeltaFix.save C (3*t+5) (3*t+2) (keys t) M (idx t) nd
    (fun v hv => by simp [keys] at hv; omega)
    (fun v _ _ => by unfold idx;split <;> omega)
    non (live pos ok a y) 1 (.inl ⟨rfl,i,hi,ci⟩)
  obtain ⟨D,s,ld,val⟩ := DeltaReduce.route K (3*t+2) (3*t+2) id (bias t a y)
    (fun _ hi => hi)
  have bound := DeltaAnchor.lower D t true false a true (by cases a <;> decide) (by
    intro z
    obtain ⟨u,q⟩ := signs ok z a y
    refine ⟨u ^^ (r ^^ s),fun x h => ?_⟩
    rw [val,addBias,w]
    change ((value C _ (panel t (entry t a y) _) ^^ r) ^^ s) = _
    rw [read,q,linear,Bool.xor_assoc,Bool.xor_assoc])
  have n : (keys t).length = 3 := rfl
  omega

private theorem controls (C : Circuit) (g : Gate) (hg : g ∈ C.gates) (ng : nl g = true)
    (i : Nat) (h : g.left = .input i ∨ g.right = .input i) : ∃ v, ctrl C i v := by
  have key : ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d)) = true →
    (a=b ∨ c=d) ∧ (a=c ∨ b=d) := by decide +kernel
  obtain ⟨l,r⟩ := key _ _ _ _ ng
  rcases h with e|e
  · rcases l with m|m
    · exact ⟨false,g,hg,ng,.inl ⟨e,fun b => by cases b <;> simp [m]⟩⟩
    · exact ⟨true,g,hg,ng,.inl ⟨e,fun b => by cases b <;> simp [m]⟩⟩
  · rcases r with m|m
    · exact ⟨false,g,hg,ng,.inr ⟨e,fun b => by cases b <;> simp [m]⟩⟩
    · exact ⟨true,g,hg,ng,.inr ⟨e,fun b => by cases b <;> simp [m]⟩⟩


theorem controlled (pos : 1 ≤ t) (ok : Omits C t)
    (g : Gate) (hg : g ∈ C.gates) (ng : nl g = true)
    (whereAt : i = 3*t ∨ i = 3*t+2) (hit : g.left = .input i ∨ g.right = .input i) :
    4*t+5 ≤ C.gates.length := by
  obtain ⟨v,hv⟩ := controls C g hg ng i hit
  rcases whereAt with rfl|rfl
  · exact freeze pos ok v false (i:=3*t) (by simp [keys]) (by simpa [entry] using hv)
  · exact freeze pos ok false v (i:=3*t+2) (by simp [keys]) (by simpa +arith [entry] using hv)

end DeltaMixed
