import DeltaMixedBase
import DeltaMixedPanel
import DeltaPinned

/- Mixed omission bound. A triple touching a nonlinear gate can
   be erased at cost four. If neither a nor y is read directly by
   a nonlinear gate, the affine and nonlinear counts suffice.
   Otherwise DeltaMixedPanel charges four gates to a,b,y. -/
namespace DeltaMixed
open Cone DeltaSpec DeltaForm DeltaReduce DeltaRank List

variable {C : Circuit} {t j : Nat}

private theorem putFace (hj : j < t) (u z : Vec) (x h : Bool) :
    put (3*j) u (face t z false true false x h) =
      face t (put (3*j) u z) false true false x h := by
  funext i
  by_cases hi : 3*j ≤ i ∧ i ≤ 3*j+2
  · simp [put,face,hi,show i ≠ 3*t by omega,show i ≠ 3*t+1 by omega,
      show i ≠ 3*t+2 by omega,show i ≠ 3*t+3 by omega,show i ≠ 3*t+4 by omega]
  simp [put,face,hi]

private theorem sep (ok : Omits C t) (hj : j < t) :
    ∀ u v : Vec, (term j 1 u ≠ term j 1 v ∨ term j 2 u ≠ term j 2 v) →
      ∃ z : Vec, value C (3*t+5) (put (3*j) u z) ≠ value C (3*t+5) (put (3*j) v z) := by
  intro u v bad
  apply Classical.byContradiction
  intro no
  let p := put (3*j) u u
  let q := put (3*j) v u
  obtain ⟨r,hp⟩ := signs ok p false false
  obtain ⟨s,hq⟩ := signs ok q false false
  have eq (x h : Bool) :
      (score (sum t 1 p) (sum t 2 p) false true false x h ^^ r) =
      (score (sum t 1 q) (sum t 2 q) false true false x h ^^ s) := by
    rw [← hp,← hq]
    unfold answer p q
    rw [← putFace hj,← putFace hj]
    exact Classical.byContradiction fun ne => no ⟨_,ne⟩
  have same := (by decide +kernel : ∀ a b c d r s : Bool,
    (∀ x h : Bool, (score a b false true false x h ^^ r) =
      (score c d false true false x h ^^ s)) → a = c ∧ b = d) _ _ _ _ _ _ eq
  have equal (c : Nat) (hc : c ≤ 2) (he : sum t c p = sum t c q) :
      term j c u = term j c v := by
    have outside (i : Nat) (hi : i < 3*j ∨ 3*j+2 < i) : p i = q i := by
      simp [p,q,put,show ¬(3*j ≤ i ∧ i ≤ 3*j+2) by omega]
    have e := sum_diff hj c hc p q outside
    rw [he] at e
    have w := (by decide +kernel : ∀ a b d : Bool, (a ^^ a) = (b ^^ d) → b = d) _ _ _ e
    simpa [term,p,q,put,hc] using w
  exact bad.elim (fun h => h (equal 1 (by omega) same.1)) (fun h => h (equal 2 (by omega) same.2))

private theorem non (ok : Omits C t) (hj : j < t) :
    ∀ u : Vec, ∃ z w : Vec, value C (3*t+5) (put (3*j) u z) ≠
      value C (3*t+5) (put (3*j) u w) := by
  intro u
  let p := put (3*j) u u
  obtain ⟨x,h,l,k,ne⟩ := varied (sum t 1 p) (sum t 2 p) false false
  refine ⟨face t u false true false x h,face t u false true false l k,?_⟩
  rw [putFace hj,putFace hj]
  exact fun e => ne (determines ok p false true false _ _ _ _ e)

private theorem restrict (C K : Circuit) (t j : Nat) (hj : j < t+1)
    (ok : Omits C (t+1)) (x : Vec) (b : Bool)
    (one : term j 1 x = false) (two : term j 2 x = false)
    (val : ∀ z, value K (3*(t+1)+5) z =
      (value C (3*(t+1)+5) (put (3*j) x z) ^^ b)) :
    ∃ D : Circuit, Omits D t ∧ D.gates.length = K.gates.length := by
  obtain ⟨D,r,l,v⟩ := route K (3*(t+1)+5) (3*t+5) (clip j)
    (fun _ => false) (fun i hi => by unfold clip; split <;> omega)
  have lift (z : Vec) : value D (3*t+5) z =
      ((value C (3*(t+1)+5) (insertAt j x z) ^^ b) ^^ r) := by
    rw [v,val]
    simp only [Bool.xor_false,insertAt]
  have restores (z : Vec) : target (t+1) (insertAt j x z) = target t z := by
    have fix (i : Nat) : insertAt j x z (3*(t+1)+i) = z (3*t+i) := by
      simp [insertAt,put,clip,show ¬ 3*(t+1)+i ≤ 3*j+2 by omega,
        show ¬ 3*(t+1)+i < 3*j by omega,show 3*(t+1)+i-3 = 3*t+i by omega]
    unfold target
    rw [sum_eq hj _ _ 1 (by decide),sum_eq hj _ _ 2 (by decide),one,two,
      Bool.xor_false,Bool.xor_false,fix 1,fix 2,fix 3,fix 4,show insertAt j x z (3*(t+1)) = z (3*t) from fix 0]
  refine ⟨D,?_,l⟩
  intro u w agree same
  rw [lift,lift,Bool.xor_left_inj,Bool.xor_left_inj] at same
  rw [← restores u,← restores w]
  apply ok _ _ _ same
  intro i hi
  unfold insertAt put
  split
  · rfl
  · apply agree; unfold clip; split <;> omega

private theorem recover (n : Nat) (gs : List Gate) (x y : Vec)
    (readEq : ∀ g ∈ gs, nl g = true → ∀ i < n,
      g.left = .input i ∨ g.right = .input i → x i = y i)
    (eq : outputs n x gs = outputs n y gs) :
    record n x gs = record n y gs ∧ run (word n x) [] gs = run (word n y) [] gs := by
  induction gs with
  | nil => exact ⟨rfl,rfl⟩
  | cons g gs ih =>
    have tail : outputs n x gs = outputs n y gs := by
      cases a : nl g <;> simp [outputs,a] at eq
      · exact eq.2
      · exact eq
    obtain ⟨recEq,runEq⟩ := ih (fun a e => readEq a (mem_cons_of_mem _ e)) tail
    have read (w : Wire) (same : ∀ i < n, w = .input i → x i = y i) :
        wire gs w n x = wire gs w n y := by
      cases w with
      | input i =>
        simp only [wire,Cone.read,raw]
        split
        · exact same _ (by assumption) rfl
        · rfl
      | _ => simp [wire,Cone.read,runEq]
    have head (a : nl g = true) : wire gs g.left n x = wire gs g.left n y ∧
        wire gs g.right n x = wire gs g.right n y :=
      ⟨read _ (fun i l h => readEq g mem_cons_self a i l (.inl h)),
        read _ (fun i l h => readEq g mem_cons_self a i l (.inr h))⟩
    constructor
    · cases a : nl g with
      | false => simp [record,a,recEq]
      | true => simp [record,a,recEq,(head a).1,(head a).2]
    · apply congr (congrArg List.cons _) runEq
      change g.op (wire gs g.left n x) (wire gs g.right n x) =
        g.op (wire gs g.left n y) (wire gs g.right n y)
      cases a : nl g with
      | false =>
        simp [outputs,a] at eq
        exact eq.1
      | true => rw [(head a).1,(head a).2]


private theorem isolated (ok : Omits C t)
    (skip : ∀ g ∈ C.gates, nl g = true → ∀ i < 3*t+5,
      g.left = .input i ∨ g.right = .input i → i = 3*t+1 ∨ i = 3*t+3 ∨ i = 3*t+4) :
    4*t+5 ≤ C.gates.length := by
  have no := rigid ok
  have affine : 3*t+5 ≤ (C.gates.filter (fun g => !nl g)).length + 3 := by
    apply DeltaPinned.count _ _ (fun z => z (3*t+1) :: z (3*t+3) :: z (3*t+4) ::
      outputs (3*t+5) z C.gates)
    · intro z
      rw [length_cons,length_cons,length_cons,outputs_len]
    intro x y _ eq
    obtain ⟨a,rest⟩ := cons.inj eq
    obtain ⟨b,rest⟩ := cons.inj rest
    obtain ⟨c,last⟩ := cons.inj rest
    have agree (g : Gate) (hg : g ∈ C.gates) (ng : nl g = true) (i : Nat)
        (hi : i < 3*t+5) (read : g.left = .input i ∨ g.right = .input i) : x i = y i := by
      rcases skip g hg ng i hi read with rfl|rfl|rfl <;> assumption
    exact separate no (recover _ _ _ _ agree last).1
  have nr := DeltaRank.bound C _ no
  have both := balance C.gates
  omega

theorem lower (C : Circuit) (t : Nat) (ok : Omits C t) : 4*t+5 ≤ C.gates.length := by
  induction t generalizing C with
  | zero => exact base C ok
  | succ t ih =>
    by_cases used : ∃ g ∈ C.gates, nl g = true ∧ ∃ i < 3*(t+1),
        g.left = .input i ∨ g.right = .input i
    · obtain ⟨g,hg,gn,i,hi,inp⟩ := used
      let j := i/3
      have hj : j < t+1 := by unfold j;omega
      obtain ⟨K,x,b,le,one,two,val⟩ := DeltaErase.erase_neutral C (3*(t+1)+5) (3*j) (by omega)
        ⟨g,hg,gn,i,by unfold j;omega,by unfold j;omega,inp⟩ (sep ok hj) (non ok hj)
      obtain ⟨D,h,l⟩ := restrict C K t j hj ok x b one two val
      have small := ih D h
      omega
    by_cases hit : ∃ g ∈ C.gates, nl g = true ∧ ∃ i, (i = 3*(t+1) ∨ i = 3*(t+1)+2) ∧
        (g.left = .input i ∨ g.right = .input i)
    · obtain ⟨g,hg,ng,i,hi,inp⟩ := hit
      exact controlled (by omega) ok g hg ng hi inp
    apply isolated ok
    intro g hg ng i hi inp
    have early : ¬ i < 3*(t+1) := fun h => used ⟨g,hg,ng,i,h,inp⟩
    have special : ¬ (i = 3*(t+1) ∨ i = 3*(t+1)+2) := fun h => hit ⟨g,hg,ng,i,h,inp⟩
    omega

end DeltaMixed
