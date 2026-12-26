import DeltaPos
import DeltaPinned
import DeltaInduct

/- In the absence of a nonlinear gate reading an ordinary triple,
   the two dimension inequalities leave only compatible controllers,
   or a zero controller with one ordinary triple. -/
namespace DeltaCases
open Cone DeltaSpec DeltaForm DeltaFloor DeltaRank List

private def place (r s : Bool) : Nat :=
  if r then (if s then 5 else 4) else (if s then 2 else 1)

private def pick (r s a b c d : Bool) :=
  if r then (if s then d else c) else (if s then b else a)

private theorem fill : ∀ r s p q u v : Bool, place r s ≠ place p q →
    (place r s + place p q = 6 ∨ u = true ∨ v = true) →
    ∃ a b c d : Bool, ((a && d) ^^ (b && c)) = true ∧
      pick r s a b c d = u ∧ pick p q a b c d = v := by
  decide +kernel

private theorem locate (t i : Nat) (h : coeff t i) :
    ∃ r s, i = 3*t + place r s := by
  rcases h with h|h|h|h
  · exact ⟨false,false,h⟩
  · exact ⟨false,true,h⟩
  · exact ⟨true,false,h⟩
  · exact ⟨true,true,h⟩

private theorem complete (t i j : Nat) (u v : Bool)
    (hi : coeff t i) (hj : coeff t j) (ne : i ≠ j)
    (h : i+j = 6*t+6 ∨ u = true ∨ v = true) :
    ∃ a b c d : Bool, ((a && d) ^^ (b && c)) = true ∧
      entry t a b c d i = u ∧ entry t a b c d j = v := by
  obtain ⟨r,s,rfl⟩ := locate t i hi
  obtain ⟨p,q,rfl⟩ := locate t j hj
  obtain ⟨a,b,c,d,det,x,y⟩ := fill r s p q u v (by omega) (by
    rcases h with h|h|h
    · exact .inl (by omega)
    · exact .inr (.inl h)
    · exact .inr (.inr h))
  have readAt (e f : Bool) :
      entry t a b c d (3*t + place e f) = pick e f a b c d := by
    cases e <;> cases f <;> simp [pick,place,entry]
  exact ⟨a,b,c,d,det,(readAt r s).trans x,(readAt p q).trans y⟩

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

private theorem affine (C : Circuit) (t : Nat) (no : NoPeriod C (3*(t+2)))
    (avoid : ∀ g ∈ C.gates, nl g = true → ∀ i < 3*t,
      g.left ≠ .input i ∧ g.right ≠ .input i)
    (D : List Nat) (cover : ∀ i, coeff t i → ∀ v, ctrl C i v → i ∈ D) :
    3*(t+2) ≤ (C.gates.filter (fun g => !nl g)).length + D.length + 2 := by
  let n := 3*(t+2)
  apply DeltaPinned.count n _ (fun x =>
    x (3*t) :: x (3*t+3) :: (outputs n x C.gates ++ D.map x))
  · intro x
    rw [length_cons,length_cons,length_append,outputs_len,length_map]
  intro x y _ eq
  obtain ⟨first,rest⟩ := cons.inj eq
  obtain ⟨second,both⟩ := cons.inj rest
  have same : outputs n x C.gates = outputs n y C.gates := by
    exact append_inj_left both (by rw [outputs_len,outputs_len])
  rw [same,append_cancel_left_eq] at both
  have agree (g : Gate) (hg : g ∈ C.gates) (ng : nl g = true) (i : Nat)
      (hi : i < n) (read : g.left = .input i ∨ g.right = .input i) : x i = y i := by
    by_cases early : i < 3*t
    · exact False.elim (read.elim (avoid _ hg ng _ early).1 (avoid _ hg ng _ early).2)
    by_cases h : i = 3*t
    · exact h.symm ▸ first
    by_cases e : i = 3*t+3
    · exact e.symm ▸ second
    have hc : coeff t i := by unfold n at hi; unfold coeff; omega
    obtain ⟨v,hv⟩ := controls C g hg ng i read
    exact map_eq_map_iff.mp both i (cover i hc v hv)
  exact separate no (recover n _ _ _ agree same).1


theorem split (C : Circuit) (t : Nat) (pos : 1 ≤ t) (ok : Omits C t)
    (avoid : ∀ g ∈ C.gates, nl g = true → ∀ i < 3*t,
      g.left ≠ .input i ∧ g.right ≠ .input i) :
    4*t+7 ≤ C.gates.length ∨ (t = 1 ∧ ∃ i, coeff t i ∧ ctrl C i false) ∨
    (∃ a b c d : Bool, ((a && d) ^^ (b && c)) = true ∧
      ∃ i j, coeff t i ∧ coeff t j ∧ i ≠ j ∧
        ctrl C i (entry t a b c d i) ∧ ctrl C j (entry t a b c d j)) := by
  have no := DeltaInduct.rigid C t pos ok
  have rb := DeltaRank.bound C _ no
  have balance := DeltaReduce.balance C.gates
  by_cases enough : 4*t+7 ≤ C.gates.length
  · exact .inl enough
  right
  by_cases single : t = 1 ∧ ∃ i, coeff t i ∧ ctrl C i false
  · exact .inl single
  right
  apply Classical.byContradiction
  intro fail
  have bad (i j : Nat) (u v : Bool) (ci : coeff t i) (cj : coeff t j)
      (ne : i ≠ j) (ru : ctrl C i u) (rv : ctrl C j v) :
      i+j ≠ 6*t+6 ∧ u = false ∧ v = false := by
    have reject : ¬ (i+j = 6*t+6 ∨ u = true ∨ v = true) := by
      intro h
      obtain ⟨a,b,c,d,det,p,q⟩ := complete t i j u v ci cj ne h
      exact fail ⟨a,b,c,d,det,i,j,ci,cj,ne,by rw [p]; exact ru,by rw [q]; exact rv⟩
    exact ⟨fun e => reject (.inl e),
      Bool.eq_false_iff.mpr (fun e => reject (.inr (.inl e))),
      Bool.eq_false_iff.mpr (fun e => reject (.inr (.inr e)))⟩
  obtain ⟨i,u,ci,ru⟩ : ∃ i u, coeff t i ∧ ctrl C i u := by
    apply Classical.byContradiction
    intro none
    have ab := affine C t no avoid [] (fun i ci u ru => False.elim (none ⟨i,u,ci,ru⟩))
    rw [length_nil] at ab
    omega
  obtain ⟨j,v,cj,ne,rv⟩ : ∃ j v, coeff t j ∧ i ≠ j ∧ ctrl C j v := by
    apply Classical.byContradiction
    intro none
    have ab := affine C t no avoid [i] (by
      intro j cj v rv
      have ji : i = j := Classical.byContradiction fun neq => none ⟨j,v,cj,neq,rv⟩
      simp [ji])
    rw [length_cons,length_nil] at ab
    omega
  obtain ⟨ij,rfl,rfl⟩ := bad i j u v ci cj ne ru rv
  have big : t ≠ 1 := fun h => single ⟨h,i,ci,ru⟩
  have nb := DeltaPinned.bound C t i pos ok ci ru
  have ab := affine C t no avoid [i,j] (by
    intro k ck w rw
    by_cases ik : i = k
    · simp [ik]
    by_cases jk : j = k
    · simp [jk]
    have di := (bad i k false w ci ck ik ru rw).1
    have dj := (bad j k false w cj ck jk rv rw).1
    unfold coeff at ci cj ck
    exfalso
    omega)
  rw [length_cons,length_cons,length_nil] at ab
  omega

end DeltaCases

