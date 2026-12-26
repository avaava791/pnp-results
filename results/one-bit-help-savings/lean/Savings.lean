import GateMinimum

/- Savings compares two semantic optima, even when no interface
   is specified. Labels refer to output tasks, not to gate names. -/
namespace Savings
open List HalfFamily Cone Cut GateMinimum Inline
variable {V : Type} {ids : List V} {n : Nat} {f : V → Bits → Bool}

noncomputable def solo (n : Nat) (f : V → Bits → Bool) (i : V) := size [i] n f
noncomputable def separate (ids : List V) (n : Nat) (f : V → Bits → Bool) :=
  (ids.map (solo n f)).sum
noncomputable def gain (ids : List V) (n : Nat) (f : V → Bits → Bool) :=
  separate ids n f - size ids n f

theorem subadditive (ids : List V) (n : Nat) (f : V → Bits → Bool) :
    size ids n f ≤ separate ids n f := by
  have each (i : V) : ∃ C : Circuit, C.gates.length = solo n f i ∧
      ∀ x ∈ cube n, eval C x [] = f i x := by
    obtain ⟨gs,out,l,v⟩ := optimal [i] n f
    exact ⟨⟨gs,out i⟩,l,fun x hx => v x hx i mem_cons_self⟩
  let P : Plan V := ⟨[],[],fun i => Classical.choose (each i)⟩
  have cap : Front.Can ids n f 0 (solo n f) 0 :=
    ⟨P,Nat.le_refl _,Nat.le_refl _,fun i _ => Nat.le_of_eq (Classical.choose_spec (each i)).1,
     fun x hx i _ => (Classical.choose_spec (each i)).2 x hx⟩
  simpa [separate] using fits_iff.mp (fit cap)

theorem identity (ids : List V) (n : Nat) (f : V → Bits → Bool) :
    gain ids n f + size ids n f = separate ids n f :=
  Nat.sub_add_cancel (subadditive ids n f)

theorem unchanged {r : V → Bits → Bool} (same : ∀ x ∈ cube n, ∀ i ∈ ids, f i x = r i x) :
    gain ids n f = gain ids n r := by
  have eq : ids.map (solo n f) = ids.map (solo n r) := by
    apply map_congr_left
    intro i hi
    exact GateMinimum.unchanged (ids:=[i]) (n:=n) (f:=f) (r:=r)
      (fun x hx j hj => same x hx j ((show [i] ⊆ ids by simp [hi]) hj))
  unfold gain separate
  rw [eq,GateMinimum.unchanged same]

theorem guards (P : Plan V) (own : V → List Nat) :
    gain ids n (ViewCode.output (Guards.guarded P own)) = gain ids n (ViewCode.output P) :=
  unchanged (fun x _ i _ => Guards.actual P own i x)

theorem padding [DecidableEq V] (gs : List Gate) (out : V → Wire)
    (nd : ids.Nodup) (hk : 2 ≤ ids.length) :
    ∃ (gs' : List Gate) (out' : V → Wire),
      gs'.length = gs.length + ids.length + 1 ∧ ids.length ≤ DAG.width gs' out' ids ∧
      ∀ n, gain ids n (Front.funOf gs' out') = gain ids n (Front.funOf gs out) := by
  obtain ⟨gs',out',len,width,same⟩ := Padding.padding gs out ids nd hk
  exact ⟨gs',out',len,width,fun _ => unchanged (fun x _ i hi => same x i hi)⟩

theorem add_each (ids : List V) (a : Nat) (g : V → Nat) :
    (ids.map fun i => a + g i).sum = ids.length * a + (ids.map g).sum := by
  induction ids with
  | nil => simp
  | cons i ids ih => simp only [map_cons,sum_cons,length_cons,ih,Nat.succ_mul];omega

theorem duplicate {P : Plan V} (ok : Essential.Correct P ids n f) :
    separate ids n f ≤ ids.length * P.gates.length + (ids.map fun i => (P.localD i).gates.length).sum := by
  rw [← add_each]
  apply Inline.sum_le
  intro i hi
  obtain ⟨gs,out,l,v⟩ := Inline.compile P [i]
  apply fits_iff.mp
  refine ⟨gs,out,?_,fun x hx j hj =>
    (v x j hj).trans (ok x hx j ((show [i] ⊆ ids by simp [hi]) hj))⟩
  simp [l,cost]

/-- Any implementation with at most e extra gates pays at most e
    toward the saving by padding. A shared gate can save at most k-1. -/
theorem forced {P : Plan V} (ok : Essential.Correct P ids n f) {e : Nat}
    (near : cost P ids ≤ size ids n f + e) :
    gain ids n f ≤ (ids.length-1)*P.gates.length + e := by
  have d := duplicate ok
  have ub : ids.length * P.gates.length ≤ (ids.length-1)*P.gates.length + P.gates.length :=
    Nat.le_trans (Nat.mul_le_mul_right _ (show ids.length ≤ ids.length-1+1 by omega))
      (Nat.le_of_eq (Nat.succ_mul _ _))
  unfold cost at near
  unfold gain
  omega

theorem forced_dag [DecidableEq V] {gs : List Gate} {out : V → Wire}
    (nd : ids.Nodup) (ok : DAG.Computes gs out ids n f) {e : Nat}
    (near : gs.length ≤ size ids n f + e) :
    gain ids n f ≤ (ids.length-1)*(Label.plan gs out ids).gates.length + e := by
  obtain ⟨sz,_,valid⟩ := DAG.transfer nd ok
  exact forced valid (sz.symm ▸ near : cost (Label.plan gs out ids) ids ≤ size ids n f + e)

end Savings
