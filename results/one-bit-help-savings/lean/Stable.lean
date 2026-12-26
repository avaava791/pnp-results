import DAG

/- Track wires that are constant along any prescribed relation of raw
   input pairs. Expanding a binary gate adds at most one such wire. -/
namespace Stable
open Cone List HalfFamily
variable {V : Type}
noncomputable section
open scoped Classical

def quiet (R : Bits → Bits → Prop) (f : Bits → Bool) : Bool :=
  decide (∀ x y, R x y → f x = f y)

def value (gs : List Gate) (w : Wire) (x : Bits) :=
  Cone.read x [] (run x [] gs) w

def mark (R : Bits → Bits → Prop) (gs : List Gate) (w : Wire) :=
  quiet R (value gs w)

theorem carry (R : Bits → Bits → Prop) (g : Gate) (gs : List Gate) (ws : List Wire)
    (away : ∀ w ∈ ws, w ≠ .gate 0) :
    ((ws.map older).filter (mark R gs)).length = (ws.filter (mark R (g::gs))).length := by
  rw [filter_map,length_map]
  apply congrArg List.length
  apply filter_congr
  intro w hw
  have e : value (g::gs) w = value gs (older w) := by
    funext x
    simp only [value,run,read_older _ _ _ _ _ (away w hw)]
  exact congrArg (quiet R) e.symm

theorem merge (R : Bits → Bits → Prop) (g : Gate) (gs : List Gate)
    (l : mark R gs g.left = true) (r : mark R gs g.right = true) :
    mark R (g::gs) (.gate 0) = true := by
  unfold mark quiet at *
  apply decide_eq_true
  intro x y h
  have a := of_decide_eq_true l x y h
  have b := of_decide_eq_true r x y h
  have eq := congr (congrArg g.op a) b
  exact eq

theorem step_bound (R : Bits → Bits → Prop) (g : Gate) (gs : List Gate) (ws : List Wire) :
    ((step g ws).filter (mark R gs)).length ≤ (ws.filter (mark R (g :: gs))).length + 1 := by
  by_cases yes : .gate 0 ∈ ws
  · let keep : Wire → Bool := fun w => decide (w ≠ .gate 0)
    let rest := (ws.filter keep).map older
    have safe : ∀ w ∈ ws.filter keep, w ≠ .gate 0 :=
      fun _ hw => of_decide_eq_true (mem_filter.mp hw).2
    have eq : (rest.filter (mark R gs)).length =
        ((ws.filter (mark R (g::gs))).filter keep).length := by
      rw [carry R g gs (ws.filter keep) safe,filter_filter,filter_filter]
      simp only [Bool.and_comm]
    have le := Nat.le_trans (Nat.le_of_eq eq) (length_filter_le _ _)
    rw [step,ite_eq_left yes]
    change ((g.left :: g.right :: rest).filter (mark R gs)).length ≤ _
    cases l : mark R gs g.left <;> cases r : mark R gs g.right
    · simp [l,r];omega
    · simp [l,r,le]
    · simp [l,r,le]
    · have lt : ((ws.filter (mark R (g::gs))).filter keep).length <
          (ws.filter (mark R (g::gs))).length :=
        length_filter_lt_length_iff_exists.mpr
          ⟨.gate 0,mem_filter.mpr ⟨yes,merge R g gs l r⟩,by simp [keep]⟩
      simp only [filter_cons,l,r,ite_true,length_cons]
      omega
  · rw [step,ite_eq_right yes,carry R g gs ws]
    · omega
    · intro w hw eq
      subst w
      exact yes hw

theorem trace_bound (R : Bits → Bits → Prop) (gs : List Gate) (ws : List Wire) :
    ((trace gs ws).filter (mark R [])).length ≤ gs.length + (ws.filter (mark R gs)).length := by
  induction gs generalizing ws with
  | nil => simp [trace]
  | cons g gs ih =>
    have a := ih (step g ws)
    have b := step_bound R g gs ws
    rw [trace,length_cons]
    omega

variable {gs : List Gate} {out : V → Wire} {ids : List V} {n : Nat} {f : V → Bits → Bool}

def Needed (ids : List V) (n : Nat) (f : V → Bits → Bool) (a : Nat) :=
  ∃ i ∈ ids, ∃ x ∈ cube n, f i (Cone.flip x a) ≠ f i x

theorem present (ok : DAG.Computes gs out ids n f) {a : Nat} (need : Needed ids n f a) :
    Wire.input a ∈ trace gs (ids.map out) := by
  obtain ⟨i,hi,x,hx,diff⟩ := need
  have hy : Cone.flip x a ∈ cube n :=
    (cube_mem _ _).mpr ((flip_length _ _).trans ((cube_mem _ _).mp hx))
  apply Classical.byContradiction
  intro absent
  apply diff
  rw [← ok _ hy i hi,← ok _ hx i hi]
  apply trace_sound gs (ids.map out) _ _ _ _ _ (mem_map.mpr ⟨i,hi,rfl⟩)
  intro j hj
  rw [flip_other x a j (by intro e;subst j;contradiction)]

/-- Every essential raw wire that is quiet on R must be paid for by
    a gate or by an output that is itself quiet on R. -/
theorem lower (ok : DAG.Computes gs out ids n f) (R : Bits → Bits → Prop)
    (domain : ∀ x y, R x y → x ∈ cube n ∧ y ∈ cube n) (s : List Nat) (nd : s.Nodup)
    (need : ∀ a ∈ s, Needed ids n f a) :
    (s.filter (fun a => quiet R (fun x => x[a]?.getD false))).length ≤
      gs.length + (ids.filter (fun i => quiet R (f i))).length := by
  let t := s.filter (fun a => quiet R (fun x => x[a]?.getD false))
  have unique : (t.map Wire.input).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    exact List.Pairwise.imp (by simp) (nd.filter _)
  have sub : t.map Wire.input ⊆ (trace gs (ids.map out)).filter (mark R []) := by
    intro w hw
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hw
    obtain ⟨mem,tag⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨present ok (need a mem),tag⟩
  have le := Nat.le_trans (unique.length_le_of_subset sub) (trace_bound R gs (ids.map out))
  rw [length_map,filter_map,length_map] at le
  have same : ids.filter (mark R gs ∘ out) = ids.filter (fun i => quiet R (f i)) := by
    apply filter_congr
    intro i hi
    have e : (∀ x y, R x y → value gs (out i) x = value gs (out i) y) ↔
        (∀ x y, R x y → f i x = f i y) := by
      constructor <;> intro h x y hr <;>
        have hx := (domain x y hr).1 <;> have hy := (domain x y hr).2
      · rw [← ok x hx i hi,← ok y hy i hi]
        exact h x y hr
      · unfold value
        rw [ok x hx i hi,ok y hy i hi]
        exact h x y hr
    simp only [Function.comp_apply,mark,quiet,e]
  rw [same] at le
  exact le


/-- A hitting set of raw coordinates for the essential supports of
    the outputs saves one uncharged input per selected coordinate.
    The witnesses need not occur at a single common assignment. -/
theorem hitting (ok : DAG.Computes gs out ids n f) (s : List Nat) (nd : s.Nodup)
    (need : ∀ a ∈ s, Needed ids n f a) (hits : List Nat)
    (cover : ∀ i ∈ ids, ∃ a ∈ hits, ∃ x ∈ cube n, f i (Cone.flip x a) ≠ f i x) :
    s.length ≤ gs.length + hits.length := by
  let R := fun x y : Bits => x ∈ cube n ∧ ∃ a ∈ hits, y = Cone.flip x a
  have domain : ∀ x y, R x y → x ∈ cube n ∧ y ∈ cube n := by
    rintro x _ ⟨hx,a,_,rfl⟩
    exact ⟨hx,(cube_mem _ _).mpr ((flip_length _ _).trans ((cube_mem _ _).mp hx))⟩
  have bound := lower ok R domain s nd need
  have none : ids.filter (fun i => quiet R (f i)) = [] := by
    apply filter_eq_nil_iff.mpr
    intro i hi tag
    obtain ⟨a,ha,x,hx,diff⟩ := cover i hi
    exact diff (of_decide_eq_true tag x (Cone.flip x a) ⟨hx,a,ha,rfl⟩).symm
  let t := s.filter (fun a => quiet R (fun x => x[a]?.getD false))
  rw [none,length_nil,Nat.add_zero] at bound
  have sub : s ⊆ t ++ hits := by
    intro a ha
    by_cases mem : a ∈ hits
    · exact mem_append_right _ mem
    apply mem_append_left
    apply mem_filter.mpr
    refine ⟨ha,decide_eq_true ?_⟩
    rintro x _ ⟨_,j,hj,rfl⟩
    dsimp only
    rw [flip_other _ j a (by intro e;subst j;contradiction)]
  have le := nd.length_le_of_subset sub
  rw [length_append] at le
  exact Nat.le_trans le (Nat.add_le_add_right bound hits.length)

theorem common (ok : DAG.Computes gs out ids n f) (s : List Nat) (nd : s.Nodup)
    (need : ∀ a ∈ s, Needed ids n f a) (z : Nat)
    (cover : ∀ i ∈ ids, ∃ x ∈ cube n, f i (Cone.flip x z) ≠ f i x) :
    s.length - 1 ≤ gs.length := by
  have h := hitting ok s nd need [z] (fun i hi => ⟨z,mem_cons_self,cover i hi⟩)
  rw [length_singleton] at h
  omega

end
end Stable
