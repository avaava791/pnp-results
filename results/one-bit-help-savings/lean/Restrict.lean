import Cone

/- Compile several restrictions of one DAG into one multi-output DAG.
   For each original gate, equal residual ordered input pairs share one
   new gate. Each restriction uses the same data x but its own fixed
   control message. No algebraic relationship between controls is assumed. -/
namespace Restrict
open List Cone

abbrev Key := Wire × Wire
abbrev Op := Bool → Bool → Bool

def value (op : Op) (x state : List Bool) (p : Key) : Bool :=
  op (Cone.read x [] state p.1) (Cone.read x [] state p.2)

def unary (f : Bool → Bool) (a : Wire) : Option Wire :=
  if f false = f true then some (.fixed (f false))
  else if f false then none else some a

theorem unary_ok (f : Bool → Bool) (a w : Wire) (x state : List Bool)
    (h : unary f a = some w) :
    Cone.read x [] state w = f (Cone.read x [] state a) := by
  unfold unary at h
  split at h
  · rename_i eq
    cases h
    change f false = f _
    cases Cone.read x [] state a
    · rfl
    · exact eq
  · rename_i ne
    split at h
    · contradiction
    · rename_i hf
      cases h
      have h0 : f false = false := by cases e : f false <;> simp_all
      have h1 : f true = true := by cases e : f true <;> simp_all
      cases Cone.read x [] state a <;> simp [h0,h1]

/-- With no fixed input, also eliminate identical arguments, constants,
    and projections when the residual unary function is not negation. -/
def simple (op : Op) (a b : Wire) : Option Wire :=
  if a = b then unary (fun u => op u u) a
  else if op false false = op false true ∧ op true false = op true true then
    unary (fun u => op u false) a
  else if op false false = op true false ∧ op false true = op true true then
    unary (op false) b
  else none

theorem simple_ok (op : Op) (a b w : Wire) (x state : List Bool)
    (h : simple op a b = some w) :
    Cone.read x [] state w = op (Cone.read x [] state a) (Cone.read x [] state b) := by
  unfold simple at h
  split at h
  · rename_i eq
    subst b
    exact unary_ok (fun u => op u u) a w x state h
  · split at h
    · rename_i ind
      rw [unary_ok _ _ _ x state h]
      cases Cone.read x [] state b <;> cases Cone.read x [] state a <;> simp [ind.1,ind.2]
    · split at h
      · rename_i ind
        rw [unary_ok _ _ _ x state h]
        cases Cone.read x [] state a <;> cases Cone.read x [] state b <;> simp [ind.1,ind.2]
      · contradiction

def constant : Wire → Option Bool
  | .fixed a => some a
  | _ => none

theorem constant_read {w : Wire} {a : Bool} (h : constant w = some a) (x state : List Bool) :
    Cone.read x [] state w = a := by
  cases w <;> simp_all [constant,Cone.read]

/-- Both constants, a fixed argument giving a constant or an identity,
    and the cases in 'simple' use no gate. -/
def fold (op : Op) (p : Key) : Option Wire :=
  match constant p.1, constant p.2 with
  | some a, some b => some (.fixed (op a b))
  | some a, none => unary (op a) p.2
  | none, some b => unary (fun u => op u b) p.1
  | none, none => simple op p.1 p.2

theorem fold_ok (op : Op) (p : Key) (w : Wire) (x state : List Bool)
    (h : fold op p = some w) : Cone.read x [] state w = value op x state p := by
  unfold fold at h
  unfold value
  split at h
  · rename_i a b ha hb
    cases h
    rw [constant_read ha,constant_read hb]
    rfl
  · rename_i a ha _
    rw [constant_read ha]
    exact unary_ok _ _ _ _ _ h
  · rename_i b _ hb
    rw [constant_read hb]
    exact unary_ok _ _ _ _ _ h
  · exact simple_ok _ _ _ _ _ _ h

def unique : List Key → List Key
  | [] => []
  | p :: ps =>
    let old := unique ps
    if p ∈ old then old else p :: old

theorem unique_mem (ps : List Key) (p : Key) : p ∈ unique ps ↔ p ∈ ps := by
  induction ps with
  | nil => rfl
  | cons a ps ih =>
    rw [unique]
    split
    · rename_i ha
      rw [mem_cons,← ih]
      exact ⟨Or.inr,fun h => h.elim (fun e => e.symm ▸ ha) id⟩
    · rw [mem_cons,mem_cons,ih]

theorem unique_nodup (ps : List Key) : (unique ps).Nodup := by
  induction ps with
  | nil => exact nodup_nil
  | cons a ps ih =>
    rw [unique]
    split
    · exact ih
    · rename_i h
      exact nodup_cons.mpr ⟨h,ih⟩

def keys (op : Op) (ps : List Key) :=
  unique (ps.filter (fun p => (fold op p).isNone))

theorem keys_nodup (op : Op) (ps : List Key) : (keys op ps).Nodup :=
  unique_nodup _

theorem keys_mem (op : Op) (ps : List Key) (p : Key) :
    p ∈ keys op ps ↔ p ∈ ps ∧ fold op p = none := by
  simp [keys,unique_mem]

theorem keys_size (op : Op) (ps : List Key) : (keys op ps).length ≤ ps.length :=
  (keys_nodup op ps).length_le_of_subset
    (fun p h => ((keys_mem op ps p).mp h).1)

/-- Prefixing k new gates shifts all existing gate references by k. -/
def shift (k : Nat) : Wire → Wire
  | .gate d => .gate (k+d)
  | w => w

theorem shift_read (x state added : List Bool) (w : Wire) :
    Cone.read x [] (added ++ state) (shift added.length w) = Cone.read x [] state w := by
  cases w with
  | gate d =>
    have le : added.length ≤ added.length + d := by omega
    simp only [shift,Cone.read,getElem?_append_right le,Nat.add_sub_cancel_left]
  | _ => rfl

/-- Emit one physical gate per unsimplified distinct input pair.
    All pairs are expressed relative to the state preceding this batch. -/
def batch (op : Op) : List Key → List Gate → List Gate
  | [], gs => gs
  | p :: ps, gs =>
    ⟨op,shift ps.length p.1,shift ps.length p.2⟩ :: batch op ps gs

theorem batch_size (op : Op) (ps : List Key) (gs : List Gate) :
    (batch op ps gs).length = ps.length + gs.length := by
  induction ps with
  | nil => simp [batch]
  | cons p ps ih => simp [batch,ih,Nat.succ_add]

theorem batch_run (op : Op) (ps : List Key) (gs : List Gate) (x : List Bool) :
    run x [] (batch op ps gs) = ps.map (value op x (run x [] gs)) ++ run x [] gs := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    let added := ps.map (value op x (run x [] gs))
    have shiftOk : ∀ w, Cone.read x [] (added ++ run x [] gs) (shift ps.length w) =
        Cone.read x [] (run x [] gs) w := by
      intro w
      have h := shift_read x (run x [] gs) added w
      rw [show added.length = ps.length from length_map _] at h
      exact h
    rw [batch,run,ih]
    unfold added at shiftOk
    simp only [shiftOk,map_cons,cons_append,value]

def resolve (op : Op) (ks : List Key) (p : Key) :=
  match fold op p with
  | some w => shift ks.length w
  | none => Wire.gate (ks.idxOf p)

theorem resolve_ok (op : Op) (ps : List Key) (p : Key) (hp : p ∈ ps)
    (gs : List Gate) (x : List Bool) :
    Cone.read x [] (run x [] (batch op (keys op ps) gs)) (resolve op (keys op ps) p) =
      value op x (run x [] gs) p := by
  rw [batch_run,resolve]
  let ks := keys op ps
  let f := value op x (run x [] gs)
  split
  · rename_i w eq
    have sh := shift_read x (run x [] gs) (ks.map f) w
    rw [length_map] at sh
    exact sh.trans (fold_ok op p w x (run x [] gs) eq)
  · rename_i eq
    have mem : p ∈ ks := (keys_mem _ _ _).mpr ⟨hp,eq⟩
    have small := idxOf_lt_length_of_mem mem
    have lt : ks.idxOf p < (ks.map f).length := by simpa using small
    change (((ks.map f) ++ run x [] gs)[ks.idxOf p]?).getD false = f p
    rw [getElem?_append_left lt,getElem?_eq_getElem lt,getElem_map,
      getElem_idxOf small,Option.getD_some]


/-- refs r d is the current compiled wire representing original gate d
    for restriction row r. A row index is a position in the id list. -/
structure State where
  gates : List Gate
  refs : Nat → Nat → Wire
  counts : List Nat

def start : State := ⟨[],fun _ _ => .fixed false,[]⟩

def substWire (s : State) (r : Nat) (z : List Bool) : Wire → Wire
  | .message j => .fixed (z[j]?.getD false)
  | .gate d => s.refs r d
  | w => w

def args (s : State) (r : Nat) (z : List Bool) (g : Gate) : Key :=
  (substWire s r z g.left,substWire s r z g.right)

def emit (s : State) (op : Op) (ps : List Key) : State :=
  let ks := keys op ps
  let answers := ps.map (resolve op ks)
  ⟨batch op ks s.gates,
    fun r d => match d with
    | 0 => answers[r]?.getD (.fixed false)
    | j+1 => shift ks.length (s.refs r j),
    ks.length :: s.counts⟩

theorem emit_old (s : State) (op : Op) (ps : List Key) (x : List Bool) (r d : Nat) :
    Cone.read x [] (run x [] (emit s op ps).gates) ((emit s op ps).refs r (d+1)) =
      Cone.read x [] (run x [] s.gates) (s.refs r d) := by
  change Cone.read x [] (run x [] (batch op (keys op ps) s.gates))
    (shift (keys op ps).length (s.refs r d)) = _
  rw [batch_run]
  have h := shift_read x (run x [] s.gates)
    ((keys op ps).map (value op x (run x [] s.gates))) (s.refs r d)
  rw [length_map] at h
  exact h

theorem emit_new (s : State) (op : Op) (ps : List Key) (x : List Bool) (r : Nat)
    (p : Key) (h : ps[r]? = some p) :
    Cone.read x [] (run x [] (emit s op ps).gates) ((emit s op ps).refs r 0) =
      value op x (run x [] s.gates) p := by
  change Cone.read x [] (run x [] (batch op (keys op ps) s.gates))
    (((ps.map (resolve op (keys op ps)))[r]?).getD (.fixed false)) = _
  rw [getElem?_map,h]
  obtain ⟨hr,eq⟩ := List.getElem?_eq_some_iff.mp h
  exact resolve_ok op ps p (eq ▸ (getElem_mem hr)) s.gates x

variable {V : Type} [DecidableEq V]

def rows (ids : List V) (z : V → List Bool) (s : State) (g : Gate) :=
  ids.map (fun i => args s (ids.idxOf i) (z i) g)

theorem rows_at (ids : List V) (z : V → List Bool) (s : State) (g : Gate)
    (i : V) (hi : i ∈ ids) :
    (rows ids z s g)[ids.idxOf i]? = some (args s (ids.idxOf i) (z i) g) := by
  have lt := idxOf_lt_length_of_mem hi
  rw [rows,getElem?_map,getElem?_eq_getElem lt,getElem_idxOf lt]
  rfl

def stage (ids : List V) (z : V → List Bool) : List Gate → State
  | [] => start
  | g :: gs =>
    let s := stage ids z gs
    emit s g.op (rows ids z s g)

theorem stage_correct (ids : List V) (z : V → List Bool) (i : V) (hi : i ∈ ids)
    (x : List Bool) (gs : List Gate) :
    let s := stage ids z gs
    ∀ w, Cone.read x [] (run x [] s.gates) (substWire s (ids.idxOf i) (z i) w) =
      Cone.read x (z i) (run x (z i) gs) w := by
  induction gs with
  | nil =>
    intro s w
    cases w with
    | gate d => simp [s,stage,start,substWire,Cone.read,run]
    | _ => rfl
  | cons g gs ih =>
    intro s w
    cases w with
    | input j => rfl
    | message j => rfl
    | fixed b => rfl
    | gate d =>
      let old := stage ids z gs
      let ps := rows ids z old g
      cases d with
      | zero =>
        have h := emit_new old g.op ps x (ids.idxOf i) _ (rows_at ids z old g i hi)
        have hh := congr (congrArg g.op (ih g.left)) (ih g.right)
        exact h.trans hh
      | succ j =>
        exact (emit_old old g.op ps x (ids.idxOf i) j).trans (ih (.gate j))

def build (C : Circuit) (ids : List V) (z : V → List Bool) :=
  (stage ids z C.gates).gates

def out (C : Circuit) (ids : List V) (z : V → List Bool) (i : V) :=
  substWire (stage ids z C.gates) (ids.idxOf i) (z i) C.out

theorem correct (C : Circuit) (ids : List V) (z : V → List Bool)
    (i : V) (hi : i ∈ ids) (x : List Bool) :
    Cone.read x [] (run x [] (build C ids z)) (out C ids z i) =
      Cone.eval C x (z i) :=
  stage_correct ids z i hi x C.gates C.out


/-- Aligned with C.gates, newest first. Each entry is the number of
    distinct, non-folded ordered input pairs at this original gate. -/
def counts (C : Circuit) (ids : List V) (z : V → List Bool) :=
  (stage ids z C.gates).counts

def extra (C : Circuit) (ids : List V) (z : V → List Bool) :=
  ((counts C ids z).map (fun c => c-1)).sum

def saved (C : Circuit) (ids : List V) (z : V → List Bool) :=
  (counts C ids z).countP (· == 0)

theorem stage_cost (ids : List V) (z : V → List Bool) (gs : List Gate) :
    let s := stage ids z gs
    s.counts.length = gs.length ∧ s.gates.length = s.counts.sum ∧
    ∀ c ∈ s.counts, c ≤ ids.length := by
  induction gs with
  | nil => simp [stage,start]
  | cons g gs ih =>
    obtain ⟨hlen,hsum,lim⟩ := ih
    let s := stage ids z gs
    have bound := keys_size g.op (rows ids z s g)
    rw [rows,length_map] at bound
    simp only [stage,emit,length_cons,batch_size,sum_cons,hlen,hsum]
    exact ⟨trivial,trivial,forall_mem_cons.mpr ⟨bound,lim⟩⟩

theorem count_spec (C : Circuit) (ids : List V) (z : V → List Bool) :
    (counts C ids z).length = C.gates.length ∧
    (build C ids z).length = (counts C ids z).sum ∧
    ∀ c ∈ counts C ids z, c ≤ ids.length :=
  stage_cost ids z C.gates

theorem count_identity (cs : List Nat) :
    cs.sum + cs.countP (· == 0) = cs.length + (cs.map (fun c => c-1)).sum := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [sum_cons,countP_cons,length_cons,map_cons,sum_cons]
    simp only [beq_iff_eq]
    split <;> omega

/-- Exact accounting, including the credit for every gate that disappears
    entirely. Dead gates are retained unless all restrictions fold them. -/
theorem account (C : Circuit) (ids : List V) (z : V → List Bool) :
    (build C ids z).length + saved C ids z = C.gates.length + extra C ids z := by
  obtain ⟨len,sum,_⟩ := count_spec C ids z
  rw [sum,← len]
  exact count_identity (counts C ids z)

theorem size (C : Circuit) (ids : List V) (z : V → List Bool) :
    (build C ids z).length ≤ C.gates.length + extra C ids z := by
  rw [← account C ids z]
  exact Nat.le_add_right _ _

/-- If an independent lower bound applies to the compiled DAG, it transfers
    back to the original gate count after the exact duplication adjustment. -/
theorem transfer (C : Circuit) (ids : List V) (z : V → List Bool)
    (L : Nat) (lb : L ≤ (build C ids z).length) :
    L + saved C ids z ≤ C.gates.length + extra C ids z := by
  rw [← account C ids z]
  exact Nat.add_le_add_right lb _

end Restrict
