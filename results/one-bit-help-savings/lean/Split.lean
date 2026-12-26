import Plan

/- Split an arbitrarily interleaved, topologically ordered DAG without
   duplicating gates. Wires in each component are reindexed as gates of
   other components disappear. The port order is oldest to newest. -/
namespace Split
open List Cone

/-- The shared bank has owner none. Each value some i names the private
    DAG of output i. Only a shared gate can supply a boundary port. -/
structure Entry (V : Type) where
  gate : Gate
  owner : Option V
  port : Bool

variable {V : Type}

def source (es : List (Entry V)) : List Gate := es.map Entry.gate

def exposed (e : Entry V) : Bool :=
  match e.owner with
  | none => e.port
  | some _ => false

/-- Structural validity of a gate reference. Read-only data, constants
    and out-of-range references need no owner. An original message wire
    is false because the original DAG has an empty external message. -/
def visible (who : Option V) : List (Entry V) → Nat → Prop
  | [], _ => True
  | e :: _, 0 => e.owner = who ∨ (who ≠ none ∧ exposed e = true)
  | _ :: es, i+1 => visible who es i

def allowed (who : Option V) (es : List (Entry V)) : Wire → Prop
  | .gate i => visible who es i
  | _ => True

def valid : List (Entry V) → Prop
  | [] => True
  | e :: es => valid es ∧ allowed e.owner es e.gate.left ∧ allowed e.owner es e.gate.right

/-- Original value of a wire with the specified suffix of earlier gates. -/
def original (es : List (Entry V)) (x : List Bool) :=
  read x [] (run x [] (source es))

def messages : List (Entry V) → List Bool → List Bool
  | [], _ => []
  | e :: es, x =>
    if exposed e then messages es x ++ [original (e :: es) x (.gate 0)] else messages es x

theorem message_length (es : List (Entry V)) (x : List Bool) :
    (messages es x).length = es.countP exposed := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [messages,countP_cons]
    split <;> simp [ih]

/-- The message for a private component may already include ports from
    newer gates. Its prefix is enough for computations on earlier gates. -/
def Ready (who : Option V) (es : List (Entry V)) (x msg : List Bool) :=
  who = none ∨ ∃ tail, msg = messages es x ++ tail

theorem ready_tail {who : Option V} {e : Entry V} {es : List (Entry V)}
    {x msg : List Bool} (h : Ready who (e :: es) x msg) : Ready who es x msg := by
  rcases h with eq | ⟨tail,eq⟩
  · exact Or.inl eq
  right
  rw [messages] at eq
  split at eq
  · rw [append_assoc] at eq
    exact ⟨_,eq⟩
  · exact ⟨_,eq⟩

theorem port_value {who : Option V} {e : Entry V} {es : List (Entry V)}
    {x msg : List Bool} (h : Ready who (e :: es) x msg)
    (priv : who ≠ none) (pub : exposed e = true) :
    msg[es.countP exposed]?.getD false = original (e :: es) x (.gate 0) := by
  obtain ⟨tail,eq⟩ := h.resolve_left priv
  rw [messages,ite_eq_left pub,append_assoc] at eq
  rw [eq,← message_length es x,getElem?_append_right (Nat.le_refl _),
    Nat.sub_self,singleton_append,getElem?_cons_zero,Option.getD_some]

def bump : Wire → Wire
  | .gate i => .gate (i+1)
  | w => w

theorem read_bump (x msg state : List Bool) (b : Bool) (w : Wire) :
    read x msg (b :: state) (bump w) = read x msg state w := by
  cases w <;> rfl

variable [DecidableEq V]

/-- A reference to an earlier gate becomes its compacted gate position
    or, across the shared/private boundary, the corresponding message bit. -/
def relocate (who : Option V) : List (Entry V) → Nat → Wire
  | [], _ => .fixed false
  | e :: es, 0 =>
    if e.owner = who then .gate 0 else .message (es.countP exposed)
  | e :: es, i+1 =>
    if e.owner = who then bump (relocate who es i) else relocate who es i

def translate (who : Option V) (es : List (Entry V)) : Wire → Wire
  | .gate i => relocate who es i
  | .message _ => .fixed false
  | w => w

def translated (who : Option V) (es : List (Entry V)) (g : Gate) : Gate :=
  ⟨g.op,translate who es g.left,translate who es g.right⟩

def component (who : Option V) : List (Entry V) → List Gate
  | [] => []
  | e :: es =>
    if e.owner = who then translated who es e.gate :: component who es else component who es

def result (who : Option V) (es : List (Entry V)) (x msg : List Bool) (w : Wire) :=
  read x msg (run x msg (component who es)) (translate who es w)

theorem new_gate (who : Option V) (e : Entry V) (es : List (Entry V))
    (x msg : List Bool) (same : e.owner = who) :
    result who (e :: es) x msg (.gate 0) =
      e.gate.op (result who es x msg e.gate.left) (result who es x msg e.gate.right) := by
  unfold result
  rw [translate,relocate,ite_eq_left same,component,ite_eq_left same]
  rfl

theorem old_gate (who : Option V) (e : Entry V) (es : List (Entry V))
    (x msg : List Bool) (i : Nat) :
    result who (e :: es) x msg (.gate (i+1)) = result who es x msg (.gate i) := by
  unfold result
  rw [translate,relocate,component]
  split
  · rw [run,read_bump]; rfl
  · rfl

/-- Semantic preservation holds for every visible wire, including gates
    used by several later gates in different private components. -/
theorem simulate (es : List (Entry V)) (ok : valid es)
    (who : Option V) (x msg : List Bool) (ready : Ready who es x msg) :
    ∀ w, allowed who es w → result who es x msg w = original es x w := by
  induction es with
  | nil =>
    intro w _
    cases w with
    | gate i => simp [result,translate,relocate,original,source,run,Cone.read]
    | message j => simp [result,translate,original,Cone.read]
    | _ => rfl
  | cons e es ih =>
    have h := ih ok.1 (ready_tail ready)
    intro w hw
    cases w with
    | input i => rfl
    | fixed b => rfl
    | message j => simp [result,translate,original,Cone.read]
    | gate i =>
      cases i with
      | zero =>
        change e.owner = who ∨ (who ≠ none ∧ exposed e = true) at hw
        by_cases same : e.owner = who
        · have vl : allowed who es e.gate.left := same ▸ ok.2.1
          have vr : allowed who es e.gate.right := same ▸ ok.2.2
          rw [new_gate who e es x msg same,h _ vl,h _ vr]
          rfl
        · obtain ⟨priv,pub⟩ := hw.resolve_left same
          unfold result
          rw [translate,relocate,ite_eq_right same]
          exact port_value ready priv pub
      | succ i =>
        rw [old_gate,h (.gate i) hw]
        rfl

def earlier (e : Entry V) (ws : List Wire) :=
  if e.owner = none then ws.map bump else ws

def ports : List (Entry V) → List Wire
  | [] => []
  | e :: es =>
    let old := earlier e (ports es)
    if exposed e then old ++ [.gate 0] else old

omit [DecidableEq V] in
theorem ports_length (es : List (Entry V)) : (ports es).length = es.countP exposed := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have h : (earlier e (ports es)).length = es.countP exposed := by
      unfold earlier
      split <;> simp [ih]
    rw [ports,countP_cons]
    split <;> simp [h]

theorem earlier_values (e : Entry V) (es : List (Entry V)) (ws : List Wire) (x : List Bool) :
    Bank.encode (component none (e :: es)) (earlier e ws) x =
      Bank.encode (component none es) ws x := by
  rw [component,earlier]
  split
  · unfold Bank.encode
    rw [map_map]
    apply map_congr_left
    intro w _
    rw [Function.comp_apply,Cone.run,read_bump]
  · rfl

omit [DecidableEq V] in
theorem exposed_owner (e : Entry V) (pub : exposed e = true) : e.owner = none := by
  cases h : e.owner with
  | none => rfl
  | some i => simp [exposed,h] at pub

theorem bank_value (es : List (Entry V)) (ok : valid es) (x : List Bool) :
    Bank.encode (component none es) (ports es) x = messages es x := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have old := (earlier_values e es (ports es) x).trans (ih ok.1)
    rw [ports,messages]
    split
    · rename_i pub
      have same := exposed_owner e pub
      have top := simulate (e :: es) ok none x [] (Or.inl rfl)
        (.gate 0) (show visible none (e :: es) 0 from Or.inl same)
      unfold result at top
      rw [translate,relocate,ite_eq_left same] at top
      unfold Bank.encode at old ⊢
      rw [map_append,map_cons,map_nil,old,top]
    · exact old

/-- The extracted plan is executable even before certificates of its
    wiring discipline and output ownership are supplied. -/
def make (es : List (Entry V)) (out : V → Wire) : Cut.Plan V :=
  ⟨component none es,ports es,
    fun i => ⟨component (some i) es,translate (some i) es (out i)⟩⟩

theorem output_value (es : List (Entry V)) (out : V → Wire) (ok : valid es)
    (i : V) (legal : allowed (some i) es (out i)) (x : List Bool) :
    eval ((make es out).localD i) x (Cut.enc (make es out) x) =
      original es x (out i) := by
  have eq : Cut.enc (make es out) x = messages es x := bank_value es ok x
  rw [eq]
  exact simulate es ok (some i) x (messages es x) (Or.inr ⟨[],by simp⟩) _ legal

def localCount (es : List (Entry V)) (ids : List V) :=
  (ids.map (fun i => (component (some i) es).length)).sum

theorem local_skip (e : Entry V) (es : List (Entry V)) (ids : List V)
    (skip : ∀ i ∈ ids, e.owner ≠ some i) :
    localCount (e :: es) ids = localCount es ids := by
  unfold localCount
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  rw [component,ite_eq_right (skip i hi)]

theorem local_increment (e : Entry V) (es : List (Entry V)) (ids : List V)
    (nd : ids.Nodup) (i : V) (hi : i ∈ ids) (own : e.owner = some i) :
    localCount (e :: es) ids = localCount es ids + 1 := by
  induction ids with
  | nil => contradiction
  | cons j js ih =>
    obtain ⟨absent,nd⟩ := nodup_cons.mp nd
    change (component (some j) (e :: es)).length + localCount (e :: es) js =
      (component (some j) es).length + localCount es js + 1
    by_cases eq : i = j
    · subst j
      have skip : ∀ u ∈ js, e.owner ≠ some u := by
        intro u hu h
        have same := Option.some.inj (own.symm.trans h)
        exact absent (same.symm ▸ hu)
      rw [component,ite_eq_left own,length_cons,local_skip e es js skip]
      omega
    · have ne : e.owner ≠ some j := fun h => eq (Option.some.inj (own.symm.trans h))
      rw [component,ite_eq_right ne,ih nd ((mem_cons.mp hi).resolve_left eq)]
      omega

/-- Shared gates are counted once and each private gate belongs to one
    of the listed outputs. No dead-gate elimination is needed. -/
def assigned (es : List (Entry V)) (ids : List V) :=
  ∀ e ∈ es, ∀ i, e.owner = some i → i ∈ ids

theorem count_gates (es : List (Entry V)) (ids : List V)
    (nd : ids.Nodup) (owners : assigned es ids) :
    (component none es).length + localCount es ids = es.length := by
  induction es with
  | nil =>
    have zero : localCount ([] : List (Entry V)) ids = 0 := by
      unfold localCount
      change (ids.map (fun _ => 0)).sum = 0
      rw [Sharing.const_sum _ _ 0 (fun _ _ => rfl),Nat.mul_zero]
    rw [zero]
    rfl
  | cons e es ih =>
    have h := ih (fun a ha => owners a (mem_cons_of_mem _ ha))
    cases own : e.owner with
    | none =>
      have skip : ∀ i ∈ ids, e.owner ≠ some i := by simp [own]
      rw [component,ite_eq_left own,local_skip e es ids skip,length_cons,length_cons]
      omega
    | some i =>
      have ne : e.owner ≠ none := by simp [own]
      have hi := owners e (by simp) i own
      rw [component,ite_eq_right ne,local_increment e es ids nd i hi own,length_cons]
      omega

/-- Complete assembly for any chosen output identifiers. The last
    conjunct compares the entire ordered output vector. -/
theorem preserve (gs : List Gate) (out : V → Wire) (ids : List V)
    (es : List (Entry V)) (labeling : source es = gs)
    (nd : ids.Nodup) (owners : assigned es ids) (ok : valid es)
    (legal : ∀ i ∈ ids, allowed (some i) es (out i)) :
    let P := make es out
    Cut.cost P ids = gs.length ∧ P.out.length = es.countP exposed ∧
    (∀ x, Cut.enc P x = messages es x) ∧
    (∀ x, ∀ i ∈ ids, eval (P.localD i) x (Cut.enc P x) = read x [] (run x [] gs) (out i)) ∧
    (∀ x, ids.map (fun i => eval (P.localD i) x (Cut.enc P x)) =
      Bank.encode gs (ids.map out) x) := by
  subst gs
  refine ⟨?_,ports_length es,bank_value es ok,?_,?_⟩
  · exact (count_gates es ids nd owners).trans (length_map Entry.gate).symm
  · exact fun x i hi => output_value es out ok i (legal i hi) x
  · intro x
    unfold Bank.encode
    rw [map_map]
    apply map_congr_left
    exact fun i hi => output_value es out ok i (legal i hi) x

def decorate (gs : List Gate) (labels : List (Option V × Bool)) : List (Entry V) :=
  gs.zipWith (fun g p => ⟨g,p.1,p.2⟩) labels

omit [DecidableEq V] in
theorem decorate_source (gs : List Gate) (labels : List (Option V × Bool))
    (hl : labels.length = gs.length) : source (decorate gs labels) = gs := by
  induction gs generalizing labels with
  | nil => rfl
  | cons g gs ih =>
    cases labels with
    | nil => simp at hl
    | cons t ts =>
      exact congrArg (g :: ·) (ih ts (by simpa using hl))

def indexed (out : List Wire) (i : Nat) := out[i]?.getD (.fixed false)

theorem indexed_outputs (out : List Wire) :
    (range out.length).map (indexed out) = out := by
  apply List.ext_getElem (by simp)
  intro i _ hi
  rw [getElem_map,getElem_range,indexed,getElem?_eq_getElem hi,Option.getD_some]

/-- Ordinary gate/output lists with an aligned ownership labelling.
    Both costs are exact. A true port flag on a shared gate reserves
    one message wire, even when that wire is unused by the outputs. -/
theorem list_plan (gs : List Gate) (out : List Wire) (labels : List (Option Nat × Bool))
    (hl : labels.length = gs.length)
    (owners : assigned (decorate gs labels) (range out.length))
    (ok : valid (decorate gs labels))
    (legal : ∀ i < out.length, allowed (some i) (decorate gs labels) (indexed out i)) :
    ∃ P : Cut.Plan Nat,
      Cut.cost P (range out.length) = gs.length ∧
      P.out.length = (decorate gs labels).countP exposed ∧
      (∀ x, Cut.enc P x = messages (decorate gs labels) x) ∧
      (∀ x, (range out.length).map (fun i => eval (P.localD i) x (Cut.enc P x)) =
        Bank.encode gs out x) := by
  obtain ⟨cost,num,bank,_,all⟩ :=
    preserve gs (indexed out) (range out.length) _ (decorate_source gs labels hl)
      nodup_range owners ok (fun i hi => legal i (mem_range.mp hi))
  refine ⟨_,cost,num,bank,?_⟩
  intro x
  exact (all x).trans (congrArg (fun ws => Bank.encode gs ws x) (indexed_outputs out))

end Split
