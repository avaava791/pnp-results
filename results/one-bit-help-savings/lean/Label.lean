import Split

/- Automatic ownership and boundary discovery for an arbitrary gate DAG.
   Each demand is either from a private output component (some i) or
   from the shared component (none). Gates are scanned newest first.

   A gate with no demands is kept as a non-port shared gate. Its fan-ins
   still receive shared demands so the entire original graph stays legal.
   Dead gates can thus increase the port count compared to first pruning
   the graph. No minimality property is required or claimed. -/
namespace Label
open List Cone Split
variable {V : Type}

abbrev Requests (V : Type) := Nat → List (Option V)

/-- At the output layer, collect all output identifiers using position d. -/
def initial (out : V → Wire) (ids : List V) : Requests V :=
  fun d => (ids.filter (fun i => decide (out i = .gate d))).map some

def push (who : Option V) (w : Wire) (d : Nat) (rs : List (Option V)) :=
  if w = .gate d then who :: rs else rs

/-- Older references are reindexed and both inputs of the gate just
    processed add a demand from the newly selected owner. -/
def advance (rs : Requests V) (who : Option V) (g : Gate) : Requests V :=
  fun d => push who g.left d (push who g.right d (rs (d+1)))

theorem push_mem (who v : Option V) (w : Wire) (d : Nat) (rs : List (Option V)) :
    v ∈ push who w d rs ↔ (w = .gate d ∧ v = who) ∨ v ∈ rs := by
  by_cases h : w = .gate d <;> simp [push,h]

theorem advance_mem (rs : Requests V) (who : Option V) (g : Gate) (d : Nat) (v : Option V) :
    v ∈ advance rs who g d ↔
      ((g.left = .gate d ∨ g.right = .gate d) ∧ v = who) ∨ v ∈ rs (d+1) := by
  simp only [advance,push_mem]
  grind

def Within (ids : List V) (rs : Requests V) : Prop :=
  ∀ d i, some i ∈ rs d → i ∈ ids

theorem initial_within (ids : List V) (out : V → Wire) : Within ids (initial out ids) := by
  intro d i hi
  obtain ⟨j,hj,h⟩ := mem_map.mp hi
  exact Option.some.inj h ▸ (mem_filter.mp hj).1

variable [DecidableEq V]

/-- A nonempty unanimous private demand gives a private owner.
    In every other case the gate is shared. -/
def owner : List (Option V) → Option V
  | some i :: rs => if rs.all (fun j => decide (j = some i)) then some i else none
  | _ => none

def mark (g : Gate) (rs : List (Option V)) : Entry V :=
  ⟨g,owner rs, (owner rs).isNone && rs.any Option.isSome⟩

theorem owner_iff (rs : List (Option V)) (i : V) :
    owner rs = some i ↔ some i ∈ rs ∧ ∀ v ∈ rs, v = some i := by
  cases rs with
  | nil => simp [owner]
  | cons a rs =>
    cases a with
    | none => simp [owner]
    | some j =>
      constructor
      · intro h
        rw [owner] at h
        split at h
        · rename_i unanimous
          have ji := Option.some.inj h
          subst i
          exact ⟨mem_cons_self ..,forall_mem_cons.mpr ⟨rfl,
            fun z hz => of_decide_eq_true (all_eq_true.mp unanimous z hz)⟩⟩
        · contradiction
      · rintro ⟨_,all⟩
        have ji := Option.some.inj (all (some j) (mem_cons_self ..))
        subst i
        have agree : rs.all (fun a => decide (a = some j)) = true :=
          all_eq_true.mpr (fun v hv => decide_eq_true (all v (mem_cons_of_mem _ hv)))
        rw [owner,ite_eq_left agree]

theorem exposed_iff (g : Gate) (rs : List (Option V)) :
    exposed (mark g rs) = true ↔ owner rs = none ∧ ∃ i, some i ∈ rs := by
  have someRequest : rs.any Option.isSome = true ↔ ∃ i, some i ∈ rs := by
    rw [any_eq_true]
    constructor
    · rintro ⟨u,mem,yes⟩
      obtain ⟨i,rfl⟩ := Option.isSome_iff_exists.mp yes
      exact ⟨i,mem⟩
    · rintro ⟨i,hi⟩
      exact ⟨some i,hi,rfl⟩
  cases h : owner rs <;> simp [exposed,mark,h,someRequest]

theorem mark_visible (g : Gate) (rs : List (Option V)) (v : Option V) (hv : v ∈ rs)
    (es : List (Entry V)) : visible v (mark g rs :: es) 0 := by
  rw [visible]
  cases h : owner rs with
  | some i =>
    exact Or.inl (h.trans (((owner_iff rs i).mp h).2 v hv).symm)
  | none =>
    cases v with
    | none => exact Or.inl h
    | some i => exact Or.inr ⟨by simp,(exposed_iff g rs).mpr ⟨h,i,hv⟩⟩

theorem advance_within (ids : List V) (rs : Requests V) (g : Gate)
    (within : Within ids rs) : Within ids (advance rs (owner (rs 0)) g) := by
  intro d i hi
  rcases (advance_mem _ _ _ _ _).mp hi with ⟨_,h⟩ | old
  · exact within 0 i ((owner_iff _ _).mp h.symm).1
  · exact within _ i old

def scan : List Gate → Requests V → List (Entry V)
  | [], _ => []
  | g :: gs, rs =>
    let e := mark g (rs 0)
    e :: scan gs (advance rs e.owner g)

theorem scan_correct (gs : List Gate) (ids : List V) (rs : Requests V)
    (within : Within ids rs) :
    let es := scan gs rs
    valid es ∧ source es = gs ∧ assigned es ids ∧
      ∀ d v, v ∈ rs d → visible v es d := by
  induction gs generalizing rs with
  | nil =>
    exact ⟨trivial,rfl,fun _ h => False.elim (not_mem_nil h),fun d _ _ => by simp [scan,visible]⟩
  | cons g gs ih =>
    let e := mark g (rs 0)
    let es := scan gs (advance rs e.owner g)
    obtain ⟨legal,src,idsOk,seen⟩ := ih _ (advance_within ids rs g within)
    have inputs : ∀ w : Wire, g.left = w ∨ g.right = w → allowed e.owner es w := by
      intro w hw
      cases w with
      | gate d => exact seen d e.owner ((advance_mem _ _ _ _ _).mpr (Or.inl ⟨hw,rfl⟩))
      | _ => trivial
    refine ⟨⟨legal,inputs _ (Or.inl rfl),inputs _ (Or.inr rfl)⟩,?_,?_,?_⟩
    · exact congrArg (g :: ·) src
    · intro a ha i own
      change a ∈ e :: es at ha
      rcases mem_cons.mp ha with rfl | h
      · exact within 0 i ((owner_iff _ _).mp own).1
      · exact idsOk a h i own
    · intro d v hv
      cases d with
      | zero => exact mark_visible g (rs 0) v hv es
      | succ d => exact seen d v ((advance_mem _ _ _ _ _).mpr (Or.inr hv))


def entries (gs : List Gate) (out : V → Wire) (ids : List V) :=
  scan gs (initial out ids)

/-- The generated labels simultaneously certify all local gate inputs,
    the original gate order, owner membership and all output wires. -/
theorem correct (gs : List Gate) (out : V → Wire) (ids : List V) :
    let es := entries gs out ids
    valid es ∧ source es = gs ∧ assigned es ids ∧
      ∀ i ∈ ids, allowed (some i) es (out i) := by
  obtain ⟨ok,src,own,visible⟩ := scan_correct gs ids _ (initial_within ids out)
  refine ⟨ok,src,own,?_⟩
  intro i hi
  cases eq : out i with
  | gate d =>
    exact visible d (some i) (mem_map.mpr
      ⟨i,mem_filter.mpr ⟨hi,decide_eq_true eq⟩,rfl⟩)
  | _ => trivial

def plan (gs : List Gate) (out : V → Wire) (ids : List V) : Cut.Plan V :=
  Split.make (entries gs out ids) out

/-- No labelling certificate is required from the caller. -/
theorem preserve (gs : List Gate) (out : V → Wire) (ids : List V) (nd : ids.Nodup) :
    let P := plan gs out ids
    let es := entries gs out ids
    Cut.cost P ids = gs.length ∧ P.out.length = es.countP exposed ∧
    (∀ x, Cut.enc P x = messages es x) ∧
    (∀ x, ∀ i ∈ ids,
      eval (P.localD i) x (Cut.enc P x) = Cone.read x [] (run x [] gs) (out i)) ∧
    (∀ x, ids.map (fun i => eval (P.localD i) x (Cut.enc P x)) =
      Bank.encode gs (ids.map out) x) := by
  obtain ⟨ok,src,own,leg⟩ := correct gs out ids
  exact Split.preserve gs out ids _ src nd own ok leg

/-- Direct specialization to a gate list and an ordered output list.
    The gate count and output values are preserved without hypotheses. -/
theorem list_plan (gs : List Gate) (out : List Wire) :
    let ids := range out.length
    let P := plan gs (indexed out) ids
    Cut.cost P ids = gs.length ∧
      P.out.length = (entries gs (indexed out) ids).countP exposed ∧
      ∀ x, ids.map (fun i => eval (P.localD i) x (Cut.enc P x)) =
        Bank.encode gs out x := by
  obtain ⟨cost,num,_,_,all⟩ := preserve gs (indexed out) (range out.length) nodup_range
  exact ⟨cost,num,fun x => (all x).trans
    (congrArg (fun ws => Bank.encode gs ws x) (indexed_outputs out))⟩

end Label
