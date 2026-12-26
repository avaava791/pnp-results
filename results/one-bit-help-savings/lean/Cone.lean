import Std

/- Binary Boolean circuits with unrestricted reuse of previous gate outputs.
   Tracing one live output backwards through one gate adds at most one live
   wire, including when several later gates read that same output. -/
namespace Cone
open List

/-- A gate reference is relative to the wires already computed, with
    0 denoting the newest one. Data and message indices are absolute.
    All references outside the corresponding list denote false. -/
inductive Wire where
  | input (i : Nat)
  | message (j : Nat)
  | fixed (b : Bool)
  | gate (d : Nat)
deriving DecidableEq

structure Gate where
  op : Bool → Bool → Bool
  left : Wire
  right : Wire

/-- The newest gate is at the head of the list. Both arguments of each
    gate can read any earlier gate, namely any position in the tail. -/
structure Circuit where
  gates : List Gate
  out : Wire

def read (x msg state : List Bool) : Wire → Bool
  | .input i => x[i]?.getD false
  | .message j => msg[j]?.getD false
  | .fixed b => b
  | .gate d => state[d]?.getD false

def run (x msg : List Bool) : List Gate → List Bool
  | [] => []
  | g :: gs =>
    let state := run x msg gs
    g.op (read x msg state g.left) (read x msg state g.right) :: state

def eval (C : Circuit) (x msg : List Bool) : Bool :=
  read x msg (run x msg C.gates) C.out

def flip (x : List Bool) (i : Nat) := x.set i (!(x[i]?.getD false))

theorem flip_length (x : List Bool) (i : Nat) : (flip x i).length = x.length :=
  List.length_set

theorem flip_get (x : List Bool) (i : Nat) (h : i < x.length) :
    (flip x i)[i]?.getD false = !(x[i]?.getD false) := by
  simp only [flip,List.getElem?_set_self h,Option.getD_some]

theorem flip_other (x : List Bool) (i j : Nat) (h : i ≠ j) :
    (flip x i)[j]? = x[j]? := List.getElem?_set_ne h

theorem flip_involutive (x : List Bool) (i : Nat) (h : i < x.length) :
    flip (flip x i) i = x := by
  unfold flip
  rw [List.getElem?_set_self h,Option.getD_some,Bool.not_not,List.set_set,
      List.getElem?_eq_getElem h,Option.getD_some,List.set_getElem_self h]

/-- Reindex a reference when going back one gate. The removed gate
    itself is dealt with separately in 'step'. -/
def older : Wire → Wire
  | .gate (d+1) => .gate d
  | w => w

def step (g : Gate) (ws : List Wire) : List Wire :=
  if .gate 0 ∈ ws then
    g.left :: g.right :: (ws.filter (fun w => decide (w ≠ .gate 0))).map older
  else ws.map older

/-- All references to the removed gate are replaced together. Adding
    two wires for each occurrence would only yield a formula bound. -/
theorem step_size (g : Gate) (ws : List Wire) : (step g ws).length ≤ ws.length + 1 := by
  unfold step
  split
  · rename_i mem
    have lt : (ws.filter (fun w => decide (w ≠ .gate 0))).length < ws.length := by
      apply Nat.lt_of_le_of_ne (List.length_filter_le _ _)
      intro e
      have bad := List.length_filter_eq_length_iff.mp e (.gate 0) mem
      simp at bad
    simp only [length_cons,length_map]
    omega
  · simp

theorem kept (g : Gate) (ws : List Wire) {w : Wire} (mem : w ∈ ws) (ne : w ≠ .gate 0) :
    older w ∈ step g ws := by
  unfold step
  split
  · exact mem_cons_of_mem _ (mem_cons_of_mem _ (mem_map.mpr
      ⟨w,mem_filter.mpr ⟨mem,decide_eq_true ne⟩,rfl⟩))
  · exact mem_map.mpr ⟨w,mem,rfl⟩

theorem read_older (x msg state : List Bool) (b : Bool) (w : Wire) (ne : w ≠ .gate 0) :
    read x msg (b :: state) w = read x msg state (older w) := by
  cases w with
  | gate d => cases d with
    | zero => contradiction
    | succ d => rfl
  | _ => rfl

def trace : List Gate → List Wire → List Wire
  | [], ws => ws
  | g :: gs, ws => trace gs (step g ws)

theorem trace_size (gs : List Gate) (ws : List Wire) :
    (trace gs ws).length ≤ gs.length + ws.length := by
  induction gs generalizing ws with
  | nil => simp [trace]
  | cons g gs ih =>
    have a := step_size g ws
    have b := ih (step g ws)
    rw [trace,length_cons]
    omega

/-- Agreement on the traced input references suffices for agreement
    on all requested wires. The message may be any shared constant. -/
theorem trace_sound (gs : List Gate) (ws : List Wire) (x y msg : List Bool)
    (same : ∀ i, Wire.input i ∈ trace gs ws → x[i]?.getD false = y[i]?.getD false) :
    ∀ w ∈ ws, read x msg (run x msg gs) w = read y msg (run y msg gs) w := by
  induction gs generalizing ws with
  | nil =>
    intro w mem
    cases w with
    | input i => exact same i mem
    | _ => rfl
  | cons g gs ih =>
    have h := ih (step g ws) same
    intro w mem
    by_cases ne : w = .gate 0
    · subst w
      have hl := h g.left (by simp [step,mem])
      have hr := h g.right (by simp [step,mem])
      have he := congr (congrArg g.op hl) hr
      exact he
    · rw [run,run,read_older _ _ _ _ _ ne,read_older _ _ _ _ _ ne]
      exact h _ (kept g ws mem ne)


def inputIndex : Wire → Option Nat
  | .input i => some i
  | _ => none

theorem thin (xs : List Nat) : ∃ s : List Nat, s.Nodup ∧ s.length ≤ xs.length ∧ xs ⊆ s := by
  induction xs with
  | nil => exact ⟨[],by simp⟩
  | cons i xs ih =>
    obtain ⟨s,nd,le,sub⟩ := ih
    by_cases h : i ∈ s
    · exact ⟨s,nd,by simp only [length_cons]; omega,cons_subset.mpr ⟨h,sub⟩⟩
    · exact ⟨i :: s,nodup_cons.mpr ⟨h,nd⟩,by simpa using le,
        cons_subset.mpr ⟨mem_cons_self ..,fun _ hj => mem_cons_of_mem _ (sub hj)⟩⟩

/-- A *single* set of at most g+1 data variables works simultaneously
    for every message, even if a message is longer than the circuit. -/
theorem support (C : Circuit) :
    ∃ s : List Nat, s.Nodup ∧ s.length ≤ C.gates.length + 1 ∧
      ∀ x y msg : List Bool,
      (∀ i ∈ s, x[i]?.getD false = y[i]?.getD false) → eval C x msg = eval C y msg := by
  let live := trace C.gates [C.out]
  obtain ⟨s,nd,le,sub⟩ := thin (live.filterMap inputIndex)
  have size := Nat.le_trans le (List.length_filterMap_le inputIndex live)
  refine ⟨s,nd,Nat.le_trans size (trace_size C.gates [C.out]),?_⟩
  intro x y msg same
  apply trace_sound C.gates [C.out] x y msg _ C.out (mem_cons_self ..)
  intro i hi
  exact same i (sub (mem_filterMap.mpr ⟨.input i,hi,rfl⟩))

def Depends (C : Circuit) (i : Nat) : Prop :=
  ∃ x msg : List Bool, eval C (flip x i) msg ≠ eval C x msg

/-- Every list of pairwise distinct essential data variables has at most
    g+1 entries. Each dependence may have its own witnessing message. -/
theorem bound (C : Circuit) (s : List Nat) (nd : s.Nodup)
    (ess : ∀ i ∈ s, Depends C i) : s.length ≤ C.gates.length + 1 := by
  obtain ⟨vars,_,le,same⟩ := support C
  apply Nat.le_trans _ le
  apply nd.length_le_of_subset
  intro i hi
  apply Classical.byContradiction
  intro out
  obtain ⟨x,msg,ne⟩ := ess i hi
  apply ne
  apply same
  intro j hj
  rw [flip_other x i j (by intro e; subst j; contradiction)]

theorem unused (C : Circuit) (m : Nat) (h : C.gates.length + 1 < m) :
    ∃ i < m, ∀ x msg : List Bool, eval C (flip x i) msg = eval C x msg := by
  apply Classical.byContradiction
  intro no
  have ess : ∀ i ∈ range m, Depends C i := by
    intro i hi
    apply Classical.byContradiction
    intro neg
    exact no ⟨i,mem_range.mp hi,fun x msg =>
      Classical.byContradiction (fun ne => neg ⟨x,msg,ne⟩)⟩
  have le := bound C (range m) nodup_range ess
  rw [length_range] at le
  exact Nat.not_le.mpr h le

end Cone
