import Cone

/- The same live-wire trace counts essential variables at a bank of outputs.
   For a private circuit using advice at least one live wire is reserved for
   the advice, even if the dependence witnesses use different messages. -/
namespace Bank
open List Cone

def encode (gs : List Cone.Gate) (out : List Cone.Wire) (x : List Bool) :=
  out.map (Cone.read x [] (Cone.run x [] gs))

private theorem data_nodup (s : List Nat) (nd : s.Nodup) :
    (s.map Wire.input).Nodup := by
  rw [List.Nodup, List.pairwise_map]
  exact List.Pairwise.imp (by simp) nd

private theorem traced_input (gs : List Gate) (out : List Wire)
    (i : Nat) (x msg : List Bool)
    (ne : out.map (read (flip x i) msg (run (flip x i) msg gs)) ≠
          out.map (read x msg (run x msg gs))) :
    Wire.input i ∈ trace gs out := by
  apply Classical.byContradiction
  intro absent
  apply ne
  apply List.map_congr_left
  apply trace_sound
  intro j hj
  rw [flip_other x i j (by intro e; subst j; contradiction)]

theorem bank (gs : List Cone.Gate) (out : List Cone.Wire) (s : List Nat) (nd : s.Nodup)
    (ess : ∀ i ∈ s, ∃ x, encode gs out (Cone.flip x i) ≠ encode gs out x) :
    s.length ≤ gs.length + out.length := by
  have sub : s.map Wire.input ⊆ trace gs out := by
    intro w hw
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hw
    obtain ⟨x, ne⟩ := ess i hi
    exact traced_input gs out i x [] ne
  have le := (data_nodup s nd).length_le_of_subset sub
  rw [length_map] at le
  exact Nat.le_trans le (trace_size gs out)

private theorem message_agree (gs : List Gate) (ws : List Wire) (x u v : List Bool)
    (same : ∀ j, Wire.message j ∈ trace gs ws → u[j]?.getD false = v[j]?.getD false) :
    ∀ w ∈ ws, read x u (run x u gs) w = read x v (run x v gs) w := by
  induction gs generalizing ws with
  | nil =>
    intro w hw
    cases w with
    | message j => exact same j hw
    | _ => rfl
  | cons g gs ih =>
    have h := ih (step g ws) same
    intro w hw
    by_cases ew : w = .gate 0
    · subst w
      have l := h g.left (by simp [step, hw])
      have r := h g.right (by simp [step, hw])
      have he := congr (congrArg g.op l) r
      exact he
    · rw [run, run, read_older _ _ _ _ _ ew, read_older _ _ _ _ _ ew]
      exact h _ (kept g ws hw ew)

theorem private_bound (C : Cone.Circuit) (s : List Nat) (nd : s.Nodup)
    (ess : ∀ i ∈ s, Cone.Depends C i)
    (uses : ∃ x u v, Cone.eval C x u ≠ Cone.eval C x v) :
    s.length ≤ C.gates.length := by
  obtain ⟨x, u, v, ne⟩ := uses
  have some_msg : ∃ j, Wire.message j ∈ trace C.gates [C.out] := by
    apply Classical.byContradiction
    intro no
    apply ne
    exact message_agree C.gates [C.out] x u v
      (fun j hj => False.elim (no ⟨j, hj⟩)) C.out (mem_cons_self ..)
  obtain ⟨j, hj⟩ := some_msg
  have nd' : (Wire.message j :: s.map Wire.input).Nodup :=
    nodup_cons.mpr ⟨by simp, data_nodup s nd⟩
  have sub : Wire.message j :: s.map Wire.input ⊆ trace C.gates [C.out] := by
    refine cons_subset.mpr ⟨hj, ?_⟩
    intro w hw
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hw
    obtain ⟨y, msg, diff⟩ := ess i hi
    apply traced_input C.gates [C.out] i y msg
    simpa [eval] using diff
  have le := Nat.le_trans (nd'.length_le_of_subset sub) (trace_size C.gates [C.out])
  simpa using le

end Bank
