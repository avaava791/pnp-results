import SharedUpper

/- Upper tradeoffs for a common XOR of two length-d conjunctions with
   one raw leaf per output. Counts use truncated natural subtraction. -/
namespace SharedRange
open List Cone HalfFamily Cut Ports Front
variable {V : Type} {u v : List Nat} {d : Nat}

/-- The full core is transmitted as a single bit. Each decoder only
    uses one XOR gate and one of the raw data variables. -/
theorem complete (ids : List V) (n : Nat) (leaf : V → Nat) (hu : u.length = d)
    (hv : v.length = d) (hd : 2 ≤ d) :
    Front.Can ids n (task u v leaf) 1 (fun _ => 1) (2*d-1) := by
  have nu := length_pos_iff.mp (show 0 < u.length by omega)
  have nv := length_pos_iff.mp (show 0 < v.length by omega)
  obtain ⟨E,D,e,t,ok⟩ := Aggregate.whole n [u,v] [] (by simp) (by simp [nu,nv])
  simp only [flatten_cons,flatten_nil,length_append,length_nil,hu,hv] at e t
  let P : Plan Unit := ⟨E.gates,[E.out],fun _ => D⟩
  exact SharedUpper.last_gate ids leaf P (Nat.le_refl _)
    (show E.gates.length ≤ 2*d-1 by omega) (show D.gates.length + 1 ≤ 1 by omega) ok

theorem small (ids : List V) (n : Nat) (leaf : V → Nat) (hu : u.length = d)
    (hv : v.length = d) (hd : 2 ≤ d) (g : Nat) (lo : 1 ≤ g) :
    Front.Can ids n (task u v leaf) 1 (fun _ => g) (2*d-1) := by
  obtain ⟨P,ports,sz,budget,ok⟩ := complete ids n leaf hu hv hd
  exact ⟨P,ports,sz,fun i hi => Nat.le_trans (budget i hi) lo,ok⟩

/-- If the first block has room for a prefix of 2d-g+1 variables,
    transmit just the AND of that prefix. When g ≥ 2d the port may
    forward a single raw wire at no gate cost. -/
theorem large (ids : List V) (n : Nat) (leaf : V → Nat) (hu : u.length = d)
    (hv : v.length = d) (hd : 2 ≤ d) (g : Nat) (lo : d+1 ≤ g) :
    Front.Can ids n (task u v leaf) 1 (fun _ => g) (2*d-g) := by
  let k := 2*d-g+1
  have fit : k ≤ u.length := by unfold k;omega
  have valid : u.take k ≠ [] :=
    length_pos_iff.mp (by rw [length_take_of_le fit];unfold k;omega)
  have nv := length_pos_iff.mp (show 0 < v.length by omega)
  have w := Aggregate.piece n (u.take k) (u.drop k) [v] valid (by simp [nv])
  rw [take_append_drop,length_take_of_le fit,length_drop] at w
  obtain ⟨E,D,e,t,ok⟩ := w
  simp only [flatten_cons,flatten_nil,length_append,length_nil,hu,hv] at t
  let P : Plan Unit := ⟨E.gates,[E.out],fun _ => D⟩
  exact SharedUpper.last_gate ids leaf P (Nat.le_refl _)
    (show E.gates.length ≤ 2*d-g by unfold k at e;omega)
    (show D.gates.length + 1 ≤ g by unfold k at t;omega) ok

/-- With two ports there is no rounding for any positive private budget. -/
theorem two (ids : List V) (n : Nat) (leaf : V → Nat) (hu : u.length = d)
    (hv : v.length = d) (hd : 2 ≤ d) (g : Nat) (lo : 1 ≤ g) :
    Front.Can ids n (task u v leaf) 2 (fun _ => g) (2*d-g) := by
  have nu := length_pos_iff.mp (show 0 < u.length by omega)
  have nv := length_pos_iff.mp (show 0 < v.length by omega)
  obtain ⟨P,ports,cost,priv,ok⟩ :=
    TwoPorts.arbitrary (p:=[u,v]) (n:=n) (by simp) (by simp [nu,nv]) (g-1)
  simp only [flatten_cons,flatten_nil,length_append,length_nil,hu,hv] at cost
  exact SharedUpper.last_gate ids leaf P ports (by omega) (by omega) ok

end SharedRange
