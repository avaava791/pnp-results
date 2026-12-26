import Rewire

/- A bank can expose at most one new bit per gate. Common raw wires
   and constants are already available for free at every private tail. -/
namespace PortCap
open List HalfFamily Cone Cut Rewire
variable {V : Type}

def wires (gs : List Gate) := (range gs.length).map Wire.gate

theorem len (gs : List Gate) : (wires gs).length = gs.length := by
  simp [wires]

theorem packet (gs : List Gate) (x : Bits) :
    Bank.encode gs (wires gs) x = run x [] gs := by
  have sz : (run x [] gs).length = gs.length := by
    induction gs with
    | nil => rfl
    | cons g gs ih => simp [run,ih]
  apply ext_getElem (by rw [Bank.encode,length_map,len,sz])
  intro j _ hj
  simp only [Bank.encode,wires,getElem_map,getElem_range,Cone.read,
    getElem?_eq_getElem hj,Option.getD_some]

def translate : Wire → Wire
  | .message _ => .fixed false
  | .gate j => .message j
  | w => w

def pick (ws : List Wire) (j : Nat) :=
  translate (ws[j]?.getD (.fixed false))

theorem provides_all (P : Plan V) :
    Provides (Bank.encode P.gates (wires P.gates)) (enc P) [] (pick P.out) := by
  intro x j
  rw [packet,enc,Bank.encode,getElem?_map,pick]
  cases P.out[j]? with
  | none => rfl
  | some w => cases w <;> rfl

theorem capped (ids : List V) (P : Plan V) :
    ∃ Q : Plan V, Q.out.length = P.gates.length ∧ Q.gates = P.gates ∧
      cost Q ids = cost P ids ∧ ∀ i x, ViewCode.output Q i x = ViewCode.output P i x := by
  obtain ⟨Q,w,g,c,v⟩ := reroute P P.gates [] (wires P.gates) (provides_all P) ids
  simp only [length_nil,Nat.mul_zero,Nat.add_zero] at c
  exact ⟨Q,by rw [w,len],g,Nat.add_right_cancel c,v⟩

theorem cap (ids : List V) (n : Nat) (f : V → Bits → Bool) (b h : Nat) :
    TotalMin.value ids n f b h = TotalMin.value ids n f (min b h) h := by
  by_cases le : b ≤ h
  · rw [Nat.min_eq_left le]
  rw [Nat.min_eq_right (by omega : h ≤ b)]
  apply Nat.le_antisymm (TotalMin.antitone (by omega) (Nat.le_refl _))
  obtain ⟨P,_,sz,eq,ok⟩ := TotalMin.realize ids n f b h
  obtain ⟨Q,width,g,c,v⟩ := capped ids P
  exact TotalMin.iff_le.mp ⟨Q,by omega,by rw [g];exact sz,by omega,
    fun x hx i hi => (v i x).trans (ok x hx i hi)⟩

end PortCap
