import DeltaSpec
import HalfFamily

/- For circuits without nontrivial constant derivatives, the pair of
   arguments at each nonlinear gate jointly distinguish all raw inputs.
   If some inputs may only enter affine gates, their values can instead
   be distinguished by the vector of affine gate outputs. -/
namespace DeltaRank
open List Cone HalfFamily DeltaSpec

abbrev X := Nat → Bool
def word (n : Nat) (x : X) := (range n).map x
def shift (z x y : X) : X := fun i => z i ^^ (x i ^^ y i)
def wire (gs : List Gate) (w : Wire) (n : Nat) (x : X) :=
  Cone.read (word n x) [] (run (word n x) [] gs) w

/-- Nonlinear gates contribute two bits each. The order is the order
    of the gate list, from newest to oldest. -/
def record (n : Nat) (x : X) : List Gate → Bits
  | [] => []
  | g::gs => if nl g then wire gs g.left n x :: wire gs g.right n x :: record n x gs
             else record n x gs

def outputs (n : Nat) (x : X) : List Gate → Bits
  | [] => []
  | g::gs => if nl g then outputs n x gs
             else g.op (wire gs g.left n x) (wire gs g.right n x) :: outputs n x gs

variable {m n : Nat} {gs : List Gate} {x y : X}

theorem record_len (gs : List Gate) (n : Nat) (x : X) :
    (record n x gs).length = 2 * (gs.filter nl).length := by
  induction gs with
  | nil => simp [record]
  | cons g gs ih => cases h : nl g <;> simp [record, h, ih, Nat.mul_add]

theorem outputs_len (gs : List Gate) (n : Nat) (x : X) :
    (outputs n x gs).length = (gs.filter (fun g => !nl g)).length := by
  induction gs with
  | nil => simp [outputs]
  | cons g gs ih => cases h : nl g <;> simp [outputs, h, ih]

private theorem affine (g : Gate) (h : nl g = false)
    (a b c d e f : Bool) :
    g.op (a ^^ (b ^^ c)) (d ^^ (e ^^ f)) =
      (g.op a d ^^ (g.op b e ^^ g.op c f)) := by
  let v := fun p q => ((p && (g.op false false ^^ g.op true false)) ^^
    (q && (g.op false false ^^ g.op false true))) ^^ g.op false false
  have eq (p q : Bool) : g.op p q = v p q := by
    unfold nl at h
    unfold v
    cases p <;> cases q <;> revert h <;>
      generalize g.op false false = i <;> generalize g.op false true = j <;>
      generalize g.op true false = k <;> generalize g.op true true = l <;>
      cases i <;> cases j <;> cases k <;> cases l <;> decide
  rw [eq, eq a, eq b, eq c]
  have law : ∀ p q r a b c d e f : Bool,
      ((((a ^^ (b ^^ c)) && p) ^^ ((d ^^ (e ^^ f)) && q)) ^^ r) =
      ((((a && p) ^^ (d && q)) ^^ r) ^^
       ((((b && p) ^^ (e && q)) ^^ r) ^^ (((c && p) ^^ (f && q)) ^^ r))) := by
    decide +kernel
  exact law _ _ _ _ _ _ _ _ _

theorem raw (i n : Nat) (x : X) :
    (word n x)[i]?.getD false = if i < n then x i else false := by
  by_cases h : i < n
  · simp [word,h]
  · rw [getElem?_eq_none]; simp [h]
    simpa [word] using Nat.le_of_not_gt h

theorem translate (h : record n x gs = record n y gs) (z : X) (w : Wire) :
    wire gs w n (shift z x y) =
      (wire gs w n z ^^ (wire gs w n x ^^ wire gs w n y)) := by
  induction gs generalizing w with
  | nil =>
    cases w with
    | input i => simp only [wire,Cone.read,raw]; split <;> rfl
    | _ => simp [wire,Cone.read,run]
  | cons g gs ih =>
    have tail : record n x gs = record n y gs := by
      cases a : nl g <;> simp [record,a] at h
      · exact h
      · exact h.2.2
    cases w with
    | input i => simp only [wire,Cone.read,raw]; split <;> rfl
    | message i => simp [wire,Cone.read]
    | fixed b => simp [wire,Cone.read]
    | gate i =>
      cases i with
      | succ i => exact ih tail (.gate i)
      | zero =>
        let val (u : X) := g.op (wire gs g.left n u) (wire gs g.right n u)
        change val (shift z x y) = (val z ^^ (val x ^^ val y))
        unfold val
        rw [ih tail _,ih tail _]
        cases a : nl g with
        | false => exact affine g a _ _ _ _ _ _
        | true =>
          simp [record,a] at h
          simp [h.1,h.2.1]

/-- If the two runs agree at affine outputs and off the designated
    input set, they agree at both operands of each nonlinear gate. -/
theorem recover (vis : ∀ g ∈ gs, nl g = true → ∀ i < m,
    g.left ≠ .input i ∧ g.right ≠ .input i)
    (same : ∀ i, m ≤ i → x i = y i)
    (eq : outputs n x gs = outputs n y gs) :
    record n x gs = record n y gs ∧ run (word n x) [] gs = run (word n y) [] gs := by
  induction gs with
  | nil => exact ⟨rfl,rfl⟩
  | cons g gs ih =>
    have tail : outputs n x gs = outputs n y gs := by
      cases a : nl g <;> simp [outputs,a] at eq
      · exact eq.2
      · exact eq
    obtain ⟨recEq,runEq⟩ := ih (fun a e => vis a (mem_cons_of_mem _ e)) tail
    have readEq (w : Wire) (miss : ∀ i < m, w ≠ .input i) :
        wire gs w n x = wire gs w n y := by
      cases w with
      | input i =>
        have le := Nat.le_of_not_gt (fun h => miss i h rfl)
        simp [wire,Cone.read,raw,same i le]
      | _ => simp [wire,Cone.read,runEq]
    have head (a : nl g = true) : wire gs g.left n x = wire gs g.left n y ∧
        wire gs g.right n x = wire gs g.right n y :=
      ⟨readEq _ (fun i l => (vis g mem_cons_self a i l).1),
        readEq _ (fun i l => (vis g mem_cons_self a i l).2)⟩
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

def NoPeriod (C : Circuit) (n : Nat) :=
  ∀ x y : Nat → Bool, (∀ z : Nat → Bool,
    eval C ((List.range n).map (fun i => z i ^^ (x i ^^ y i))) [] =
      (eval C ((List.range n).map z) [] ^^
       (eval C ((List.range n).map x) [] ^^ eval C ((List.range n).map y) []))) →
    ∀ i < n, x i = y i

theorem separate {C : Circuit} (no : NoPeriod C n)
    (eq : record n x C.gates = record n y C.gates) :
    ∀ i < n, x i = y i :=
  no x y (fun z => translate eq z C.out)

private def bits (b : Bits) : X := fun i => b[i]?.getD false

private theorem count (m k : Nat) (f : X → Bits) (len : ∀ x, (f x).length = k)
    (inj : ∀ x y, (∀ i, m ≤ i → x i = y i) → f x = f y → ∀ i < m, x i = y i) :
    m ≤ k := by
  have distinct : ∀ x ∈ cube m, ∀ y ∈ cube m, f (bits x) = f (bits y) → x = y := by
    intro x hx y hy e
    rw [cube_mem] at hx hy
    have same (i : Nat) (hi : m ≤ i) : bits x i = bits y i := by
      simp only [bits, getElem?_eq_none (show x.length ≤ i by omega),
        getElem?_eq_none (show y.length ≤ i by omega)]
    apply List.ext_getElem (by omega)
    intro i xi yi
    simpa [bits,xi,yi] using inj _ _ same e i (by omega)
  have sub : (cube m).map (fun b => f (bits b)) ⊆ cube k := by
    intro b hb
    obtain ⟨x,_,rfl⟩ := mem_map.mp hb
    exact (cube_mem k _).mpr (len _)
  have le := (map_nd (fun b => f (bits b)) _ (cube_nodup m) distinct).length_le_of_subset sub
  rw [length_map,cube_length,cube_length] at le
  exact Nat.le_of_not_gt fun gt => Nat.not_le.mpr
    (Nat.pow_lt_pow_right (by decide : 1 < 2) gt) le

theorem bound (C : Cone.Circuit) (n : Nat) (no : NoPeriod C n) :
    n ≤ 2 * (C.gates.filter DeltaSpec.nl).length :=
  count n _ (fun x => record n x C.gates) (record_len _ n)
    (fun _ _ _ e => separate no e)

theorem affine_bound_no_out (C : Circuit) (m n : Nat)
    (vis : ∀ g ∈ C.gates, nl g = true → ∀ i < m, g.left ≠ .input i ∧ g.right ≠ .input i)
    (no : NoPeriod C n) (le : m ≤ n) :
    m ≤ (C.gates.filter (fun g => !nl g)).length :=
  count m _ (fun x => outputs n x C.gates) (outputs_len _ n)
    (fun _ _ same e i hi => separate no (recover vis same e).1 i (Nat.lt_of_lt_of_le hi le))

theorem affine_bound (C : Circuit) (m n : Nat)
    (vis : ∀ g ∈ C.gates, nl g = true → ∀ i < m, g.left ≠ .input i ∧ g.right ≠ .input i)
    (no : NoPeriod C n) (le : m ≤ n) (_out : ∀ i < m, C.out ≠ .input i) :
    m ≤ (C.gates.filter (fun g => !nl g)).length :=
  affine_bound_no_out C m n vis no le

end DeltaRank
