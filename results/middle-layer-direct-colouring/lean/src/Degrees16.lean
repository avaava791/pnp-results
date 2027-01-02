import Direct15
namespace Color16
open Color15

def family (m i : Nat) (c : Int) (x : Word) : Bool :=
  decide (x.count true = m ∧ x[i]? = some true ∧ paint (2*m) x = c)

def degree (m i : Nat) (c : Int) :=
  ((words (2*m)).filter (family m i c)).length

theorem actual (m i : Nat) (hm : 2 ≤ m) :
    (degree m i 1 : Int) - degree m i (-1) = diff (2*m) i := by
  unfold degree diff
  rw [expanded]
  have go (l : List Word) (h : ∀ x ∈ l, x.length = 2*m) :
      ((l.filter (family m i 1)).length : Int) - (l.filter (family m i (-1))).length =
      (l.map (fun x => if point i x = 1 then paint (2*m) x else 0)).sum := by
    induction l with
    | nil => simp
    | cons x l ih =>
      have k := ih (fun y hy => h y (by simp [hy]))
      have z := ((direct m hm).1 x (h x (by simp))).2
      simp only [List.filter_cons,List.map_cons,List.sum_cons]
      by_cases a : x.count true = m
      · simp [a] at z
        simp [point,s] at k
        rcases z with b|b <;> cases e : x[i]? with
        | none => simp [point,s,e,family,a,b]; omega
        | some v => cases v <;> simp [point,s,e,family,a,b] <;> omega
      · simp [a] at z
        simp [family,a,z,k]
  exact go _ (fun x hx => (lists _ x).mp hx)

section
open Classical
theorem paper (m i : Nat) (hm : 2 ≤ m) (hi : i < 2*m) :
    (degree m i 1 : Int) - degree m i (-1) =
    if ∃ a : Nat, m = 2^a then (if i < m/2 then 3 else -1) else 0 := by
  classical
  rw [actual m i hm]
  split
  · exact (direct m hm).2.1 ‹_› i hi
  · exact ((direct m hm).2.2 ‹_›).1 i hi
end
#print axioms actual
#print axioms paper
end Color16
