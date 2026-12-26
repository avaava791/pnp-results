import Rewire
import Jump
import SupportSplit

/- Share the larger child of a fully supported root. Everyone
   recomputes the other child and the root. -/
namespace KeepChild
open List HalfFamily Cone Cut Rewire TotalMin TailMin Excess Jump
variable {V : Type} {ids : List V} {n h : Nat} {f : V → Bits → Bool}

def clear : Wire → Wire
  | .message _ => .fixed false
  | w => w

def firstOnly : Nat → Wire
  | 0 => .gate 0
  | _+1 => .fixed false

def patch (op : Bool → Bool → Bool) (K : Circuit) :=
  let L := TailTable.change clear K
  Gate.mk op (.message 0) L.out :: L.gates

theorem patch_size (op : Bool → Bool → Bool) (K : Circuit) :
    (patch op K).length = K.gates.length + 1 := by
  simp [patch,TailTable.length_eq]

theorem supplies (U K : Circuit) (op : Bool → Bool → Bool) :
    Provides (fun x => [eval U x []]) (fun x => [op (eval U x []) (eval K x [])])
      (patch op K) firstOnly := by
  intro x j
  cases j with
  | succ => rfl
  | zero =>
    have v : eval (TailTable.change clear K) x [eval U x []] = eval K x [] := by
      apply TailTable.change_ok
      intro s w
      cases w <;> rfl
    exact congrArg (op (eval U x [])) v

theorem rerun (ids : List V) (n : Nat) (f : V → Bits → Bool) (E U K : Circuit)
    (op : Bool → Bool → Bool) (real : ∀ x, eval E x [] = op (eval U x []) (eval K x []))
    (u : Bits → Bool) (eu : ∀ x ∈ cube n, eval E x [] = u x) :
    value ids n f 1 U.gates.length ≤ U.gates.length +
      (ids.map fun i => fee n u (f i)).sum + ids.length * (K.gates.length+1) := by
  let a x := eval U x []
  have short : solo n a ≤ U.gates.length := solo_le (D:=U) (fun _ _ => rfl)
  have each (i : V) : fee n a (f i) ≤ K.gates.length+1 + fee n u (f i) := by
    obtain ⟨D,d,v⟩ := optimal n u (f i)
    obtain ⟨J,l,w⟩ := tail (supplies U K op) D
    refine TailMin.iff_le.mp ⟨J,by rw [l,patch_size,d,Nat.add_comm]; exact Nat.le_refl _,?_⟩
    intro x hx
    unfold a
    rw [w,← real,eu x hx,v x hx]
  have s := Inline.sum_le (ids:=ids) (fun i _ => each i)
  rw [Savings.add_each] at s
  apply Nat.le_trans (TotalMin.iff_le.mp (from_signal (ids:=ids) (f:=f) a short))
  unfold Excess.charge
  omega

theorem larger (ne : ids ≠ []) (n : Nat) (f : V → Bits → Bool) (E U K : Circuit)
    (op : Bool → Bool → Bool) (real : ∀ x, eval E x [] = op (eval U x []) (eval K x []))
    (u : Bits → Bool) (eu : ∀ x ∈ cube n, eval E x [] = u x)
    (lengths : U.gates.length + K.gates.length + 1 = E.gates.length)
    (le : K.gates.length ≤ U.gates.length) (sz : E.gates.length = h+1)
    (cut : charge ids n f u = value ids n f 1 (h+1)) (soloE : E.gates.length = solo n u) :
    dropAt ids n f 1 h ≤ (ids.length-1)*((h+2)/2) := by
  have p := length_pos_iff.mpr ne
  have a := rerun ids n f E U K op real u eu
  have b : value ids n f 1 h ≤ value ids n f 1 U.gates.length :=
    antitone (Nat.le_refl _) (by omega)
  have z := Nat.mul_le_mul_left (ids.length-1)
    (show K.gates.length+1 ≤ (h+2)/2 by omega)
  have e : ids.length * (K.gates.length+1) =
      (ids.length-1)*(K.gates.length+1) + (K.gates.length+1) := by
    have r := Nat.succ_mul (ids.length-1) (K.gates.length+1)
    rwa [show (ids.length-1).succ = ids.length by omega] at r
  unfold Excess.charge at cut
  unfold dropAt
  omega

/-- One fully supported, individually optimal recipient suffices.
    Neither the other recipients nor the total optimum need be tight. -/
theorem recipient {i : V} (hi : i ∈ ids) (s : List Nat) (nd : s.Nodup)
    (live : ∀ a ∈ s, ∃ x ∈ cube n, f i (flip x a) ≠ f i x)
    (u : Bits → Bool) (sz : solo n u = h+1)
    (full : s.length = solo n u + fee n u (f i) + 1)
    (cut : charge ids n f u = value ids n f 1 (h+1)) :
    dropAt ids n f 1 h ≤ (ids.length-1)*((h+2)/2) := by
  have ne := ne_nil_of_mem hi
  obtain ⟨E,el,eu⟩ := solo_optimal n u
  obtain ⟨D,dl,ok⟩ := optimal n u (f i)
  have r : Rows.Realizes n (f i) D E := fun x hx => by rw [eu x hx,ok x hx]
  obtain ⟨U,K,op,l,a⟩ := SupportSplit.children nd live r (by omega) (by omega)
  rcases Nat.le_total K.gates.length U.gates.length with le|le
  · exact larger ne n f E U K op a u eu l le (el.trans sz) cut el
  · exact larger ne n f E K U (fun x y => op y x) a u eu (by omega) le (el.trans sz) cut el

theorem bound (many : 2 ≤ ids.length) {i : V} (hi : i ∈ ids) (s : List Nat) (nd : s.Nodup)
    (live : ∀ a ∈ s, ∃ x ∈ cube n, f i (flip x a) ≠ f i x)
    (full : s.length = solo n (f i) + 1) (tight : Tight ids n f (h+1)) :
    dropAt ids n f 1 h ≤ (ids.length-1)*((h+2)/2) := by
  obtain ⟨u,eq,t⟩ := tight
  apply recipient hi s nd live u eq (by rw [← t i hi,full])
  have m := balance (ne_nil_of_mem hi) n f u
  rw [(free_iff ..).mpr t,eq] at m
  have a := slack_eq ids n f 1 (h+1)
  rw [(tight_iff many).mpr ⟨u,eq,t⟩] at a
  omega

end KeepChild
