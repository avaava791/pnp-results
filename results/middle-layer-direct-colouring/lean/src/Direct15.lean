import Balance15
import Word15
namespace Color15

def words : Nat → List Word
  | 0 => [[]]
  | n+1 => (words n).map (false :: ·) ++ (words n).map (true :: ·)

theorem lists (n : Nat) (x : Word) : x ∈ words n ↔ x.length = n := by
  induction n generalizing x with
  | zero => simp [words]
  | succ n ih =>
    cases x with
    | nil => simp [words]
    | cons a x => cases a <;> simp [words,ih]

theorem unique (n : Nat) : (words n).Nodup := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [words,List.nodup_append]
    refine ⟨ih.map (false :: ·) (by intro a b e; simpa using e),ih.map (true :: ·) (by intro a b e; simpa using e),?_⟩
    intro x l y r
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp l
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp r
    simp

theorem expanded (n : Nat) (F : Word → Int) : E n F = ((words n).map F).sum := by
  induction n generalizing F with
  | zero => simp [E,words]
  | succ n ih => simp only [E,words,List.map_append,List.map_map,List.sum_append,ih]; rfl

theorem same_E (n : Nat) {F G : Word → Int} (p : ∀ x : Word, x.length=n → F x=G x) :
    E n F = E n G := by
  rw [expanded,expanded,List.map_congr_left (fun x h => p x ((lists n x).mp h))]

theorem swap (n : Nat) (F : Word → Int) : E n (fun x => F (neg x)) = E n F := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    rw [E,E,Int.add_comm]
    exact congr (congrArg Int.add (ih (fun x => F (false::x)))) (ih (fun x => F (true::x)))

theorem cancels (n : Nat) (F : Word → Int) (p : ∀ x : Word, x.length=n → F (neg x) = -F x) :
    E n F = 0 := by
  have z := same_E n (F:=fun x => F (neg x)) (G:=fun x => (-1)*F x)
    (fun x l => by simp [p x l])
  rw [swap,scale] at z
  omega

theorem sum_paint (n : Nat) (l : 4 ≤ n) : E n (paint n) = 0 :=
  cancels n _ (fun x b => (paints n x b l).1)

theorem coord (x : Word) (i : Nat) (h : i < x.length) : point i (neg x) = -point i x := by
  simp [point,neg,List.getElem?_eq_getElem h,WordProof.sg]

theorem pointValue (x : Word) (i : Nat) : point i x = 1 ∨ point i x = -1 := WordProof.signBit _

def diff (n i : Nat) := E n (fun x => if point i x = 1 then paint n x else 0)
def joint (n i j : Nat) := E n
  (fun x => if point i x = 1 ∧ point j x = 1 then paint n x else 0)

theorem twice (n i : Nat) (l : 4 ≤ n) (u : i<n) : 2 * diff n i = expected n i := by
  rw [← paint_M n i (by omega) u,diff,← scale]
  suffices h : E n (fun x => 2 * if point i x = 1 then paint n x else 0) =
      E n (paint n) + M n (paint n) i by rw [h,sum_paint n l,Int.zero_add]
  unfold M
  rw [← linear]
  apply same_E
  intro x _
  rcases pointValue x i with h|h <;> rw [h] <;> simp <;> omega

theorem joint_diff (n i j : Nat) (l : 4 ≤ n) (a : i<n) (b : j<n) :
    2*joint n i j = diff n i + diff n j := by
  let R (x : Word) := paint n x * (point i x * point j x)
  have c : E n R = 0 := by
    apply cancels
    intro x h
    unfold R
    rw [(paints n x h l).1,coord x i (by omega),coord x j (by omega),
        Int.neg_mul_neg,Int.neg_mul]
  have z : 4*joint n i j = E n (paint n) + M n (paint n) i + M n (paint n) j + E n R := by
    unfold joint M
    rw [← scale,← linear,← linear,← linear]
    apply same_E
    intro x _
    unfold R
    rcases pointValue x i with h|h <;> rcases pointValue x j with k|k <;>
      simp [h,k] <;> omega
  rw [sum_paint n l,c,paint_M _ _ (by omega) a,paint_M _ _ (by omega) b,
      ← twice _ _ l a,← twice _ _ l b] at z
  omega


theorem countWeight (x : Word) : weight x = 2*(x.count true : Int) - x.length := by
  induction x with
  | nil => simp [weight]
  | cons a x ih => cases a <;> simp [weight,s,ih] <;> omega

theorem powerTest (m : Nat) (hm : 2 ≤ m) : special m = 1 ↔ ∃ a : Nat, m = 2^a := by
  simp only [special,hm,true_and]
  constructor
  · intro h
    split at h
    next e => exact ⟨m.log2,e.symm⟩
    next => contradiction
  · rintro ⟨a,rfl⟩
    simp [Nat.log2_two_pow]

theorem incidence (m i : Nat) (hm : 2 ≤ m) (hi : i < 2*m) :
    diff (2*m) i = if special m = 1 then (if i < m/2 then 3 else -1) else 0 := by
  have h := twice (2*m) i (by omega) hi
  rw [expected,sp_double m hm,show 2*m/4 = m/2 by omega] at h
  have d : special m = 0 ∨ special m = 1 := by unfold special; split <;> simp
  rcases d with e|e <;> by_cases a : i < m/2 <;> simp [e,a] at h ⊢ <;> omega

theorem direct (m : Nat) (hm : 2 ≤ m) :
    (∀ x : Word, x.length = 2*m →
      paint (2*m) (neg x) = -paint (2*m) x ∧
      (if x.count true = m then paint (2*m) x = 1 ∨ paint (2*m) x = -1
       else paint (2*m) x = 0)) ∧
    ((∃ a : Nat, m = 2^a) →
      ∀ i < 2*m, diff (2*m) i = if i < m/2 then 3 else -1) ∧
    ((¬∃ a : Nat, m = 2^a) →
      (∀ i < 2*m, diff (2*m) i = 0) ∧
      ∀ i < 2*m, ∀ j < 2*m, joint (2*m) i j = 0) := by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    have a := paints (2*m) x hx (by omega)
    simpa only [show (weight x = 0) = (x.count true = m) by
      apply propext; rw [countWeight,hx]; omega] using a
  · intro e i hi
    rw [incidence m i hm hi,ite_eq_left ((powerTest m hm).mpr e)]
  · intro e
    have z : ∀ i < 2*m, diff (2*m) i = 0 := by
      intro i hi
      rw [incidence m i hm hi,ite_eq_right (mt (powerTest m hm).mp e)]
    refine ⟨z,?_⟩
    intro i hi j hj
    have h := joint_diff (2*m) i j (by omega) hi hj
    rw [z i hi,z j hj] at h
    omega

#print axioms direct
#print axioms joint_diff
end Color15
