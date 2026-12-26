import DeltaFloor

/- A zero coefficient restriction remains rigid. We compare the two
   tables on the omitted bits through their three differences from 00.
   Any two nonconstant tables read from the same one bit have identical
   differences. This already detects movement of any other coefficient. -/
namespace DeltaPinned
open Cone DeltaSpec DeltaForm DeltaCore DeltaFloor HalfFamily

private abbrev Table := Bool → Bool → Bool
private def shape (f : Table) :=
  (f false false ^^ f false true, f false false ^^ f true false, f false false ^^ f true true)

private def fits (f g : Table) : Prop :=
  shape f = (false,false,false) ∨ shape g = (false,false,false) ∨ shape f = shape g

private instance (f g : Table) : Decidable (fits f g) := by unfold fits; infer_instance

set_option synthInstance.maxSize 600 in
private theorem part (f e : Table) (ok : ∀ h k r s, e h k = e r s → f h k = f r s) :
    shape f = (false,false,false) ∨ shape f = shape e := by
  have check : ∀ a b c d p q r s : Bool, (a=b → p=q) → (a=c → p=r) →
      (a=d → p=s) → (b=c → q=r) → (b=d → q=s) → (c=d → r=s) →
      (p ^^ q,p ^^ r,p ^^ s) = (false,false,false) ∨
      (p ^^ q,p ^^ r,p ^^ s) = (a ^^ b,a ^^ c,a ^^ d) := by decide +kernel
  exact check _ _ _ _ _ _ _ _ (ok false false false true) (ok false false true false)
    (ok false false true true) (ok false true true false) (ok false true true true)
    (ok true false true true)

private def panel (p q a b c d u v : Bool) : Table := fun h k =>
  ((p ^^ ((h ^^ u) && a)) ^^ ((k ^^ v) && c)) &&
    ((q ^^ ((h ^^ u) && b)) ^^ ((k ^^ v) && d))

private def select (r s a b c d : Bool) : Bool :=
  if r then (if s then d else c) else (if s then b else a)

set_option maxHeartbeats 400000 in
private theorem detect : ∀ r s l m n o : Bool, select r s l m n o = false →
    ∀ p q u v : Bool, (∀ a b c d : Bool, select r s a b c d = false →
      fits (panel true true a b c d false false)
        (panel p q (a ^^ l) (b ^^ m) (c ^^ n) (d ^^ o) u v)) →
    l = false ∧ m = false ∧ n = false ∧ o = false := by
  decide +kernel

private theorem detect_sum : ∀ r s p q p' q' u v : Bool,
    (∀ a b c d : Bool, select r s a b c d = false →
      fits (panel p q a b c d false false) (panel p' q' a b c d u v)) →
    p' = (p ^^ (if r = s then v else u)) ∧ q' = (q ^^ (if r = s then u else v)) := by
  decide +kernel

private theorem exchange : ∀ a b c : Bool,
    ((a ^^ c) ^^ (b ^^ c)) = (a ^^ b) := by decide +kernel

private theorem sum_agree (n c : Nat) (hc : c ≤ 2) (x y : Vec)
    (h : ∀ i < 3*n, x i = y i) :
    sum n c x = sum n c y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum,sum,ih fun i hi => h i (by omega)]
    rw [term,term,h (3*n) (by omega),h (3*n+c) (by omega)]

private theorem sum_diff {n j : Nat} (hj : j < n) (c : Nat) (hc : c ≤ 2) (x y : Vec)
    (h : ∀ i, i < 3*j ∨ 3*j+2 < i → x i = y i) :
    (sum n c x ^^ sum n c y) = (term j c x ^^ term j c y) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sum,sum]
    by_cases e : j = n
    · subst j
      rw [sum_agree n c hc x y (fun i hi => h i (.inl hi))]
      exact (by decide +kernel : ∀ a b c : Bool,
        ((c ^^ a) ^^ (c ^^ b)) = (a ^^ b)) _ _ _
    · have step : term n c x = term n c y := by
        rw [term,term,h (3*n) (.inr (by omega)),h (3*n+c) (.inr (by omega))]
      rw [step,exchange,ih (by omega)]

private def add (x d : Vec) : Vec := fun i => x i ^^ d i

private theorem sum_period {t : Nat} (d : Vec) (c : Nat) (hc : 1 ≤ c) (hc' : c ≤ 2)
    (e : Bool) (h : ∀ z : Vec, sum t c (add z d) = (sum t c z ^^ e)) :
    ∀ j < t, d (3*j) = false ∧ d (3*j+c) = false := by
  intro j hj
  let O : Vec := fun _ => false
  have test (a b : Bool) : (((a ^^ d (3*j)) && (b ^^ d (3*j+c))) ^^
      (d (3*j) && d (3*j+c))) = (a && b) := by
    let z : Vec := fun i => if i = 3*j then a else if i = 3*j+c then b else false
    have outside (i : Nat) (hi : i < 3*j ∨ 3*j+2 < i) : z i = O i := by
      simp [z,O,show i ≠ 3*j by omega,show i ≠ 3*j+c by omega]
    have r := sum_diff hj c hc' (add z d) (add O d)
      (fun i hi => by simp only [add,outside i hi])
    rw [h,h,exchange,sum_diff hj c hc' z O outside] at r
    simpa [term,add,z,O,show c ≠ 0 by omega] using r.symm
  exact (by decide +kernel : ∀ p q : Bool,
    (∀ a b : Bool, (((a ^^ p) && (b ^^ q)) ^^ (p && q)) = (a && b)) →
      p = false ∧ q = false) _ _ test


private def face (t : Nat) (z : Vec) (a b c d h k : Bool) (i : Nat) : Bool :=
  if i = 3*t then h else if i = 3*t+1 then a else if i = 3*t+2 then b else
  if i = 3*t+3 then k else if i = 3*t+4 then c else if i = 3*t+5 then d else z i

private theorem sums (t : Nat) (z : Vec) (a b c d h k : Bool) :
    target (t+2) (face t z a b c d h k) =
      panel (sum t 1 z) (sum t 2 z) a b c d false false h k := by
  have pref (r : Nat) (hr : r ≤ 2) : sum t r (face t z a b c d h k) = sum t r z := by
    apply sum_agree t r hr
    intro i hi
    simp [face, show i ≠ 3*t by omega, show i ≠ 3*t+1 by omega,
      show i ≠ 3*t+2 by omega, show i ≠ 3*t+3 by omega, show i ≠ 3*t+4 by omega,
      show i ≠ 3*t+5 by omega]
  unfold target
  rw [sum,sum,pref 1 (by omega),sum,sum,pref 2 (by omega)]
  simp [term,face,Nat.mul_add,panel,Nat.add_assoc]

private theorem face_add (t : Nat) (z u : Vec) (a b c d h k : Bool) :
    add (face t z a b c d h k) u = face t (add z u)
      (a ^^ u (3*t+1)) (b ^^ u (3*t+2)) (c ^^ u (3*t+4)) (d ^^ u (3*t+5))
      (h ^^ u (3*t)) (k ^^ u (3*t+3)) := by
  funext i
  unfold add face
  (repeat' split) <;> first | rfl | subst i; rfl

private theorem start (t : Nat) (pos : 1 ≤ t) (r : Nat) (hr : r ≤ 2) :
    sum t r (fun i => decide (i < 3)) = true := by
  induction t with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 0
    · subst n; simp [sum,term,show r < 3 by omega]
    rw [sum,ih (by omega)]
    simp [term,show ¬(3*n < 3) by omega]

private theorem compared (C : Circuit) (t i : Nat) (ok : Omits C t)
    (u : Vec) (flip : Bool) (rel : ∀ z : Vec, z i = false →
      value C (3*(t+2)) (add z u) = (value C (3*(t+2)) z ^^ flip))
    (z : Vec) (a b c d : Bool) (pin : ∀ h k, face t z a b c d h k i = false) :
    fits (panel (sum t 1 z) (sum t 2 z) a b c d false false)
      (panel (sum t 1 (add z u)) (sum t 2 (add z u))
        (a ^^ u (3*t+1)) (b ^^ u (3*t+2)) (c ^^ u (3*t+4)) (d ^^ u (3*t+5))
        (u (3*t)) (u (3*t+3))) := by
  let f := fun h k => value C (3*(t+2)) (face t z a b c d h k)
  have same (h k r s : Bool) (j : Nat) (_ : j < 3*(t+2))
      (l : j ≠ 3*t) (p : j ≠ 3*(t+1)) :
      face t z a b c d h k j = face t z a b c d r s j := by
    simp [face,l,show j ≠ 3*t+3 by omega]
  have left := part (panel (sum t 1 z) (sum t 2 z) a b c d false false) f (by
    intro h k r s e
    rw [← sums,← sums]
    exact ok _ _ (same h k r s) e)
  rcases left with zero | le
  · exact .inl zero
  have right := part (panel (sum t 1 (add z u)) (sum t 2 (add z u))
        (a ^^ u (3*t+1)) (b ^^ u (3*t+2)) (c ^^ u (3*t+4)) (d ^^ u (3*t+5))
        (u (3*t)) (u (3*t+3))) f (by
    intro h k r s e
    have eq (h k : Bool) : panel (sum t 1 (add z u)) (sum t 2 (add z u))
        (a ^^ u (3*t+1)) (b ^^ u (3*t+2)) (c ^^ u (3*t+4)) (d ^^ u (3*t+5))
        (u (3*t)) (u (3*t+3)) h k = target (t+2) (add (face t z a b c d h k) u) := by
      rw [face_add, sums]
      simp [panel]
    rw [eq,eq]
    apply ok
    · intro j hj l p
      simp only [add, same h k r s j hj l p]
    · unfold f at e
      rw [rel _ (pin h k), rel _ (pin r s), e])
  rcases right with zero | re
  · exact .inr (.inl zero)
  · exact .inr (.inr (le.trans re.symm))


/-- The one-bit encoder on any zero-coefficient face has no nonzero
    direction, tangent to that face, with constant Boolean derivative. -/
theorem rigid (C : Circuit) (t i : Nat) (pos : 1 ≤ t) (ok : Omits C t)
    (hi : i = 3*t+1 ∨ i = 3*t+2 ∨ i = 3*t+4 ∨ i = 3*t+5)
    (u : Vec) (ui : u i = false) (flip : Bool)
    (rel : ∀ z : Vec, z i = false →
      value C (3*(t+2)) (fun j => z j ^^ u j) = (value C (3*(t+2)) z ^^ flip)) :
    ∀ j < 3*(t+2), u j = false := by
  obtain ⟨r,s,index⟩ : ∃ r s : Bool, i = 3*t + (if r then 3 else 0) + (if s then 2 else 1) := by
    rcases hi with h | h | h | h
    · exact ⟨false,false,h⟩
    · exact ⟨false,true,h⟩
    · exact ⟨true,false,h⟩
    · exact ⟨true,true,h⟩
  have su : select r s (u (3*t+1)) (u (3*t+2)) (u (3*t+4)) (u (3*t+5)) = false := by
    rw [index] at ui
    cases r <;> cases s <;> exact ui
  have cmp (z : Vec) (a b c d : Bool) (h : select r s a b c d = false) :
      fits (panel (sum t 1 z) (sum t 2 z) a b c d false false)
        (panel (sum t 1 (add z u)) (sum t 2 (add z u))
          (a ^^ u (3*t+1)) (b ^^ u (3*t+2)) (c ^^ u (3*t+4)) (d ^^ u (3*t+5))
          (u (3*t)) (u (3*t+3))) := by
    apply compared C t i ok u flip rel
    intro h' k'
    rw [index, ← h]
    cases r <;> cases s <;> simp [face,select,Nat.add_assoc]
  obtain ⟨a,b,c,d⟩ := detect _ _ _ _ _ _ su
    (sum t 1 (add (fun j => decide (j < 3)) u)) (sum t 2 (add (fun j => decide (j < 3)) u))
    (u (3*t)) (u (3*t+3)) (by
      have test := cmp (fun j => decide (j < 3))
      rw [start t pos 1 (by omega),start t pos 2 (by omega)] at test
      exact test)
  have drift (z : Vec) :
      sum t 1 (add z u) = (sum t 1 z ^^ (if r = s then u (3*t+3) else u (3*t))) ∧
      sum t 2 (add z u) = (sum t 2 z ^^ (if r = s then u (3*t) else u (3*t+3))) := by
    apply detect_sum r s
    simpa only [a,b,c,d,Bool.xor_false] using cmp z
  have left := sum_period (t:=t) u 1 (by omega) (by omega) _ (fun z => (drift z).1)
  have right := sum_period (t:=t) u 2 (by omega) (by omega) _ (fun z => (drift z).2)
  have empty (j : Nat) (hj : j < 3*t) : u j = false := by
    have l := left (j/3) (by omega)
    have r := right (j/3) (by omega)
    rcases (show j = 3*(j/3) ∨ j = 3*(j/3)+1 ∨ j = 3*(j/3)+2 by omega) with h | h | h
    · exact h.symm ▸ l.1
    · exact h.symm ▸ l.2
    · exact h.symm ▸ r.2
  have anchors := drift u
  rw [sum_agree t 1 (by omega) (add u u) u (fun j hj => by simp [add,empty j hj]),
      sum_agree t 2 (by omega) (add u u) u (fun j hj => by simp [add,empty j hj])] at anchors
  have unxor : ∀ a b : Bool, a = (a ^^ b) → b = false := by decide +kernel
  have ends : u (3*t) = false ∧ u (3*t+3) = false := by
    split at anchors
    · exact ⟨unxor _ _ anchors.2,unxor _ _ anchors.1⟩
    · exact ⟨unxor _ _ anchors.1,unxor _ _ anchors.2⟩
  intro j hj
  rcases (show j < 3*t ∨ j = 3*t ∨ j = 3*t+1 ∨ j = 3*t+2 ∨ j = 3*t+3 ∨
      j = 3*t+4 ∨ j = 3*t+5 by omega) with h | h | h | h | h | h | h
  · exact empty j h
  · exact h.symm ▸ ends.1
  · exact h.symm ▸ a
  · exact h.symm ▸ b
  · exact h.symm ▸ ends.2
  · exact h.symm ▸ c
  · exact h.symm ▸ d


open List DeltaRank

private def kills (i : Nat) (g : Gate) : Prop :=
  (g.left = .input i ∧ ∀ b, g.op false b = g.op false false) ∨
  (g.right = .input i ∧ ∀ b, g.op b false = g.op false false)

private instance (i : Nat) (g : Gate) : Decidable (kills i g) := by
  unfold kills
  infer_instance

private def freeze (i : Nat) (g : Gate) : Gate :=
  if kills i g then {g with op := fun _ _ => g.op false false} else g

private theorem run_eq (i n : Nat) (x : Vec) (hx : x i = false) (gs : List Gate) :
    run (word n x) [] (gs.map (freeze i)) = run (word n x) [] gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [map_cons,run,run,ih]
    by_cases e : kills i g
    · simp only [freeze,ite_eq_left e]
      rcases e with ⟨l,u⟩ | ⟨r,u⟩
      · rw [l]
        simp only [Cone.read,raw,hx,ite_self]
        exact congrArg (fun b => b :: run (word n x) [] gs) (u _).symm
      · rw [r]
        simp only [Cone.read,raw,hx,ite_self]
        exact congrArg (fun b => b :: run (word n x) [] gs) (u _).symm
    · simp only [freeze,ite_eq_right e]

private theorem smaller (i : Nat) (gs : List Gate)
    (used : ∃ g ∈ gs, nl g = true ∧ kills i g) :
    ((gs.map (freeze i)).filter nl).length < (gs.filter nl).length := by
  let p : Gate → Bool := fun g => decide (¬kills i g)
  have subs : ((gs.map (freeze i)).filter nl) = ((gs.filter nl).filter p).map (freeze i) := by
    clear used
    induction gs with
    | nil => rfl
    | cons g gs ih =>
      rw [map_cons,filter_cons,ih]
      by_cases e : kills i g
      · have off : nl (freeze i g) = false := by simp [freeze,e,nl]
        cases a : nl g <;> simp [a,off,p,e]
      · cases a : nl g <;> simp [freeze,e,a,p]
  rw [subs,length_map]
  apply Nat.lt_of_le_of_ne (length_filter_le _ _)
  intro h
  obtain ⟨g,mem,ng,kill⟩ := used
  have bad := length_filter_eq_length_iff.mp h g (mem_filter.mpr ⟨mem,ng⟩)
  simp [p,kill] at bad


private def bits (b : Bits) : X := fun i => b[i]?.getD false

theorem count (m k : Nat) (f : X → Bits) (len : ∀ x, (f x).length = k)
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


private def pin (i : Nat) (x : Vec) : Vec := fun j => if j = i then false else x j

/-- Each nonlinear gate that is constant on the pinned face can be
    dropped from the record. The remaining record must distinguish
    all assignments on that face. -/
theorem bound (C : Circuit) (t i : Nat) (pos : 1 ≤ t) (ok : Omits C t)
    (hi : i = 3*t+1 ∨ i = 3*t+2 ∨ i = 3*t+4 ∨ i = 3*t+5)
    (used : ∃ g ∈ C.gates, nl g = true ∧
      ((g.left = .input i ∧ ∀ b, g.op false b = g.op false false) ∨
       (g.right = .input i ∧ ∀ b, g.op b false = g.op false false))) :
    3*t + 5 + 2 ≤ 2*(C.gates.filter nl).length := by
  let n := 3*(t+2)
  let gs := C.gates.map (freeze i)
  have exactOn (x : Vec) (hx : x i = false) :
      wire gs C.out n x = value C n x := by
    unfold wire gs
    rw [run_eq i n x hx]
    rfl
  have mass : n ≤ 2*(gs.filter nl).length+1 := by
    apply count n _ (fun x => x i :: record n (pin i x) gs)
    · intro x
      rw [length_cons,record_len]
    intro x y _ e
    obtain ⟨ei,recEq⟩ := cons.inj e
    let u : Vec := fun j => pin i x j ^^ pin i y j
    have ui : u i = false := by simp [u,pin]
    have no := rigid C t i pos ok hi u ui
      (wire gs C.out n (pin i x) ^^ wire gs C.out n (pin i y)) (by
        intro z hz
        have shifted : shift z (pin i x) (pin i y) i = false := by simp [shift,pin,hz]
        have h := translate recEq z C.out
        rw [exactOn _ shifted,exactOn _ hz] at h
        exact h)
    intro j hj
    by_cases h : j = i
    · exact h.symm ▸ ei
    have zero := no j hj
    simp only [u,pin,ite_eq_right h] at zero
    exact (by decide +kernel : ∀ a b : Bool, (a ^^ b) = false → a = b) _ _ zero
  have lt : (gs.filter nl).length < (C.gates.filter nl).length := smaller i C.gates used
  unfold n at mass
  omega

end DeltaPinned

