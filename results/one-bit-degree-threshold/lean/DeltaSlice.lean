import DeltaFloor

/- The restriction fixing the two omitted columns to the identity is an
   anchored circuit. It detects every visible triple and every period
   whose coefficient part is zero. No charge for the restriction is used. -/
namespace DeltaSlice
open Cone DeltaSpec DeltaForm DeltaCore DeltaFloor DeltaReduce

variable {C : Circuit} {t j : Nat}

private def idx (t i : Nat) : Nat :=
  if i ≤ 3*t then i else if i = 3*t+3 then 3*t+1 else 3*t+2

private def bias (t i : Nat) : Bool := decide (i = 3*t+1 ∨ i = 3*t+5)

private def emb (t : Nat) (x : Vec) (i : Nat) :=
  (if idx t i < 3*t+2 then x (idx t i) else false) ^^ bias t i

private theorem early (x : Vec) {i : Nat} (h : i ≤ 3*t) :
    emb t x i = x i := by
  simp [emb,idx,h,bias,show i < 3*t+2 by omega,show i ≠ 3*t+1 by omega,
    show i ≠ 3*t+5 by omega]

private theorem late (x : Vec) :
    emb t x (3*(t+1)) = x (3*t+1) := by
  simp +arith [emb,idx,bias,Nat.mul_add]

private theorem score (x : Vec) (h k : Bool) :
    target (t+2) (emb t (pair t x h k)) =
      ((h ^^ sum t 1 x) && (k ^^ sum t 2 x)) := by
  have agree (i : Nat) (l : i < 3*t) : emb t (pair t x h k) i = x i := by
    rw [early _ (by omega)]
    simp [pair,show i ≠ 3*t by omega,show i ≠ 3*t+1 by omega]
  have e (c : Nat) (hc : c ≤ 2) :
      sum (t+2) c (emb t (pair t x h k)) =
        ((sum t c x ^^ term t c (emb t (pair t x h k))) ^^
          term (t+1) c (emb t (pair t x h k))) := by
    have eq := DeltaCore.sum_agree (n:=t) (emb t (pair t x h k)) x c hc (by
      intro j hj
      rw [term,term,agree _ (by omega),agree _ (by omega)])
    rw [sum,sum,eq]
  unfold target
  rw [e 1 (by decide),e 2 (by decide)]
  simp +arith [term,emb,idx,bias,pair,Nat.mul_add,Bool.xor_comm]

private theorem anchor (ok : Omits C t) :
    ∃ (K : Circuit) (b : Bool), Anchored K t ∧
      ∀ x, value K (3*t+2) x = (value C (3*(t+2)) (emb t x) ^^ b) := by
  obtain ⟨K,b,_,w⟩ := route_full C (3*(t+2)) (3*t+2) (idx t) (bias t)
  refine ⟨K,b,?_,w⟩
  intro x
  let f (h k : Bool) := value K (3*t+2) (pair t x h k)
  let g (h k : Bool) := (h ^^ sum t 1 x) && (k ^^ sum t 2 x)
  have dis (h k h' k' : Bool) (e : f h k = f h' k') : g h k = g h' k' := by
    have same (i : Nat) (_hi : i < 3*(t+2)) (a : i ≠ 3*t) (d : i ≠ 3*(t+1)) :
        emb t (pair t x h k) i = emb t (pair t x h' k') i := by
      by_cases l : i ≤ 3*t
      · rw [early _ l,early _ l]
        simp [pair,a,show i ≠ 3*t+1 by omega]
      · simp [emb,idx,l,show i ≠ 3*t+3 by omega]
    unfold f at e
    rw [w,w,Bool.xor_left_inj] at e
    have r := ok _ _ same e
    rw [score,score] at r
    exact r
  let u := sum t 1 x
  let v := sum t 2 x
  have l : g u v = false := by simp [g,u,v]
  have r : g (!u) (!v) = true := by simp [g,u,v]
  have ne : f u v ≠ f (!u) (!v) := by
    intro e
    have z := dis _ _ _ _ e
    rw [l,r] at z
    contradiction
  refine ⟨f u v, fun h k => ?_⟩
  exact (by decide +kernel : ∀ i j d c : Bool,
    i ≠ j → (d=i → c=false) → (d=j → c=true) → d = (c ^^ i))
      _ _ (f h k) (g h k) ne
        (fun e => (dis _ _ _ _ e).trans l) (fun e => (dis _ _ _ _ e).trans r)

private theorem comm (hj : j < t) (x z : Vec) :
    emb t (put (3*j) x z) = put (3*j) x (emb t z) := by
  funext i
  by_cases l : i ≤ 3*t
  · rw [early _ l]
    simp only [put,early z l]
  · by_cases r : i = 3*t+3
    · subst i
      simp +arith [emb,idx,put]
      split <;> split <;> first | rfl | omega
    · simp [emb,idx,l,r,put,show ¬ (3*j ≤ i ∧ i ≤ 3*j+2) by omega]

theorem sep (ok : Omits C t) (hj : j < t) :
    ∀ x y : Vec, ((x (3*j) && x (3*j+1)) ≠ (y (3*j) && y (3*j+1)) ∨
      (x (3*j) && x (3*j+2)) ≠ (y (3*j) && y (3*j+2))) →
      ∃ z : Vec, value C (3*(t+2)) (put (3*j) x z) ≠
        value C (3*(t+2)) (put (3*j) y z) := by
  obtain ⟨K,b,h,w⟩ := anchor ok
  intro x y d
  obtain ⟨z,ne⟩ := DeltaPoly.sep K t h _ hj x y d
  rw [w,w,comm hj,comm hj] at ne
  exact ⟨emb t z,fun e => ne (by rw [e])⟩

theorem non (ok : Omits C t) (hj : j < t) :
    ∀ x : Vec, ∃ y z : Vec, value C (3*(t+2)) (put (3*j) x y) ≠
      value C (3*(t+2)) (put (3*j) x z) := by
  obtain ⟨K,b,h,w⟩ := anchor ok
  intro x
  obtain ⟨y,z,ne⟩ := DeltaPoly.non K t h _ hj x
  rw [w,w,comm hj,comm hj] at ne
  exact ⟨emb t y,emb t z,fun e => ne (by rw [e])⟩

private def shrink (t : Nat) (x : Vec) (i : Nat) :=
  if i = 3*t+1 then x (3*(t+1)) else x i

theorem zero (ok : Omits C t) (x y : Vec)
    (rel : ∀ z : Vec, value C (3*(t+2)) (fun i => z i ^^ (x i ^^ y i)) =
      (value C (3*(t+2)) z ^^ (value C (3*(t+2)) x ^^ value C (3*(t+2)) y)))
    (a : x (3*t+1) = y (3*t+1)) (b : x (3*t+2) = y (3*t+2))
    (c : x (3*t+4) = y (3*t+4)) (d : x (3*t+5) = y (3*t+5)) :
    ∀ i < 3*(t+2), x i = y i := by
  obtain ⟨K,p,h,w⟩ := anchor ok
  let u := shrink t x
  let v := shrink t y
  let e := value C (3*(t+2)) x ^^ value C (3*(t+2)) y
  have move (z : Vec) :
      value K (3*t+2) (fun i => z i ^^ (u i ^^ v i)) = (value K (3*t+2) z ^^ e) := by
    have eq : value C (3*(t+2)) (emb t (fun i => z i ^^ (u i ^^ v i))) =
        value C (3*(t+2)) (fun i => emb t z i ^^ (x i ^^ y i)) := by
      unfold value
      apply congrArg (fun l => eval C l [])
      apply List.map_eq_map_iff.mpr
      intro i hi
      replace hi := List.mem_range.mp hi
      by_cases lo : i ≤ 3*t
      · rw [early _ lo,early _ lo]
        simp [u,v,shrink,show i ≠ 3*t+1 by omega]
      by_cases hk : i = 3*(t+1)
      · subst i
        rw [late,late]
        simp [u,v,shrink]
      have same : x i = y i := by
        rcases (show i = 3*t+1 ∨ i = 3*t+2 ∨ i = 3*t+4 ∨ i = 3*t+5 by omega)
          with f|f|f|f <;> subst i <;> assumption
      simp [emb,idx,lo,show i ≠ 3*t+3 by omega,same]
    rw [w,w,eq,rel]
    exact (by decide +kernel : ∀ u v p : Bool, ((u ^^ v) ^^ p) = ((u ^^ p) ^^ v)) _ _ _
  have off : e = (value K (3*t+2) u ^^ value K (3*t+2) v) := by
    have z := move u
    have same : (fun i => u i ^^ (u i ^^ v i)) = v := by
      funext i; simp
    rw [same] at z
    exact (by decide +kernel : ∀ u v e : Bool, v = (u ^^ e) → e = (u ^^ v)) _ _ _ z
  have rig := DeltaPoly.rigid K t h u v (by rw [← off];exact move)
  intro i hi
  by_cases lo : i ≤ 3*t
  · simpa [u,v,shrink,show i ≠ 3*t+1 by omega] using rig i (by omega)
  by_cases hk : i = 3*(t+1)
  · subst i;simpa [u,v,shrink] using rig (3*t+1) (by omega)
  rcases (show i = 3*t+1 ∨ i = 3*t+2 ∨ i = 3*t+4 ∨ i = 3*t+5 by omega)
    with f|f|f|f <;> subst i <;> assumption

end DeltaSlice
