import Promise
namespace Sharing
open List
variable {X W : Type}

theorem complement_count (f : W → Bool) (ws : List W) :
    (ws.filter f).length + (ws.filter (fun w => !(f w))).length = ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih => cases e : f w <;> simp [e] <;> omega

def firstHalf [DecidableEq W] (ws : List W) (w : W) : Bool :=
  decide (w ∈ ws.take (ws.length/2))

theorem half_count [DecidableEq W] (ws : List W) (nd : ws.Nodup) :
    (ws.filter (firstHalf ws)).length = ws.length / 2 := by
  let n := ws.length / 2
  have spl : (ws.take n ++ ws.drop n).Nodup := by rw [take_append_drop]; exact nd
  have a : (ws.take n).filter (firstHalf ws) = ws.take n :=
    filter_eq_self.mpr fun _ hw => decide_eq_true hw
  have b : (ws.drop n).filter (firstHalf ws) = [] := by
    apply filter_eq_nil_iff.mpr
    intro w hw h
    exact (nodup_append.mp spl).2.2 w (of_decide_eq_true h) w hw rfl
  conv => lhs; arg 1; arg 2; rw [← take_append_drop n ws]
  rw [filter_append,a,b,append_nil,length_take_of_le (by unfold n; omega)]

def chooseRow [DecidableEq X] (x y : X) (f : W → Bool) (z : X) : W → Bool :=
  if z = x then f else if z = y then (fun w => !(f w)) else (fun _ => true)

theorem choose_hard [DecidableEq X] (x y : X) (r : List X)
    (xy : y ≠ x) (f : W → Bool) (allW : List W) :
    Hard (chooseRow x y f) (x :: y :: r) allW := by
  intro t _ _
  by_cases h : 2 * (t.filter f).length ≤ t.length
  · exact ⟨x, by simp, by simpa [chooseRow] using h⟩
  · refine ⟨y, by simp, ?_⟩
    simp only [chooseRow, ite_eq_right xy, ite_true]
    have h' := complement_count f t
    omega

theorem const_sum (r : List X) (f : X → Nat) (a : Nat)
    (h : ∀ x ∈ r, f x = a) : (r.map f).sum = r.length * a := by
  induction r with
  | nil => simp
  | cons x r ih =>
    rw [map_cons,sum_cons,h x (by simp),ih (fun z hz => h z (by simp [hz])),
      length_cons, Nat.succ_mul, Nat.add_comm]

theorem balanced_cost [DecidableEq X] [DecidableEq W]
    (x y : X) (r : List X) (hd : (x :: y :: r).Nodup)
    (ws : List W) (nd : ws.Nodup) (ns : List Nat) :
    let g := chooseRow x y (firstHalf ws)
    ((x :: y :: r).map (fun z => bound ns 1 (ws.filter (g z)).length)).sum =
      bound ((x :: y :: r).length :: ns) 1 ws.length := by
  intro g
  have xy : y ≠ x := fun e => (nodup_cons.mp hd).1 (by simp [e])
  have xr : x ∉ r := fun hx => (nodup_cons.mp hd).1 (by simp [hx])
  have yr : y ∉ r := (nodup_cons.mp (nodup_cons.mp hd).2).1
  have hr : ∀ z ∈ r, bound ns 1 (ws.filter (g z)).length = bound ns 1 ws.length := by
    intro z hz
    have za : z ≠ x := by intro e; subst z; contradiction
    have zb : z ≠ y := by intro e; subst z; contradiction
    have hzz : ws.filter (g z) = ws := filter_eq_self.mpr (by intro w _; simp [g,chooseRow,za,zb])
    rw [hzz]
  rw [map_cons,map_cons,sum_cons,sum_cons,const_sum r _ _ hr, bound]
  have h0 : g x = firstHalf ws := by simp [g,chooseRow]
  have h1 : g y = (fun w => !(firstHalf ws w)) := by simp [g,chooseRow,xy]
  have h2 := complement_count (firstHalf ws) ws
  have h3 := half_count ws nd
  have b := balanced_pair ns 1 (ws.filter (firstHalf ws)).length
    (ws.filter (fun w => !(firstHalf ws w))).length (by omega) (by omega)
  rw [h2] at b
  simp only [h0,h1,length_cons]
  rw [show r.length + 1 + 1 - 2 = r.length by omega,b]
  omega

def attach (p : X → W → Bool) (next : X → Table X W) : Table X W
  | [] => p
  | x :: t => next x t

/-- Attainability, using a decoder that sees the preceding input symbols.
The obstruction is true even for words ruled out earlier in the history. -/
theorem attain [DecidableEq X] [DecidableEq W] (as : List (List X))
    (ok : ∀ xs ∈ as, 2 ≤ xs.length ∧ xs.Nodup) (ws : List W) (nd : ws.Nodup) :
    ∃ p : Table X W, (∀ allW, Local allW as p) ∧
      misses as p ws = bound (sizes as) 1 ws.length := by
  induction as generalizing ws with
  | nil => exact ⟨fun _ _ _ => true, fun _ => trivial, rfl⟩
  | cons xs tail ih =>
    obtain ⟨len, hd⟩ := ok xs (by simp)
    obtain _ | ⟨x, _ | ⟨y,r⟩⟩ := xs
    · simp at len
    · simp at len
    have xy : y ≠ x := fun e => (nodup_cons.mp hd).1 (by simp [e])
    let g := chooseRow x y (firstHalf ws)
    have hh := ih (fun z hz => ok z (by simp [hz]))
    have hs := fun z => hh (ws.filter (g z)) (nd.sublist filter_sublist)
    obtain ⟨next,hn⟩ := Classical.axiomOfChoice hs
    refine ⟨attach g next, fun allW =>
      ⟨choose_hard x y r xy (firstHalf ws) allW, fun z _ => (hn z).1 allW⟩, ?_⟩
    rw [misses]
    apply Eq.trans _ (balanced_cost x y r hd ws nd (sizes tail))
    apply congrArg List.sum
    apply List.map_congr_left
    intro z _
    exact (hn z).2

theorem optimal_promise [DecidableEq X] [DecidableEq W] (as : List (List X))
    (ok : ∀ xs ∈ as, 2 ≤ xs.length ∧ xs.Nodup) (ws : List W) (nd : ws.Nodup) :
    ∃ (p : Table X W) (keep : List X → Bool), Local ws as p ∧
      (∀ t ∈ grid as, keep t = true → ∃ w ∈ ws, works p t w = true) ∧
      omitted as keep = bound (sizes as) 1 ws.length := by
  obtain ⟨p,hp,h⟩ := attain as ok ws nd
  exact ⟨p, fun t => ws.any (works p t), hp ws,
    fun _ _ h' => any_eq_true.mp h', (misses_eq as p ws).symm.trans h⟩

end Sharing
