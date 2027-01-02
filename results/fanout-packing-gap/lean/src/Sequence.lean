module
public import Choice

/- A two-position exchange replaces the density partition in the hand
   argument. It uses only nonnegativity of the scale and descending costs. -/
@[expose] public section
namespace Upper

def Desc (xs : List Nat) := xs.Pairwise (· ≥ ·)

-- cap/scale represents B + p when scale is positive.
def PrefixBound (scale cap : Nat) (xs : List Nat) :=
  ∀ h, h ≤ xs.length → scale * ((xs.take h).sum + h*h) ≤ cap*h

theorem exchange_identity (w c x y : Nat) (u v : Marked) :
    score w c (u ++ (x,true)::(y,true)::v) +
    score w c (u ++ (x,false)::(y,false)::v) + (w : Int)*y =
    2 * score w c (u ++ (x,false)::(y,true)::v) + (w : Int)*x := by
  simp [score,weight,inversions,yes]
  grind

theorem exchange (w c x y : Nat) (u v : Marked) (xy : y ≤ x) :
    ¬ (∀ a, values a = values (u ++ (x,false)::(y,true)::v) →
      Better w c (u ++ (x,false)::(y,true)::v) a) := by
  intro bestChoice
  have plus := (bestChoice (u ++ (x,true)::(y,true)::v) (by simp [values])).1
  have minus := (bestChoice (u ++ (x,false)::(y,false)::v) (by simp [values])).2
    (by simp [yes])
  have eq := exchange_identity w c x y u v
  have le : (w : Int)*y ≤ (w : Int)*x := by
    exact Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  omega

theorem score_of_prefix (w c : Nat) (a b : List Nat) :
    score w c (tag true a ++ tag false b) =
      (w : Int) * (a.sum + (a.length : Int)*a.length) - (c : Int)*a.length := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := mark_all a
  obtain ⟨g₁,g₂,g₃⟩ := mark_none b
  simp [score,h₁,h₂,h₃,h₄,g₁,g₂,g₃]

theorem at_most_zero {w c : Nat} {a : Marked}
    (sorted : Desc (values a)) (bound : PrefixBound w c (values a)) :
    score w c a ≤ 0 := by
  obtain ⟨b,same,optimal⟩ := best w c a
  apply Int.le_trans (optimal a rfl).1
  rw [←same] at sorted bound optimal
  rcases shape b with ⟨l,r,eq⟩ | ⟨u,v,x,y,eq⟩
  · subst b
    have val : values (tag true l ++ tag false r) = l ++ r := by
      simp [values,tag,Function.comp_def]
    rw [val] at bound
    have h := bound l.length (by simp)
    rw [List.take_append_of_le_length (Nat.le_refl _),List.take_length] at h
    rw [score_of_prefix]
    have h' := Int.ofNat_le.mpr h
    simp only [Int.natCast_add,Int.natCast_mul] at h'
    omega
  · subst b
    have val : values (u ++ (x,false)::(y,true)::v) = values u ++ x::y::values v := by
      simp [values]
    rw [val] at sorted
    have le : y ≤ x := (List.pairwise_cons.mp (List.pairwise_append.mp sorted).2.1).1 y
      List.mem_cons_self
    exact (exchange w c x y u v le optimal).elim

theorem sequence_bound {w c : Nat} (a : Marked)
    (sorted : Desc (values a)) (bound : PrefixBound w c (values a)) :
    w * (weight a + inversions a + yes a * yes a) ≤ c * yes a := by
  have h := at_most_zero sorted bound
  apply Int.ofNat_le.mp
  simp only [Int.natCast_add,Int.natCast_mul]
  unfold score at h
  omega

#print axioms exchange_identity
#print axioms exchange
#print axioms sequence_bound

end Upper
