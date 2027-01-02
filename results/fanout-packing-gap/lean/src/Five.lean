module
public import Attach
@[expose] public section
namespace Short
def five {α : Type} (a b c d e : α) (i : Fin 5) : α :=
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | _ => e

def Good (a b c d e : Int) := ∃ s t, Rank.Fits (five a b c d e) s t

theorem weaker {a b c d e A B C D E : Int} (ok : Good A B C D E)
    (le : a ≤ A ∧ b ≤ B ∧ c ≤ C ∧ d ≤ D ∧ e ≤ E) : Good a b c d e := by
  obtain ⟨s,t,hs,ht,h⟩ := ok
  refine ⟨s,t,hs,ht,?_⟩
  intro i
  obtain ⟨l,r,cost⟩ := h i
  refine ⟨l,r,?_⟩
  have small : five a b c d e i ≤ five A B C D E i := by
    unfold five
    split <;> omega
  omega

theorem case0 : Good 3 2 0 (-2) (-3) :=
  ⟨five 1 0 3 2 4,five 4 2 3 0 1,by unfold Rank.Fits Rank.Separate; decide⟩

theorem case1 : Good 3 1 1 (-2) (-3) :=
  ⟨five 0 1 3 2 4,five 3 2 4 0 1,by unfold Rank.Fits Rank.Separate; decide⟩

theorem case2 : Good 2 2 1 (-2) (-3) :=
  ⟨five 0 1 3 2 4,five 2 3 4 0 1,by unfold Rank.Fits Rank.Separate; decide⟩

theorem case3 : Good 3 2 (-1) (-1) (-3) :=
  ⟨five 0 2 1 3 4,five 3 4 0 2 1,by unfold Rank.Fits Rank.Separate; decide⟩

theorem case4 : Good 3 1 0 (-1) (-3) :=
  ⟨five 1 2 0 3 4,five 4 3 0 2 1,by unfold Rank.Fits Rank.Separate; decide⟩

theorem case5 : Good 2 2 0 (-1) (-3) :=
  ⟨five 1 2 0 3 4,five 3 4 0 2 1,by unfold Rank.Fits Rank.Separate; decide⟩

theorem case6 : Good 2 1 1 (-1) (-3) :=
  ⟨five 0 2 3 1 4,five 2 3 4 0 1,by unfold Rank.Fits Rank.Separate; decide⟩

theorem case7 : Good 3 0 0 0 (-3) :=
  ⟨five 1 0 2 3 4,five 4 0 2 3 1,by unfold Rank.Fits Rank.Separate; decide⟩

theorem case8 : Good 2 1 0 0 (-3) :=
  ⟨five 2 1 0 3 4,five 4 2 0 3 1,by unfold Rank.Fits Rank.Separate; decide⟩

theorem case9 : Good 1 1 1 0 (-3) :=
  ⟨five 1 2 3 0 4,five 2 3 4 0 1,by unfold Rank.Fits Rank.Separate; decide⟩

theorem case10 : Good 3 2 (-1) (-2) (-2) :=
  ⟨five 0 2 1 3 4,five 3 4 0 1 2,by unfold Rank.Fits Rank.Separate; decide⟩

theorem case11 : Good 3 1 0 (-2) (-2) :=
  ⟨five 1 2 0 3 4,five 4 3 0 1 2,by unfold Rank.Fits Rank.Separate; decide⟩

theorem case12 : Good 2 2 0 (-2) (-2) :=
  ⟨five 1 2 0 3 4,five 3 4 0 1 2,by unfold Rank.Fits Rank.Separate; decide⟩

theorem case13 : Good 2 1 1 (-2) (-2) :=
  ⟨five 1 0 3 2 4,five 3 1 4 0 2,by unfold Rank.Fits Rank.Separate; decide⟩

theorem case14 : Good 3 1 (-1) (-1) (-2) :=
  ⟨five 0 3 1 2 4,five 3 4 0 1 2,by unfold Rank.Fits Rank.Separate; decide⟩

theorem case15 : Good 2 2 (-1) (-1) (-2) :=
  ⟨five 0 2 1 4 3,five 2 4 0 3 1,by unfold Rank.Fits Rank.Separate; decide⟩

theorem case16 : Good 3 0 0 (-1) (-2) :=
  ⟨five 1 0 3 2 4,five 4 0 3 1 2,by unfold Rank.Fits Rank.Separate; decide⟩

theorem case17 : Good 2 1 0 (-1) (-2) :=
  ⟨five 1 3 0 2 4,five 3 4 0 1 2,by unfold Rank.Fits Rank.Separate; decide⟩

theorem case18 : Good 1 1 1 (-1) (-2) :=
  ⟨five 0 2 3 1 4,five 1 3 4 0 2,by unfold Rank.Fits Rank.Separate; decide⟩

theorem case19 : Good 2 0 0 0 (-2) :=
  ⟨five 2 0 1 3 4,five 4 0 1 3 2,by unfold Rank.Fits Rank.Separate; decide⟩

theorem case20 : Good 1 1 0 0 (-2) :=
  ⟨five 2 3 0 1 4,five 3 4 0 1 2,by unfold Rank.Fits Rank.Separate; decide⟩

theorem case21 : Good 3 0 (-1) (-1) (-1) :=
  ⟨five 1 0 2 3 4,five 4 0 1 2 3,by unfold Rank.Fits Rank.Separate; decide⟩

theorem case22 : Good 2 1 (-1) (-1) (-1) :=
  ⟨five 2 0 1 3 4,five 4 1 0 2 3,by unfold Rank.Fits Rank.Separate; decide⟩

theorem case23 : Good 2 0 0 (-1) (-1) :=
  ⟨five 2 0 1 3 4,five 4 0 1 2 3,by unfold Rank.Fits Rank.Separate; decide⟩

theorem case24 : Good 1 1 0 (-1) (-1) :=
  ⟨five 1 3 0 2 4,five 2 4 0 1 3,by unfold Rank.Fits Rank.Separate; decide⟩

theorem case25 : Good 1 0 0 0 (-1) :=
  ⟨five 3 0 1 2 4,five 4 0 1 2 3,by unfold Rank.Fits Rank.Separate; decide⟩

theorem case26 : Good 0 0 0 0 0 :=
  ⟨five 0 1 2 3 4,five 0 1 2 3 4,by unfold Rank.Fits Rank.Separate; decide⟩

theorem complete_five (a b c d e : Int) (desc : a ≥ b ∧ b ≥ c ∧ c ≥ d ∧ d ≥ e)
    (caps : a ≤ 3 ∧ a+b ≤ 5 ∧ a+b+c ≤ 5 ∧ a+b+c+d ≤ 3 ∧ a+b+c+d+e ≤ 0) :
    Good a b c d e := by
  by_cases h : a < 3
  · by_cases h : a < 2
    · by_cases h : a < 1
      · exact weaker case26 (by omega)
      · by_cases h : b < 1
        · exact weaker case25 (by omega)
        · by_cases h : c < 1
          · by_cases h : c < 0
            · exact weaker case22 (by omega)
            · by_cases h : d < 0
              · exact weaker case24 (by omega)
              · exact weaker case20 (by omega)
          · by_cases h : e < -2
            · exact weaker case9 (by omega)
            · exact weaker case18 (by omega)
    · by_cases h : b < 2
      · by_cases h : b < 1
        · by_cases h : b < 0
          · exact weaker case21 (by omega)
          · by_cases h : c < 0
            · exact weaker case21 (by omega)
            · by_cases h : d < 0
              · exact weaker case23 (by omega)
              · exact weaker case19 (by omega)
        · by_cases h : c < 1
          · by_cases h : c < 0
            · exact weaker case22 (by omega)
            · by_cases h : e < -2
              · exact weaker case8 (by omega)
              · exact weaker case17 (by omega)
          · by_cases h : d < -1
            · exact weaker case13 (by omega)
            · exact weaker case6 (by omega)
      · by_cases h : d < -1
        · by_cases h : d < -2
          · exact weaker case2 (by omega)
          · by_cases h : e < -2
            · exact weaker case2 (by omega)
            · exact weaker case12 (by omega)
        · by_cases h : c < 0
          · exact weaker case15 (by omega)
          · exact weaker case5 (by omega)
  · by_cases h : b < 2
    · by_cases h : b < 1
      · by_cases h : b < 0
        · exact weaker case21 (by omega)
        · by_cases h : c < 0
          · exact weaker case21 (by omega)
          · by_cases h : e < -2
            · exact weaker case7 (by omega)
            · exact weaker case16 (by omega)
      · by_cases h : d < -1
        · by_cases h : d < -2
          · exact weaker case1 (by omega)
          · by_cases h : e < -2
            · exact weaker case1 (by omega)
            · exact weaker case11 (by omega)
        · by_cases h : c < 0
          · exact weaker case14 (by omega)
          · exact weaker case4 (by omega)
    · by_cases h : c < 0
      · by_cases h : c < -1
        · exact weaker case10 (by omega)
        · by_cases h : d < -1
          · exact weaker case10 (by omega)
          · exact weaker case3 (by omega)
      · exact weaker case0 (by omega)

#print axioms complete_five
end Short
