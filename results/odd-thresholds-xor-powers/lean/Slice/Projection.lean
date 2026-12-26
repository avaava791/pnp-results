import Slice.Certificate
import Slice.SeedGuard

/-! Two flags on an arbitrary translated joint flat. The bound is a
single-copy condition. The conclusion holds for every ordering. -/
namespace Slice.Certificate
open Slice.Block Slice.SeedGuard
variable {m D K : Nat}

noncomputable def weightOf {d : Nat} (g : Word d → Bool) (P : Word d → Prop) :=
  dimS P + dimS (Directions g P)

def Limit (f : Word D → Bool) (K : Nat) : Prop :=
  ∀ x P, Block.Sub P → weightOf (fun y => f (xorWord x y)) P ≤ K

noncomputable def weightOfCopy (b : Piece m) := weightOf b.f (reach b [])

theorem localBound {f : Word D → Bool} (lim : Limit f K)
    {b : Piece m} (copy : Copy f b) (P : Word b.d → Prop) (hp : Block.Sub P) :
    weightOf b.f P ≤ K := by
  obtain ⟨h,lin,x,rfl⟩ := copy
  exact lim x P hp

theorem on_cut (pre post : List (Piece m)) (b : Piece m)
    (aff : flatOutput (pre ++ b :: post)) :
    ∀ u v, reach b pre u → reach b post v → Diff b.f u v := by
  intro u v hu hv
  have E := mixed_on_projection pre post b aff hu hv (zero m)
  rw [b.lin.z] at E
  unfold mixed deriv at E
  rw [zeroAdd, zeroAdd,comm v u] at E
  unfold Diff
  have bit : ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d)) = false → a = (c ^^ b ^^ d) := by decide
  exact bit _ _ _ _ E

theorem at_cut {f : Word D → Bool} (lim : Limit f K)
    (pre post : List (Piece m)) (b : Piece m) (cp : Copy f b)
    (aff : flatOutput (pre ++ b :: post)) :
    dimS (reach b pre) + dimS (reach b post) ≤ K := by
  have bound : CoreBound b.f (2*b.d-K) false := by
    intro P J hp hj inc hd _
    have h₁ := localBound lim cp P hp
    have h₂ := dim_subset hj (directions_sub b.f hp)
      (fun w hw => ⟨inc w hw,fun y hy => hd y w hy hw⟩)
    have h₃ := (dimS_spec hp).1
    have h₄ := (dimS_spec hj).1
    unfold weightOf at h₁
    rw [(dimS_spec hp).2,(dimS_spec hj).2,← Nat.pow_add,← Nat.pow_add,← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h := cross_core (reach_sub b pre) (reach_sub b post) bound (on_cut pre post b aff)
  rw [(dimS_spec (reach_sub b pre)).2,(dimS_spec (reach_sub b post)).2,
    ← Nat.pow_add,← Nat.pow_add,← Nat.pow_add] at h
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h
  omega

theorem telescope {f : Word D → Bool} (lim : Limit f K)
    (pre bs : List (Piece m)) (cp : ∀ b ∈ bs, Copy f b)
    (aff : flatOutput (pre ++ bs)) :
    m + dimS (vanish pre) ≤ dimS (vanish bs) + dimS (vanish (pre ++ bs)) + bs.length*K := by
  induction bs generalizing pre with
  | nil =>
    have h : vanish ([] : List (Piece m)) = all m := by funext x; simp [vanish,all]
    simp [h,all_dim]
  | cons b bs ih =>
    have step := at_cut lim pre bs b (cp _ (by simp)) aff
    have eq : pre ++ [b] ++ bs = pre ++ b :: bs := by simp
    have tail := ih (pre ++ [b]) (fun c hc => cp c (by simp [hc])) (by rw [eq]; exact aff)
    rw [eq] at tail
    have := rank_step b bs
    have := rank_pre b pre
    rw [List.length_cons,Nat.succ_mul]
    omega

theorem dimension {f : Word D → Bool} (lim : Limit f K)
    (bs : List (Piece m)) (cp : ∀ b ∈ bs, Copy f b)
    (faith : faithful bs) (aff : flatOutput bs) :
    2*m ≤ bs.length*K := by
  have v : vanish ([] : List (Piece m)) = all m := by funext x; simp [vanish,all]
  have t := telescope lim [] bs cp (by simpa using aff)
  rw [v,all_dim,List.nil_append,faithful_dim bs faith] at t
  omega

theorem tight_head {f : Word D → Bool} (lim : Limit f K)
    (b : Piece m) (bs : List (Piece m)) (cp : ∀ c ∈ b::bs, Copy f c)
    (faith : faithful (b::bs)) (aff : flatOutput (b::bs))
    (big : (b::bs).length*K ≤ 2*m) : weightOfCopy b = K := by
  have ub := localBound lim (cp b (by simp)) _ (reach_sub b [])
  have incl : ∀ u, reach b bs u → Directions b.f (reach b []) u := by
    intro u hu
    exact ⟨TagScore.reach_mono b bs u hu,fun v hv => on_cut [] bs b aff v u hv hu⟩
  have h := dim_subset (reach_sub b bs) (directions_sub b.f (reach_sub b [])) incl
  have t := telescope lim [b] bs (fun c hc => cp c (by simp [hc])) aff
  have z := faithful_dim _ faith
  have e₁ := rank_step b bs
  have e₂ := TagScore.endpoint_balance b
  unfold TagScore.endpoint at e₂
  change m + dimS (vanish [b]) ≤ dimS (vanish bs) + dimS (vanish (b::bs)) + bs.length*K at t
  rw [List.length_cons,Nat.succ_mul] at big
  unfold weightOfCopy weightOf
  unfold weightOf at ub
  omega

theorem tight_each {f : Word D → Bool} (lim : Limit f K)
    (bs : List (Piece m)) (cp : ∀ c ∈ bs, Copy f c)
    (faith : faithful bs) (aff : flatOutput bs) (big : bs.length*K ≤ 2*m) :
    ∀ b ∈ bs, weightOfCopy b = K := by
  intro b hb
  obtain ⟨xs,ys,rfl⟩ := List.append_of_mem hb
  have p : (xs ++ b::ys).Perm (b::(xs++ys)) := List.perm_middle
  exact tight_head lim b _ (fun c hc => cp _ (p.mem_iff.mpr hc))
    (faithful_perm p faith) (output_perm p aff) (by rw [← p.length_eq]; exact big)
end Slice.Certificate
