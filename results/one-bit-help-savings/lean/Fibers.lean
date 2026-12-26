import Cone
import HalfFamily
import Turan
namespace Fibers
open List HalfFamily Cone

variable {V : Type}

/-- Correctness on one fiber. The decoder at i requires the opposite
answer on flipping its representative. Flipping j changes the truth
of the i-th test only when i can read j. -/
theorem doubling (n : Nat) (R : V → V → Prop) (rep : V → Nat)
    (test : V → Bits → Prop) (s : List V)
    (ok : ∀ i ∈ s, rep i < n ∧
      ∀ x ∈ cube n, test i x → ¬test i (flip x (rep i)))
    (stable : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ R i j →
      ∀ x ∈ cube n, test i x → test i (flip x (rep j)))
    (nd : s.Nodup) (ord : s.Pairwise (fun i j => ¬R j i))
    (ys : List Bits) (sub : ys ⊆ cube n) (uniq : ys.Nodup)
    (correct : ∀ x ∈ ys, ∀ i ∈ s, test i x) :
    2^s.length * ys.length ≤ 2^n := by
  induction s generalizing ys with
  | nil =>
    simpa only [length_nil,Nat.pow_zero,Nat.one_mul,cube_length]
      using uniq.length_le_of_subset sub
  | cons i s ih =>
    let f := fun x => Cone.flip x (rep i)
    have h := ok i (by simp)
    have eq : ∀ x ∈ ys, f (f x) = x := by
      intro x hx
      have l := (cube_mem n x).mp (sub hx)
      exact flip_involutive x _ (by rw [l];exact h.1)
    have nd' := map_nd f ys uniq (by
      intro x hx z hz e
      exact (eq x hx).symm.trans ((congrArg f e).trans (eq z hz)))
    let more := ys ++ ys.map f
    have du : more.Nodup := by
      refine nodup_append.mpr ⟨uniq,nd',?_⟩
      intro x hx z hz e
      obtain ⟨y,hy,rfl⟩ := mem_map.mp hz
      apply h.2 y (sub hy) (correct y hy i (by simp))
      rw [← show x = flip y (rep i) from e]
      exact correct x hx i (by simp)
    have dsub : more ⊆ cube n := by
      intro x hx
      rcases mem_append.mp hx with g|g
      · exact sub g
      obtain ⟨y,hy,rfl⟩ := mem_map.mp g
      exact (cube_mem _ _).mpr ((flip_length _ _).trans ((cube_mem n y).mp (sub hy)))
    have tnd := nodup_cons.mp nd
    have order := pairwise_cons.mp ord
    have keep : ∀ x ∈ more, ∀ j ∈ s, test j x := by
      intro x hx j hj
      have hj' := mem_cons_of_mem i hj
      rcases mem_append.mp hx with g|g
      · exact correct x g j hj'
      obtain ⟨y,hy,rfl⟩ := mem_map.mp g
      exact stable j hj' i (by simp) (by intro e;subst j;exact tnd.1 hj)
        (order.1 j hj) y (sub hy) (correct y hy j hj')
    have r := ih (fun j hj => ok j (mem_cons_of_mem i hj))
      (fun a ha b hb => stable a (mem_cons_of_mem i ha) b (mem_cons_of_mem i hb))
      tnd.2 order.2 more dsub du keep
    simpa only [length_cons,Nat.pow_succ,Nat.mul_assoc,Nat.two_mul,
      more,length_append,length_map] using r

/-- Any correct set of density at least 2^-b suffices. -/
theorem edge_price [DecidableEq V] (n b q : Nat) (R : V → V → Prop) [DecidableRel R]
    (rep : V → Nat) (test : V → Bits → Prop) (nodes : List V)
    (nd : nodes.Nodup) (lp : ∀ i, ¬R i i)
    (ok : ∀ i ∈ nodes, rep i < n ∧
      ∀ x ∈ cube n, test i x → ¬test i (flip x (rep i)))
    (stable : ∀ i ∈ nodes, ∀ j ∈ nodes, i ≠ j → ¬ R i j →
      ∀ x ∈ cube n, test i x → test i (flip x (rep j)))
    (ys : List Bits) (sub : ys ⊆ cube n) (uniq : ys.Nodup)
    (correct : ∀ x ∈ ys, ∀ i ∈ nodes, test i x)
    (big : 2^n ≤ 2^b * ys.length) :
    2*q*nodes.length ≤
      (nodes.map (fun i => (nodes.filter (fun j => decide (R i j))).length)).sum + b*q*(q+1) := by
  apply GateTuran.edges _ _ nd lp
  intro s hs ns ord
  have sr := reverse_subset.mpr hs
  have nr : s.reverse.Nodup := pairwise_reverse.mpr
    (ns.imp (fun e => Ne.symm e))
  have g := doubling n R rep test s.reverse (fun _ hi => ok _ (sr hi))
    (fun _ hi _ hj => stable _ (sr hi) _ (sr hj)) nr (pairwise_reverse.mpr ord)
    ys sub uniq (fun x hx _ hi => correct x hx _ (sr hi))
  rw [length_reverse] at g
  have pos : 0 < ys.length := by
    apply Nat.lt_of_not_ge
    intro h
    have z : ys.length = 0 := by omega
    rw [z,Nat.mul_zero] at big
    exact Nat.not_le.mpr (Nat.pow_pos (by decide)) big
  exact Nat.le_of_not_gt (fun gt => Nat.not_le.mpr
    (Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by decide : 1<2) gt) pos)
    (Nat.le_trans g big))

def fiber (enc : Bits → Bits) (n : Nat) (m : Bits) :=
  (cube n).filter (fun x => enc x == m)

theorem total (enc : Bits → Bits) (xs names : List Bits)
    (h : ∀ x ∈ xs, enc x ∈ names) :
    xs.length ≤ (names.map (fun m => (xs.filter (fun x => enc x == m)).length)).sum := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    have t := ih (fun y hy => h y (mem_cons_of_mem _ hy))
    have inc : ∀ ls : List Bits, (ls.map (fun m =>
        (xs.filter (fun z => enc z == m)).length)).sum +
          (ls.filter (fun m => enc x == m)).length =
        (ls.map (fun m => ((x::xs).filter (fun z => enc z == m)).length)).sum := by
      intro ls
      induction ls with
      | nil => rfl
      | cons a ls l =>
        rw [map_cons,map_cons,sum_cons,sum_cons]
        cases e : enc x == a <;> simp only [filter_cons,e,ite_true,Bool.false_eq_true,
          ite_false,length_cons] at l ⊢ <;> omega
    have mem : enc x ∈ names.filter (fun m => enc x == m) := mem_filter.mpr ⟨h x (by simp),by simp⟩
    have len := (singleton_sublist.mpr mem).length_le
    rw [← inc names, length_cons]
    simp only [length_cons,length_nil] at len
    omega

theorem heavy (enc : Bits → Bits) (n b : Nat) (len : ∀ x ∈ cube n, (enc x).length = b) :
    ∃ m ∈ cube b, 2^n ≤ 2^b * (fiber enc n m).length := by
  let score := fun m => (fiber enc n m).length
  have a : (cube n).length ≤ ((cube b).map score).sum :=
    total enc _ _ (fun x hx => (cube_mem _ _).mpr (len x hx))
  rw [cube_length] at a
  apply Classical.byContradiction
  intro no
  have upper : ∀ ls : List Bits, ls ⊆ cube b →
      2^b * (ls.map score).sum + ls.length ≤ ls.length * 2^n := by
    intro ls
    induction ls with
    | nil => simp
    | cons x ls ih =>
      intro sub
      have c := cons_subset.mp sub
      have t := ih c.2
      have z : 2^b * score x < 2^n := Nat.lt_of_not_ge fun e => no ⟨x,c.1,e⟩
      rw [map_cons,sum_cons,Nat.mul_add,length_cons,Nat.succ_mul]
      omega
  have c := upper (cube b) (fun _ h => h)
  rw [cube_length] at c
  have pos : 0 < 2^b := Nat.pow_pos (by decide)
  have r := Nat.mul_le_mul_left (2^b) a
  omega

end Fibers
