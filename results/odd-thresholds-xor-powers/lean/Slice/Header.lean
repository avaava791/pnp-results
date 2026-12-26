import Slice.Tail

namespace Slice
variable {n m h b d r : Nat}

/-- A header of b bits is at the front. Lean reduces d+(b+1) on the right. -/
def join : {k : Nat} → Word k → Word d → Word (d+k)
  | 0, _, v => v
  | _+1, .cons a u, v => .cons a (join u v)

def front (d : Nat) : (k : Nat) → Word (d+k) → Word k
  | 0, _ => .nil
  | k+1, .cons a u => .cons a (front d k u)

def back {d : Nat} : (k : Nat) → Word (d+k) → Word d
  | 0, v => v
  | k+1, .cons _ u => back k u

theorem rejoin (k : Nat) (x : Word (d+k)) :
    join (front d k x) (back k x) = x := by
  induction k with
  | zero => rfl
  | succ k ih => cases x; simp only [join, front, back, ih]

theorem join_zero (u : Word b) (v : Word d) :
    join u v = zero (d+b) ↔ u = zero b ∧ v = zero d := by
  induction u with
  | nil => simp [join, zero]
  | cons a u ih => simp [join, zero, ih, and_assoc]

theorem join_dot (p q : Word b) (v w : Word d) :
    dot (join p v) (join q w) = (dot p q ^^ dot v w) := by
  induction p with
  | nil => cases q; simp [join, dot]
  | cons a p ih => cases q; simp only [join, dot, ih, Bool.xor_assoc]

theorem front_dot (p : Word b) (v : Word d) (x : Word (d+b)) :
    dot (join p v) x = (dot p (front d b x) ^^ dot v (back b x)) := by
  simpa only [rejoin] using join_dot p (front d b x) v (back b x)

def independent (L : Word d → Word r) : Prop :=
  ∀ j : Word r, j ≠ zero r → ∃ a : Word d, a ≠ zero d ∧
      ∃ c : Bool, ∀ θ, dot j (L θ) = (dot a θ ^^ c)

def extend (p : Word b) (L : Word d → Word r) (θ : Word (d+b)) : Word (r+b) :=
  join (xorWord (front d b θ) p) (L (back b θ))

theorem extend_independent (p : Word b) (L : Word d → Word r)
    (hi : independent L) : independent (extend p L) := by
  intro j hn
  let u := front r b j
  let v := back b j
  have hj : j = join u v := (rejoin b j).symm
  have hn' : ¬(u = zero b ∧ v = zero r) := fun h => hn (hj.trans ((join_zero _ _).mpr h))
  rw [hj]
  by_cases hv : v = zero r
  · refine ⟨join u (zero d), fun h => hn' ⟨((join_zero _ _).mp h).1,hv⟩,dot u p,?_⟩
    intro θ
    rw [hv, extend, join_dot, front_dot, dot_zero, dot_zero, dot_xor]
    simp
  · obtain ⟨a,ha,c,he⟩ := hi v hv
    refine ⟨join u a, fun h => ha ((join_zero _ _).mp h).2, dot u p ^^ c,?_⟩
    intro θ
    rw [extend, join_dot, front_dot, dot_xor, he]
    cases dot u (front d b θ) <;> cases dot u p <;> cases dot a (back b θ) <;> cases c <;> rfl

theorem header_global (U : Word h → Word (d+b) → Word n) (p : Word b)
    (x : Board n h) (hc : GlobalCert (fun z θ => U z (join p θ)) x r) :
    GlobalCert U x (r+b) := by
  obtain ⟨L,hl,ha⟩ := hc
  refine ⟨extend p L,?_,extend_independent p L ha⟩
  intro θ hθ z
  obtain ⟨hf,ht⟩ := (join_zero _ _).mp hθ
  have hv := hl (back b θ) ht z
  simpa only [← (xor_zero _ _).mp hf, rejoin] using hv

theorem header_local (U : Word (d+b) → Word n) (p : Word b)
    (x : Word n) (hc : Certified (fun θ => U (join p θ)) x r) :
    Certified U x (r+b) := by
  obtain ⟨L,hl,ha⟩ := hc
  refine ⟨extend p L,?_,extend_independent p L ha⟩
  intro θ hθ
  obtain ⟨hf,ht⟩ := (join_zero _ _).mp hθ
  have hv := hl (back b θ) ht
  simpa only [← (xor_zero _ _).mp hf, rejoin] using hv

/-- A fixed decoder can be specialized by arbitrary headers. Even local headers
    are allowed to vary across the rows. The global conclusion uses one header. -/
theorem program_tradeoff {s : Nat} (U : Word h → Word (d+b) → Word n)
    (G : Word m → Word (d+b)) (M : Nat) (hp : 0 < M)
    (hsize : 2^m = M * 2^n) (hb : Bias G M) (k : Nat) (hk : k ≤ n)
    (Y : Word s → Board n h) (hu : UniformRows Y)
    (tail : ∀ x, 2 * total (fun i => penalty n h k (imbalanceSq x (Y i))) < 2^s) :
    ∃ i, (∀ (p : Word h → Word b) (rs : Word h → Nat),
       (∀ z, Certified (fun θ => U z (join (p z) θ)) (Y i z) (rs z)) →
        2^h*n < total (fun z => rs z + b) + 2*2^h) ∧
      (∀ (p : Word b) (x : Board n h) (r : Nat), r+b < k →
        GlobalCert (fun z θ => U z (join p θ)) x r →
        imbalanceSq x (Y i) < cutoff n h (r+b)) := by
  obtain ⟨i,hl,hg⟩ := tail_joint U G M hp hsize hb k hk Y hu tail
  refine ⟨i,?_,fun p x r hr hx => hg x _ hr (header_global U p x hx)⟩
  intro p rs hcert
  exact exact_charge (Y i) (fun z => rs z + b)
    (hl (Y i) _ (fun z => header_local (U z) (p z) _ (hcert z)))

end Slice
