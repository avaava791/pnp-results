import Slice.Rigid

namespace Slice.Block
open scoped Classical
variable {m q k : Nat}

def regularWidth (q k : Nat) (b : Piece m) :=
  0 < b.units ∧ b.d = b.units * q ∧ StrongAt k b

/-- The two reach spaces test vanishing on opposite sides of each cut. -/
def pureOrder (pre : List (Piece m)) : List (Piece m) → Prop
  | [] => True
  | b::bs =>
    ((0 < dimS (reach b bs) ∧ dimS (reach b pre) = 0) ∨
     (0 < dimS (reach b pre) ∧ dimS (reach b bs) = 0)) ∧
    pureOrder (pre ++ [b]) bs

def unitCount (bs : List (Piece m)) := (bs.map Piece.units).sum

theorem rank_pre (b : Piece m) (xs : List (Piece m)) :
    dimS (vanish (xs++[b])) + dimS (reach b xs) = dimS (vanish xs) := by
  have h : vanish (xs++[b]) = vanish (b::xs) := by
    funext x
    apply propext
    constructor <;> intro h t ht <;> exact h t (by simpa [or_comm] using ht)
  rw [h]
  exact rank_step b xs

/-- The variables a,b,c count units of width, not blocks. -/
theorem split_count (pre xs : List (Piece m)) (hf : flatOutput (pre++xs))
    (hk : 1 ≤ k) (hw : ∀ b ∈ xs, regularWidth q k b) :
    ∃ a b c : Nat, unitCount xs = a+b+c ∧
      m ≤ dimS (vanish xs) + a*q + c*k ∧
      dimS (vanish pre) ≤ dimS (vanish (pre++xs)) + b*q + c*k ∧
      (c=0 → pureOrder pre xs) := by
  induction xs generalizing pre with
  | nil =>
    have h : vanish ([] : List (Piece m)) = (fun _ => True) := by funext x; simp [vanish]
    have he : dimS (vanish ([] : List (Piece m))) = m := by
      simp [h,dimS,sizeOfSet,mark,total_const,Nat.log2_two_pow]
    exact ⟨0,0,0,by simp [unitCount],by simp [he],by simp,fun _ => trivial⟩
  | cons p xs ih =>
    obtain ⟨hu,hd,hp⟩ := hw p (by simp)
    have ha : pre++[p]++xs = pre++p::xs := by simp
    obtain ⟨a,b,c,hs,hl,hr,he⟩ := ih (pre++[p]) (by rw [ha];exact hf)
      (fun t ht => hw t (by simp [ht]))
    rw [ha] at hr
    have hL := rank_step p xs
    have hR := rank_pre p pre
    have u : unitCount (p::xs) = p.units + unitCount xs := by simp [unitCount]
    have leL := (dimS_spec (reach_sub p xs)).1
    have leR := (dimS_spec (reach_sub p pre)).1
    by_cases il : 0 < dimS (reach p xs) ∧ dimS (reach p pre) = 0
    · refine ⟨a+p.units,b,c,by omega,?_,by omega,fun h => ⟨.inl il,he h⟩⟩
      rw [Nat.add_mul]; omega
    by_cases ir : 0 < dimS (reach p pre) ∧ dimS (reach p xs) = 0
    · refine ⟨a,b+p.units,c,by omega,by omega,?_,fun h => ⟨.inr ir,he h⟩⟩
      rw [Nat.add_mul]; omega
    have hb : dimS (reach p pre) ≤ k ∧ dimS (reach p xs) ≤ k := by
      by_cases e : dimS (reach p pre) = 0
      · omega
      · exact two_sided_small pre xs p hf hk hp (by omega) (by omega)
    have hk' := Nat.mul_le_mul_right k hu
    rw [Nat.one_mul] at hk'
    refine ⟨a,b,c+p.units,by omega,?_,?_,fun h => by omega⟩ <;> rw [Nat.add_mul] <;> omega

def faithful (bs : List (Piece m)) := ∀ x, vanish bs x → x = zero m

theorem faithful_count (xs : List (Piece m)) (hf : flatOutput xs) (hm : faithful xs)
    (hk : 1 ≤ k) (hw : ∀ b ∈ xs, regularWidth q k b) :
    ∃ a b c : Nat, unitCount xs = a+b+c ∧
      m ≤ a*q+c*k ∧ m ≤ b*q+c*k ∧ (c=0 → pureOrder [] xs) := by
  obtain ⟨a,b,c,h,hl,hr,he⟩ := split_count [] xs hf hk hw
  have eq : vanish xs = (fun x => zero m = x) := by
    funext x
    exact propext ⟨fun hx => (hm _ hx).symm,fun h => h ▸ (vanish_sub xs).z⟩
  have sz : sizeOfSet (vanish xs) = 1 := by rw [eq]; exact singleton _
  have fin : dimS (vanish xs) = 0 := by rw [dimS,sz];rfl
  have emp : vanish ([] : List (Piece m)) = (fun _ => True) := by funext x; simp [vanish]
  have big : dimS (vanish ([] : List (Piece m))) = m := by
    simp [emp,dimS,sizeOfSet,mark,total_const,Nat.log2_two_pow]
  simp only [List.nil_append,big,fin,Nat.zero_add] at hl hr
  exact ⟨a,b,c,h,hl,hr,he⟩

/-- A single numerical bound suffices for the half-dimension, odd and
    near-equality conclusions. Use the smaller of a and b. -/
theorem unit_gap {a b c : Nat} (hq : 2*k ≤ q)
    (hl : m ≤ a*q+c*k) (hr : m ≤ b*q+c*k) :
    2*m + (a-b + (b-a) + c) * (q - 2*k) ≤ (a+b+c)*q := by
  have hc : c*(q-2*k) + 2*(c*k) = c*q := by
    rw [Nat.mul_sub,Nat.mul_left_comm c 2]
    have he := Nat.mul_le_mul_left c hq
    rw [Nat.mul_left_comm c 2] at he
    omega
  have h₁ := Nat.mul_le_mul_left (a-b) (Nat.sub_le q (2*k))
  have h₂ := Nat.mul_le_mul_left (b-a) (Nat.sub_le q (2*k))
  rw [Nat.sub_mul a b q] at h₁
  rw [Nat.sub_mul b a q] at h₂
  rw [Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.add_mul]
  omega

theorem flag_balance (xs : List (Piece m)) (hf : flatOutput xs) (hm : faithful xs)
    (hk : 1 ≤ k) (hq : 2*k ≤ q) (hw : ∀ b ∈ xs, regularWidth q k b) :
    2*m ≤ unitCount xs * q ∧
    (unitCount xs % 2 = 1 → 2*m + (q-2*k) ≤ unitCount xs * q) ∧
    (unitCount xs % 2 = 0 → unitCount xs * q < 2*m + 2*(q-2*k) →
      pureOrder [] xs ∧ ∃ a, unitCount xs = a+a ∧ m ≤ a*q) := by
  obtain ⟨a,b,c,hs,hl,hr,he⟩ := faithful_count xs hf hm hk hw
  have g := unit_gap hq hl hr
  rw [hs]
  refine ⟨by omega,?_,?_⟩
  · intro odd
    have hpos : 1 ≤ a-b + (b-a) + c := by omega
    have h := Nat.mul_le_mul_right (q-2*k) hpos
    rw [Nat.one_mul] at h
    omega
  · intro even close
    have ht : a-b + (b-a) + c < 2 := by
      apply Nat.lt_of_not_ge
      intro h
      have := Nat.mul_le_mul_right (q-2*k) h
      omega
    have hc : c=0 := by omega
    refine ⟨he hc,a,by omega,?_⟩
    simpa [hc] using hl

/-- In the graph reduction a spill is a projection lying in the union
    but in no individual edge. Input hypotheses record the dimension and
    width changes of the reduction, including a loss of up to four bits.
    A near-optimal starting flat allows no spill. -/
theorem reduction_balance (xs : List (Piece m)) (hf : flatOutput xs) (hm : faithful xs)
    (hk : 4 ≤ k) (hq : 2*k < q) (hw : ∀ b ∈ xs, regularWidth q k b)
    (M n spill paired : Nat)
    (width : M = unitCount xs + spill + 2*paired)
    (even : M % 2 = 0)
    (loss : unitCount xs * q + 2*n + spill*(q-8) ≤ M*q + 2*m) :
    2*n ≤ M*q ∧
    (M*q < 2*n + 2*(q-2*k) → spill=0 ∧ pureOrder [] xs ∧
      ∃ a, unitCount xs = a+a ∧ m ≤ a*q) := by
  obtain ⟨base,odd,balanced⟩ := flag_balance xs hf hm (by omega) (Nat.le_of_lt hq) hw
  refine ⟨by omega,fun near => ?_⟩
  have hs : spill ≤ 1 := by
    apply Nat.le_of_not_lt
    intro hn
    have h := Nat.mul_le_mul_right (q-8) (show 2 ≤ spill by omega)
    omega
  have zeroSpill : spill=0 := by
    by_cases h : spill=0
    · exact h
    · have h1 : spill=1 := by omega
      have h2 := odd (by omega)
      rw [h1,Nat.one_mul] at loss
      omega
  exact ⟨zeroSpill,balanced (by omega) (by omega)⟩

/-- Width q, odd number of pieces, h=k+1. No assumptions on the
    independence of the individual block projections are required. -/
theorem odd_dimension (xs : List (Piece m)) (hf : flatOutput xs) (hm : faithful xs)
    (hk : 1 ≤ k) (hq : 2*k ≤ q)
    (hw : ∀ b ∈ xs, b.units = 1 ∧ b.d = q ∧ StrongAt k b)
    (a : Nat) (hn : xs.length = 2*a+1) : m ≤ a*q+k := by
  have hw' (b) (hb : b ∈ xs) : regularWidth q k b := by
    obtain ⟨h₁,h₂,h₃⟩ := hw b hb
    exact ⟨by omega,by rw [h₁,h₂,Nat.one_mul],h₃⟩
  have hlen : unitCount xs = xs.length := by
    suffices ∀ bs : List (Piece m), (∀ b ∈ bs, b.units = 1) → unitCount bs = bs.length from
      this xs (fun b hb => (hw b hb).1)
    intro bs
    induction bs with
    | nil => intro; rfl
    | cons b bs ih =>
      intro h
      have e : unitCount (b::bs) = b.units + unitCount bs := by simp [unitCount]
      rw [e,h b (by simp),ih (fun z hz => h z (by simp [hz])),List.length_cons,Nat.add_comm]
  have h := (flag_balance xs hf hm hk hq hw').2.1 (by omega)
  rw [hlen,hn,Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at h
  omega

end Slice.Block
