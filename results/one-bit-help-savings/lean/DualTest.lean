import DecodeTwo
import NoThree

/- Each of the 63 compatible two-gate decoders specifies a mask and
   prescribed bits for the encoder. Verify the entire covering relation. -/
namespace DualTest
open List DecodeTwo MaskSpec MaskSets MaskShapes TwoMask

def sign : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffccffccffffffffffaaffaaffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffccffccffaaffaaccccffffaaaaffff0f0fffff
def dest : Nat := 0xf7f78088f7f78f78f7f7b344f7f7d522f7f77f88f7f88078f7c48044f7c48044f7a28022f7a28022f7088088f7087f88f4f48374f2f28572f8f88f78f8f87f88f8088f88e6e69166c4c4b344c4c47f88c408b388c8c8bf48a2a2d522a2a27f88a208d588a8a8df288080f7006e6e19ee525225d25da22a225d5dd5225d5d7f885d082a8858582fd84c4c3bcc343443b43bc44c443b3bb3443b3b7f883b084c8838384fb82a2a5daa07f8707807078f7807077f8807087088040473840202758208f7808808f77f8808f87f7808c47f4408a27f220808808808088f780808b3440808d52208087f8808087f8808087f8808087f8808087f8808087f88

def port : List Pair := (0,4294967295) :: s0.map (fun x => (x,x))

def fitsAt (p : Pair) : Bool :=
  ((p.1 ^^^ 0x08087f88) &&& (p.2 ^^^ 0x08087f88) != 0) ||
  (range 63).any fun i =>
    lane sign i == (p.1 ^^^ p.2) && lane dest i == (p.1 ^^^ 0x08087f88)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 7000000 in
theorem checked :
    NoThree.test choices port (expand port).eraseDups fitsAt = true := by
  decide +kernel

theorem lift2 {a : Nat} (lt : a < 2^32)
    (t : reach (a::s0) 2 0x08087f88) :
    ∃ p, select a p = 0x08087f88 ∧ fitsAt p = true := by
  have inp : port.map (select a) = a::s0 := by
    apply initial
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and,show 4294967295 = 2^32-1 by decide,Nat.testBit_two_pow_sub_one]
    by_cases h : i < 32
    · simp [h]
    · simp [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le lt (Nat.pow_le_pow_right
        (by decide) (show 32 ≤ i by omega)))]
  rw [← inp] at t
  have r := two t
  have l : NoThree.covers (select a) port (f0 (port.map (select a))) := fun _ m => mem_map.mp m
  have v : NoThree.covers (select a) (expand port).eraseDups (f1 (port.map (select a))) := by
    intro x hx
    obtain ⟨p,m,e⟩ := lift (s:=port) (u:=a) hx
    exact ⟨p,mem_eraseDups.mpr m,e⟩
  obtain ⟨p,m,e⟩ := NoThree.extend (synced a) l v _ r
  exact ⟨p,e,NoThree.cross_ok checked m⟩

def ok (t : Nat) := decide (t < 4294967296) && fold32 (((tile t) &&& sign) ^^^ dest)

def block (u v : Nat) : Bool :=
  let c := u &&& v
  ok c && ok (u ||| v) && ok (u ^^^ v) && ok (u ^^^ c) &&
  ok (v ^^^ c) && ok u && ok v && ok 0

def test (xs ys : List Nat) : Bool := xs.all (fun x => ys.all (block x))

theorem tested {S T : List Nat} {a : Nat} (h : test S T = true)
    (b : comb (f0 S) (f0 T) a) : ok a = true := by
  obtain ⟨x,hx,y,hy,c⟩ := b
  have r := all_eq_true.mp (all_eq_true.mp h _ hx) _ hy
  simp only [block,Bool.and_eq_true] at r
  simp only [codes,mem_cons,not_mem_nil,or_false] at c
  obtain ⟨⟨⟨⟨⟨⟨⟨z1,z2⟩,z3⟩,z4⟩,z5⟩,z6⟩,z7⟩,z8⟩ := r
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact z8
  · exact z6
  · exact z7
  · exact z1
  · exact z2
  · exact z3
  · exact z4
  · exact z5

theorem impossible {u : Nat} (w : ok u = true)
    (t : reach (u::s0) 2 0x08087f88) : False := by
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at w
  obtain ⟨p,e,h⟩ := lift2 w.1 t
  have m : (p.1 ^^^ 0x08087f88) &&& (p.2 ^^^ 0x08087f88) = 0 := by
    rw [← e]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_xor,bit]
    cases u.testBit i <;> simp
  simp only [fitsAt,m,bne_self_eq_false,Bool.false_or,any_eq_true,mem_range,
    Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨i,hi,hx,hy⟩ := h
  apply different w.2 hi
  rw [lxor,land,tile_lane w.1 hi,hx,hy,← e,select,Nat.and_comm u,
    ← Nat.xor_assoc p.1,Nat.xor_self,Nat.zero_xor,Nat.xor_self]

end DualTest
