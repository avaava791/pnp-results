import MaskShapes
import TwoMask

/- A separation certificate for the three-plus-three case. A Boolean
   classifier on 13 selected bits of a table is checked on both sides.
   Its contents need not be trusted. The first side checks every encoder
   formula, the second every completion of every compatible decoder. -/
namespace NoThree
open List MaskSpec MaskShapes TwoMask

def bits : Nat :=
  (0x00000008000008000000001000000000000000000000000000000000000000000000000000000000002000088000020000000000000000000000000000000000 <<< 0) |||
  (0x0000000000000000004000000000000004a400080000020000400040000000000000000000000000000000800000000000040808010000000080008880000800 <<< 512) |||
  (0x0020100b8000000000000001000000000000000000000000000100090009000000000000000000000000000a00000a0000000000000000000002000a00000000 <<< 1024) |||
  (0x000000000000000000000004000000000088008a20000000008c008c0001000200008889100000000000888800000000008888880000000004ac988fb1090a0a <<< 1536) |||
  (0x00000008000800000000000000000000000000000000000000001008800100000000000000000000000000000000020000000000000000002000000000000000 <<< 2048) |||
  (0x00000008000000020000400000000000000000000000000000000000000000000400980800010000000080000000000000000000000000008000800880080000 <<< 2560) |||
  (0x00000000000000000000000000000000000000000000000001000000000000000000000000000000020002000000020000000000000000000000020000000000 <<< 3072) |||
  (0x00000000000000000400000800010200000000080000000000000008000000000000000000000000000008880000020200000808000000000888088800000000 <<< 3584) |||
  (0x00000000111000000000000010100000000008081101000000000000001000100000000000000000000000000000022004000008000102000000000000000000 <<< 4096) |||
  (0x00000000000000000000000000000040000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000800080 <<< 4608) |||
  (0x00008008100100000000000000010000000000000000000004041009110900030000000000000000000000000000020200000000000000000004080800030202 <<< 5120) |||
  (0x00000000000000000000000000040000000000080000000000000008000400040000100880010000000000000000000800000008000000000088808980090008 <<< 5632) |||
  (0x04ac988bb1190a02000000001010100000000000110000000000000890010000000400080100020000000008a000220000000000000000000000000020000000 <<< 6144) |||
  (0x000000000000000000000000400000000000000aa000000000000000c000400000000009900000000000000080000000000000008000000000a09008b0088800 <<< 6656) |||
  (0x008800882000020000000008010103000000000000000000000000000100000000000000000000000420080a23000a0200000000000000000000000000000200 <<< 7168) |||
  (0x00000000000000000000000000000400002000088000020000000008800000000000000000000000000000000000080000000008800000000088008a88000a00 <<< 7680)

def bad (u : Nat) := bits.testBit (((u >>> 2) &&& 4095) ||| ((u >>> 15) <<< 12))
def rawOK (u : Nat) : Bool := decide (u < 65536) && !(bad u)

/-- Enumerate n-bit errors in rows where the symbolic entries agree. -/
def subs : Nat → Nat → List Nat
  | 0,_ => [0]
  | n+1,m =>
    let l := subs n (m >>> 1)
    if m.testBit 0 then l.map (fun x => 2*x)
    else l.flatMap fun x => [2*x,2*x+1]

def pass3 (p : Pair) : Bool :=
  ((p.1 ^^^ 0x588e) &&& (p.2 ^^^ 0x588e) != 0) ||
    (subs 16 (p.1 ^^^ p.2)).all (fun v => bad ((p.1 ^^^ 0x588e) ^^^ v))

variable {A : Type}
def cross (op : A → A → List A) (s t : List A) :=
  s.flatMap fun x => t.flatMap (op x)
def test (op : A → A → List A) (s t : List A) (p : A → Bool) :=
  s.all fun x => t.all fun y => (op x y).all p
def check [BEq A] (op : A → A → List A) (s : List A) (p : A → Bool) :=
  let t := (cross op s s).eraseDups
  test op s (cross op s t) p && test op t t p

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem bank_checked : check codes raw rawOK = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem tail_checked : check choices base pass3 = true := by decide +kernel

theorem sub_mem {n v m : Nat} (b : v < 2^n) (h : v &&& m = 0) :
    v ∈ subs n m := by
  induction n generalizing v m with
  | zero =>
    have : v = 0 := by rw [Nat.pow_zero] at b; omega
    simp [this,subs]
  | succ n ih =>
    have small : v >>> 1 < 2^n := by
      rw [Nat.shiftRight_eq_div_pow,Nat.pow_one,Nat.div_lt_iff_lt_mul (by decide)]
      rw [Nat.pow_succ] at b
      exact b
    have hm : (v >>> 1) &&& (m >>> 1) = 0 := by
      rw [← Nat.shiftRight_and_distrib,h,Nat.zero_shiftRight]
    have belongs := ih small hm
    have eq : v >>> 1 = v/2 := by rw [Nat.shiftRight_eq_div_pow,Nat.pow_one]
    rw [subs]
    split
    · rename_i one
      have both := congrArg (fun a : Nat => a.testBit 0) h
      change (v &&& m).testBit 0 = Nat.testBit 0 0 at both
      rw [Nat.testBit_and,one,Bool.and_true,Nat.testBit_zero] at both
      have nv : v%2 ≠ 1 := of_decide_eq_false both
      exact mem_map.mpr ⟨_,belongs,by omega⟩
    · exact mem_flatMap.mpr ⟨_,belongs,by simp only [mem_cons,not_mem_nil,or_false]; omega⟩

theorem force {u : Nat} (b : u < 65536) {p : Pair} (ok : pass3 p = true)
    (e : select u p = 0x588e) : bad u = true := by
  have all : (subs 16 (p.1 ^^^ p.2)).all (fun v => bad ((p.1 ^^^ 0x588e) ^^^ v)) = true :=
    by simpa [pass3,compatible e] using ok
  let m := p.1 ^^^ p.2
  let v := u ^^^ (m &&& u)
  have small : v < 2^16 := Nat.xor_lt_two_pow b (Nat.lt_of_le_of_lt Nat.and_le_right b)
  have h : v &&& m = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [v,Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit]
    cases u.testBit i <;> cases m.testBit i <;> rfl
  have hh := List.all_eq_true.mp all v (sub_mem small h)
  have eq : (p.1 ^^^ 0x588e) ^^^ v = u := by
    rw [← e,select]
    change (p.1 ^^^ (p.1 ^^^ (m &&& u))) ^^^ (u ^^^ (m &&& u)) = u
    rw [← Nat.xor_assoc p.1 p.1,Nat.xor_self,Nat.zero_xor,Nat.xor_comm u,
      ← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
  change bad ((p.1 ^^^ 0x588e) ^^^ v) = true at hh
  rwa [eq] at hh

def covers (f : A → Nat) (s : List A) (P : Nat → Prop) : Prop :=
  ∀ t, P t → ∃ x ∈ s, f x = t

theorem extend {f : A → Nat} {op : A → A → List A}
    (hom : ∀ x y, (op x y).map f = codes (f x) (f y))
    {s t : List A} {P Q : Nat → Prop} (l : covers f s P) (r : covers f t Q) :
    covers f (cross op s t) (comb P Q) := by
  rintro z ⟨a,ha,b,hb,c⟩
  obtain ⟨x,hx,rfl⟩ := l a ha
  obtain ⟨y,hy,rfl⟩ := r b hb
  rw [← hom] at c
  obtain ⟨u,hu,e⟩ := mem_map.mp c
  exact ⟨u,mem_flatMap.mpr ⟨x,hx,mem_flatMap.mpr ⟨y,hy,hu⟩⟩,e⟩

theorem cross_ok {op : A → A → List A} {s t : List A} {p : A → Bool}
    (ok : test op s t p = true) {x : A} (hx : x ∈ cross op s t) : p x = true := by
  obtain ⟨a,ha,h⟩ := mem_flatMap.mp hx
  obtain ⟨b,hb,mem⟩ := mem_flatMap.mp h
  exact all_eq_true.mp (all_eq_true.mp (all_eq_true.mp ok a ha) b hb) x mem

theorem tested [BEq A] [LawfulBEq A] {f : A → Nat} {op : A → A → List A}
    (hom : ∀ x y, (op x y).map f = codes (f x) (f y))
    {s : List A} {p : A → Bool} (ok : check op s p = true)
    {z : Nat} (h : f3 (s.map f) z) : ∃ x, f x = z ∧ p x = true := by
  let t := (cross op s s).eraseDups
  have c0 : covers f s (f0 (s.map f)) := fun _ m => mem_map.mp m
  have c1 : covers f t (f1 (s.map f)) := by
    intro v hv
    obtain ⟨x,m,e⟩ := extend hom c0 c0 v hv
    exact ⟨x,mem_eraseDups.mpr m,e⟩
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
  rcases h with h|h
  · obtain ⟨x,hx,e⟩ := extend hom c0 (extend hom c0 c1) z h
    exact ⟨x,e,cross_ok left hx⟩
  · obtain ⟨x,hx,e⟩ := extend hom c1 c1 z h
    exact ⟨x,e,cross_ok right hx⟩

/-- A shared table formed using three gates cannot yield q in three more. -/
theorem no33 : ¬ Ports.One 4 MaskSpec.q 3 3 := by
  intro h
  obtain ⟨u,l,r⟩ := MaskBridge.bridge h
  have left : f3 (raw.map id) u := by rw [map_id]; exact three l
  obtain ⟨x,e,ok⟩ := tested (f:=id) (fun a b => map_id (codes a b)) bank_checked left
  change x = u at e
  subst x
  have data : u < 65536 ∧ bad u = false := by simpa [rawOK] using ok
  have right : f3 (base.map (select u)) 0x588e := by rw [inputs data.1]; exact three r
  obtain ⟨p,eq,hp⟩ := tested (synced u) tail_checked right
  have contradiction := force data.1 hp eq
  rw [data.2] at contradiction
  contradiction

end NoThree
