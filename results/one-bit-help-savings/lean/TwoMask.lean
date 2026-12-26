import MaskBridge

/- Symbolic two-gate decoder. Each wire is a pair of 16-bit tables,
   one for each value of the common port. On every row the selected
   entry must equal the target. A short finite calculation then forces
   the two entries to differ on all rows. -/
namespace TwoMask
open List MaskSpec

def simple : List Nat :=
  [0x0000,0x00aa,0x00cc,0x00f0,0x0a0a,0x0c0c,0x0f00,0x0ff0,0x2222,
   0x3030,0x3300,0x33cc,0x3c3c,0x4444,0x5050,0x5500,0x55aa,0x5a5a,
   0x6666,0x8888,0xa0a0,0xaa00,0xaaaa,0xc0c0,0xcc00,0xcccc,0xeeee,
   0xf000,0xf0f0,0xfafa,0xfcfc,0xff00,0xffaa,0xffcc,0xfff0]

abbrev Pair := Nat × Nat
def base : List Pair :=
  (0,0xffff) :: raw.map (fun x => (x,x))

def select (u : Nat) (p : Pair) : Nat := p.1 ^^^ ((p.1 ^^^ p.2) &&& u)

theorem low {u : Nat} (b : u < 65536) : 0xffff &&& u = u := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,show 0xffff = 2^16-1 by decide,Nat.testBit_two_pow_sub_one]
  by_cases h : i < 16
  · simp [h]
  · have ub : u < 2^i := Nat.lt_of_lt_of_le (show u < 2^16 from b)
      (Nat.pow_le_pow_right (by decide) (by omega))
    simp [Nat.testBit_lt_two_pow ub]

theorem initial (u m : Nat) (s : List Nat) (b : m &&& u = u) :
    ((0,m)::s.map (fun x => (x,x))).map (select u) = u::s := by
  rw [map_cons,map_map]
  have eq : select u ∘ (fun x => (x,x)) = id := by
    funext x
    simp [select]
  have e : select u (0,m) = u := by
    change 0 ^^^ ((0 ^^^ m) &&& u) = u
    rw [Nat.zero_xor,Nat.zero_xor,b]
  rw [e,eq,map_id]

theorem inputs {u : Nat} (b : u < 65536) : base.map (select u) = u::raw :=
  initial _ _ _ (low b)

theorem bit (u i : Nat) (p : Pair) :
    (select u p).testBit i = if u.testBit i then p.2.testBit i else p.1.testBit i := by
  rw [select,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_xor]
  cases u.testBit i <;> simp

def both (op : Nat → Nat → Nat) (x y : Pair) : Pair := (op x.1 y.1,op x.2 y.2)

theorem sel_op (op : Nat → Nat → Nat) (f : Bool → Bool → Bool)
    (agree : ∀ a b i, (op a b).testBit i = f (a.testBit i) (b.testBit i))
    (u : Nat) (x y : Pair) :
    select u (both op x y) = op (select u x) (select u y) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [bit,both,agree]
  cases u.testBit i <;> rfl

def choices (x y : Pair) : List Pair :=
  [(0,0),x,y,both Nat.land x y,both Nat.lor x y,both Nat.xor x y,
   both Nat.xor x (both Nat.land x y),both Nat.xor y (both Nat.land x y)]

theorem synced (u : Nat) (x y : Pair) :
    (choices x y).map (select u) = codes (select u x) (select u y) := by
  have a := sel_op Nat.land Bool.and Nat.testBit_and u
  have b := sel_op Nat.lor Bool.or Nat.testBit_or u
  have c := sel_op Nat.xor Bool.xor Nat.testBit_xor u
  have e : select u (0,0) = 0 := by simp [select]
  simp only [choices,map_cons,map_nil,e,a,b,c,codes]
  rfl

def expand (s : List Pair) := s.flatMap fun x => s.flatMap fun y => choices x y

theorem lift {u t : Nat} {s : List Pair} (d : step (s.map (select u)) t) :
    ∃ p ∈ expand s, select u p = t := by
  obtain ⟨a,ha,b,hb,h⟩ := d
  obtain ⟨x,hx,rfl⟩ := mem_map.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_map.mp hb
  rw [← synced] at h
  obtain ⟨p,hp,e⟩ := mem_map.mp h
  exact ⟨p,mem_flatMap.mpr ⟨x,hx,mem_flatMap.mpr ⟨y,hy,hp⟩⟩,e⟩

def pass (p : Pair) : Bool :=
  ((p.1 ^^^ 0x588e) &&& (p.2 ^^^ 0x588e) != 0) ||
    ((p.1 ^^^ p.2 == 0xffff) && simple.contains p.1)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem checked :
    ((expand base).all fun p => (expand (p::base)).all pass) = true := by
  decide +kernel



theorem compatible {u : Nat} {p : Pair} (e : select u p = 0x588e) :
    (p.1 ^^^ 0x588e) &&& (p.2 ^^^ 0x588e) = 0 := by
  rw [← e]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_xor,bit]
  cases u.testBit i <;> simp

theorem extract {u : Nat} (b : u < 65536) {p : Pair} (ok : pass p = true)
    (e : select u p = 0x588e) : u ^^^ 0x588e ∈ simple := by
  have data : p.1 ^^^ p.2 = 0xffff ∧ p.1 ∈ simple := by
    simpa [pass,compatible e] using ok
  rw [← e,select,data.1,low b,Nat.xor_comm p.1 u,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
  exact data.2

theorem last {s : List Nat} {q : Nat} (r : reach s 1 q) : step s q := by
  obtain ⟨x,ok,mem⟩ := r
  rcases mem_cons.mp mem with rfl|h
  · exact ok
  · exact ⟨q,h,q,h,by simp [codes]⟩

theorem reduce_any {u : Nat} (b : u < 65536)
    (d : reach (u::raw) 2 0x588e) : u ^^^ 0x588e ∈ simple := by
  rw [← inputs b] at d
  obtain ⟨a,st,r⟩ := d
  obtain ⟨p,hp,rfl⟩ := lift st
  have ls : step ((p::base).map (select u)) 0x588e := last r
  obtain ⟨q,hq,e⟩ := lift ls
  exact extract b (all_eq_true.mp (all_eq_true.mp checked p hp) q hq) e

/-- Exported also with the common zero-preserving code convention. -/
theorem reduce {u : Nat} (b : u < 65536) (_z : u.testBit 0 = false)
    (d : reach (u::raw) 2 0x588e) : u ^^^ 0x588e ∈ simple :=
  reduce_any b d

theorem span :
    (raw.all fun x => raw.all fun y => (codes x y).all fun t => simple.contains t) = true ∧
    (simple.all fun t => raw.any fun x => raw.any fun y => (codes x y).contains t) = true ∧
    simple.Nodup ∧ simple.length = 35 := by decide +kernel

end TwoMask
