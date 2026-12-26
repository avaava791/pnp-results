import Compile
import Essential

/- An off-fiber obstruction. Two real data wires expose every own bit
   at every frozen port value, with the original function unchanged. -/
namespace Guards
open List Cone Cut HalfFamily

def shift : Wire → Wire
  | .message j => .message (j+2)
  | w => w

def changeGate (g : Gate) : Gate := ⟨g.op,shift g.left,shift g.right⟩

theorem read_shift (x m s : Bits) (w : Wire) :
    read x m s (shift w) = read x (m.drop 2) s w := by
  cases w with
  | message j =>
    simp only [shift,Cone.read,getElem?_drop,Nat.add_comm 2 j]
  | _ => rfl

theorem run_shift (x m : Bits) (gs : List Gate) :
    run x m (gs.map changeGate) = run x (m.drop 2) gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [map_cons,run,changeGate,ih,read_shift]

def carry : List Nat → Wire → Wire
  | [], w => w
  | _::vs, w => Compile.lift (carry vs w)

theorem older (x m state : Bits) (b : Bool) (w : Wire) :
    read x m (b :: state) (Compile.lift w) = read x m state w := by
  cases w <;> rfl

theorem keep (s : Compile.State) (x m : Bits) (w : Wire) (vs : List Nat) :
    read x m (run x m (Compile.chain vs s).gates) (carry vs w) =
      read x m (run x m s.gates) w := by
  induction vs with
  | nil => rfl
  | cons i vs ih =>
    rw [Compile.chain,carry]
    simp only [Compile.emit,run,older,ih]

def start (C : Circuit) : Compile.State :=
  ⟨C.gates.map changeGate,.fixed false,[]⟩

def up3 (w : Wire) := Compile.lift (Compile.lift (Compile.lift w))
def up5 (w : Wire) := Compile.lift (Compile.lift (up3 w))

def switch (gs : List Gate) (old alt : Wire) : Circuit :=
  ⟨[⟨Bool.xor,.gate 0,up5 old⟩,
    ⟨Bool.and,.gate 0,.gate 1⟩,
    ⟨Bool.xor,up3 old,up3 alt⟩,
    ⟨Bool.or,.gate 0,.gate 1⟩,
    ⟨Bool.xor,.input 1,.message 1⟩,
    ⟨Bool.xor,.input 0,.message 0⟩] ++ gs, .gate 0⟩

def flag (x m : Bits) :=
  (x[1]?.getD false ^^ m[1]?.getD false) || (x[0]?.getD false ^^ m[0]?.getD false)

theorem switch_value (gs : List Gate) (a b : Wire) (x m : Bits) :
    eval (switch gs a b) x m =
      if flag x m then read x m (run x m gs) b else read x m (run x m gs) a := by
  let st := run x m gs
  let u := x[0]?.getD false ^^ m[0]?.getD false
  let v := x[1]?.getD false ^^ m[1]?.getD false
  let r := flag x m :: v :: u :: st
  let d := read x m r (up3 a) ^^ read x m r (up3 b)
  let y := d && flag x m
  change (y ^^ read x m (y :: d :: r) (up5 a)) = _
  simp only [y,d,r,up5,up3,older,st]
  cases flag x m <;> cases read x m (run x m gs) a <;> cases read x m (run x m gs) b <;> rfl

def guardCircuit (C : Circuit) (vs : List Nat) : Circuit :=
  let s := Compile.chain vs (start C)
  switch s.gates (carry vs (shift C.out)) s.acc

theorem decoder_value (C : Circuit) (vs : List Nat) (x m : Bits) :
    eval (guardCircuit C vs) x m = if flag x m then xorOn x vs else eval C x (m.drop 2) := by
  unfold guardCircuit
  rw [switch_value,keep]
  have a := Compile.chain_value vs (start C) x m
  change read x m (run x m (Compile.chain vs (start C)).gates)
    (Compile.chain vs (start C)).acc = (xorOn x vs ^^ false) at a
  rw [a,Bool.xor_false]
  simp only [start,read_shift,run_shift]
  rfl

theorem decoder_size (C : Circuit) (vs : List Nat) :
    (guardCircuit C vs).gates.length = C.gates.length + vs.length + 6 := by
  have len := (Compile.chain_size vs (start C)).1
  simp only [guardCircuit,switch,length_append,length_cons,length_nil,len]
  simp only [start,length_map]
  omega

variable {V : Type}

def guarded (P : Plan V) (own : V → List Nat) : Plan V :=
  ⟨P.gates, .input 0 :: .input 1 :: P.out, fun i => guardCircuit (P.localD i) (own i)⟩

theorem actual (P : Plan V) (own : V → List Nat) (i : V) (x : Bits) :
    eval ((guarded P own).localD i) x (enc (guarded P own) x) =
    eval (P.localD i) x (enc P x) := by
  change eval (guardCircuit (P.localD i) (own i)) x
    (x[0]?.getD false :: x[1]?.getD false :: enc P x) = _
  rw [decoder_value]
  simp [flag]

theorem cost_eq (P : Plan V) (own : V → List Nat) (ids : List V) :
    cost (guarded P own) ids = cost P ids + (ids.flatMap own).length + 6*ids.length := by
  unfold cost
  induction ids with
  | nil => simp [guarded]
  | cons i ids ih =>
    rw [map_cons,map_cons,sum_cons,sum_cons,flatMap_cons,length_append,length_cons,Nat.mul_add]
    have h : ((guarded P own).localD i).gates.length =
        (P.localD i).gates.length + (own i).length + 6 := decoder_size ..
    omega

theorem mismatch (x m : Bits) (j : Nat) (lt : j < 2)
    (d : x[j]?.getD false ≠ m[j]?.getD false) : flag x m = true := by
  have diff : (x[j]?.getD false ^^ m[j]?.getD false) = true := by
    cases h : x[j]?.getD false <;> cases g : m[j]?.getD false <;> simp_all
  rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl <;> simp [flag,diff]

/-- Each missing own input can be revealed on a pair whose guard is
    false for consistency and hence selects the fallback parity. -/
theorem reveal {P : Plan V} {ids : List V} {own : V → List Nat} {n : Nat}
    (blk : Blocks ids own n) (two : 2 ≤ n) (m : Bits) {i : V} (hi : i ∈ ids)
    {a : Nat} (ha : a ∈ own i) : Reads (guarded P own) n m i a := by
  let j := if a = 0 then 1 else 0
  have lt : j < 2 := by unfold j; split <;> omega
  have ne : a ≠ j := by unfold j; split <;> omega
  let x := replicate n (!(m[j]?.getD false))
  have hx : x ∈ cube n := (cube_mem _ _).mpr (length_replicate ..)
  have eq : x[j]?.getD false = !(m[j]?.getD false) := by
    have u : j < n := by omega
    simp [x,u]
  have d : x[j]?.getD false ≠ m[j]?.getD false := by
    rw [eq]
    cases m[j]?.getD false <;> decide
  have first := mismatch x m j lt d
  have second := mismatch (Cone.flip x a) m j lt (by rw [flip_other _ _ _ ne]; exact d)
  have ha' : a < x.length := by
    rw [(cube_mem _ _).mp hx]
    exact blk.inside i hi a ha
  refine ⟨x,hx,?_⟩
  simp only [guarded,decoder_value,first,second,ite_true,toggle x a _ ha (blk.distinct i hi) ha']
  cases xorOn x (own i) <;> decide

/-- A pair of raw port wires and N+6k extra gates erase all frozen
    omissions simultaneously without changing any actual output. -/
theorem erase {P : Plan V} {ids : List V} {own : V → List Nat} {n : Nat}
    (blk : Blocks ids own n) (two : 2 ≤ n) :
    ∃ Q : Plan V, Q.out.length = P.out.length + 2 ∧
      cost Q ids = cost P ids + (ids.flatMap own).length + 6*ids.length ∧
      (∀ i x, eval (Q.localD i) x (enc Q x) = eval (P.localD i) x (enc P x)) ∧
      (∀ m, ∀ i ∈ ids, lost Q n m own i = []) := by
  refine ⟨guarded P own,rfl,cost_eq ..,actual P own,?_⟩
  intro m i hi
  by_cases e : lost (guarded P own) n m own i = []
  · exact e
  obtain ⟨a,ha⟩ := exists_mem_of_ne_nil _ e
  obtain ⟨o,no⟩ := lost_mem.mp ha
  exact False.elim (no (reveal blk two m hi o))

end Guards
