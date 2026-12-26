import MaskSpec
import Check -- Order the large kernel checks to limit peak memory in parallel builds.

/- A truth-table bridge for four-bit inputs. Each wire is centered by
   its value at 0000. Thus a single mask represents a function and its
   complement, even when negation of an input is not free. This gives
   a necessary condition, which suffices for the lower bounds. -/
namespace MaskBridge
open List HalfFamily MaskSpec Ports

def zero : Bits := [false,false,false,false]

def rows := (range 16).map (fun i => [i.testBit 0,i.testBit 1,i.testBit 2,i.testBit 3])

def pack : List Bits → (Bits → Bool) → Nat
  | [], _ => 0
  | x::xs, f => ((pack xs f) <<< 1) ||| (f x).toNat

theorem at_bit (xs : List Bits) (f : Bits → Bool) (i : Nat) :
    (pack xs f).testBit i = (xs[i]?.map f).getD false := by
  induction xs generalizing i with
  | nil => simp [pack]
  | cons x xs ih =>
    cases i with
    | zero => simp [pack]; cases f x <;> rfl
    | succ i =>
      simp only [pack,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_bool_toNat,
        getElem?_cons_succ,Nat.succ_sub_one,ih]
      simp

def mask (f : Bits → Bool) := pack rows (fun x => f x ^^ f zero)

theorem valid {i : Nat} {x : Bits} (e : rows[i]? = some x) : x ∈ cube 4 := by
  obtain ⟨j,_,rfl⟩ := mem_map.mp (mem_of_getElem? e)
  exact (cube_mem _ _).mpr rfl

theorem congruent {f g : Bits → Bool} (eq : ∀ x ∈ cube 4, f x = g x) :
    mask f = mask g := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [mask,at_bit]
  cases e : rows[i]? with
  | none => rfl
  | some x => simp only [Option.map_some,Option.getD_some,eq _ (valid e),
      eq zero ((cube_mem _ _).mpr rfl)]

theorem constant (b : Bool) : mask (fun _ => b) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [mask,at_bit]
  cases rows[i]? <;> simp

def select (op : Bool → Bool → Bool) (x y : Nat) : Nat :=
  if op true false then
    if op false true then (if op true true then x ||| y else x ^^^ y)
    else (if op true true then x else x ^^^ (x &&& y))
  else
    if op false true then (if op true true then y else y ^^^ (x &&& y))
    else (if op true true then x &&& y else 0)

theorem legal (op : Bool → Bool → Bool) (x y : Nat) : select op x y ∈ codes x y := by
  unfold select
  repeat' first | split | simp [codes]

theorem selected (op : Bool → Bool → Bool) (z : op false false = false) (x y i : Nat) :
    (select op x y).testBit i = op (x.testBit i) (y.testBit i) := by
  cases a : op true false <;> cases b : op false true <;> cases c : op true true <;>
    cases u : x.testBit i <;> cases v : y.testBit i <;>
    simp [select,a,b,c,z,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor,u,v]

theorem gate (op : Bool → Bool → Bool) (f g : Bits → Bool) :
    mask (fun x => op (f x) (g x)) ∈ codes (mask f) (mask g) := by
  let adj := fun a b => op (a ^^ f zero) (b ^^ g zero) ^^ op (f zero) (g zero)
  have z : adj false false = false := by simp [adj]
  have eq : mask (fun x => op (f x) (g x)) = select adj (mask f) (mask g) := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [selected _ z]
    simp only [mask,at_bit]
    cases e : rows[i]? with
    | none => exact z.symm
    | some x =>
      simp [adj]
  rw [eq]
  exact legal _ _ _

theorem input (j : Nat) : mask (fun x => x[j]?.getD false) ∈ raw := by
  by_cases lt : j < 4
  · have e : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases e with rfl|rfl|rfl|rfl <;> decide +kernel
  · have eq : mask (fun x => x[j]?.getD false) = mask (fun _ => false) := by
      apply congruent
      intro x hx
      have n : x.length ≤ j := by rw [(cube_mem _ _).mp hx]; omega
      simp [getElem?_eq_none n]
    rw [eq,constant]
    exact mem_cons_self

theorem truth : mask q = 0x588e := by decide +kernel

def signal (m : Bits → Bits) (gs : List Cone.Gate) (w : Cone.Wire) (x : Bits) :=
  Cone.read x (m x) (Cone.run x (m x) gs) w

def Covers (m : Bits → Bits) (gs : List Cone.Gate) (s : List Nat) :=
  ∀ w, mask (signal m gs w) ∈ s

theorem start {m : Bits → Bits} {s : List Nat} (r : raw ⊆ s)
    (free : ∀ i : Nat, mask (fun x => (m x)[i]?.getD false) ∈ s) : Covers m [] s := by
  intro w
  cases w with
  | input i => exact r (input i)
  | message j => exact free j
  | fixed b => exact r ((constant b).symm ▸ (show 0 ∈ raw from mem_cons_self))
  | gate i =>
    have eq : signal m [] (.gate i) = fun _ => false := rfl
    rw [eq,constant]
    exact r mem_cons_self

theorem update {m : Bits → Bits} {s : List Nat} {gs : List Cone.Gate}
    (c : Covers m gs s) (g : Cone.Gate) :
    ∃ u, step s u ∧ Covers m (g::gs) (u::s) := by
  refine ⟨mask (signal m (g::gs) (.gate 0)),
    ⟨_,c g.left,_,c g.right,gate g.op _ _⟩,?_⟩
  intro w
  by_cases e : w = .gate 0
  · subst w
    exact mem_cons_self
  · have eq : signal m (g::gs) w = signal m gs (Cone.older w) := by
      funext x
      exact Cone.read_older _ _ _ _ _ e
    rw [eq]
    exact mem_cons_of_mem _ (c _)

theorem walk {m : Bits → Bits} {s : List Nat} (init : Covers m [] s)
    (gs : List Cone.Gate) (z k : Nat)
    (done : ∀ t, Covers m gs t → reach t k z) :
    reach s (gs.length + k) z := by
  induction gs generalizing k with
  | nil => rw [length_nil,Nat.zero_add]; exact done s init
  | cons g gs ih =>
    rw [length_cons,Nat.succ_add]
    apply ih (k+1)
    intro t c
    obtain ⟨u,ok,cover⟩ := update c g
    exact ⟨u,ok,done _ cover⟩

theorem pad {z : Nat} {s : List Nat} (mem : z ∈ s) (k : Nat) : reach s k z := by
  induction k generalizing s with
  | zero => exact mem
  | succ k ih =>
    exact ⟨z,⟨z,mem,z,mem,by simp [codes]⟩,ih mem_cons_self⟩

theorem circuit {m : Bits → Bits} {s : List Nat} (init : Covers m [] s)
    (D : Cone.Circuit) {k : Nat} (le : D.gates.length ≤ k) :
    reach s k (mask (fun x => Cone.eval D x (m x))) := by
  have w := walk init D.gates (mask (fun x => Cone.eval D x (m x))) (k-D.gates.length)
    (fun _ c => pad (c D.out) _)
  rwa [Nat.add_sub_of_le le] at w

theorem first (E : Cone.Circuit) {a : Nat} (le : E.gates.length ≤ a) :
    reach raw a (mask (fun x => Cone.eval E x [])) := by
  have init : Covers (fun _ => []) [] raw := by
    apply start (fun _ h => h)
    intro i
    change mask (fun _ => false) ∈ raw
    rw [constant]
    exact mem_cons_self
  exact circuit init E le

theorem second (D : Cone.Circuit) (f : Bits → Bool) {d : Nat} (le : D.gates.length ≤ d) :
    reach (mask f :: raw) d (mask (fun x => Cone.eval D x [f x])) := by
  have init : Covers (fun x => [f x]) [] (mask f :: raw) := by
    apply start (fun _ h => mem_cons_of_mem _ h)
    intro i
    cases i with
    | zero => exact mem_cons_self
    | succ j =>
      change mask (fun _ => false) ∈ mask f :: raw
      rw [constant]
      exact mem_cons_of_mem _ mem_cons_self
  exact circuit init D le

theorem bridge {d a : Nat} (h : One 4 q d a) :
    ∃ u, reach raw a u ∧ reach (u::raw) d 0x588e := by
  obtain ⟨E,D,e,l,ok⟩ := h
  let f := fun x => Cone.eval E x []
  have cap := second D f l
  have eq := congruent (f:=fun x => Cone.eval D x [f x]) (g:=q) ok
  rw [eq,truth] at cap
  exact ⟨_,first E e,cap⟩

end MaskBridge
