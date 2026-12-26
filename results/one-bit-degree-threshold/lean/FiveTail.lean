import NoThree
import MaskSets

/- Every two-gate signal on five inputs omits at least two coordinates.
   For a prospective decoder, rows where its first (respectively second)
   column is wrong force the shared bit to one (respectively zero).
   After projecting away any two coordinates the two sets of rows meet.
   Thus even an arbitrary function of three coordinates cannot serve. -/
namespace FiveTail
open List MaskSpec MaskShapes MaskSets TwoMask NoThree

def base5 : List Pair :=
  (0,0xffffffff) :: s0.map (fun x => (x,x))

/-- Each coordinate pairs rows by stride, retaining the lower row. -/
abbrev Axis := Nat × Nat

def cuts : List (Axis × Axis) :=
  let x : Axis := (1,0x55555555)
  let y : Axis := (2,0x33333333)
  let z : Axis := (4,0x0f0f0f0f)
  let w : Axis := (8,0x00ff00ff)
  let u : Axis := (16,0x0000ffff)
  [(x,y),(x,z),(x,w),(x,u),(y,z),(y,w),(y,u),(z,w),(z,u),(w,u)]

def misses (e : Nat) (a : Axis) := (e >>> a.1) &&& a.2 == e &&& a.2

def project (x : Nat) (a : Axis) : Nat := (x ||| (x >>> a.1)) &&& a.2

theorem project_and {e : Nat} {a : Axis} (h : misses e a = true) (x : Nat) :
    project (x &&& e) a = project x a &&& e := by
  unfold misses at h
  apply Nat.eq_of_testBit_eq
  intro i
  have t := congrArg (fun n : Nat => n.testBit i) (eq_of_beq h)
  simp only [project,Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftRight] at t ⊢
  cases m : a.2.testBit i with
  | false => simp
  | true =>
    simp only [m,Bool.and_true] at t
    rw [t]
    cases e.testBit i <;> simp

def drop (x : Nat) (c : Axis × Axis) := project (project x c.1) c.2

theorem drop_and {e : Nat} {c : Axis × Axis}
    (h : misses e c.1 = true) (g : misses e c.2 = true) (x : Nat) :
    drop (x &&& e) c = drop x c &&& e := by
  rw [drop,project_and h,project_and g,drop]

def reject (p : Pair) : Bool :=
  let x := p.1 ^^^ 0x08087f88
  let y := p.2 ^^^ 0x08087f88
  (x &&& y != 0) || cuts.all (fun c => drop x c &&& drop y c != 0)

set_option maxRecDepth 8000 in
theorem small : (s2.all fun e => (0xffffffff &&& e == e) &&
    cuts.any (fun c => misses e c.1 && misses e c.2)) = true := by
  decide +kernel

theorem forced {e : Nat} {p : Pair} (v : select e p = 0x08087f88) :
    (p.1 ^^^ 0x08087f88) &&& e = p.1 ^^^ 0x08087f88 ∧
    (p.2 ^^^ 0x08087f88) &&& e = 0 := by
  rw [← v]
  constructor <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    simp only [Nat.testBit_and,Nat.testBit_xor,bit] <;>
    cases e.testBit i <;> simp

theorem conflict {x y e : Nat} (hx : x &&& e = x) (hy : y &&& e = 0) :
    x &&& y = 0 := by
  rw [← hx,Nat.and_assoc,Nat.and_comm e y,hy,Nat.and_zero]

theorem excluded {e : Nat} {c : Axis × Axis} {p : Pair}
    (hc : c ∈ cuts) (a : misses e c.1 = true) (b : misses e c.2 = true)
    (u : reject p = true) (v : select e p = 0x08087f88) : False := by
  obtain ⟨l,r⟩ := forced v
  let x := p.1 ^^^ 0x08087f88
  let y := p.2 ^^^ 0x08087f88
  have h : drop x c &&& e = drop x c := by rw [← drop_and a b,l]
  have k : drop y c &&& e = 0 := by rw [← drop_and a b,r]; simp [drop,project]
  have p' : (cuts.all (fun i => drop x i &&& drop y i != 0)) = true := by
    simpa [reject,conflict l r] using u
  have t := all_eq_true.mp p' c hc
  simp [conflict h k] at t

private def first := (cross choices base5 base5).eraseDups
private def second := cross choices base5 first

private theorem join {x : Pair} {xs : List Pair}
    (l : test choices [x] second reject = true)
    (r : test choices xs second reject = true) :
    test choices (x::xs) second reject = true := by
  simp only [test,all_cons,all_nil,Bool.and_true] at l
  simp only [test,all_cons,l,Bool.true_and]
  exact r

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 20000000

private theorem p0 : test choices [(0,0xffffffff)] second reject = true := by decide +kernel
private theorem p1 : test choices [(0,0)] second reject = true := by decide +kernel
private theorem p2 : test choices [(0xaaaaaaaa,0xaaaaaaaa)] second reject = true := by decide +kernel
private theorem p3 : test choices [(0xcccccccc,0xcccccccc)] second reject = true := by decide +kernel
private theorem p4 : test choices [(0xf0f0f0f0,0xf0f0f0f0)] second reject = true := by decide +kernel
private theorem p5 : test choices [(0xff00ff00,0xff00ff00)] second reject = true := by decide +kernel
private theorem p6 : test choices [(0xffff0000,0xffff0000)] second reject = true := by decide +kernel
private theorem ql : test choices (first.take 41) first reject = true := by decide +kernel
private theorem qr : test choices (first.drop 41) first reject = true := by decide +kernel

private theorem q1 : test choices first first reject = true := by
  have l := ql
  have r := qr
  simp only [test,all_eq_true] at l r ⊢
  intro x hx
  rw [← take_append_drop 41 first] at hx
  rcases mem_append.mp hx with m|m
  · exact l x m
  · exact r x m

set_option maxHeartbeats 300000
set_option maxRecDepth 3000

private theorem assemble {A : Type} [BEq A] (op : A → A → List A)
    (s : List A) (p : A → Bool) (l : test op s (cross op s (cross op s s).eraseDups) p = true)
    (r : test op (cross op s s).eraseDups (cross op s s).eraseDups p = true) :
    check op s p = true :=
  Bool.and_eq_true_iff.mpr ⟨l,r⟩

theorem checked5 : check choices base5 reject = true := by
  have l := join p0 (join p1 (join p2 (join p3 (join p4 (join p5 (join (xs:=[]) p6 rfl))))))
  exact assemble choices base5 reject l q1

theorem no23_of_misses {e : Nat} (plain : 0xffffffff &&& e = e)
    (omitted : (cuts.any fun c => misses e c.1 && misses e c.2) = true)
    (t : MaskSpec.reach (e::MaskSets.s0) 3 0x08087f88) : False := by
  obtain ⟨c,hc,z⟩ := any_eq_true.mp omitted
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp z
  have inp : base5.map (select e) = e::s0 := initial _ _ _ plain
  have f : f3 (base5.map (select e)) 0x08087f88 := by rw [inp]; exact three t
  obtain ⟨p,eq,ok⟩ := tested (synced e) checked5 f
  exact excluded hc a b ok eq

theorem no23 {e : Nat} (h : e ∈ MaskSets.s2)
    (t : MaskSpec.reach (e::MaskSets.s0) 3 0x08087f88) : False := by
  obtain ⟨plain,omitted⟩ := Bool.and_eq_true_iff.mp (all_eq_true.mp small e h)
  exact no23_of_misses (eq_of_beq plain) omitted t

end FiveTail
