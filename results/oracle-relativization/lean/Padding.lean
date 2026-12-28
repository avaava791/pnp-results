import Machine

namespace Clocked.Pad
open Rel

-- Query length is bounded by the initial buffer length plus elapsed time.
def safe (n : Nat) : Action → Prop
  | .stop _ => True
  | .next z => z.query.length ≤ n+1
  | .ask q y z => q.length ≤ n ∧ y.query.length = 0 ∧ z.query.length = 0

theorem stepSafe (t : Table) (s : State) : safe s.query.length (step t s) := by
  unfold step execOp
  dsimp only
  split <;> simp [safe]

open Classical in
theorem lengthBound (t : Table) (a : Oracle) (n : Nat) (s : State) :
    ∀ q ∈ (run t a n s).2, q.length < s.query.length + n := by
  induction n generalizing s with
  | zero => simp [run]
  | succ n ih =>
    have h := stepSafe t s
    rw [run]
    cases e : step t s with
    | stop r => simp
    | next z =>
      rw [e] at h
      change z.query.length ≤ s.query.length+1 at h
      intro q hq
      have := ih z q hq
      omega
    | ask q y z =>
      rw [e] at h
      simp only [safe] at h
      intro v hv
      rcases List.mem_cons.mp hv with rfl|hv
      · omega
      · have := ih (if a q then y else z) v hv
        split at this <;> omega

-- Pascal recursion for the number of padding bits.
def count (b : Nat) : Nat → Nat → Nat
  | 0, _ => b
  | _+1, 0 => 0
  | k+1, n+1 => count b k n + count b (k+1) n

def fac : Nat → Nat
  | 0 => 1
  | k+1 => fac k * (k+1)

theorem pascal (b k n : Nat) :
    (k+1)*count b (k+1) (n+1) = (n+1)*count b k n := by
  induction n generalizing k with
  | zero => cases k <;> simp [count]
  | succ n ih =>
    rw [count,Nat.mul_add,ih]
    cases k with
    | zero => simp only [count,Nat.succ_mul,Nat.zero_mul]; omega
    | succ k =>
      rw [Nat.succ_mul (k+1), ih k, Nat.succ_mul (n+1)]
      rw [count,Nat.mul_add]
      omega

theorem lower (b k n : Nat) :
    b * n^k ≤ fac k * count b k (n+k) := by
  induction k with
  | zero => simp [fac,count]
  | succ k ih =>
    rw [fac,Nat.mul_assoc, Nat.add_succ n k,pascal,Nat.pow_succ,← Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_right n ih)
    rw [Nat.mul_assoc,Nat.mul_comm (count b k (n+k))]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))

theorem enough (d n : Nat) : n^d ≤ count (fac d) d (n+d) := by
  have pos : 0 < fac d := by
    induction d with
    | zero => decide
    | succ d ih => exact Nat.mul_pos ih (by omega)
  exact Nat.le_of_mul_le_mul_left (lower (fac d) d n) pos

inductive PC where
  | tag (i : Nat)
  | copy | bit | move
  | prep (k : Nat)
  | home
  | enter (k : Nat)
  | rewind (k : Nat)
  | ret (k : Nat)
  | emit (m : Nat)
  | yes | no
  deriving DecidableEq

open PC
def labels (i d : Nat) : List PC :=
  [tag i,copy,bit,move,home,yes,no] ++
  (List.range (i+1)).map tag ++ (List.range (d+3)).map prep ++
  (List.range (d+1)).map enter ++ (List.range (d+1)).map rewind ++
  (List.range (d+1)).map ret ++ (List.range (fac d+1)).map emit

abbrev Cmd := Nat × PC × PC
def go (o : Nat) (p : PC) : Cmd := (o,p,p)
def ins (d : Nat) : PC → Option Bool → Cmd
  | tag 0, _ => go 10 copy
  | tag (i+1), _ => go 11 (tag i)
  | copy, none => go 10 (prep (d+2))
  | copy, some _ => go 11 bit
  | bit, some true => go 11 move
  | bit, _ => go 10 move
  | move, _ => go 5 copy
  | prep (k+1), _ => go 5 (prep k)
  | prep 0, _ => go 7 home
  | home, none => go 4 (enter d)
  | home, _ => go 8 home
  | enter 0, _ => go 12 (emit (fac d))
  | enter (k+1), none => go 7 (rewind (k+1))
  | enter (k+1), some _ => go 6 (enter k)
  | rewind k, some false => go 8 (rewind k)
  | rewind k, _ => go 12 (ret k)
  | ret k, _ => if k = d then (2,yes,no) else go 5 (enter (k+1))
  | emit 0, none => go 7 (ret 0)
  | emit 0, _ => go 8 (ret 0)
  | emit (m+1), _ => go 11 (emit m)
  | yes, _ => go 1 yes
  | no, _ => go 0 no

-- Assemble a finite list of labels to ordinary Machine.lean table entries.
def idx (p : PC) : List PC → Nat
  | [] => 0
  | x::xs => if p = x then 0 else idx p xs + 1

def row (l : List PC) (c : Cmd) : Table := [c.1,idx c.2.1 l,idx c.2.2 l]
def assemble (d : Nat) (l : List PC) : List PC → Table
  | [] => []
  | p::ps => row l (ins d p none) ++ row l (ins d p (some false)) ++
      row l (ins d p (some true)) ++ assemble d l ps

def st (l : List PC) (p : PC) (u v : Tape) (q : Word) : State := ⟨idx p l,u,v,q,[]⟩
def act (l : List PC) (s : State) (c : Cmd) :=
  execOp s c.1 (idx c.2.1 l) (idx c.2.2 l)

theorem assembly (l : List PC) (d : Nat) (ps : List PC) (p : PC) (h : p ∈ ps)
    (u v : Tape) (q : Word) :
    step (assemble d l ps) (st ps p u v q) =
    act l (st ps p u v q) (ins d p (v.headD none)) := by
  induction ps with
  | nil => simp at h
  | cons z zs ih =>
    by_cases eq : p = z
    · subst z
      unfold step st
      simp only [idx,if_true]
      cases v.headD none with
      | none => rfl
      | some b => cases b <;> rfl
    · have sub : p ∈ zs := (List.mem_cons.mp h).resolve_left eq
      specialize ih sub
      -- Target addresses do not depend on the current PC.
      unfold step st at *
      simp only [idx,if_neg eq,assemble,row,List.cons_append,List.nil_append,
        Nat.mul_succ,Nat.mul_add,Nat.mul_one] at *
      simp only [Nat.add_right_comm _ 3, Nat.add_right_comm _ 9] at *
      exact ih

inductive Path (t : Table) : Nat → State → State → Prop where
  | idle (s) : Path t 0 s s
  | single {s z} : step t s = .next z → Path t 1 s z
  | join {n m s u z} : Path t n s u → Path t m u z → Path t (n+m) s z

theorem consume {t n s z} (h : Path t n s z) (a : Oracle) (fuel : Nat) :
    run t a (n+fuel) s = run t a fuel z := by
  induction h generalizing fuel with
  | idle => simp
  | single e => rw [Nat.add_comm,run,e]
  | join _ _ ih jh => rw [Nat.add_assoc,ih,jh]

def table (i d : Nat) := assemble d (labels i d) (labels i d)
def cells (n : Nat) (v : Tape) := List.replicate n (some false) ++ v
def ones (n : Nat) (q : Word) := List.replicate n true ++ q

theorem cats {α : Type} (x : α) (m n : Nat) (v : List α) :
    List.replicate m x ++ (List.replicate n x ++ v) = List.replicate (m+n) x ++ v := by
  induction m with
  | zero => simp
  | succ m ih => simp [Nat.succ_add,List.replicate_succ,ih]

theorem cellsJoin (m n : Nat) (v : Tape) : cells m (cells n v) = cells (m+n) v :=
  cats _ _ _ _

theorem onesJoin (m n : Nat) (v : Word) : ones m (ones n v) = ones (m+n) v :=
  cats _ _ _ _

theorem cellsNext (n : Nat) (v : Tape) : cells n (some false :: v) = cells (n+1) v :=
  cellsJoin n 1 v

theorem onesNext (n : Nat) (v : Word) : ones n (true :: v) = ones (n+1) v :=
  onesJoin n 1 v

section
variable (i d : Nat)
local notation "S" => st (labels i d)
local notation "R" => Path (table i d)

theorem tick {p u v q z} (h : p ∈ labels i d)
    (e : act (labels i d) (S p u v q) (ins d p (v.headD none)) = .next z) :
    R 1 (S p u v q) z :=
  .single ((assembly _ _ _ _ h _ _ _).trans e)

theorem emitting (m : Nat) (hm : m ≤ fac d) (n : Nat) (l : Tape)
    (a : Option Bool) (q : Word) :
    R (m+1) (S (emit m) (a::l) (cells n [none]) q)
      (S (ret 0) l (a :: cells n [none]) (ones m q)) := by
  induction m generalizing q with
  | zero =>
    apply tick
    · simp [labels]
    · cases n <;> rfl
  | succ m ih =>
    have h : R 1 (S (emit (m+1)) (a::l) (cells n [none]) q)
        (S (emit m) (a::l) (cells n [none]) (true::q)) := by
      apply tick
      · simp [labels]; omega
      · rfl
    have z := h.join (ih (by omega) (true::q))
    rw [onesNext,Nat.add_comm 1] at z
    exact z

theorem backwards (k : Nat) (hk : k ≤ d) (p : Nat) (l v : Tape)
    (a : Option Bool) (ha : a ≠ some false) (q : Word) :
    R (p+1) (S (rewind k) (cells p (a::l)).tail ((cells p (a::l)).headD none :: v) q)
      (S (ret k) l (a :: cells p v) q) := by
  induction p generalizing v with
  | zero =>
    apply tick
    · simp [labels]; omega
    · cases a with
      | none => rfl
      | some b => cases b with
        | true => rfl
        | false => contradiction
  | succ p ih =>
    have h : R 1 (S (rewind k) (cells p (a::l)) (some false :: v) q)
        (S (rewind k) (cells p (a::l)).tail
          ((cells p (a::l)).headD none :: some false :: v) q) := by
      apply tick
      · simp [labels]; omega
      · rfl
    have z := h.join (ih (some false::v))
    rw [cellsNext,Nat.add_comm 1] at z
    exact z

-- The p cells to the left must also be traversed on return.
def cost (b : Nat) : Nat → Nat → Nat
  | 0,_ => 1+(b+1)
  | _+1,0 => 2
  | k+1,n+1 => cost b k n + cost b (k+1) n + 3

theorem scan (k : Nat) (hk : k ≤ d) (n p : Nat) (l : Tape)
    (a : Option Bool) (ha : a ≠ some false) (q : Word) (base : k = 0 → p = 0) :
    R (cost (fac d) k n + p)
      (S (enter k) (cells p (a::l)) (cells n [none]) q)
      (S (ret k) l (a :: cells (p+n) [none]) (ones (count (fac d) k n) q)) := by
  induction k generalizing n p a l q with
  | zero =>
    subst_vars
    have ep := base rfl
    subst p
    have h : R 1 (S (enter 0) (a::l) (cells n [none]) q)
        (S (emit (fac d)) (a::l) (cells n [none]) q) := by
      apply tick
      · simp [labels]
      · rfl
    rw [Nat.zero_add,count,cost]
    exact h.join (emitting i d _ (Nat.le_refl _) n l a q)
  | succ k child =>
    induction n generalizing p q with
    | zero =>
      have h : R 1 (S (enter (k+1)) (cells p (a::l)) [none] q)
          (S (rewind (k+1)) (cells p (a::l)).tail
            ((cells p (a::l)).headD none :: [none]) q) := by
        apply tick
        · simp [labels]; omega
        · rfl
      have z := h.join (backwards i d _ hk p l [none] a ha q)
      rw [show 1+(p+1) = 2+p by omega] at z
      rw [cost,count]; exact z
    | succ n ih =>
      let u := cells p (a::l)
      let out := ones (count (fac d) k n) q
      have h : R 1 (S (enter (k+1)) u (cells (n+1) [none]) q)
          (S (enter k) (some true :: u) (cells n [none]) q) := by
        apply tick
        · simp [labels]; omega
        · rfl
      have g := child (by omega) n 0 u (some true) (by decide) q (by simp)
      rw [Nat.zero_add] at g
      have h' : R 1 (S (ret k) u (some true :: cells n [none]) out)
          (S (enter (k+1)) (cells (p+1) (a::l)) (cells n [none]) out) := by
        apply tick
        · simp [labels]; omega
        · rw [ins,if_neg (by omega : k ≠ d)]
          rfl
      have z := ((h.join g).join h').join (ih (p+1) out (by omega))
      simp only [out] at z
      rw [onesJoin,Nat.add_comm (count (fac d) (k+1) n),show p+1+n=p+(n+1) by omega] at z
      rw [count,cost]
      rw [show cost (fac d) k n + cost (fac d) (k+1) n + 3 + p = 1 + (cost (fac d) k n + 0) + 1 + (cost (fac d) (k+1) n + (p+1)) by omega]
      exact z

def tagWord : Nat → Word
  | 0 => [false]
  | j+1 => true :: tagWord j

def body : Word → Word
  | [] => [false]
  | b::xs => true :: b :: body xs

theorem header (j : Nat) (hj : j ≤ i) (v : Tape) (q : Word) :
    R (j+1) (S (tag j) [] v q) (S copy [] v ((tagWord j).reverse ++ q)) := by
  induction j generalizing q with
  | zero =>
    apply tick
    · simp [labels]
    · rfl
  | succ j ih =>
    have h : R 1 (S (tag (j+1)) [] v q) (S (tag j) [] v (true::q)) := by
      apply tick
      · simp [labels]; omega
      · rfl
    rw [tagWord,List.reverse_cons,List.append_assoc]
    rw [Nat.add_comm (j+1) 1]
    exact h.join (ih (by omega) (true::q))

theorem copying (x : Word) (p : Nat) (q : Word) :
    R (3*x.length+1) (S copy (cells p []) (x.map some) q)
      (S (prep (d+2)) (cells (p+x.length) []) [] ((body x).reverse ++ q)) := by
  induction x generalizing p q with
  | nil =>
    apply tick
    · simp [labels]
    · rfl
  | cons b xs ih =>
    let v := (b::xs).map some
    have h : R 1 (S copy (cells p []) v q) (S bit (cells p []) v (true::q)) := by
      apply tick
      · simp [labels]
      · rfl
    have g : R 1 (S bit (cells p []) v (true::q)) (S move (cells p []) v (b::true::q)) := by
      apply tick
      · simp [labels]
      · cases b <;> rfl
    have f : R 1 (S move (cells p []) v (b::true::q))
        (S copy (cells (p+1) []) (xs.map some) (b::true::q)) := by
      apply tick
      · simp [labels]
      · rfl
    have z := ((h.join g).join f).join (ih (p+1) (b::true::q))
    rw [List.length_cons,body,List.reverse_cons,List.reverse_cons]
    simp only [List.append_assoc,List.cons_append,List.nil_append]
    rw [show p+(xs.length+1) = p+1+xs.length by omega,
      show 3*(xs.length+1)+1 = 1+1+1+(3*xs.length+1) by omega]
    exact z

theorem homeward (n : Nat) (v : Tape) (q : Word) :
    R (n+1) (S home (cells n []).tail ((cells n []).headD none :: v) q)
      (S (enter d) [none] (cells n v) q) := by
  induction n generalizing v with
  | zero =>
    apply tick
    · simp [labels]
    · rfl
  | succ n ih =>
    have h : R 1 (S home (cells n []) (some false::v) q)
        (S home (cells n []).tail ((cells n []).headD none :: some false :: v) q) := by
      apply tick
      · simp [labels]
      · rfl
    have z := h.join (ih (some false::v))
    rw [cellsNext,Nat.add_comm 1] at z
    exact z

theorem prepare (m n : Nat) (hm : m ≤ d+2) (q : Word) :
    R (m+1+(n+m+1)) (S (prep m) (cells n []) [] q)
      (S (enter d) [none] (cells (n+m) [none]) q) := by
  induction m generalizing n with
  | zero =>
    have h : R 1 (S (prep 0) (cells n []) [] q)
        (S home (cells n []).tail ((cells n []).headD none :: [none]) q) := by
      apply tick
      · simp [labels]
      · rfl
    exact h.join (homeward i d n [none] q)
  | succ m ih =>
    have h : R 1 (S (prep (m+1)) (cells n []) [] q)
        (S (prep m) (cells (n+1) []) [] q) := by
      apply tick
      · simp [labels]; omega
      · rfl
    rw [show n+(m+1) = n+1+m by omega,
      show m+1+1+(n+1+m+1) = 1+(m+1+(n+1+m+1)) by omega]
    exact h.join (ih (n+1) (by omega))

def size (d n : Nat) := n+(d+2)
def addr (i d : Nat) (x : Word) :=
  (tagWord i ++ body x) ++ List.replicate (count (fac d) d (size d x.length)) true
def time (i d n : Nat) :=
  i+1+(3*n+1)+(d+2+1+(size d n+1))+cost (fac d) d (size d n)

theorem writing (x : Word) :
    R (time i d x.length) (start x [])
      (S (ret d) [] (none::cells (size d x.length) [none]) (addr i d x).reverse) := by
  have h := header i d i (Nat.le_refl _) (x.map some) []
  rw [List.append_nil] at h
  have g := copying i d x 0 (tagWord i).reverse
  rw [Nat.zero_add] at g
  have z := ((h.join g).join (prepare i d (d+2) x.length (Nat.le_refl _) _))
  have f := scan i d d (Nat.le_refl _) (size d x.length) 0 [] none (by decide)
    ((body x).reverse ++ (tagWord i).reverse) (by simp)
  rw [Nat.zero_add,Nat.add_zero] at f
  rw [addr,List.reverse_append,List.reverse_append,List.reverse_replicate]
  have e : idx (tag i) (labels i d) = 0 := by
    simp [labels,idx]
  have init : start x [] = S (tag i) [] (x.map some) [] := by
    unfold st start; rw [e]
  rw [init]
  exact z.join f

open Classical in
theorem finish (a : Oracle) (x : Word) (fuel : Nat) (hf : time i d x.length+2 ≤ fuel) :
    run (table i d) a fuel (start x []) =
      (if a (addr i d x) then true else false, [addr i d x]) := by
  obtain ⟨j,hj⟩ : ∃ j, fuel = time i d x.length + (j+1+1) :=
    ⟨fuel-(time i d x.length+2), by omega⟩
  let v := none::cells (size d x.length) [none]
  have ask : step (table i d) (S (ret d) [] v (addr i d x).reverse) =
      .ask (addr i d x) (S yes [] v []) (S no [] v []) := by
    rw [table,assembly _ _ _ _ (by simp [labels] : ret d ∈ labels i d)]
    rw [ins,if_pos rfl]
    change Action.ask (addr i d x).reverse.reverse _ _ = _
    rw [List.reverse_reverse]
    rfl
  have ok : step (table i d) (S yes [] v []) = .stop true := by
    rw [table,assembly _ _ _ _ (by simp [labels] : yes ∈ labels i d)]
    rfl
  have bad : step (table i d) (S no [] v []) = .stop false := by
    rw [table,assembly _ _ _ _ (by simp [labels] : no ∈ labels i d)]
    rfl
  rw [hj,consume (writing i d x),run,ask]
  by_cases h : a (addr i d x)
  · simp only [if_pos h]; rw [run,ok]
  · simp only [if_neg h]; rw [run,bad]
end

-- Polynomial majorants. All exponents are fixed before the input is supplied.
def Poly (f : Nat → Nat) := ∃ e : Nat, ∀ n, f n ≤ (n+2)^e

theorem plus {f g} (hf : Poly f) (hg : Poly g) : Poly (fun n => f n + g n) := by
  obtain ⟨r,hr⟩ := hf
  obtain ⟨s,hs⟩ := hg
  refine ⟨r+s+1,fun n => ?_⟩
  have h1 := Nat.le_trans (hr n) (Nat.pow_le_pow_right (by omega : n+2 > 0)
    (show r ≤ r+s by omega))
  have h2 := Nat.le_trans (hs n) (Nat.pow_le_pow_right (by omega : n+2 > 0)
    (show s ≤ r+s by omega))
  rw [Nat.pow_succ]
  have := Nat.mul_le_mul_left ((n+2)^(r+s)) (show 2 ≤ n+2 by omega)
  change f n + g n ≤ _
  omega

theorem times {f g} (hf : Poly f) (hg : Poly g) : Poly (fun n => f n * g n) := by
  obtain ⟨r,hr⟩ := hf
  obtain ⟨s,hs⟩ := hg
  exact ⟨r+s,fun n => by rw [Nat.pow_add]; exact Nat.mul_le_mul (hr n) (hs n)⟩

theorem constant (c : Nat) : Poly (fun _ => c) := by
  induction c with
  | zero => exact ⟨0,by simp⟩
  | succ c ih => exact plus ih (show Poly (fun _ => 1) from ⟨0,by simp⟩)

theorem linear : Poly (fun n => n) := ⟨1,fun n => by simp⟩

def bound (b : Nat) : Nat → Nat → Nat
  | 0,_ => 1+(b+1)
  | k+1,n => 2+n*(bound b k n+3)

theorem costBound (b k n m : Nat) (h : m ≤ n) : cost b k m ≤ bound b k n := by
  induction k generalizing m with
  | zero => simp [bound,cost]
  | succ k ih =>
    have aux (j : Nat) (hj : j ≤ n) : cost b (k+1) j ≤ 2+j*(bound b k n+3) := by
      induction j with
      | zero => simp [cost]
      | succ j prev =>
        specialize prev (by omega)
        specialize ih j (by omega)
        rw [cost,Nat.succ_mul]
        omega
    rw [bound]
    exact Nat.le_trans (aux m h) (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) 2)

theorem polyBound (b k : Nat) {f} (hf : Poly f) : Poly (fun n => bound b k (f n)) := by
  induction k with
  | zero => exact constant _
  | succ k ih => exact plus (constant 2) (times hf (plus ih (constant 3)))

theorem polyTime (i d : Nat) : Poly (fun n => time i d n+2) := by
  have sz : Poly (size d) := plus linear (constant (d+2))
  have main : Poly (fun n => cost (fac d) d (size d n)) := by
    obtain ⟨e,he⟩ := polyBound (fac d) d sz
    exact ⟨e,fun n => Nat.le_trans (costBound _ _ _ _ (Nat.le_refl _)) (he n)⟩
  exact plus (plus (plus (plus (constant (i+1)) (plus (times (constant 3) linear)
    (constant 1))) (plus (constant (d+2+1)) (plus sz (constant 1)))) main) (constant 2)

theorem reader (i d : Nat) (a : Oracle) : Det a (fun x => a (addr i d x)) := by
  obtain ⟨e,he⟩ := polyTime i d
  refine ⟨⟨e,table i d⟩,?_⟩
  funext x
  apply propext
  change a (addr i d x) ↔ (run (table i d) a ((x.length+2)^e) (start x [])).1 = true
  rw [finish i d a x _ (he x.length)]
  split <;> simp_all

theorem stripTag (i j : Nat) (u v : Word) (h : tagWord i ++ u = tagWord j ++ v) :
    i = j ∧ u = v := by
  induction i generalizing j with
  | zero => cases j <;> simp [tagWord] at * <;> assumption
  | succ i ih =>
    cases j with
    | zero => simp [tagWord] at h
    | succ j =>
      obtain ⟨rfl,rfl⟩ := ih j (by simpa only [tagWord,List.cons_append,List.cons.injEq,
        true_and] using h)
      exact ⟨rfl,rfl⟩

theorem stripBody (x y u v : Word) (h : body x ++ u = body y ++ v) : x = y := by
  induction x generalizing y with
  | nil => cases y <;> simp [body] at *
  | cons b xs ih =>
    cases y with
    | nil => simp [body] at h
    | cons c ys =>
      simp [body] at h
      rw [h.1,ih ys h.2]

noncomputable def program (i : Nat) := decode (i/2)
def enabled (i : Nat) : Bool := decide (i%2 = 1)
def language (i : Nat) (a : Oracle) (x : Word) :=
  ∃ c : Word, accepts (program i) a (if enabled i then c else []) x

theorem enumerate (a : Oracle) (L : Lang) (h : NonDet a L) : ∃ i, L = language i a := by
  obtain ⟨p,e,rfl⟩ := h
  let i := 2*code p + (if e then 1 else 0)
  have hd : i / 2 = code p := by dsimp [i]; split <;> omega
  have he : enabled i = e := by
    cases e <;> simp [enabled,i] <;> omega
  refine ⟨i,?_⟩
  funext x
  simp only [language,program,hd,decodeCode,he]

noncomputable def address (i : Nat) (x : Word) := addr i (program i).degree x

theorem long (i : Nat) (x : Word) :
    (x.length+2)^(program i).degree ≤ (address i x).length := by
  have e := enough (program i).degree (x.length+2)
  simp only [address,addr,List.length_append,List.length_replicate,size]
  rw [show x.length+((program i).degree+2) = x.length+2+(program i).degree by omega]
  omega

theorem localRun (i : Nat) (x : Word) (a b : Oracle)
    (h : Agree (address i x).length a b) : language i a x ↔ language i b x := by
  unfold language
  apply exists_congr
  intro c
  let p := program i
  let s := start x (if enabled i then c else [])
  have r := replay p.table a b ((x.length+2)^p.degree) s (by
    intro q hq
    apply h
    have e := lengthBound _ _ _ _ _ hq
    have h0 : s.query.length = 0 := rfl
    rw [h0,Nat.zero_add] at e
    exact Nat.lt_of_lt_of_le e (long i x))
  exact iff_of_eq (congrArg (fun z : Bool × List Word => z.1 = true) r)

noncomputable def padding : Padding Det NonDet where
  run := language
  addr := address
  inj := by
    intro i x j y h
    simp only [address,addr,List.append_assoc] at h
    have e := stripTag _ _ _ _ h
    exact ⟨e.1,stripBody _ _ _ _ e.2⟩
  short := localRun
  covers := enumerate
  read := fun a i => reader i (program i).degree a
  incl := inclusion

theorem equality : ∃ a, Det a = NonDet a := Rel.collapse padding

theorem twoOracles : ∃ a b, a ≠ b ∧ Det a = NonDet a ∧ Det b ≠ NonDet b :=
  Rel.both padding traces

#print axioms lengthBound
#print axioms enough
#print axioms writing
#print axioms finish
#print axioms polyTime
#print axioms reader
#print axioms padding
#print axioms equality
#print axioms twoOracles
end Clocked.Pad
