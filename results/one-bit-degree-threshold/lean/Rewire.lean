import TotalMin

/- A private circuit can be evaluated after a replacement circuit that uses
   new ports. Reindex its gate references, including invalid references. -/
namespace Rewire
open List HalfFamily Cone Cut Aggregate
variable {V : Type}

abbrev Packet := Bits → Bits

def Provides (source target : Packet) (pre : List Gate) (pick : Nat → Wire) :=
  ∀ x j, Cone.read x (source x) (run x (source x) pre) (pick j) = (target x)[j]?.getD false

def base (pick : Nat → Wire) : Wire → Wire
  | .gate _ => .fixed false
  | .message j => pick j
  | w => w

theorem transfer {src dst : Packet} {pre : List Gate} {pick : Nat → Wire}
    (valid : Provides src dst pre pick) (ds : List Gate) :
    ∃ (front : List Gate) (tr : Wire → Wire), front.length = ds.length ∧
      ∀ x w, Cone.read x (src x) (run x (src x) (front ++ pre)) (tr w) =
        Cone.read x (dst x) (run x (dst x) ds) w := by
  induction ds with
  | nil =>
    refine ⟨[],base pick,rfl,?_⟩
    intro x w
    cases w with
    | message j => exact valid x j
    | _ => rfl
  | cons g ds ih =>
    obtain ⟨front,tr,len,ok⟩ := ih
    let q := Gate.mk g.op (tr g.left) (tr g.right)
    let step := fun w => if w = Wire.gate 0 then Wire.gate 0 else push 1 (tr (older w))
    refine ⟨q :: front, step, by simp [len],?_⟩
    intro x w
    unfold step
    split
    · rename_i is
      subst w
      have h := congr (congrArg g.op (ok x g.left)) (ok x g.right)
      exact h
    · rename_i other
      have cr := carry (front ++ pre) [q] x (src x) (tr (older w))
      simp only [length_cons,length_nil] at cr
      rw [cons_append,show q :: (front ++ pre) = [q] ++ (front ++ pre) from rfl,
        cr,ok,run,read_older _ _ _ _ _ other]

theorem tail {src dst : Packet} {pre : List Gate} {pick : Nat → Wire}
    (valid : Provides src dst pre pick) (D : Circuit) :
    ∃ K : Circuit, K.gates.length = D.gates.length + pre.length ∧
      ∀ x, eval K x (src x) = eval D x (dst x) := by
  obtain ⟨ds,tr,len,v⟩ := transfer valid D.gates
  exact ⟨⟨ds++pre,tr D.out⟩,by simp [len],fun x => v x D.out⟩

theorem reroute (P : Plan V) (gs pre : List Gate) (ws : List Wire)
    {pick : Nat → Wire} (valid : Provides (Bank.encode gs ws) (enc P) pre pick)
    (ids : List V) :
    ∃ Q : Plan V, Q.out = ws ∧ Q.gates = gs ∧
      cost Q ids + P.gates.length = cost P ids + gs.length + ids.length * pre.length ∧
      ∀ i x, ViewCode.output Q i x = ViewCode.output P i x := by
  let D (i : V) := Classical.choose (tail valid (P.localD i))
  have h (i : V) := Classical.choose_spec (tail valid (P.localD i))
  let Q : Plan V := ⟨gs,ws,D⟩
  refine ⟨Q,rfl,rfl,?_,fun i x => (h i).2 x⟩
  have eq : ids.map (fun i => (Q.localD i).gates.length) =
      ids.map (fun i => pre.length + (P.localD i).gates.length) :=
    map_congr_left (fun i _ => (h i).1.trans (Nat.add_comm ..))
  rw [cost,cost,eq,Savings.add_each,show Q.gates = gs by rfl]
  omega

def inspect (ws : List Wire) (w : Wire) : Wire := .message (ws.idxOf w)

theorem lookup (gs : List Gate) (ws : List Wire) (w : Wire) (mem : w ∈ ws) (x : Bits)
    (s : Bits) :
    Cone.read x (Bank.encode gs ws x) s (inspect ws w) = Cone.read x [] (run x [] gs) w := by
  have lt := idxOf_lt_length_of_mem mem
  rw [inspect,Cone.read,Bank.encode,getElem?_map,getElem?_eq_getElem lt,getElem_idxOf lt]
  rfl

def emit (g : Gate) (ws : List Wire) : Gate :=
  ⟨g.op,inspect (step g ws) g.left,inspect (step g ws) g.right⟩

def route (g : Gate) (ws : List Wire) (w : Wire) : Wire :=
  if w = .gate 0 then .gate 0 else inspect (step g ws) (older w)

def routeAt (g : Gate) (ws : List Wire) (j : Nat) :=
  (ws[j]?.map (route g ws)).getD (.fixed false)

theorem one_gate (gs : List Gate) (g : Gate) (ws : List Wire) :
    Provides (Bank.encode gs (step g ws)) (Bank.encode (g::gs) ws) [emit g ws] (routeAt g ws) := by
  intro x j
  unfold routeAt
  have get : (Bank.encode (g::gs) ws x)[j]? =
      ws[j]?.map (Cone.read x [] (run x [] (g::gs))) := getElem?_map
  rw [get]
  cases e : ws[j]? with
  | none => rfl
  | some w =>
    have mw : w ∈ ws := mem_of_getElem? e
    change Cone.read _ _ _ (route g ws w) = Cone.read _ _ _ w
    unfold route
    split
    · rename_i eq
      subst w
      have l := lookup gs (step g ws) g.left (by simp [step,mw]) x []
      have r := lookup gs (step g ws) g.right (by simp [step,mw]) x []
      have both := congr (congrArg g.op l) r
      exact both
    · rename_i ne
      rw [lookup gs _ _ (kept g ws mw ne),run,read_older _ _ _ _ _ ne]

end Rewire
