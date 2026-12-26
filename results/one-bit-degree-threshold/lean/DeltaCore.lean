import DeltaForm
import DeltaRank
import LiftRate

/- The three groups of coordinates are interleaved. Sets S list the raw
   indices 3*i which a decoder must miss. No cost is imposed on that decoder. -/
namespace DeltaCore
open HalfFamily Cone DeltaForm DeltaSpec TailMin LiftMap
open DeltaRank (word)

def pack (x : Bits) (i : Nat) := x[i]?.getD false
def target (n : Nat) (x : Vec) := DeltaForm.sum n 1 x && DeltaForm.sum n 2 x
def Q (n : Nat) (x : Bits) := target n (pack x)

def Valid (n : Nat) (S : List Nat) : Prop :=
  S.Nodup ∧ ∀ i ∈ S, ∃ j < n, i = 3*j

def Carries (n : Nat) (S : List Nat) (F : Bits → Bool) : Prop :=
  ∀ x y : Vec, (∀ i < 3*n, i ∉ S → x i = y i) →
  F (word (3*n) x) = F (word (3*n) y) → target n x = target n y

variable {n i j : Nat} {S T : List Nat} {F : Bits → Bool}

theorem inside (n : Nat) (x : Vec) : word n x ∈ cube n := by
  simp [word,cube_mem]

theorem get (x : Vec) (hi : i < n) : pack (word n x) i = x i := by
  simp [pack,word,hi]

theorem sum_agree (x y : Vec) (c : Nat) (_hc : c ≤ 2)
    (same : ∀ j < n, term j c x = term j c y) : DeltaForm.sum n c x = DeltaForm.sum n c y := by
  induction n with
  | zero => rfl
  | succ t ih =>
    rw [DeltaForm.sum,DeltaForm.sum,ih (fun j hj => same j (by omega)),same t (by omega)]

theorem project (n : Nat) (x : Vec) : Q n (word (3*n) x) = target n x := by
  have h (c : Nat) (hc : c ≤ 2) : DeltaForm.sum n c (pack (word (3*n) x)) = DeltaForm.sum n c x := by
    apply sum_agree _ _ _ hc
    intro j hj
    rw [term,term,get x (by omega),get x (by omega)]
  rw [Q,target,target,h 1 (by decide),h 2 (by decide)]

theorem self (n : Nat) (S : List Nat) : Carries n S (Q n) := by
  intro x y _ e
  simpa only [project] using e

private def prod (j c : Nat) : Gate := ⟨Bool.and,.input (3*j),.input (3*j+c)⟩

private theorem build (n : Nat) (pos : 0 < n) :
    ∃ gs : List Gate, gs.length + 2 = 4*n ∧
      ∀ x : Bits, (run x [] gs)[0]?.getD false = DeltaForm.sum n 1 (pack x) ∧
        (run x [] gs)[1]?.getD false = DeltaForm.sum n 2 (pack x) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : n = 0
    · subst n
      refine ⟨[prod 0 1,prod 0 2],rfl,fun x => ?_⟩
      simp [run,prod,Cone.read,DeltaForm.sum,term,pack]
    obtain ⟨gs,len,v⟩ := ih (by omega)
    let add : Gate := ⟨Bool.xor,.gate 3,.gate 1⟩
    refine ⟨add :: add :: prod n 1 :: prod n 2 :: gs,by simp; omega,fun x => ?_⟩
    obtain ⟨h,k⟩ := v x
    simp only [run,Cone.read,add,prod,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
    simp only [DeltaForm.sum,term,pack] at h k ⊢
    exact ⟨congrArg (fun z => z ^^ term n 1 (pack x)) h,congrArg (fun z => z ^^ term n 2 (pack x)) k⟩

theorem upper (pos : 0 < n) : solo (3*n) (Q n) + 1 ≤ 4*n := by
  obtain ⟨gs,len,v⟩ := build n pos
  let C : Circuit := ⟨⟨Bool.and,.gate 0,.gate 1⟩::gs,.gate 0⟩
  have ok (x : Bits) (_h : x ∈ cube (3*n)) : eval C x [] = Q n x := by
    change ((run x [] gs)[0]?.getD false && (run x [] gs)[1]?.getD false) = _
    rw [(v x).1,(v x).2]; rfl
  have z := solo_le (D:=C) ok
  change solo (3*n) (Q n) ≤ gs.length+1 at z
  omega

def all (n : Nat) := (List.range n).map (fun j => 3*j)

theorem init (n : Nat) : Valid n (all n) ∧ (all n).length = n := by
  refine ⟨⟨?_,?_⟩,by simp [all]⟩
  · unfold all
    rw [List.Nodup,List.pairwise_map]
    exact List.Pairwise.imp (fun h e => h (by omega)) List.nodup_range
  · intro i h
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    exact ⟨a,List.mem_range.mp ha,rfl⟩

theorem chain (hf : Carries n S F) (V : Nat → Bool) (E : Circuit)
    (ok : ∀ x ∈ cube (3*n), ∀ y ∈ cube (3*n),
      Same (3*n) V x y → eval E x [] = eval E y [] → F x = F y) :
    Carries n (S.filter (fun i => !V i)) (fun x => eval E x []) := by
  intro x y agree eq
  apply hf x y (fun i hi h => agree i hi (fun e => h (List.mem_filter.mp e).1))
  apply ok _ (inside _ _) _ (inside _ _) _ eq
  intro i hi v
  have h := agree i hi (by simp [v])
  simp [word,hi,h]

end DeltaCore
