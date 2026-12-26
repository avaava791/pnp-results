import CenterPlan

/- Adding one genuinely new coordinate by XOR to one nonconstant
   output increases the optimum by exactly one at *every* choice of
   shared gate and port caps. The new coordinate comes first. -/
namespace FreshXor
open List HalfFamily Cone Cut CenterGate CenterPlan TotalMin
variable {V : Type} {ids : List V} {n b h : Nat} {f g : V → Bits → Bool} {i : V}

def Grounded (ids : List V) (n : Nat) (f : V → Bits → Bool) :=
  ∀ j ∈ ids, f j (base n) = false

def Active (n : Nat) (f : V → Bits → Bool) (i : V) := ∃ x ∈ cube n, f i x = true

def Extends (ids : List V) (n : Nat) (f g : V → Bits → Bool) :=
  ∀ x ∈ cube n, ∀ j ∈ ids, g j (false::x) = f j x

def Changes (n : Nat) (g : V → Bits → Bool) (i : V) :=
  ∃ x ∈ cube n, g i (false::x) ≠ g i (true::x)

theorem extra {x : Bits} (hx : x ∈ cube n) (a : Bool) : a::x ∈ cube (n+1) := by
  simp [cube_mem,(cube_mem ..).mp hx]

theorem project (ground : Grounded ids n f) (hi : i ∈ ids) (live : Active n f i)
    (ext : Extends ids n f g) (diff : Changes n g i)
    {P : Plan V} (ok : Essential.Correct P ids (n+1) g) :
    ∃ Q : Plan V, Q.out.length = P.out.length ∧ Q.gates.length ≤ P.gates.length ∧
      cost Q ids < cost P ids ∧ Essential.Correct Q ids n f := by
  obtain ⟨Q,le,len,small,same,stable⟩ := CenterPlan.plan P n
  have old0 (j : V) (hj : j ∈ ids) (x : Bits) (hx : x ∈ cube n) :
      ViewCode.output P j (false::x) = f j x :=
    (ok _ (extra hx false) j hj).trans (ext x hx j hj)
  have atzero (j : V) (hj : j ∈ ids) :
      ViewCode.output P j (false::base n) = false :=
    (old0 j hj _ (by simp [base,cube_mem])).trans (ground j hj)
  refine ⟨Q,len,le,?_,?_⟩
  · unfold cost
    have sum := Inline.sum_le (ids:=ids) (fun j _ => small j)
    by_cases e : Q.gates.length = P.gates.length
    · have lt : (Q.localD i).gates.length < (P.localD i).gates.length := by
        apply Nat.lt_of_le_of_ne (small i)
        intro equal
        rcases stable e i equal with flat|constant
        · obtain ⟨x,hx,t⟩ := live
          have bad := flat x
          change ViewCode.output P i (false::x) = ViewCode.output P i (false::base n) at bad
          rw [old0 i hi _ hx,atzero i hi,t] at bad
          contradiction
        · obtain ⟨x,hx,t⟩ := diff
          exact t (((ok _ (extra hx false) i hi).symm.trans (constant x)).trans
            (ok _ (extra hx true) i hi))
      exact Nat.add_lt_add_of_le_of_lt le (strict_sum small hi lt)
    · omega
  · intro x hx j hj
    change ViewCode.output Q j x = f j x
    rw [same,norm,old0 j hj x hx,atzero j hj,Bool.xor_false]

theorem lower (ground : Grounded ids n f) (hi : i ∈ ids) (live : Active n f i)
    (ext : Extends ids n f g) (diff : Changes n g i) (b h : Nat) :
    value ids n f b h + 1 ≤ value ids (n+1) g b h := by
  obtain ⟨P,w,e,c,ok⟩ := realize ids (n+1) g b h
  obtain ⟨Q,len,le,lt,valid⟩ := project ground hi live ext diff ok
  have l : value ids n f b h ≤ cost Q ids :=
    iff_le.mp ⟨Q,by omega,by omega,Nat.le_refl _,valid⟩
  omega


def push : Wire → Wire
  | .input j => .input (j+1)
  | w => w

def shifted (gs : List Gate) := gs.map (fun g => Gate.mk g.op (push g.left) (push g.right))

theorem eval_push (D : Circuit) (a : Bool) (x m : Bits) :
    eval (TailTable.change push D) (a::x) m = eval D x m := by
  apply TailTable.change_ok
  intro s w
  cases w <;> rfl

theorem enc_push (P : Plan V) (a : Bool) (x : Bits) :
    Bank.encode (shifted P.gates) (P.out.map push) (a::x) = enc P x := by
  unfold enc Bank.encode
  rw [map_map]
  apply map_congr_left
  exact fun w _ => eval_push ⟨P.gates,w⟩ a x []

def add (D : Circuit) : Circuit :=
  ⟨⟨Bool.xor,D.out,.input 0⟩ :: D.gates,.gate 0⟩

theorem eval_add (D : Circuit) (a : Bool) (x m : Bits) :
    eval (add D) (a::x) m = (eval D (a::x) m ^^ a) := rfl

variable [DecidableEq V]

def attach (i : V) (f : V → Bits → Bool) (j : V) : Bits → Bool
  | [] => false
  | a :: x => if j = i then f j x ^^ a else f j x

def after (P : Plan V) (i : V) : Plan V :=
  ⟨shifted P.gates,P.out.map push,fun j =>
    if j = i then add (TailTable.change push (P.localD j))
    else TailTable.change push (P.localD j)⟩

theorem price (P : Plan V) (nd : ids.Nodup) (hi : i ∈ ids) :
    cost (after P i) ids = cost P ids + 1 := by
  have pr := perm_cons_erase hi
  have no := (nodup_cons.mp (pr.nodup nd)).1
  have rem : (ids.erase i).map (fun j => ((after P i).localD j).gates.length) =
      (ids.erase i).map (fun j => (P.localD j).gates.length) := by
    apply map_congr_left
    intro j hj
    have ne : j ≠ i := fun e => no (e ▸ hj)
    simp only [after,ite_eq_right ne,TailTable.length_eq]
  unfold cost
  rw [(pr.map (fun j => ((after P i).localD j).gates.length)).sum_nat,
    (pr.map (fun j => (P.localD j).gates.length)).sum_nat,map_cons,map_cons,sum_cons,sum_cons,rem]
  simp [after,shifted,add,TailTable.change]
  omega

theorem calc_after (P : Plan V) (ok : Essential.Correct P ids n f) (i : V) :
    Essential.Correct (after P i) ids (n+1) (attach i f) := by
  rintro (_|⟨a,x⟩) hx j hj
  · simp [cube_mem] at hx
  have h : x ∈ cube n := by simpa [cube_mem] using hx
  have em : enc (after P i) (a::x) = enc P x := enc_push P a x
  rw [em]
  simp only [after,attach]
  by_cases e : j = i
  · rw [ite_eq_left e,ite_eq_left e,eval_add,eval_push,ok x h j hj]
  · rw [ite_eq_right e,ite_eq_right e,eval_push,ok x h j hj]

theorem exact (ground : Grounded ids n f) (nd : ids.Nodup) (hi : i ∈ ids)
    (live : Active n f i) (b h : Nat) :
    value ids (n+1) (attach i f) b h = value ids n f b h + 1 := by
  have ext : Extends ids n f (attach i f) := by
    intro x _ j _
    simp [attach]
  have diff : Changes n (attach i f) i := by
    refine ⟨base n,by simp [base,cube_mem],?_⟩
    simp [attach,ground _ hi]
  apply Nat.le_antisymm _ (lower ground hi live ext diff b h)
  obtain ⟨P,w,e,c,ok⟩ := realize ids n f b h
  exact iff_le.mp ⟨after P i,by simpa [after] using w,by simpa [after,shifted] using e,
    by rw [price _ nd hi,c];omega,calc_after P ok i⟩


theorem attain (ids : List V) (n : Nat) (f : V → Bits → Bool) (nd : ids.Nodup) :
    ∃ b h, value ids n f b h = GateMinimum.size ids n f := by
  obtain ⟨gs,out,len,ok⟩ := GateMinimum.optimal ids n f
  obtain ⟨sz,_,valid⟩ := DAG.transfer nd ok
  let P := Label.plan gs out ids
  refine ⟨P.out.length,P.gates.length,Nat.le_antisymm ?_ (bounds ..).1⟩
  exact iff_le.mp ⟨P,Nat.le_refl _,Nat.le_refl _,Nat.le_of_eq (sz.trans len),valid⟩

theorem size_exact (ground : Grounded ids n f) (nd : ids.Nodup) (hi : i ∈ ids)
    (live : Active n f i) :
    GateMinimum.size ids (n+1) (attach i f) = GateMinimum.size ids n f + 1 := by
  obtain ⟨b,h,e⟩ := attain ids n f nd
  obtain ⟨b',h',e'⟩ := attain ids (n+1) (attach i f) nd
  have l := (bounds ids n f b' h').1
  have r := (bounds ids (n+1) (attach i f) b h).1
  rw [FreshXor.exact ground nd hi live,e] at r
  rw [FreshXor.exact ground nd hi live] at e'
  omega

theorem gain_exact (ground : Grounded ids n f) (nd : ids.Nodup) (hi : i ∈ ids)
    (live : Active n f i) :
    Savings.gain ids (n+1) (attach i f) = Savings.gain ids n f := by
  have e := FreshXor.exact ground nd hi live 0 0
  rw [TotalMin.zero,TotalMin.zero] at e
  rw [Savings.gain,Savings.gain,e,size_exact ground nd hi live]
  omega

end FreshXor
