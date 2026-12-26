import Front
import TwoPorts

/- All three upper bounds use concrete unrestricted binary DAGs.
   Correctness on the whole ambient cube does not need disjointness. -/
namespace SharedUpper
open List Cone HalfFamily Cut Ports Front
variable {V : Type}

def finish (C : Circuit) (a : Nat) : Circuit :=
  ⟨⟨Bool.xor,C.out,.input a⟩ :: C.gates,.gate 0⟩

theorem finish_value (C : Circuit) (a : Nat) (x m : Bits) :
    eval (finish C a) x m = (eval C x m ^^ x[a]?.getD false) := rfl

theorem core (u v : List Nat) (a : Nat) (x : Bits) :
    target [u,v,[a]] x = (target [u,v] x ^^ x[a]?.getD false) := by
  simp [target,mix,atom]

theorem swap (u v : List Nat) (a : Nat) (x : Bits) :
    target [u,[a],v] x = target [u,v,[a]] x := by
  simp only [target,mix,Bool.xor_false,Bool.xor_comm (atom x [a]) (atom x v)]

theorem last_gate {n b g h : Nat} {u v : List Nat}
    (ids : List V) (leaf : V → Nat) (P : Plan Unit)
    (ports : P.out.length ≤ b) (cost : P.gates.length ≤ h)
    (privateSize : (P.localD ()).gates.length + 1 ≤ g)
    (ok : ∀ x ∈ cube n, eval (P.localD ()) x (enc P x) = target [u,v] x) :
    Front.Can ids n (task u v leaf) b (fun _ => g) h := by
  let Q : Plan V := ⟨P.gates,P.out,fun i => finish (P.localD ()) (leaf i)⟩
  refine ⟨Q,ports,cost,fun _ _ => privateSize,?_⟩
  intro x hx i _
  change eval (finish (P.localD ()) (leaf i)) x (enc P x) = target _ x
  rw [finish_value,ok x hx,core]

variable {u v : List Nat} {d : Nat}

/-- One private output. The bank mixes its own leaf into the first
    conjunction and the tail combines that bit with the second one. -/
theorem single (i : V) (n : Nat) (leaf : V → Nat) (hu : u.length = d)
    (hv : v.length = d) (hd : 2 ≤ d) :
    Front.Can [i] n (task u v leaf) 1 (fun _ => d) d := by
  have nu := length_pos_iff.mp (show 0 < u.length by omega)
  have nv := length_pos_iff.mp (show 0 < v.length by omega)
  obtain ⟨E,D,e,t,ok⟩ := Aggregate.whole n [u,[leaf i]] [v] (by simp)
    (by simp [nu,nv])
  simp only [flatten_cons,flatten_nil,length_append,length_cons,length_nil,hu,hv] at e t
  refine ⟨⟨E.gates,[E.out],fun _ => D⟩,Nat.le_refl _,
    show E.gates.length ≤ d by omega,fun _ _ => show D.gates.length ≤ d by omega,?_⟩
  intro x hx j hj
  rw [mem_singleton.mp hj]
  exact (ok x hx).trans (swap u v (leaf i) x)

/-- One common port. Precompute both conjunctions and their XOR. -/
theorem one (ids : List V) (n : Nat) (leaf : V → Nat) (hu : u.length = d)
    (hv : v.length = d) (hd : 2 ≤ d) :
    Front.Can ids n (task u v leaf) 1 (fun _ => d) (2*d-1) := by
  have nu := length_pos_iff.mp (show 0 < u.length by omega)
  have nv := length_pos_iff.mp (show 0 < v.length by omega)
  obtain ⟨E,D,e,t,ok⟩ := Aggregate.whole n [u,v] [] (by simp) (by simp [nu,nv])
  simp only [flatten_cons,flatten_nil,length_append,length_nil,hu,hv] at e t
  let P : Plan Unit := ⟨E.gates,[E.out],fun _ => D⟩
  exact last_gate ids leaf P (Nat.le_refl _) (show E.gates.length ≤ 2*d-1 by omega)
    (show D.gates.length + 1 ≤ d by omega) ok

/-- Two common ports. Cut the 2d-leaf core with private budget d-1,
    then spend the remaining gate on the output's own leaf. -/
theorem two (ids : List V) (n : Nat) (leaf : V → Nat) (hu : u.length = d)
    (hv : v.length = d) (hd : 2 ≤ d) :
    Front.Can ids n (task u v leaf) 2 (fun _ => d) d := by
  have nu := length_pos_iff.mp (show 0 < u.length by omega)
  have nv := length_pos_iff.mp (show 0 < v.length by omega)
  obtain ⟨P,ports,cost,privateSize,ok⟩ :=
    TwoPorts.arbitrary (p:=[u,v]) (n:=n) (by simp) (by simp [nu,nv]) (d-1)
  simp only [flatten_cons,flatten_nil,length_append,length_nil,hu,hv] at cost
  exact last_gate ids leaf P ports (by omega) (by omega) ok

end SharedUpper
