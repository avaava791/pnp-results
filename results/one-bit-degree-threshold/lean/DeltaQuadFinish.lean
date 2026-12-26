import DeltaQuadSpec

/- Realize the leaves of a recipe after substitution, up to polarity.
   A constant occupies no slot. Each other live signal occupies one
   slot and can be consumed twice only after charging a duplication.
   Merging two live wires spends a gate and frees one slot. -/
namespace DeltaQuad
open List HalfFamily Cone DeltaBase DeltaRecipe DeltaDerivative TailMin
open DeltaTokens (cost lift_perm cost_perm)

abbrev UnitCost := (Bits → Bool) × Nat

def Supply (N : Nat) (p : Bits → Bits) (t : UnitCost) : Prop :=
  (∃ c, ∀ x ∈ cube N, t.1 (p x) = c) ∨
    (∃ (k : Nat) (v : Bits → Bool) (c : Bool),
      k+1 ≤ t.2 ∧ Aggregate.Realizes k (fun x _ => v x) ∧
      ∀ x ∈ cube N, t.1 (p x) = (v x ^^ c))

private def Stored (N : Nat) (p : Bits → Bits) (gs : List Gate) (t : UnitCost) : Prop :=
  (t.2 = 0 ∧ ∃ c, ∀ x ∈ cube N, t.1 (p x) = c) ∨
  (t.2 = 1 ∧ ∃ (w : Wire) (c : Bool), ∀ x ∈ cube N,
    t.1 (p x) = (Cone.read x [] (run x [] gs) w ^^ c))

private def Bank (N : Nat) (p : Bits → Bits) (gs : List Gate) (ts : List UnitCost) :=
  ∀ t ∈ ts, Stored N p gs t

variable {N H b : Nat} {F : Bits → Bool} {p : Bits → Bits}
    {gs : List Gate} {ts : List UnitCost} {u v : UnitCost}

private theorem Stored.lift (s : Stored N p gs u) (front : List Gate) :
    Stored N p (front ++ gs) u := by
  rcases s with fixed|⟨one,w,c,h⟩
  · exact .inl fixed
  · exact .inr ⟨one,Aggregate.push front.length w,c,fun x hx => by
      rw [Aggregate.carry,h x hx]⟩

private theorem load (inputs : ∀ t ∈ ts, Supply N p t) :
    ∃ (gs : List Gate) (us : List UnitCost),
      us.map Prod.fst = ts.map Prod.fst ∧ gs.length + cost us ≤ cost ts ∧
      Bank N p gs us := by
  induction ts with
  | nil => exact ⟨[],[],rfl,Nat.le_refl _,fun _ h => by contradiction⟩
  | cons u ts ih =>
    obtain ⟨gs,us,eq,cap,ok⟩ := ih (fun t ht => inputs t (mem_cons_of_mem _ ht))
    rcases inputs u mem_cons_self with fixed|⟨k,v,c,le,r,h⟩
    · refine ⟨gs,(u.1,0)::us,by rw [map_cons,map_cons,eq],?_,?_⟩
      · simp only [cost,map_cons,sum_cons] at cap ⊢
        omega
      · intro t ht
        rcases mem_cons.mp ht with rfl|ht
        · exact .inl ⟨rfl,fixed⟩
        · exact ok t ht
    · obtain ⟨front,w,len,eval⟩ := r gs
      refine ⟨front ++ gs,(u.1,1)::us,by rw [map_cons,map_cons,eq],?_,?_⟩
      · simp only [cost,map_cons,sum_cons,length_append,len] at cap ⊢
        omega
      · intro t ht
        rcases mem_cons.mp ht with rfl|ht
        · exact .inr ⟨rfl,w,c,fun x hx => by rw [eval]; exact h x hx⟩
        · exact (ok t ht).lift front

/-- An arbitrary unary truth table uses either a fixed wire or
    the original wire, with a possible complement in either case. -/
private theorem unary (g : Bool → Bool) (w : Wire) (gs : List Gate) :
    ∃ (z : Wire) (r : Bool), ∀ x : Bits,
      g (Cone.read x [] (run x [] gs) w) = (Cone.read x [] (run x [] gs) z ^^ r) := by
  by_cases eq : g false = g true
  · refine ⟨.fixed false,g false,fun x => ?_⟩
    change g _ = (false ^^ g false)
    cases Cone.read x [] (run x [] gs) w <;> simp [eq]
  · refine ⟨w,g false,fun x => ?_⟩
    cases Cone.read x [] (run x [] gs) w
    · exact (Bool.false_xor _).symm
    · exact (by decide +kernel : ∀ a b : Bool, a ≠ b → b = (true ^^ a)) _ _ eq

private theorem combine (g : Op) (a : Stored N p gs u) (b : Stored N p gs v) :
    ∃ (front : List Gate) (k : Nat), front.length + k ≤ u.2 + v.2 ∧
      Stored N p (front ++ gs) (join g u.1 v.1,k) := by
  rcases a with ⟨zero,c,h⟩|⟨one,w,c,h⟩ <;> rcases b with ⟨nil,d,e⟩|⟨pos,z,d,e⟩
  · refine ⟨[],0,by simp,.inl ⟨rfl,g c d,fun x hx => ?_⟩⟩
    exact congr (congrArg g (h x hx)) (e x hx)
  · obtain ⟨y,r,q⟩ := unary (fun a => g c (a ^^ d)) z gs
    refine ⟨[],1,by simp [pos],.inr ⟨rfl,y,r,fun x hx => ?_⟩⟩
    simp only [join,h x hx,e x hx,nil_append]
    exact q x
  · obtain ⟨y,r,q⟩ := unary (fun a => g (a ^^ c) d) w gs
    refine ⟨[],1,by simp [one],.inr ⟨rfl,y,r,fun x hx => ?_⟩⟩
    simp only [join,h x hx,e x hx,nil_append]
    exact q x
  · let gate := Gate.mk (fun a b => g (a ^^ c) (b ^^ d)) w z
    refine ⟨[gate],1,by simp [one,pos],.inr ⟨rfl,.gate 0,false,fun x hx => ?_⟩⟩
    simp only [join,h x hx,e x hx,Bool.xor_false]
    rfl

private def Goal (N H : Nat) (F : Bits → Bool) (p : Bits → Bits) :=
  ∃ E, solo N E < H ∧ ∃ c : Bool, ∀ x ∈ cube N, (E x ^^ c) = F (p x)

private theorem assemble {fs : List (Bits → Bool)} (pos : 0 < H)
    (s : Steps F b fs) (e : ts.map Prod.fst = fs) (ok : Bank N p gs ts)
    (cap : gs.length + cost ts + b ≤ H) : Goal N H F p := by
  induction s generalizing ts gs with
  | terminal =>
    obtain ⟨t,rfl,eq⟩ := map_eq_singleton_iff.mp e
    rw [← eq]
    rcases ok t mem_cons_self with ⟨_,c,h⟩|⟨one,w,c,h⟩
    · let C : Circuit := ⟨[],.fixed c⟩
      refine ⟨fun _ => c,Nat.lt_of_le_of_lt (solo_le (D:=C) (fun _ _ => rfl)) pos,
        false,fun x hx => ?_⟩
      rw [h x hx,Bool.xor_false]
    · let C : Circuit := ⟨gs,w⟩
      have lt : C.gates.length < H := by
        change gs.length < H
        simp only [cost,map_cons,map_nil,sum_cons,sum_nil,one] at cap
        omega
      exact ⟨fun x => eval C x [],Nat.lt_of_le_of_lt (solo_le (D:=C) (fun _ _ => rfl)) lt,
        c,fun x hx => (h x hx).symm⟩
  | @merge b g _ _ _ _ ih =>
    obtain ⟨u,us,rfl,rfl,eu⟩ := map_eq_cons_iff.mp e
    obtain ⟨v,vs,rfl,rfl,ev⟩ := map_eq_cons_iff.mp eu
    obtain ⟨front,k,le,stored⟩ := combine g (ok u mem_cons_self)
      (ok v (mem_cons_of_mem _ mem_cons_self))
    apply ih (ts:=(join g u.1 v.1,k)::vs) (gs:=front ++ gs) (by rw [map_cons,ev])
    · intro t ht
      rcases mem_cons.mp ht with rfl|ht
      · exact stored
      · exact (ok t (mem_cons_of_mem _ (mem_cons_of_mem _ ht))).lift front
    · simp only [cost,map_cons,sum_cons,length_append] at cap ⊢
      omega
  | duplicate _ ih =>
    obtain ⟨u,us,rfl,rfl,eu⟩ := map_eq_cons_iff.mp e
    apply ih (ts:=u::u::us) (gs:=gs) (by rw [map_cons,map_cons,eu])
    · intro t ht
      exact ok t (by simpa using ht)
    · have small : u.2 ≤ 1 := by
        rcases ok u mem_cons_self with ⟨h,_⟩|⟨h,_⟩ <;> omega
      simp only [cost,map_cons,sum_cons] at cap ⊢
      omega
  | perm r _ ih =>
    obtain ⟨us,eq,perm⟩ := lift_perm r e
    rw [cost_perm perm] at cap
    exact ih eq (fun t ht => ok t (perm.mem_iff.mpr ht)) cap

theorem finish {N H b : Nat} {F : Bits → Bool} {p : Bits → Bits} {ts : List UnitCost}
    (pos : 0 < H) (s : Steps F b (ts.map Prod.fst))
    (inputs : ∀ u ∈ ts, Supply N p u)
    (cap : (ts.map Prod.snd).sum + b ≤ H) :
    ∃ E, solo N E < H ∧ ∃ c : Bool, ∀ x ∈ cube N, (E x ^^ c) = F (p x) := by
  obtain ⟨gs,us,eq,le,ok⟩ := load inputs
  exact assemble pos s eq ok (Nat.le_trans (Nat.add_le_add_right le b) cap)

end DeltaQuad
