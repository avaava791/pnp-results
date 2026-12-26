import DeltaTokens
import DeltaExplicit

/- A complementary bound when many inputs are essential.
   Shared signals are evaluated once. All gates since the last
   duplication in each live subtree can be moved to a single port. -/
namespace DeltaCone
open List HalfFamily Cone Rewire DeltaBase DeltaRecipe DeltaTokens
open TailMin (solo fee solo_le solo_optimal)

def Context (p : Nat) (xs : List Item) : Prop :=
  ∀ src, ∃ gs, gs.length = p ∧ Ready src gs xs

def Hard (N H d : Nat) (F : Bits → Bool) :=
  solo N F = H ∧ ∀ E, solo N E < H → d ≤ fee N E F

variable {N H d b p : Nat} {F : Bits → Bool} {xs : List Item} {u : Item}

private theorem context_perm {ys : List Item} (ready : Context p xs)
    (e : xs.Perm ys) : Context p ys := by
  intro msg
  obtain ⟨gs,l,h⟩ := ready msg
  exact ⟨gs,l,fun v hv => h v (e.mem_iff.mpr hv)⟩

private theorem root (ok : Context p (u :: xs))
    (small : p + u.2 < H) : solo N u.1 < H := by
  obtain ⟨gs,len,can⟩ := ok (fun _ => [])
  obtain ⟨pre,w,l,h⟩ := can u mem_cons_self []
  have e := solo_le (n:=N) (D:=⟨pre ++ ([] ++ gs),w⟩) (f:=u.1) (fun x _ => h x)
  change solo N u.1 ≤ (pre ++ ([] ++ gs)).length at e
  simp only [length_append,length_nil] at e
  omega

private theorem cut_head (hard : Hard N H d F)
    (s : Steps F b ((u :: xs).map Prod.fst))
    (ok : Context p (u :: xs))
    (cap : p + cost (u :: xs) + (u :: xs).length + b ≤ H+1)
    (more : 2 ≤ (u :: xs).length + b) : u.2 ≤ H-d := by
  simp only [length_cons,cost,map_cons,sum_cons] at cap more
  have cheap := root (N:=N) (H:=H) ok (by omega)
  let src : Packet := fun x => [u.1 x]
  obtain ⟨gs,len,pre⟩ := ok src
  have now : Ready src gs (reset u :: xs) := by
    intro v hv
    rcases mem_cons.mp hv with rfl|h
    · intro front
      exact ⟨[],.message 0,rfl,fun _ => rfl⟩
    · exact pre _ (mem_cons_of_mem _ h)
  obtain ⟨B,size,eq⟩ := finish (xs:=reset u :: xs) s now
  have bound : fee N u.1 F ≤ B.gates.length :=
    TailMin.iff_le.mp ⟨B,Nat.le_refl _,fun x _ => eq x⟩
  have lower := hard.2 u.1 cheap
  simp only [length_cons,cost,map_cons,sum_cons,reset] at size
  omega

private theorem cut (hard : Hard N H d F) (s : Steps F b (xs.map Prod.fst))
    (ok : Context p xs) (cap : p + cost xs + xs.length + b ≤ H+1)
    (more : 2 ≤ xs.length+b) (mem : u ∈ xs) : u.2 ≤ H-d := by
  classical
  have pe := perm_cons_erase mem
  have eq : cost xs = cost (u :: xs.erase u) := cost_perm pe
  exact cut_head hard (Steps.perm (pe.map Prod.fst).symm s) (context_perm ok pe)
    (by rw [← eq,← pe.length_eq];exact cap) (by rw [← pe.length_eq];exact more)

private theorem account {fs : List (Signal Bits)}
    (hard : Hard N H d F) (s : Steps F b fs) (e : xs.map Prod.fst = fs)
    (ok : Context p xs) (cap : p + cost xs + xs.length + b ≤ H+1)
    (small : ∀ u ∈ xs, u.2 ≤ 2*(H-d)+1) :
    H ≤ p + (b+2)*(H-d)+1 := by
  induction s generalizing p xs with
  | terminal =>
    obtain ⟨gs,l,h⟩ := ok (fun _ => [])
    have st : Steps F 0 (xs.map Prod.fst) := by rw [e];exact .terminal
    obtain ⟨C,len,eq⟩ := finish st h
    have a := solo_le (n:=N) (D:=C) (f:=F) (fun x _ => eq x)
    have size := hard.1
    cases xs with
    | nil => contradiction
    | cons u us =>
      cases us with
      | cons => simp at e
      | nil =>
        have t := small u mem_cons_self
        simp only [cost,map_cons,map_nil,sum_cons,sum_nil,length_cons,length_nil] at len
        omega
  | @merge b g f r rest nxt ih =>
    cases xs with
    | nil => contradiction
    | cons u us =>
      cases us with
      | nil => simp at e
      | cons v vs =>
        simp only [map_cons,cons.injEq] at e
        obtain ⟨rfl,rfl,eq⟩ := e
        have old : Steps F b ((u::v::vs).map Prod.fst) := by
          rw [map_cons,map_cons,eq];exact .merge nxt
        have a := cut hard old ok cap (by simp;omega) (u:=u) mem_cons_self
        have c := cut hard old ok cap (by simp;omega) (u:=v) (mem_cons_of_mem _ mem_cons_self)
        apply ih (xs:=both g u v :: vs) (p:=p) (by rw [map_cons,eq])
        · intro src
          obtain ⟨gs,l,h⟩ := ok src
          exact ⟨gs,l,DeltaTokens.merge g h⟩
        · simp only [cost,map_cons,sum_cons,both,length_cons] at cap ⊢;omega
        · intro w hw
          rcases mem_cons.mp hw with rfl|hw
          · dsimp only;omega
          · exact small _ (mem_cons_of_mem _ (mem_cons_of_mem _ hw))
  | @duplicate b f rest nxt ih =>
    cases xs with
    | nil => contradiction
    | cons u us =>
      simp only [map_cons,cons.injEq] at e
      obtain ⟨rfl,eq⟩ := e
      have old : Steps F (b+1) ((u::us).map Prod.fst) := by
        rw [map_cons,eq];exact .duplicate nxt
      have c := cut_head hard old ok cap (by simp;omega)
      have now : Context (p+u.2) (reset u :: reset u :: us) := by
        intro src
        obtain ⟨gs,l,h⟩ := ok src
        obtain ⟨pre,len,live⟩ := DeltaTokens.duplicate h
        exact ⟨pre++gs,by rw [length_append,len,l,Nat.add_comm],live⟩
      have bound := ih (xs:=reset u :: reset u :: us) (by rw [map_cons,map_cons,eq]) now
        (by simp only [cost,map_cons,sum_cons,reset,length_cons] at cap ⊢;omega)
        (by
          intro v hv
          rcases mem_cons.mp hv with rfl|hv
          · exact Nat.zero_le _
          rcases mem_cons.mp hv with rfl|hv
          · exact Nat.zero_le _
          exact small _ (mem_cons_of_mem _ hv))
      rw [show b+1+2=b+2+1 by omega,Nat.succ_mul]
      omega
  | perm pe nxt ih =>
    obtain ⟨ys,h,pr⟩ := DeltaTokens.lift_perm pe e
    exact ih h (context_perm ok pr) (by rw [← cost_perm pr,← pr.length_eq];exact cap)
      (fun v hv => small v (pr.mem_iff.mpr hv))

/-- Each raw input has an influence witness on the full cube. -/
def Essential (N : Nat) (f : Bits → Bool) :=
  ∀ i < N, ∃ x ∈ cube N, ∃ y ∈ cube N,
    (∀ j < N, j ≠ i → x[j]?.getD false = y[j]?.getD false) ∧ f x ≠ f y

private theorem begin_raw (fs : List (Signal Bits))
    (simple : ∀ f ∈ fs, (∃ i : Nat, f = fun x => x[i]?.getD false) ∨
        (∃ c : Bool, f = fun _ => c)) :
    Context 0 (fs.map fun f => (f,0)) := by
  intro src
  refine ⟨[],rfl,?_⟩
  intro u hu front
  obtain ⟨f,hf,rfl⟩ := mem_map.mp hu
  rcases simple f hf with ⟨i,rfl⟩|⟨c,rfl⟩
  · exact ⟨[],.input i,rfl,fun _ => rfl⟩
  · exact ⟨[],.fixed c,rfl,fun _ => rfl⟩

private theorem leaves (fs : List (Signal Bits)) : cost (fs.map fun f => (f,0)) = 0 := by
  induction fs with
  | nil => rfl
  | cons a fs ih => simp [cost] at ih ⊢;exact ih

/-- For full support, each excess use can account for at most H-d gates.
    The two inputs of the final gate contribute two further terms. -/
theorem bound (hard : Hard N H d F) (essential : Essential N F) :
    N ≤ H+1 ∧ H ≤ (H+1-N+2)*(H-d)+1 := by
  obtain ⟨C,size,ok⟩ := solo_optimal N F
  rw [hard.1] at size
  let inp := fun x : Bits => x.take N
  let V : Bits → Bool := fun x => eval C (inp x) []
  have agree (x : Bits) (hx : x ∈ cube N) : V x = F x := by
    have l := (cube_mem _ _).mp hx
    unfold V inp;rw [take_of_length_le (by omega)];exact ok x hx
  have hV : Hard N H d V := by
    have same : solo N V = solo N F := by
      apply Nat.le_antisymm
      · rw [hard.1,← size]
        exact solo_le (D:=C) (fun x hx => (ok x hx).trans (agree x hx).symm)
      · obtain ⟨K,l,h⟩ := solo_optimal N V
        rw [← l]
        exact solo_le (D:=K) (fun x hx => (h x hx).trans (agree x hx))
    refine ⟨same.trans hard.1,fun E he => Nat.le_trans (hard.2 E he) ?_⟩
    obtain ⟨K,l,h⟩ := TailMin.optimal N E V
    exact TailMin.iff_le.mp ⟨K,Nat.le_of_eq l,fun x hx => (h x hx).trans (agree x hx)⟩
  let raw := fun (i : Nat) (x : Bits) => x[i]?.getD false
  have need : Needs V raw N := by
    intro i hi
    obtain ⟨x,hx,y,hy,r,t⟩ := essential i hi
    exact ⟨x,y,r,by rw [agree x hx,agree y hy];exact t⟩
  obtain ⟨b,ys,lp,all,s⟩ := DeltaRecipe.start C inp
  rw [size] at lp
  have allowed (f : Signal Bits) (h : f ∈ ys) : Allowed raw N f := by
    rcases all f h with ⟨i,rfl⟩|e
    · by_cases l : i < N
      · exact .inl ⟨i,l,by funext x;simp [inp,raw,l]⟩
      · exact .inr ⟨false,by funext x;simp [inp,getElem?_take,l]⟩
    · exact .inr e
  have many := DeltaRecipe.inputs s need allowed
  have start := begin_raw ys (by
    intro f h
    rcases allowed f h with ⟨j,_,e⟩|e
    · exact .inl ⟨j,e⟩
    · exact .inr e)
  have z := account hV s (by simp [Function.comp_def]) start
    (by rw [leaves,length_map];omega)
    (by intro x hx; obtain ⟨_,_,rfl⟩ := mem_map.mp hx; exact Nat.zero_le _)
  refine ⟨by omega,?_⟩
  have t := Nat.mul_le_mul_right (H-d) (show b+2 ≤ H+1-N+2 by omega)
  omega

end DeltaCone
