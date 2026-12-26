import DeltaTriProblem
import DeltaTriShiftProof
import DeltaTriShear

/- Compile a recipe to a circuit whose output determines the recipe
   target. Input and intermediate polarities are absorbed at the next
   merge. This also handles the shifts in the four-input mixed base. -/
namespace DeltaTriTight
open List DeltaBase DeltaTriCheck
open DeltaSpec (value)

private def addr (n : Nat) (x : Vec) := (List.range n).map x

private def Available (n : Nat) (gs : List Cone.Gate) (u : Signal Vec) :=
  ∃ (w : Cone.Wire) (c : Bool), ∀ x, (Cone.read (addr n x) []
    (Cone.run (addr n x) [] gs) w ^^ c) = u x

private theorem bit {i n : Nat} (small : i<n) (c : Bool) :
    Available n [] (fun x => x i ^^ c) := by
  exact ⟨.input i,c,fun x => by simp [addr,Cone.read,small]⟩

private theorem direct {i n : Nat} (small : i<n) :
    Available n [] (fun x => x i) := by simpa using bit small false

private theorem compile {n b : Nat} {f : Signal Vec} {xs : List (Signal Vec)}
    (recipe : Recipe f b xs) (gs : List Cone.Gate) (bank : ∀ u ∈ xs, Available n gs u) :
    ∃ C : Cone.Circuit, C.gates.length + 1 ≤ gs.length + xs.length + b ∧
      ∀ x y, value C n x = value C n y → f x = f y := by
  induction recipe generalizing gs with
  | @terminal b u base =>
    obtain ⟨w,c,eq⟩ := bank u mem_cons_self
    refine ⟨⟨gs,w⟩,by simp,?_⟩
    intro x y hxy
    apply base
    intro v hv
    rw [mem_singleton.mp hv,←eq,←eq y]
    exact congrArg (fun a => a ^^ c) hxy
  | @merge b op u v rest _ ih =>
    obtain ⟨w,c,eu⟩ := bank u mem_cons_self
    obtain ⟨z,d,ev⟩ := bank v (mem_cons_of_mem _ mem_cons_self)
    let G : Cone.Gate := ⟨fun a b => op (a ^^ c) (b ^^ d),w,z⟩
    have next : ∀ g ∈ join op u v :: rest, Available n (G::gs) g := by
      intro g hg
      rcases mem_cons.mp hg with rfl|hg
      · refine ⟨.gate 0,false,fun x => ?_⟩
        rw [Bool.xor_false,join,←eu,←ev]
        rfl
      obtain ⟨r,s,eq⟩ := bank g (mem_cons_of_mem _ (mem_cons_of_mem _ hg))
      refine ⟨Aggregate.push [G].length r,s,fun x => ?_⟩
      rw [← eq x]
      exact congrArg (fun a => a ^^ s) (Aggregate.carry gs [G] (addr n x) [] r)
    obtain ⟨C,len,ok⟩ := ih (G::gs) next
    exact ⟨C,by simp only [length_cons] at len ⊢;omega,ok⟩
  | duplicate _ ih =>
    obtain ⟨C,len,ok⟩ := ih gs (fun u hu => bank u (by simpa using hu))
    exact ⟨C,by simp only [length_cons] at len ⊢;omega,ok⟩
  | perm p _ ih =>
    rw [p.length_eq]
    exact ih gs (fun u hu => bank u (p.mem_iff.mpr hu))

private theorem realize {m n b : Nat} {f : Wire} (recipe : Recipe f b (start m))
    (r : Vec → Point)
    (s : Available n [] (fun x => (r x).2.1)) (t : Available n [] (fun x => (r x).2.2))
    (fields : ∀ i < m, Available n [] (fun x => (r x).1 i)) :
    ∃ C : Cone.Circuit, C.gates.length + 1 ≤ m + 2 + b ∧
      ∀ x y, value C n x = value C n y → f (r x) = f (r y) := by
  have bank : ∀ u ∈ (start m).map (fun a => a ∘ r), Available n [] u := by
    intro u hu
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hu
    rcases mem_cons.mp ha with rfl|ha
    · exact s
    rcases mem_cons.mp ha with rfl|ha
    · exact t
    obtain ⟨i,hi,rfl⟩ := mem_map.mp ha
    exact fields i (mem_range.mp hi)
  obtain ⟨C,len,ok⟩ := compile (DeltaTriPrune.pull recipe r) [] bank
  exact ⟨C,by simpa [start] using len,ok⟩

/- Put the two hidden inputs in positions 0 and 2. -/
private def freeView (z : Vec) : Vec := fun i =>
  if i=0 then z 4 else if i=1 then z 5 else if i=2 then z 1 else z 3

private theorem free_id (p q : Bool) (z : Vec) :
    target 1 none p q (freeView z) (z 0) (z 2) = shifted p q z := by
  simp [target,DeltaTri.sums,DeltaTri.term,freeView,shifted,
    Bool.xor_comm,Bool.xor_left_comm]

private theorem free : Hard 1 none := by
  intro p q f enc b run
  change Recipe f b (start 4) at run
  let r : Vec → Point := fun z => (freeView z,z 0,z 2)
  have fields : ∀ i < 4, Available 6 [] (fun z => (r z).1 i) := by
    intro i hi
    obtain rfl|rfl|rfl|rfl : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    · exact direct (by decide : 4 < 6)
    · exact direct (by decide : 5 < 6)
    · exact direct (by decide : 1 < 6)
    · exact direct (by decide : 3 < 6)
  obtain ⟨C,len,res⟩ := realize run r (direct (by decide : 0 < 6))
    (direct (by decide : 2 < 6)) fields
  have ok : Encodes C 6 0 2 (shifted p q) := by
    intro x y agree eq
    have same : freeView y = freeView x := by
      funext j
      simp only [freeView,agree 1 (by decide) (by decide) (by decide),
        agree 3 (by decide) (by decide) (by decide),
        agree 4 (by decide) (by decide) (by decide),
        agree 5 (by decide) (by decide) (by decide)]
    have data : f (freeView x,x 0,x 2) = f (freeView y,y 0,y 2) := res x y eq
    rw [same] at data
    rw [←free_id p q x,←free_id p q y,same]
    exact enc _ _ _ _ _ data
  have := shifted_lower ok
  change 3 ≤ b
  omega

/- Complementary coefficients. After swapping the hidden arguments if
   necessary, shifting h by 1+p+q and k by q leaves the shear target
   up to a bit depending only on the visible pair. -/
private def fixed (a p q h k : Bool) := if a then k ^^ q else h ^^ ((true ^^ p) ^^ q)

private def pairView (u v : Bool) : Vec := fun i => if i=0 then u else v

private def mixedTarget (a p q u v h k : Bool) :=
  target 1 (some a) p q (pairView u v) (fixed a p q h k) (fixed (!a) p q h k)

private def shear (h k u v : Bool) :=
  (h && k) ^^ (h && (u && v)) ^^ (k && ((u && v) ^^ u))

set_option maxHeartbeats 2000000 in
private theorem same_shear : ∀ a p q u v h k r s : Bool,
    mixedTarget a p q u v h k = mixedTarget a p q u v r s →
    shear h k u v = shear r s u v := by
  decide +kernel

private theorem mixed (a : Bool) : Hard 1 (some a) := by
  intro p q f enc b run
  change Recipe f b (start 2) at run
  let r : Vec → Point := fun z =>
    (pairView (z 2) (z 3),fixed a p q (z 0) (z 1),fixed (!a) p q (z 0) (z 1))
  have hd (c : Bool) : Available 4 [] (fun z => fixed c p q (z 0) (z 1)) := by
    cases c
    · exact bit (by decide : 0 < 4) ((true ^^ p) ^^ q)
    · exact bit (by decide : 1 < 4) q
  have fields : ∀ i < 2, Available 4 [] (fun z => (r z).1 i) := by
    intro i hi
    obtain rfl|rfl : i=0 ∨ i=1 := by omega
    · exact direct (by decide : 2 < 4)
    · exact direct (by decide : 3 < 4)
  obtain ⟨C,len,res⟩ := realize run r (hd a) (hd (!a)) fields
  have ok : Encodes C 4 0 1 targetShear := by
    intro x y agree eq
    have e2 := agree 2 (by decide) (by decide) (by decide)
    have e3 := agree 3 (by decide) (by decide) (by decide)
    have data := res x y eq
    dsimp only [r] at data
    rw [←e2,←e3] at data
    change shear (x 0) (x 1) (x 2) (x 3) = shear (y 0) (y 1) (y 2) (y 3)
    rw [←e2,←e3]
    apply same_shear a p q
    exact enc _ _ _ _ _ data
  have := lowerShear ok
  change 2 ≤ b
  omega

theorem small (a : Option Bool) : Hard 1 a := by
  cases a with
  | none => exact free
  | some a => exact mixed a

end DeltaTriTight
