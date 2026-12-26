import Aggregate
import Bank

/- Source-count equality leaves no room for a gate consumed from
   both sides of a partition. Reconstruct the two DAGs while tracing
   backward. Gate index 0 is always the most recently computed gate. -/
namespace FullTree
open List Cone HalfFamily

def value (gs : List Gate) (w : Wire) (x : Bits) :=
  Cone.read x [] (run x [] gs) w

def Live (gs : List Gate) (ws : List Wire) (s : List Nat) :=
  ∀ i ∈ s, ∃ x : Bits, ∃ w ∈ ws, value gs w (flip x i) ≠ value gs w x

def Build (gs : List Gate) (ws : List Wire) (k : Nat) :=
  ∃ (ds : List Gate) (tr : Wire → Wire), ds.length = k ∧
    ∀ w ∈ ws, ∀ x, value ds (tr w) x = value gs w x

variable {s : List Nat} {g : Gate} {gs : List Gate} {ws as bs : List Wire}

theorem sources (nd : s.Nodup) (live : Live gs ws s) :
    s.length ≤ gs.length + ws.length := by
  apply Bank.bank _ _ _ nd
  intro i hi
  obtain ⟨x,w,hw,v⟩ := live i hi
  exact ⟨x,fun eq => v (map_inj_left.mp eq w hw)⟩

theorem down {x y : Bits} {w : Wire} (hw : w ∈ ws)
    (diff : value (g::gs) w y ≠ value (g::gs) w x) :
    ∃ u ∈ step g ws, value gs u y ≠ value gs u x := by
  by_cases hw0 : w = .gate 0
  · subst w
    by_cases l : value gs g.left y = value gs g.left x
    · refine ⟨g.right,by simp [step,hw],?_⟩
      intro r
      have e := congr (congrArg g.op l) r
      exact diff e
    · exact ⟨g.left,by simp [step,hw],l⟩
  · refine ⟨older w,kept _ _ hw hw0,?_⟩
    unfold value at diff
    rw [run,run,read_older _ _ _ _ _ hw0,read_older _ _ _ _ _ hw0] at diff
    exact diff

theorem descend (live : Live (g::gs) ws s) : Live gs (step g ws) s := by
  intro i hi
  obtain ⟨x,w,hw,v⟩ := live i hi
  exact ⟨x,down hw v⟩

theorem used (nd : s.Nodup) (full : s.length = (g::gs).length + ws.length)
    (live : Live (g::gs) ws s) : Wire.gate 0 ∈ ws := by
  apply Classical.byContradiction
  intro no
  have le := sources nd (descend live)
  simp only [step,ite_eq_right no,length_map] at le
  rw [length_cons] at full
  omega

theorem exclusive (nd : s.Nodup) (full : s.length = gs.length + (as ++ bs).length)
    (live : Live gs (as ++ bs) s) {w : Wire} (left : w ∈ as) : w ∉ bs := by
  intro right
  have smaller : Live gs (as ++ bs.erase w) s := by
    intro i hi
    obtain ⟨x,u,hu,v⟩ := live i hi
    refine ⟨x,u,?_,v⟩
    by_cases eq : u = w
    · subst u
      exact mem_append_left _ left
    · simpa only [mem_append,mem_erase_of_ne eq] using hu
  have le := sources nd smaller
  have positive := length_pos_of_mem right
  rw [length_append,length_erase_of_mem right] at le
  rw [length_append] at full
  omega

def charge (ws : List Wire) : Nat := if .gate 0 ∈ ws then 1 else 0

theorem step_bound (g : Gate) (ws : List Wire) :
    (step g ws).length ≤ ws.length + charge ws := by
  by_cases u : Wire.gate 0 ∈ ws
  · simpa only [charge,ite_eq_left u] using step_size g ws
  · simp [charge,step,u]

theorem extend {k : Nat} (b : Build gs (step g ws) k) :
    Build (g::gs) ws (k + charge ws) := by
  obtain ⟨ds,tr,l,v⟩ := b
  by_cases u : Wire.gate 0 ∈ ws
  · let q := Gate.mk g.op (tr g.left) (tr g.right)
    let tr' := fun w => if w = Wire.gate 0 then Wire.gate 0 else Aggregate.push 1 (tr (older w))
    refine ⟨q::ds,tr',by simp [l,charge,u],?_⟩
    intro w hw x
    by_cases eq : w = .gate 0
    · subst w
      have h := congr (congrArg g.op (v g.left (by simp [step,u]) x))
        (v g.right (by simp [step,u]) x)
      exact h
    · have cr : value (q::ds) (tr' w) x = value ds (tr (older w)) x := by
        simp only [tr',ite_eq_right eq]
        exact Aggregate.carry ds [q] x [] (tr (older w))
      rw [cr,v _ (kept _ _ hw eq)]
      unfold value
      rw [run,read_older _ _ _ _ _ eq]
  · refine ⟨ds,fun w => tr (older w),by simp [l,charge,u],?_⟩
    intro w hw x
    have eq : w ≠ .gate 0 := fun e => u (e ▸ hw)
    dsimp only
    rw [v _ (kept _ _ hw eq)]
    unfold value
    rw [run,read_older _ _ _ _ _ eq]

theorem disjoint (nd : s.Nodup) (full : s.length = gs.length + (as ++ bs).length)
    (live : Live gs (as ++ bs) s) :
    ∃ a b, a+b = gs.length ∧ Build gs as a ∧ Build gs bs b := by
  induction gs generalizing as bs with
  | nil =>
    exact ⟨0,0,rfl,⟨[],id,rfl,fun _ _ _ => rfl⟩,⟨[],id,rfl,fun _ _ _ => rfl⟩⟩
  | cons g gs ih =>
    have fees : charge as + charge bs = 1 := by
      by_cases l : Wire.gate 0 ∈ as
      · have r := exclusive nd full live l
        simp [charge,l,r]
      · have r := (mem_append.mp (used nd full live)).resolve_left l
        simp [charge,l,r]
    have below : Live gs (step g as ++ step g bs) s := by
      intro i hi
      obtain ⟨x,w,hw,v⟩ := live i hi
      rcases mem_append.mp hw with h|h
      · obtain ⟨u,hu,d⟩ := down h v
        exact ⟨x,u,mem_append_left _ hu,d⟩
      · obtain ⟨u,hu,d⟩ := down h v
        exact ⟨x,u,mem_append_right _ hu,d⟩
    have eq : s.length = gs.length + (step g as ++ step g bs).length := by
      have le := sources nd below
      have l := step_bound g as
      have r := step_bound g bs
      rw [length_cons,length_append] at full
      rw [length_append] at le ⊢
      omega
    obtain ⟨a,b,sz,left,right⟩ := ih eq below
    exact ⟨a+charge as,b+charge bs,by rw [length_cons];omega,extend left,extend right⟩

theorem split_root {C : Circuit} {s : List Nat} (nd : s.Nodup)
    (full : s.length = C.gates.length + 1)
    (live : ∀ a ∈ s, ∃ x : Bits, eval C (flip x a) [] ≠ eval C x [])
    (pos : 0 < C.gates.length) :
    ∃ (U V : Circuit) (op : Bool → Bool → Bool),
      U.gates.length + V.gates.length + 1 = C.gates.length ∧
      ∀ x : Bits, eval C x [] = op (eval U x []) (eval V x []) := by
  obtain ⟨gs,w⟩ := C
  cases gs with
  | nil => contradiction
  | cons g gs =>
    have main : Live (g::gs) [w] s := by
      intro a ha
      obtain ⟨x,d⟩ := live a ha
      exact ⟨x,w,mem_cons_self,d⟩
    have eq : Wire.gate 0 = w := mem_singleton.mp (used nd full main)
    subst w
    have both : Live gs ([g.left] ++ [g.right]) s := by
      simpa [step] using descend main
    have length : s.length = gs.length + ([g.left] ++ [g.right]).length := by
      simpa using full
    obtain ⟨a,b,sz,⟨us,u,lu,vu⟩,⟨vs,v,lv,vv⟩⟩ := disjoint nd length both
    refine ⟨⟨us,u g.left⟩,⟨vs,v g.right⟩,g.op,?_,?_⟩
    · change us.length + vs.length + 1 = gs.length + 1
      rw [lu,lv,sz]
    · intro x
      have h := congr (congrArg g.op (vu g.left mem_cons_self x)) (vv g.right mem_cons_self x)
      exact h.symm

end FullTree
