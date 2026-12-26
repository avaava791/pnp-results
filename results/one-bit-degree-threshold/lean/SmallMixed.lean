import SmallFace

/- Obstruction to a read-once formula. In a saturated source bound every
   essential input belongs to one child. Two coordinates of the face
   belong to the same child. Odd parity forces injectivity in that child
   on both slices, so the third coordinate also has to belong to it.
   Descending gives a contradiction regardless of the remaining inputs. -/
namespace SmallMixed
open List HalfFamily Cone Rows SmallFace
variable {n i j k : Nat} {s : List Nat} {E U V : Circuit} {op : Bool → Bool → Bool}
  {f : Bits → Bool} {x : Bits}

def signal (C : Circuit) (x : Bits) := eval C x []
def Live (E : Circuit) (s : List Nat) :=
  ∀ a ∈ s, ∃ x, signal E (flip x a) ≠ signal E x

theorem distinct (h : Edge f x i j) : i ≠ j := by
  intro eq
  subst j
  have e : flip (flip x i) i = x := by
    by_cases lt : i < x.length
    · exact flip_involutive _ _ lt
    · have same : flip x i = x := set_eq_of_length_le (Nat.le_of_not_lt lt)
      rw [same,same]
  exact h (by rw [e,Bool.xor_comm])

theorem preserves (p : Bool → Bool) (a b c d : Bool)
    (h : (p a ^^ p b) ≠ (p c ^^ p d)) :
    (a ^^ b) ≠ (c ^^ d) ∧ (p a ^^ p b) = (a ^^ b) := by
  have ne : p false ≠ p true := by
    intro eq
    have fixed (z : Bool) : p z = p true := by cases z <;> simp [eq]
    exact h (by rw [fixed a,fixed b,fixed c,fixed d])
  have e (u v : Bool) : (p u ^^ p v) = (u ^^ v) := by
    cases u <;> cases v <;> cases hf : p false <;> cases ht : p true <;>
      simp_all
  rw [e a b,e c d] at h
  exact ⟨h,e a b⟩

theorem edge (val : ∀ x, signal E x = op (signal U x) (signal V x))
    (ni : ¬Depends V i) (nj : ¬Depends V j) (h : Edge (signal E) x i j) :
    Edge (signal U) x i j ∧
      (signal E x ^^ signal E (flip x i)) = (signal U x ^^ signal U (flip x i)) := by
  have oi (y : Bits) : signal V (flip y i) = signal V y := off ni _ _
  have oj (y : Bits) : signal V (flip y j) = signal V y := off nj _ _
  simp only [Edge,val,oi,oj] at h ⊢
  exact preserves (fun a => op a (signal V x)) _ _ _ _ h

theorem descend (val : ∀ x, signal E x = op (signal U x) (signal V x))
    (no_overlap : Depends U k → ¬ Depends V k)
    (ni : ¬Depends V i) (nj : ¬Depends V j) (tri : Face n (signal E) i j k) :
    Depends U k ∧ Face n (signal U) i j k := by
  obtain ⟨x,hx,u,v,a,b,c,d⟩ := tri
  have m := edge val ni nj u
  have w := edge val ni nj v
  have needed : Depends U k := by
    apply Classical.byContradiction
    intro nk
    apply a
    rw [m.2,w.2,commute x i k]
    unfold signal
    rw [off nk,off nk]
  have nk : ¬ Depends V k := by
    -- Disjointness is supplied by the source count.
    exact no_overlap needed
  exact ⟨needed,x,hx,m.1,w.1,(edge val ni nk a).1,(edge val ni nk b).1,
    (edge val nj nk c).1,(edge val nj nk d).1⟩

theorem either (live : Live E s) (val : ∀ x, signal E x = op (signal U x) (signal V x))
    (hi : i ∈ s) : Depends U i ∨ Depends V i := by
  obtain ⟨x,d⟩ := live _ hi
  by_cases hu : signal U (flip x i) = signal U x
  · refine .inr ⟨x,[],?_⟩
    intro h
    change signal V (flip x i) = signal V x at h
    exact d (by rw [val,val,hu,h])
  · exact .inl ⟨x,[],hu⟩

theorem partition (nd : s.Nodup) (live : Live E s)
    (size : s.length = U.gates.length + V.gates.length + 2)
    (val : ∀ x, signal E x = op (signal U x) (signal V x)) :
    (seen U s).length = U.gates.length + 1 ∧
    (∀ a ∈ s, Depends U a → ¬ Depends V a) ∧ Live U (seen U s) := by
  have p : (seen U s).length + (missed U s).length = s.length :=
    Sharing.complement_count _ _
  have a := count nd U
  have md : (missed U s).Nodup := nd.sublist filter_sublist
  have cover (j) (hj : j ∈ missed U s) : Depends V j :=
    (either live val (miss_mem.mp hj).1).resolve_left (miss_mem.mp hj).2
  have b := Cone.bound V _ md cover
  have excl (j) (_ : j ∈ s) (hu : Depends U j) : ¬Depends V j := by
    intro hv
    have hm : j ∉ missed U s := fun m => (miss_mem.mp m).2 hu
    have x := Cone.bound V (j :: missed U s) (nodup_cons.mpr ⟨hm,md⟩) (by
      intro z hz
      rcases mem_cons.mp hz with rfl|m
      · exact hv
      · exact cover _ m)
    rw [length_cons] at x
    omega
  refine ⟨by omega,excl,?_⟩
  intro j hj
  obtain ⟨mem,hu⟩ := seen_mem.mp hj
  obtain ⟨x,d⟩ := live j mem
  refine ⟨x,?_⟩
  intro eq
  have v : signal V (flip x j) = signal V x := off (excl j mem hu) _ _
  exact d (by rw [val,val,eq,v])

def Contains (n : Nat) (E : Circuit) (s : List Nat) :=
  ∃ i ∈ s, ∃ j ∈ s, ∃ k ∈ s, Face n (signal E) i j k

theorem child (nd : s.Nodup) (live : Live E s)
    (size : s.length = U.gates.length + V.gates.length + 2)
    (val : ∀ x, signal E x = op (signal U x) (signal V x))
    (hi : i ∈ s) (hj : j ∈ s) (hk : k ∈ s) (ui : Depends U i) (uj : Depends U j)
    (tri : Face n (signal E) i j k) : Contains n U (seen U s) := by
  obtain ⟨_,excl,_⟩ := partition nd live size val
  obtain ⟨uk,h⟩ := descend val (excl k hk) (excl i hi ui) (excl j hj uj) tri
  exact ⟨i,seen_mem.mpr ⟨hi,ui⟩,j,seen_mem.mpr ⟨hj,uj⟩,k,seen_mem.mpr ⟨hk,uk⟩,h⟩

theorem choose_child (nd : s.Nodup) (live : Live E s)
    (size : s.length = U.gates.length + V.gates.length + 2)
    (val : ∀ x, signal E x = op (signal U x) (signal V x))
    (tri : Contains n E s) :
    Contains n U (seen U s) ∨ Contains n V (seen V s) := by
  obtain ⟨i,hi,j,hj,k,hk,h⟩ := tri
  have swap : ∀ x, signal E x = (fun a b => op b a) (signal V x) (signal U x) := val
  have rev : s.length = V.gates.length + U.gates.length + 2 := by omega
  rcases either live val hi with ui|vi <;> rcases either live val hj with uj|vj
  · exact .inl (child nd live size val hi hj hk ui uj h)
  · rcases either live val hk with uk|vk
    · exact .inl (child nd live size val hi hk hj ui uk (SmallFace.reverse h))
    · exact .inr (child (op:=fun a b => op b a) nd live rev swap hj hk hi vj vk (SmallFace.rotate h))
  · rcases either live val hk with uk|vk
    · exact .inl (child nd live size val hj hk hi uj uk (SmallFace.rotate h))
    · exact .inr (child (op:=fun a b => op b a) nd live rev swap hi hk hj vi vk (SmallFace.reverse h))
  · exact .inr (child (op:=fun a b => op b a) nd live rev swap hi hj hk vi vj h)

theorem impossible (nd : s.Nodup) (live : Live E s)
    (full : s.length = E.gates.length + 1) (tri : Contains n E s) : False := by
  induction len : E.gates.length using Nat.strongRecOn generalizing E s with
  | ind len ih =>
    have pos : 0 < E.gates.length := by
      obtain ⟨i,hi,j,hj,k,hk,x,_,h,_⟩ := tri
      have pair : [i,j].Nodup := by simp [distinct h]
      have le := pair.length_le_of_subset (show [i,j] ⊆ s by
        intro v hv
        simp only [mem_cons,not_mem_nil,or_false] at hv
        rcases hv with rfl|rfl <;> assumption)
      change 2 ≤ s.length at le
      omega
    obtain ⟨U,V,op,l,val⟩ := FullTree.split_root (C:=E) nd full live pos
    have v : ∀ x, signal E x = op (signal U x) (signal V x) := val
    have size : s.length = U.gates.length + V.gates.length + 2 := by omega
    rcases choose_child nd live size v tri with left|right
    · obtain ⟨sz,_,lv⟩ := partition nd live size v
      exact ih U.gates.length (by omega) (nd.sublist filter_sublist) lv sz left rfl
    · have rev : s.length = V.gates.length + U.gates.length + 2 := by omega
      have w : ∀ x, signal E x = (fun a b => op b a) (signal V x) (signal U x) := val
      obtain ⟨sz,_,lv⟩ := partition (op:=fun a b => op b a) nd live rev w
      exact ih V.gates.length (by omega) (nd.sublist filter_sublist) lv sz right rfl

theorem face (nd : s.Nodup) (live : ∀ a ∈ s, ∃ x ∈ cube n, f (flip x a) ≠ f x)
    (hi : i ∈ s) (hj : j ∈ s) (hk : k ∈ s) (tri : Face n f i j k)
    (ok : ∀ x ∈ cube n, eval E x [] = f x) : s.length ≤ E.gates.length := by
  have e : Live E s := by
    intro a ha
    obtain ⟨x,hx,d⟩ := live a ha
    refine ⟨x,?_⟩
    unfold signal
    rw [ok _ (flip_mem hx a),ok x hx]
    exact d
  have b := Cone.bound E s nd (fun a ha => by
    obtain ⟨x,hx⟩ := e a ha
    exact ⟨x,[],hx⟩)
  exact Nat.le_of_not_lt (fun lt => impossible nd e (by omega)
    ⟨i,hi,j,hj,k,hk,face_congr (fun x hx => (ok x hx).symm) tri⟩)

theorem obstruction (nd : s.Nodup) (live : ∀ a ∈ s, ∃ x ∈ cube n, f (flip x a) ≠ f x)
    (tri : Triangle n f s) (ok : ∀ x ∈ cube n, eval E x [] = f x) :
    s.length ≤ E.gates.length := by
  obtain ⟨i,hi,j,hj,k,hk,a,b,c⟩ := tri
  exact face nd live hi hj hk (from_mixed a b c) ok

end SmallMixed
