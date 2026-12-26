import SmallMasks

/- Cut the last four gates into a pair of formulas over the previous
   wires. Each child may use the entire preceding circuit. The two costs
   below charge that preceding circuit independently on each side. -/
namespace SmallSplit
open List HalfFamily MaskSpec MaskShapes SmallMasks Cone TailMin Ports

def Cost (n u a : Nat) :=
  ∃ E : Circuit, E.gates.length = a ∧ mask n (fun x => eval E x []) = u

variable {n a d t u v H k : Nat} {s : List Nat} {q : Bits → Bool}

theorem leaf (av : Available n s a) (h : f0 s t) : Cost n t a := by
  obtain ⟨gs,sz,p⟩ := av
  obtain ⟨w,e⟩ := p _ h
  exact ⟨⟨gs,w⟩,sz,e⟩

theorem first (av : Available n s a) (h : f1 s t) : Cost n t (a+1) :=
  leaf (extend av h) mem_cons_self

theorem second (av : Available n s a) (h : f2 s t) : Cost n t (a+2) := by
  obtain ⟨u,hu,v,hv,e⟩ := h
  exact first (extend av hv) ⟨u,mem_cons_of_mem _ hu,v,mem_cons_self,e⟩

theorem inject (z : Nat) (h : f1 s t) : f1 (z::s) t := by
  obtain ⟨u,hu,v,hv,e⟩ := h
  exact ⟨u,mem_cons_of_mem _ hu,v,mem_cons_of_mem _ hv,e⟩

theorem third (av : Available n s a) (h : f3 s t) : Cost n t (a+3) := by
  rcases h with ⟨x,hx,v,⟨y,hy,u,hu,e⟩,p⟩|⟨u,hu,v,hv,p⟩
  · have at_v : MaskSpec.step (u::s) v := ⟨y,mem_cons_of_mem _ hy,u,mem_cons_self,e⟩
    exact first (extend (extend av hu) at_v)
      ⟨x,mem_cons_of_mem _ (mem_cons_of_mem _ hx),v,mem_cons_self,p⟩
  · exact first (extend (extend av hu) (inject u hv))
      ⟨u,mem_cons_of_mem _ mem_cons_self,v,mem_cons_self,p⟩

theorem join (left : Cost n u a) (right : Cost n v d)
    (h : mask n q ∈ codes u v) : One n q (d+1) a := by
  obtain ⟨U,lu,rfl⟩ := left
  obtain ⟨V,lv,rfl⟩ := right
  obtain ⟨op,ok⟩ := decode h
  refine ⟨U,⟨KeepChild.patch op V,.gate 0⟩,Nat.le_of_eq lu,?_,?_⟩
  · change (KeepChild.patch op V).length ≤ d+1
    rw [KeepChild.patch_size,lv]
    exact Nat.le_refl _
  · intro x hx
    have p : eval ⟨KeepChild.patch op V,.gate 0⟩ x [eval U x []] =
        op (eval U x []) (eval V x []) :=
      KeepChild.supplies U V op x 0
    exact p.trans (ok x hx)

/- A quantitative split with no assumption on essential support. -/
theorem four_tail (av : Available n s a) (h : reach s 4 (mask n q)) :
    One n q (a+1) (a+3) ∨ One n q (a+2) (a+2) := by
  rcases four h with ⟨x,hx,y,hy,e⟩|⟨x,hx,y,hy,e⟩
  · exact .inl (join (third av hy) (leaf av hx) (sw e))
  · exact .inr (join (second av hy) (first av hx) (sw e))

theorem four_plus (sz : solo n q = a+4) :
    One n q (a+1) (a+3) ∨ One n q (a+2) (a+2) := by
  obtain ⟨s',av,h⟩ := take_prefix (initial n) a (d:=4) (from_solo sz)
  rw [Nat.zero_add] at av
  exact four_tail av h

theorem at_one (sz : solo n q = 1) : One n q 1 0 := by
  obtain ⟨x,hx,y,hy,e⟩ := one (from_solo sz)
  exact join (leaf (initial n) hx) (leaf (initial n) hy) e

theorem at_two (sz : solo n q = 2) : One n q 1 1 := by
  obtain ⟨x,hx,y,hy,e⟩ := two (from_solo sz)
  exact join (first (initial n) hy) (leaf (initial n) hx) (sw e)

theorem at_three (sz : solo n q = 3) : One n q 1 2 ∨ One n q 2 1 := by
  rcases three (from_solo sz) with ⟨x,hx,y,hy,e⟩|⟨x,hx,y,hy,e⟩
  · exact .inl (join (second (initial n) hy) (leaf (initial n) hx) (sw e))
  · exact .inr (join (first (initial n) hx) (first (initial n) hy) e)

theorem small (sz : solo n q = H) (pos : 1 ≤ H) (cap : H ≤ 4) (many : 2 ≤ k) :
    ∃ a d, a ≤ H-1 ∧ One n q d a ∧ a+k*d ≤ H+(k-1)*((H+1)/2) := by
  have hs : H = 1 ∨ H = 2 ∨ H = 3 ∨ H = 4 := by omega
  rcases hs with rfl|rfl|rfl|rfl
  · exact ⟨0,1,by omega,at_one sz,by omega⟩
  · exact ⟨1,1,by omega,at_two sz,by omega⟩
  · rcases at_three sz with h|h
    · exact ⟨2,1,by omega,h,by omega⟩
    · exact ⟨1,2,by omega,h,by omega⟩
  · rcases four_plus (a:=0) sz with h|h
    · exact ⟨3,1,by omega,h,by omega⟩
    · exact ⟨2,2,by omega,h,by omega⟩

theorem large (sz : solo n q = H) (pos : 5 ≤ H) (many : 2 ≤ k) :
    ∃ a d, a ≤ H-1 ∧ One n q d a ∧ a+k*d ≤ (H-2)+k*(H-2) := by
  obtain ⟨r,rfl⟩ : ∃ r, H = r + 4 := ⟨H-4,by omega⟩
  rw [show r+4-2 = r+2 by omega]
  rcases four_plus sz with h|h
  · refine ⟨r+3,r+1,by omega,h,?_⟩
    rw [Nat.mul_succ k (r+1)]
    omega
  · exact ⟨r+2,r+2,by omega,h,Nat.le_refl _⟩

end SmallSplit
