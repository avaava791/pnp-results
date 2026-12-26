import SmallCore

/- After two gates, decompose the remaining four as in SmallSplit.
   The two children may use neither, one, or both of the older gates.
   A common second gate can itself be sent to the tail. -/
namespace SmallSix
open List HalfFamily MaskSpec MaskShapes SmallMasks SmallSplit SmallCore Cone TailMin Ports

variable {n a d t u v g h b x y k : Nat} {s : List Nat} {q f : Bits → Bool}

def Private (n : Nat) (f : Bits → Bool) (t d : Nat) :=
  ∃ F : Aggregate.Fn, Aggregate.Realizes d F ∧ mask n (fun x => F x [f x]) = t

theorem pin (eq : mask n f = h) (hx : x ∈ h :: raw n) : Private n f x 0 := by
  rcases mem_cons.mp hx with rfl|hx
  · exact ⟨_,Aggregate.port,eq⟩
  rcases mem_cons.mp hx with rfl|hx
  · have r : Aggregate.Realizes 0 (fun _ _ => false) :=
      fun _ => ⟨[],.fixed false,rfl,fun _ _ => rfl⟩
    exact ⟨_,r,constant n false⟩
  · obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    exact ⟨_,Aggregate.raw i,rfl⟩

theorem add (l : Private n f u a) (r : Private n f v d) (e : t ∈ codes u v) :
    Private n f t (a+d+1) := by
  obtain ⟨_,p,rfl⟩ := l
  obtain ⟨_,w,rfl⟩ := r
  obtain ⟨op,val⟩ := encode e
  exact ⟨_,Aggregate.join p w op,val⟩

theorem pin1 (eq : mask n f = h) (hx : f1 (h :: raw n) x) : Private n f x 1 := by
  obtain ⟨u,hu,v,hv,e⟩ := hx
  exact add (pin eq hu) (pin eq hv) e

theorem share (ch : Cost n h 2) (ha : f1 (h :: raw n) a) (hv : f2 (h :: raw n) v)
    (e : mask n q ∈ codes a v) : Good n q := by
  obtain ⟨U,sz,rfl⟩ := ch
  obtain ⟨x,hx,y,hy,p⟩ := hv
  obtain ⟨_,l,rfl⟩ := pin1 rfl ha
  obtain ⟨_,r,rfl⟩ := add (pin rfl hx) (pin1 rfl hy) p
  obtain ⟨op,ok⟩ := decode e
  obtain ⟨D,dl,dv⟩ := Aggregate.circuit (Aggregate.join l r op)
  exact .inl ⟨U,D,by omega,Nat.le_of_eq dl,fun x hx => (dv x _).trans (ok x hx)⟩

theorem classify (hg : f1 s g) (hh : f1 (g::s) h) (hv : f2 (h::g::s) v) :
    f2 (g::s) v ∨ f2 (h::s) v ∨
    (∃ y ∈ s, ∃ z ∈ codes g y, v ∈ codes z h) ∨
    (∃ y ∈ s, ∃ z ∈ codes h y, v ∈ codes z g) ∨
    (∃ y ∈ s, ∃ z ∈ codes g h, v ∈ codes z y) := by
  rcases split2 hh hv with u|⟨z,hz,w⟩|⟨x,hx,y,hy,z,hz,w⟩
  · exact .inl u
  · rcases split1 hg hz with m|⟨y,my,e⟩
    · exact .inr (.inl ⟨h,mem_cons_self,z,inject h m,w⟩)
    · exact .inr (.inr (.inl ⟨y,my,z,e,sw w⟩))
  · rcases mem_cons.mp hx with rfl|px <;> rcases mem_cons.mp hy with rfl|py
    · obtain ⟨u,hu,_⟩ := hg
      exact .inr (.inr (.inl ⟨u,hu,_,by simp [codes],absorb (sw hz) (sw w)⟩))
    · exact .inr (.inr (.inr (.inr ⟨_,py,z,sw hz,w⟩)))
    · exact .inr (.inr (.inr (.inl ⟨_,px,z,hz,w⟩)))
    · exact .inr (.inl ⟨y,mem_cons_of_mem _ py,z,
        ⟨h,mem_cons_self,x,mem_cons_of_mem _ px,hz⟩,sw w⟩)

theorem balanced (ca : Cost n a 3) (cv : Cost n v 3) (e : mask n q ∈ codes a v) :
    Good n q := .inl (SmallSplit.join ca cv e)

theorem independent (hg : f1 (raw n) g) (hh : f1 (raw n) h)
    (ha : a ∈ codes g h) (hv : f2 (h::g::raw n) v)
    (e : mask n q ∈ codes a v) : Good n q := by
  have av := initial n
  have cg := first av hg
  have ch := first av hh
  have ca := paste cg ch ha
  rcases classify hg (inject g hh) hv with m|m|⟨y,my,z,hz,w⟩|⟨y,my,z,hz,w⟩|⟨y,my,z,hz,w⟩
  · exact balanced ca (second (extend av hg) m) e
  · exact balanced ca (second (extend av hh) m) e
  · exact ind_pair cg ch (leaf av my) ha hz w e
  · exact ind_pair ch cg (leaf av my) (sw ha) hz w e
  · exact ind_both cg ch (leaf av my) ha hz w e

theorem dependent (hg : f1 (raw n) g) (hb : b ∈ raw n) (hx : x ∈ raw n)
    (hh : h ∈ codes g b) (ha : a ∈ codes h x) (hv : f2 (h::g::raw n) v)
    (e : mask n q ∈ codes a v) : Good n q := by
  have av := initial n
  have cg := first av hg
  have cb := leaf av hb
  have cx := leaf av hx
  have ch := paste cg cb hh
  have ca := paste ch cx ha
  have sh : f1 (g::raw n) h := ⟨g,mem_cons_self,b,mem_cons_of_mem _ hb,hh⟩
  rcases classify hg sh hv with m|m|⟨y,my,z,hz,w⟩|⟨y,my,z,hz,w⟩|⟨y,my,z,hz,w⟩
  · exact balanced ca (second (extend av hg) m) e
  · exact share ch ⟨h,mem_cons_self,x,mem_cons_of_mem _ hx,ha⟩ m e
  · exact dep_right cg cb cx (leaf av my) hh ha hz w e
  · exact dep_left cg cb cx (leaf av my) hh ha hz w e
  · exact balanced ca (paste (paste cg cb (absorb hh hz)) (leaf av my) w) e

theorem split (hg : f1 (raw n) g) (hh : f1 (g::raw n) h)
    (ha : f1 (h::g::raw n) a) (hv : f2 (h::g::raw n) v)
    (e : mask n q ∈ codes a v) : Good n q := by
  have av := initial n
  have cv := second (extend (extend av hg) hh) hv
  have cheap (ca : Cost n a 2) : Good n q :=
    .inr (.inl (SmallSplit.join cv ca (sw e)))
  rcases split1 hh ha with m|⟨x,m,eq⟩
  · exact cheap (first (extend av hg) m)
  rcases split1 hg hh with old|⟨b,hb,k⟩
  · rcases mem_cons.mp m with rfl|px
    · exact independent hg old (sw eq) hv e
    · exact cheap (paste (first av old) (leaf av px) eq)
  · rcases mem_cons.mp m with rfl|px
    · exact cheap (paste (first av hg) (leaf av hb) (absorb k (sw eq)))
    · exact dependent hg hb px k eq hv e

theorem structure_six (sz : solo n q = 6) :
    One n q 4 3 ∨ One n q 3 5 := by
  obtain ⟨g,hg,h,hh,r⟩ := from_solo sz
  rcases four r with ⟨x,hx,y,hy,e⟩|⟨x,hx,y,hy,e⟩
  · have av := extend (extend (initial n) hg) hh
    exact .inr (SmallSplit.join (third av hy) (leaf av hx) (sw e))
  · rcases split hg hh hx hy e with a|a|a
    · exact .inl a
    · exact .inr (Bundles.relax a (by decide) (by decide))
    · exact .inr a

theorem six (sz : solo n q = 6) (many : 2 ≤ k) :
    ∃ a d, a ≤ 5 ∧ One n q d a ∧ a+k*d ≤ 3+k*4 := by
  rcases structure_six sz with h|h
  · exact ⟨3,4,by decide,h,Nat.le_refl _⟩
  · exact ⟨5,3,Nat.le_refl _,h,by omega⟩

end SmallSix
