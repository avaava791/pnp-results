import Aggregate

/- A second port suffices to avoid the one-port rounding obstruction.
   One word aggregates whole blocks and the other carries an unfinished
   product. Blocks can be unequal and no particular order is required. -/
namespace TwoPorts
open List HalfFamily Cone Ports Cut Aggregate

def Works (n : Nat) (p : List (List Nat)) (g h : Nat) : Prop :=
  ∃ P : Plan Unit, P.out.length ≤ 2 ∧ P.gates.length ≤ h ∧
    (P.localD ()).gates.length ≤ g ∧
    ∀ x ∈ cube n, eval (P.localD ()) x (enc P x) = target p x

theorem of_one {n : Nat} {p : List (List Nat)} {g h : Nat}
    (one : One n (target p) g h) : Works n p g h := by
  obtain ⟨E,D,lenE,lenD,ok⟩ := one
  exact ⟨⟨E.gates,[E.out],fun _ => D⟩,show 1 ≤ 2 by decide,lenE,lenD,ok⟩

theorem combine {k l : Nat} {a b : Fn} (ra : Realizes k a) (rb : Realizes l b) :
    ∃ (gs : List Gate) (u v : Wire), gs.length = k+l ∧
      ∀ x, Bank.encode gs [u,v] x = [a x [], b x []] := by
  obtain ⟨s,u,hs,hu⟩ := ra []
  rw [append_nil] at hu
  obtain ⟨t,v,ht,hv⟩ := rb s
  refine ⟨t ++ s,push t.length u,v,?_,?_⟩
  · rw [length_append,hs,ht,Nat.add_comm]
  · intro x
    unfold Bank.encode
    rw [map_cons,map_cons,map_nil,carry,hu,hv]

theorem second : Realizes 0 (fun _ m => m[1]?.getD false) :=
  fun _ => ⟨[],.message 1,rfl,fun _ _ => rfl⟩

/-- The first port contributes the whole prefix. The second contributes
    a nonempty prefix of the next block, possibly that entire block. -/
theorem pair (n : Nat) (a : List (List Nat)) (s t : List Nat) (q : List (List Nat))
    (nonempty : a ≠ []) (first : ∀ v ∈ a, v ≠ []) (cut : s ≠ [])
    (last : ∀ v ∈ q, v ≠ []) :
    Works n (a ++ (s ++ t) :: q)
      (q.flatten.length + t.length + 1) ((a.flatten.length-1) + (s.length-1)) := by
  obtain ⟨gs,u,v,len,val⟩ := combine (chunk nonempty first) (leaf cut)
  obtain ⟨D,hd,dec⟩ := circuit (join port (xor_more (and_more second t) q last) Bool.xor)
  let P : Plan Unit := ⟨gs,[u,v],fun _ => D⟩
  refine ⟨P,Nat.le_refl _,Nat.le_of_eq len,?_,?_⟩
  · change D.gates.length ≤ _
    omega
  · intro x _
    change eval D x (Bank.encode gs [u,v] x) = _
    rw [val,dec,target,mix_join,mix,atom_join]
    change (mix x a ^^ (mix x q ^^ (atom x t && atom x s))) = _
    rw [Bool.and_comm (atom x t),Bool.xor_comm (mix x q)]

/-- Locate position k of the flattened list, retaining its block. -/
theorem locate (p : List (List Nat)) (k : Nat) (lt : k < p.flatten.length) :
    ∃ (a : List (List Nat)) (s : List Nat) (i : Nat) (t : List Nat) (q : List (List Nat)),
      p = a ++ (s ++ i :: t) :: q ∧ a.flatten.length + s.length = k := by
  induction p generalizing k with
  | nil => simp at lt
  | cons u p ih =>
    rw [flatten_cons,length_append] at lt
    by_cases h : k < u.length
    · have non : 0 < (u.drop k).length := by rw [length_drop];omega
      obtain ⟨i,t,eq⟩ := exists_cons_of_ne_nil (length_pos_iff.mp non)
      refine ⟨[],u.take k,i,t,p,?_,?_⟩
      · rw [← eq,take_append_drop,nil_append]
      · simp [length_take_of_le (Nat.le_of_lt h)]
    · obtain ⟨a,s,i,t,q,e,size⟩ := ih (k - u.length) (by omega)
      refine ⟨u :: a,s,i,t,q,?_,?_⟩
      · rw [e,cons_append]
      · rw [flatten_cons,length_append]
        omega

theorem exact_tradeoff (n : Nat) (p : List (List Nat)) (good : ∀ s ∈ p, s ≠ [])
    (k : Nat) (lo : 1 ≤ k) (hi : k ≤ p.flatten.length) :
    Works n p (p.flatten.length - k) (k-1) := by
  by_cases eq : k = p.flatten.length
  · have ne : p ≠ [] := by intro e; subst p; simp at hi; omega
    have o := whole n p [] ne (by simpa using good)
    rw [append_nil] at o
    rw [eq,Nat.sub_self]
    exact of_one o
  obtain ⟨a,s,i,t,q,ep,num⟩ := locate p k (by omega)
  subst p
  have last : ∀ u ∈ q, u ≠ [] := fun u hu => good u (mem_append_right _ (mem_cons_of_mem _ hu))
  by_cases ne : a = []
  · subst a
    rw [nil_append]
    simp only [flatten_nil,length_nil,Nat.zero_add] at num
    have non : s ≠ [] := length_pos_iff.mp (by omega)
    have o := piece n s (i :: t) q non last
    have ar : ((s ++ i :: t) :: q).flatten.length - k = q.flatten.length + (i :: t).length := by
      rw [flatten_cons,length_append,length_append];omega
    rw [ar,← num]
    exact of_one o
  · have first : ∀ u ∈ a, u ≠ [] := fun u hu => good u (mem_append_left _ hu)
    have pos : 0 < a.flatten.length := by
      obtain ⟨v,hv⟩ := exists_mem_of_ne_nil _ ne
      obtain ⟨j,hj⟩ := exists_mem_of_ne_nil _ (first v hv)
      exact length_pos_of_mem (show j ∈ a.flatten from mem_flatten.mpr ⟨v,hv,hj⟩)
    have r := pair n a (s ++ [i]) t q ne first (by simp) last
    rw [append_assoc,singleton_append] at r
    have bank : a.flatten.length - 1 + ((s ++ [i]).length - 1) = k - 1 := by
      rw [length_append,length_singleton];omega
    have tail : (a ++ (s ++ i :: t) :: q).flatten.length - k =
        q.flatten.length + t.length + 1 := by
      rw [flatten_append,flatten_cons,length_append,length_append,length_append,length_cons]
      omega
    rw [bank] at r
    rw [tail]
    exact r

theorem arbitrary {p : List (List Nat)} {n : Nat} (ne : p ≠ [])
    (good : ∀ s ∈ p, s ≠ []) (g : Nat) :
    Works n p g (p.flatten.length - 1 - g) := by
  obtain ⟨v,hv⟩ := exists_mem_of_ne_nil _ ne
  obtain ⟨j,hj⟩ := exists_mem_of_ne_nil _ (good v hv)
  have pos := length_pos_of_mem (show j ∈ p.flatten from mem_flatten.mpr ⟨v,hv,hj⟩)
  let k := max 1 (p.flatten.length - g)
  obtain ⟨P,two,cost,budget,ok⟩ := exact_tradeoff n p good k
    (by unfold k;omega) (by unfold k;omega)
  refine ⟨P,two,?_,?_,ok⟩ <;> unfold k at * <;> omega

theorem upper {p : List (List Nat)} {n d : Nat} (h : Shape p n d) (ne : p ≠ []) (g : Nat) :
    ∃ P : Plan Unit, P.out.length ≤ 2 ∧ P.gates.length ≤ n-1-g ∧
      (P.localD ()).gates.length ≤ g ∧
      ∀ x ∈ cube n, eval (P.localD ()) x (enc P x) = target p x := by
  have good : ∀ s ∈ p, s ≠ [] :=
    fun s hs => length_pos_iff.mp (by rw [h.size s hs];exact h.pos)
  have a := arbitrary (n:=n) ne good g
  rw [h.full] at a
  exact a

end TwoPorts
