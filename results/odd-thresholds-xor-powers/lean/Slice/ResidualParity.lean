import Slice.Deletion
import Slice.Multiplicity
import Slice.OddRank
import Slice.Realize

/-!
Residual occurrences in arbitrary order, with repeats, and a finite
catalogue of chosen decompositions. The dimension of each irreducible
part may depend on its label. This file concerns the combinatorial and
realization steps. Extracting the irreducible parts from an arbitrary
minimum-projection witness is a separate geometric problem.
-/
namespace Slice.ResidualParity
open Slice.Block Slice.OddRank Slice.Multiplicity Slice.Certificate

variable {ρ β : Type}

def double (ys : List β) : List β := ys.flatMap (fun a => [a,a])

/-- The list can be rearranged into adjacent equal pairs, counting
    occurrences, with no restriction on which original copy they came from. -/
def Paired (ys : List β) : Prop := ∃ pairs, ys.Perm (double pairs)

def RepeatAt (pool : List ρ) (parts : ρ → List β) (n : Nat) : Prop :=
  ∃ xs : List ρ, xs ⊆ pool ∧ xs.length = n ∧ Paired (xs.flatMap parts)

theorem by_length {σ : Type} {M : List σ → Prop} (xs : List σ)
    (step : ∀ us : List σ, (∀ vs : List σ, vs.length < us.length → M vs) → M us) :
    M xs := by
  suffices ∀ (n : Nat) (us : List σ), us.length = n → M us from this xs.length xs rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro us len
    apply step
    intro vs lt
    exact ih vs.length (by omega) vs rfl

section Counts
variable [DecidableEq β] {pool : List ρ} {parts : ρ → List β} {xs : List ρ}

theorem pairing (ys : List β) :
    Paired ys ↔ ∀ b, ys.count b % 2 = 0 := by
  constructor
  · rintro ⟨ps,p⟩ b
    rw [p.count_eq b]
    clear p
    induction ps with
    | nil => simp [double]
    | cons a ps ih =>
      rw [show double (a::ps) = a::a::double ps from rfl]
      simp only [List.count_cons]
      split <;> omega
  · intro h
    induction ys using by_length with
    | _ ys ih =>
      cases ys with
      | nil => exact ⟨[],.refl _⟩
      | cons a ys =>
        have mem : a ∈ ys := by
          apply Classical.byContradiction
          intro no
          have ht := h a
          simp [List.count_eq_zero.mpr no] at ht
        obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp mem
        have hm : (l++r).length < (a::(l++a::r)).length := by
          simp only [List.length_cons,List.length_append]
          omega
        have h' (b : β) : (l++r).count b % 2 = 0 := by
          specialize h b
          simp only [List.count_cons,List.count_append] at *
          split at h <;> omega
        obtain ⟨ps,p⟩ := ih (l++r) hm h'
        exact ⟨a::ps,(List.Perm.cons a List.perm_middle).trans
          (List.Perm.cons a (List.Perm.cons a p))⟩

theorem paired_iff (parts : ρ → List β) (xs : List ρ) :
    Paired (xs.flatMap parts) ↔ Deletion.balanced parts xs := pairing _

theorem count_parts (parts : ρ → List β) (xs : List ρ) (b : β) :
    (xs.flatMap parts).count b = (xs.map (fun x => (parts x).count b)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem balanced_perm {ys : List ρ} (p : xs.Perm ys)
    (h : Deletion.balanced parts xs) : Deletion.balanced parts ys := by
  intro b
  specialize h b
  rw [count_parts, (p.map _).sum_nat, ← count_parts] at h
  exact h

theorem shorten (h : Deletion.balanced parts xs) :
    ∃ ys, ys ⊆ xs ∧ ys.Nodup ∧ ys.length ≤ xs.length ∧
      ys.length%2 = xs.length%2 ∧ Deletion.balanced parts ys := by
  induction xs using by_length with
  | _ xs ih =>
    by_cases nd : xs.Nodup
    · exact ⟨xs,fun _ ha => ha,nd, Nat.le_refl _,rfl,h⟩
    obtain ⟨a,l,m,r,rfl⟩ := Deletion.duplicate_cut nd
    have size : (l ++ a :: (m ++ a :: r)).length = (l ++ m ++ r).length + 2 := by
      simp only [List.length_cons,List.length_append]
      omega
    obtain ⟨ys,sub,nd',len,par,bal⟩ := ih (l ++ m ++ r) (by omega)
      (Deletion.remove_pair a l m r h)
    refine ⟨ys,?_,nd',by omega,by omega,bal⟩
    intro x hx
    have hmem := sub hx
    simp only [List.mem_append,List.mem_cons] at hmem ⊢
    grind

theorem in_order (nd : xs.Nodup) (leg : xs ⊆ pool) :
    ∃ ys, ys.Sublist pool ∧ xs.Perm ys := by
  induction pool generalizing xs with
  | nil =>
    cases xs with
    | nil => exact ⟨[],.refl _,.refl _⟩
    | cons a xs => exact (List.not_mem_nil (leg (List.mem_cons_self))).elim
  | cons a pool ih =>
    by_cases mem : a ∈ xs
    · obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp mem
      have p : (l ++ a::r).Perm (a::(l++r)) := List.perm_middle
      have cut := List.nodup_cons.mp (p.nodup nd)
      have sub : (l++r) ⊆ pool := by
        intro x hx
        have h := leg (p.mem_iff.mpr (List.mem_cons_of_mem _ hx))
        rcases List.mem_cons.mp h with rfl | hr
        · exact (cut.1 hx).elim
        · exact hr
      obtain ⟨ys,s,pr⟩ := ih cut.2 sub
      exact ⟨a::ys,s.cons_cons a,p.trans (pr.cons a)⟩
    · obtain ⟨ys,s,p⟩ := ih nd (by
        intro x hx
        rcases List.mem_cons.mp (leg hx) with rfl|h
        · exact (mem hx).elim
        · exact h)
      exact ⟨ys,s.cons a,p⟩

def signature (ys : List β) : (coords : List β) → Word coords.length
  | [] => .nil
  | b::bs => .cons (decide (ys.count b % 2 = 1)) (signature ys bs)

def rows (parts : ρ → List β) (coords : List β) (xs : List ρ) :=
  xs.map (fun x => signature (parts x) coords)

def Covered (pool : List ρ) (parts : ρ → List β) (coords : List β) :=
  ∀ x ∈ pool, parts x ⊆ coords

theorem signature_append (xs ys coords : List β) :
    signature (xs++ys) coords = xorWord (signature xs coords) (signature ys coords) := by
  induction coords with
  | nil => rfl
  | cons b bs ih =>
    rw [signature,signature,signature,xorWord,ih,List.count_append,Word.cons.injEq]
    refine ⟨?_,rfl⟩
    rcases Nat.mod_two_eq_zero_or_one (xs.count b) with h|h <;>
      rcases Nat.mod_two_eq_zero_or_one (ys.count b) with k|k <;>
      simp [Nat.add_mod _ _ 2,h,k]

theorem sum_signature (parts : ρ → List β) (coords : List β) (xs : List ρ) :
    addRows (rows parts coords xs) = signature (xs.flatMap parts) coords := by
  induction xs with
  | nil =>
    have hz : signature ([] : List β) coords = zero coords.length := by
      induction coords with
      | nil => rfl
      | cons _ _ ih => simp [signature,zero,ih]
    exact hz.symm
  | cons x xs ih =>
    unfold rows at *
    rw [List.map_cons,addRows,ih,List.flatMap_cons,signature_append]

theorem signature_zero (ys coords : List β) :
    signature ys coords = zero coords.length ↔ ∀ b ∈ coords, ys.count b % 2 = 0 := by
  induction coords with
  | nil => simp [signature,zero]
  | cons b bs ih =>
    simp only [List.length_cons,zero,signature,Word.cons.injEq,ih]
    simp only [decide_eq_false_iff_not,List.forall_mem_cons]
    rw [show (¬ys.count b % 2 = 1) ↔ ys.count b % 2 = 0 by omega]

theorem balanced_sum {coords : List β} (cover : Covered pool parts coords)
    (leg : xs ⊆ pool) :
    Deletion.balanced parts xs ↔ addRows (rows parts coords xs) = zero coords.length := by
  rw [sum_signature,signature_zero]
  refine ⟨fun h b _ => h b,?_⟩
  intro h b
  by_cases hb : b ∈ xs.flatMap parts
  · obtain ⟨x,hx,hit⟩ := List.mem_flatMap.mp hb
    exact h b (cover x (leg hx) hit)
  · rw [List.count_eq_zero.mpr hb]


theorem augment (h : Deletion.balanced parts xs) (a : ρ) :
    Deletion.balanced parts (a::a::xs) := by
  intro b
  specialize h b
  rw [List.flatMap_cons,List.flatMap_cons,List.count_append,List.count_append]
  omega

theorem grow_pairs (leg : xs ⊆ pool) (odd : xs.length % 2 = 1)
    (h : Deletion.balanced parts xs) (k : Nat) : RepeatAt pool parts (xs.length+2*k) := by
  induction k with
  | zero =>
    exact ⟨xs,leg,by simp,(paired_iff _ _).mpr h⟩
  | succ k ih =>
    obtain ⟨ys,sub,len,p⟩ := ih
    cases ys with
    | nil => simp only [List.length_nil] at len; omega
    | cons a ys =>
      refine ⟨a::a::a::ys,?_,?_,(paired_iff _ _).mpr (augment ((paired_iff _ _).mp p) a)⟩
      · intro z hz
        apply sub
        simp_all only [List.mem_cons]
        grind
      · simp only [List.length_cons] at *
        omega

/-- Repetitions and arbitrary ordering are allowed on the left.
    The right side has distinct original residual types, even if their
    binary signatures coincide. The input catalogue may contain repeats. -/
theorem odd_repeat_iff {coords : List β} (cover : Covered pool parts coords)
    {n : Nat} (odd : n % 2 = 1) :
    RepeatAt pool parts n ↔
    ∃ ys : List ρ, ys.Sublist pool ∧ ys.Nodup ∧ ys.length ≤ n ∧ ys.length%2 = 1 ∧
      addRows (rows parts coords ys) = zero coords.length := by
  constructor
  · rintro ⟨xs,sub,len,p⟩
    obtain ⟨zs,s,nd,le,par,bal⟩ := shorten ((paired_iff _ _).mp p)
    obtain ⟨ys,hy,pr⟩ := in_order nd (fun _ ha => sub (s ha))
    have sz := pr.length_eq
    exact ⟨ys,hy,pr.nodup nd,by omega,by omega,
      (balanced_sum cover hy.subset).mp (balanced_perm pr bal)⟩
  · rintro ⟨ys,hy,_,le,par,hz⟩
    have h := grow_pairs hy.subset par ((balanced_sum cover hy.subset).mpr hz)
      ((n-ys.length)/2)
    rw [show ys.length + 2*((n-ys.length)/2) = n by omega] at h
    exact h

/-- Finiteness on the occurrence side is the ordinary binary row-rank
    comparison. No witness-size hypothesis and no deduplication of
    signatures is needed. -/
theorem odd_repeat_rank {coords : List β} (cover : Covered pool parts coords) :
    (∃ n, n%2 = 1 ∧ RepeatAt pool parts n) ↔
    rowRank (tagged (zero coords.length) :: (rows parts coords pool).map tagged) =
      rowRank ((rows parts coords pool).map tagged) := by
  rw [← odd_zero_iff_rank]
  constructor
  · rintro ⟨n,odd,rep⟩
    obtain ⟨ys,hy,_,_,par,hz⟩ := (odd_repeat_iff cover odd).mp rep
    exact ⟨rows parts coords ys, hy.map _,by simpa [rows] using par,hz⟩
  · rintro ⟨ys,hy,par,hz⟩
    obtain ⟨xs,sub,rfl⟩ := List.sublist_map_iff.mp hy
    rw [List.length_map] at par
    exact ⟨xs.length,par,xs,sub.subset,rfl,(paired_iff _ _).mpr
      ((balanced_sum cover sub.subset).mpr hz)⟩

/-- Characterize the first odd solution, including the minimum size,
    rather than only its existence. -/
theorem minimum_odd {coords : List β} (cover : Covered pool parts coords) {L : Nat}
    (odd : L%2 = 1) (ok : RepeatAt pool parts L)
    (first : ∀ n, n%2 = 1 → RepeatAt pool parts n → L ≤ n) :
    (∃ ys : List ρ, ys.Sublist pool ∧ ys.Nodup ∧ ys.length = L ∧
      addRows (rows parts coords ys) = zero coords.length) ∧
    (∀ ys : List ρ, ys.Sublist pool → ys.length%2 = 1 →
      addRows (rows parts coords ys) = zero coords.length → L ≤ ys.length) := by
  have lower (ys : List ρ) (hy : ys.Sublist pool) (par : ys.length%2 = 1)
      (hz : addRows (rows parts coords ys) = zero coords.length) : L ≤ ys.length :=
    first ys.length par ⟨ys,hy.subset,rfl,(paired_iff _ _).mpr
      ((balanced_sum cover hy.subset).mpr hz)⟩
  obtain ⟨ys,hy,nd,le,par,hz⟩ := (odd_repeat_iff cover odd).mp ok
  exact ⟨⟨ys,hy,nd,Nat.le_antisymm le (lower ys hy par hz),hz⟩,lower⟩

end Counts

section Rank
open scoped Classical

theorem rank_mono {d : Nat} (a : Word d) (vs : List (Word d)) :
    rowRank vs ≤ rowRank (a::vs) := by
  have hk : kernelSize (a::vs) ≤ kernelSize vs := by
    apply total_mono
    intro x
    rw [agrees_cons]
    simp only [mark]
    split
    · rename_i ha
      simp [ha.2]
    · exact Nat.zero_le _
  have pos : kernelSize (a::vs) ≠ 0 := by
    intro h
    have hk' := kernel_size (a::vs)
    rw [h,Nat.mul_zero] at hk'
    exact (Nat.ne_of_gt (Nat.two_pow_pos d)) hk'.symm
  exact Nat.sub_le_sub_left ((Nat.le_log2 (show kernelSize vs ≠ 0 by omega)).mpr
    (Nat.le_trans (Nat.log2_self_le pos) hk)) d

/-- A spanning sublist has at most the binary rank many entries.
    We formulate spanning by testing arbitrary orthogonal directions. -/
theorem spanning {d : Nat} (vs : List (Word d)) :
    ∃ bs, bs.Sublist vs ∧ bs.length ≤ rowRank vs ∧
      ∀ x, orthogonalTo bs x → orthogonalTo vs x := by
  induction vs with
  | nil => exact ⟨[],.refl _,Nat.zero_le _,fun _ h => h⟩
  | cons a vs ih =>
    obtain ⟨bs,sub,len,orth⟩ := ih
    by_cases he : rowRank (a::vs) = rowRank vs
    · obtain ⟨ys,hy,ey⟩ := (rank_eq_iff vs a).mp he
      refine ⟨bs,sub.cons a,by omega,?_⟩
      intro x hx b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · rw [← ey]
        exact sublist_orthogonal vs ys hy x (orth x hx)
      · exact orth x hx b hb
    · have mono := rank_mono a vs
      refine ⟨a::bs,sub.cons_cons a,by rw [List.length_cons]; omega,?_⟩
      intro x hx b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact hx _ List.mem_cons_self
      · exact orth x (fun u hu => hx u (List.mem_cons_of_mem a hu)) b hb

theorem short_sum {d : Nat} (vs : List (Word d)) (e : Word d)
    (he : rowRank (e::vs) = rowRank vs) :
    ∃ ys, ys.Sublist vs ∧ ys.length ≤ rowRank vs ∧ addRows ys = e := by
  obtain ⟨zs,hz,rfl⟩ := (rank_eq_iff vs e).mp he
  obtain ⟨bs,sub,len,orth⟩ := spanning vs
  obtain ⟨ys,hy,eq⟩ := sublist_of_orthogonal bs (addRows zs)
    (fun x hx => sublist_orthogonal vs zs hz x (orth x hx))
  exact ⟨ys,hy.trans sub,Nat.le_trans hy.length_le len,eq⟩

end Rank

/-- Applying the rank comparison gives an actual odd zero subset with
    cardinality at most the augmented rank, even with repeated rows. -/
theorem rank_subset [DecidableEq β] {coords : List β} {pool : List ρ}
    {parts : ρ → List β} (cover : Covered pool parts coords)
    (ok : ∃ n, n%2 = 1 ∧ RepeatAt pool parts n) :
    ∃ ys : List ρ, ys.Sublist pool ∧ ys.Nodup ∧ ys.length%2 = 1 ∧
      ys.length ≤ rowRank ((rows parts coords pool).map tagged) ∧
      addRows (rows parts coords ys) = zero coords.length := by
  obtain ⟨zs,sub,len,hz⟩ := short_sum _ _ ((odd_repeat_rank cover).mp ok)
  obtain ⟨vs,hv,rfl⟩ := List.sublist_map_iff.mp sub
  rw [tagged_sum,tagged,Word.cons.injEq] at hz
  obtain ⟨xs,hx,rfl⟩ := List.sublist_map_iff.mp hv
  rw [List.length_map, List.length_map] at len
  have odd := of_decide_eq_true hz.1
  rw [List.length_map] at odd
  have rep : RepeatAt pool parts xs.length :=
    ⟨xs,hx.subset,rfl,(paired_iff _ _).mpr ((balanced_sum cover hx.subset).mpr hz.2)⟩
  obtain ⟨ys,hy,nd,le,par,eq⟩ := (odd_repeat_iff cover odd).mp rep
  exact ⟨ys,hy,nd,par,Nat.le_trans le len,eq⟩

section Coordinates
variable {m d r D k : Nat} {fixed : Bool}
variable {w : β → Nat}

/-- Width of a sequence of irreducible part types. The first block
    occupies the high-index term of the dependent sum of word lengths. -/
def width (w : β → Nat) : List β → Nat
  | [] => 0
  | a::xs => width w xs + w a

theorem width_append (w : β → Nat) (xs ys : List β) :
    width w (xs++ys) = width w xs + width w ys := by
  induction xs with
  | nil => simp [width]
  | cons a xs ih =>
    simp only [List.cons_append,width,ih]
    omega

/-- A common part function for each type. Input changes of coordinates
    and output corrections are absorbed into the separate local charts. -/
def observe (A : ∀ b, Word (w b) → Bool) : (xs : List β) → Word (width w xs) → Bool
  | [], _ => false
  | b::xs, x => A b (front (width w xs) (w b) x) ^^ observe A xs (back (w b) x)

structure Slot (w : β → Nat) (m : Nat) where
  label : β
  pick : Word m → Word (w label)
  lin : Lin pick

def free (ps : List (Slot w m)) (x : Word m) :=
  ∀ p ∈ ps, p.pick x = zero (w p.label)

def evaluate (A : ∀ b, Word (w b) → Bool) : List (Slot w m) → Word m → Bool
  | [], _ => false
  | p::ps, x => A p.label (p.pick x) ^^ evaluate A ps x

theorem evaluate_append (A : ∀ b, Word (w b) → Bool) (ps us : List (Slot w m))
    (x : Word m) : evaluate A (ps++us) x = (evaluate A ps x ^^ evaluate A us x) := by
  induction ps with
  | nil => simp [evaluate]
  | cons p ps ih => simp [evaluate,ih]

def shift (s : Nat) (p : Slot w m) : Slot w (m+s) :=
  ⟨p.label,fun x => p.pick (back s x), Realize.compose (Realize.back_lin m s) p.lin⟩

theorem labels_shift (s : Nat) (ps : List (Slot w m)) :
    (ps.map (shift s)).map Slot.label = ps.map Slot.label := by
  rw [List.map_map]
  rfl

theorem evaluate_shift (A : ∀ b, Word (w b) → Bool) (ps : List (Slot w m))
    (x : Word (m+r)) :
    evaluate A (ps.map (shift r)) x = evaluate A ps (back r x) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [List.map_cons,evaluate,ih,shift]

theorem join_lin {u : Word m → Word d} {v : Word m → Word r}
    (hu : Lin u) (hv : Lin v) : Lin (fun x => join (u x) (v x)) := by
  refine ⟨(join_zero _ _).mpr ⟨hu.z,hv.z⟩,?_⟩
  have add (a b : Word d) (c e : Word r) :
      join (xorWord a b) (xorWord c e) = xorWord (join a c) (join b e) := by
    clear hu u
    induction a with
    | nil => cases b; rfl
    | cons _ _ ih => cases b; simp [xorWord,join,ih]
  intro x y
  rw [hu.add,hv.add,add]

theorem front_join (v : Word d) (z : Word r) : front r d (join v z) = v := by
  induction v with
  | nil => rfl
  | cons _ _ ih => simp only [join,front,ih]

theorem back_join (v : Word d) (z : Word r) : back d (join v z) = z := by
  induction v with
  | nil => rfl
  | cons _ _ ih => simp only [join,back,ih]

def pack : (ps : List (Slot w m)) → Word m → Word (width w (ps.map Slot.label))
  | [], _ => .nil
  | p::ps, x => join (p.pick x) (pack ps x)

theorem pack_lin (ps : List (Slot w m)) : Lin (pack ps) := by
  induction ps with
  | nil => exact ⟨rfl,fun _ _ => rfl⟩
  | cons p ps ih => exact join_lin p.lin ih

theorem observe_pack (A : ∀ b, Word (w b) → Bool) (ps : List (Slot w m))
    (x : Word m) : observe A (ps.map Slot.label) (pack ps x) = evaluate A ps x := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change (A p.label (front _ _ (join (p.pick x) (pack ps x))) ^^
      observe A (ps.map Slot.label) (back _ (join (p.pick x) (pack ps x)))) = _
    rw [front_join,back_join,ih]
    rfl

theorem pack_injective (ps : List (Slot w m)) (x : Word m)
    (h : pack ps x = zero _) : free ps x := by
  induction ps with
  | nil => simp [free]
  | cons p ps ih =>
    change join (p.pick x) (pack ps x) = zero _ at h
    obtain ⟨a,b⟩ := (join_zero _ _).mp h
    intro s hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact a
    · exact ih b s hmem

/-- One shared block per pair with type-dependent widths. Coordinates
    for distinct pairs are disjoint even if the labels are the same. -/
theorem paired_slots [DecidableEq β] (A : ∀ b, Word (w b) → Bool) (ts : List β)
    (ok : ∀ b, ts.count b % 2 = 0) :
    ∃ m, 2*m = width w ts ∧ ∃ ps : List (Slot w m),
       ps.map Slot.label = ts ∧ (∀ x, free ps x → x = zero m) ∧
       (∀ x, evaluate A ps x = false) := by
  induction ts using by_length with
  | _ ts ih =>
    cases ts with
    | nil =>
      refine ⟨0,rfl,[],rfl,?_,fun _ => rfl⟩
      intro x _
      cases x
      rfl
    | cons b ts =>
      have mem : b ∈ ts := by
        apply Classical.byContradiction
        intro no
        have ht := ok b
        simp [List.count_eq_zero.mpr no] at ht
      obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp mem
      have sz : (u++v).length < (b::(u++b::v)).length := by
        simp only [List.length_cons,List.length_append]
        omega
      have h' (a : β) : (u++v).count a % 2 = 0 := by
        specialize ok a
        simp only [List.count_cons,List.count_append] at *
        split at ok <;> omega
      obtain ⟨m,dm,ps,names,inj,z⟩ := ih _ sz h'
      obtain ⟨l,r,rfl,hl,hr⟩ := List.map_eq_append_iff.mp names
      let one : Slot w (m+w b) := ⟨b,front m (w b),Realize.front_lin m (w b)⟩
      refine ⟨m+w b,?_,one::((l.map (shift (w b)))++one::(r.map (shift (w b)))),
        ?_,?_,?_⟩
      · simp only [width,width_append] at *
        omega
      · simp only [List.map_cons,List.map_append,labels_shift,hl,hr,one]
      · intro x hx
        apply Realize.joint_zero x (hx one (by simp))
        apply inj
        intro p hp
        have mem : shift (w b) p ∈ one :: (l.map (shift (w b)) ++ one :: r.map (shift (w b))) := by
          rcases List.mem_append.mp hp with h|h
          · exact List.mem_cons_of_mem _
              (List.mem_append_left _ (List.mem_map.mpr ⟨p,h,rfl⟩))
          · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
              (List.mem_map.mpr ⟨p,h,rfl⟩)))
        exact hx (shift (w b) p) mem
      · intro x
        have bit : ∀ a b c : Bool, (a ^^ (b ^^ (a ^^ c))) = (b ^^ c) := by decide
        rw [evaluate,evaluate_append,evaluate,bit,evaluate_shift,evaluate_shift,
          ← evaluate_append,z]

/-- Two restrictions can differ by an affine bit, or only by a constant
    in the fixed-output convention. -/
structure Equivalent (fixed : Bool) (F G : Word m → Bool) : Prop where
  second : ∀ a b x, mixed F a b x = mixed G a b x
  constant : fixed = true → ∀ x, (F x ^^ G x) = (F (zero m) ^^ G (zero m))

theorem pull {F G : Word m → Bool} (e : Equivalent fixed F G)
    {u : Word d → Word m} (lu : Lin u) :
    Equivalent fixed (fun x => F (u x)) (fun x => G (u x)) := by
  constructor
  · intro a b x
    simpa only [mixed,deriv,lu.add] using e.second (u a) (u b) (u x)
  · intro hf x
    rw [lu.z]
    exact e.constant hf (u x)

theorem combine {F G H K : Word m → Bool} (e : Equivalent fixed F G)
    (e' : Equivalent fixed H K) :
    Equivalent fixed (fun x => F x ^^ H x) (fun x => G x ^^ K x) := by
  have bit : ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by decide
  have both (U V : Word m → Bool) (a b x : Word m) :
      mixed (fun y => U y ^^ V y) a b x = (mixed U a b x ^^ mixed V a b x) := by
    have once (y : Word m) : deriv (fun z => U z ^^ V z) a y = (deriv U a y ^^ deriv V a y) :=
      bit _ _ _ _
    change (deriv (fun z => U z ^^ V z) a _ ^^ deriv (fun z => U z ^^ V z) a _) = _
    rw [once,once,bit]
    rfl
  constructor
  · intro a b x
    rw [both,both,e.second,e'.second]
  · intro hf x
    rw [bit,e.constant hf,e'.constant hf,bit]

/-- Local input only. One chosen projection has a coordinate chart with
    free dimension r, its own anchor, and the indicated common part
    functions up to the permitted correction. No products, joint
    witnesses or information about other occurrences are supplied. -/
structure Chart (f : Word D → Bool) (k : Nat) (fixed : Bool)
    (A : ∀ b, Word (w b) → Bool) (ts : List β) where
  r : Nat
  size : 2*r + width w ts = 2*k
  anchor : Word D
  embed : Word (width w ts + r) → Word D
  lin : Lin embed
  inj : ∀ x, embed x = zero D → x = zero _
  value : Equivalent fixed (fun x => f (xorWord anchor (embed x)))
    (fun x => observe A ts (back r x))

def Charts (pool : List ρ) (parts : ρ → List β)
    (f : Word D → Bool) (k : Nat) (fixed : Bool) (A : ∀ b, Word (w b) → Bool) : Prop :=
  ∀ a ∈ pool, Nonempty (Chart f k fixed A (parts a))

variable {f : Word D → Bool} {A : ∀ b, Word (w b) → Bool}
variable {pool : List ρ} {parts : ρ → List β}

/-- Given one local chart per occurrence, place all the mixed-width
    slots in those charts. The terms 2*r from private coordinates
    plus one term for each part sum to exactly twice the target dimension. -/
theorem regroup (charts : Charts pool parts f k fixed A) (ys : List ρ)
    (leg : ys ⊆ pool) (ps : List (Slot w m))
    (labels : ps.map Slot.label = ys.flatMap parts) :
    ∃ (t : Nat) (root : Word t → Word m) (bs : List (Piece t)),
      2*t + width w (ps.map Slot.label) = 2*m + 2*(ys.length*k) ∧
      Lin root ∧ bs.length = ys.length ∧ (∀ b ∈ bs, Copy f b) ∧
      Equivalent fixed (board bs) (fun x => evaluate A ps (root x)) ∧
      (∀ x, vanish bs x → free ps (root x) ∧ (root x = zero m → x = zero t)) := by
  induction ys generalizing ps with
  | nil =>
    have hn : ps = [] := List.map_eq_nil_iff.mp labels
    subst ps
    refine ⟨m,id,[],by simp [width],⟨rfl,fun _ _ => rfl⟩,rfl,by simp,
      ⟨fun _ _ _ => rfl,fun _ _ => rfl⟩,fun _ _ => ⟨fun _ h => (List.not_mem_nil h).elim,
        fun h => h⟩⟩
  | cons a ys ih =>
    rw [List.flatMap_cons] at labels
    obtain ⟨l,s,rfl,hl,hs⟩ := List.map_eq_append_iff.mp labels
    obtain ⟨t,root,bs,dim,lin,len,copies,be,bv⟩ :=
      ih (fun _ h => leg (List.mem_cons_of_mem _ h)) s hs
    have ch := charts a (leg (List.mem_cons_self))
    rw [← hl] at ch
    obtain ⟨C⟩ := ch
    let root' : Word (t+C.r) → Word m := fun x => root (back C.r x)
    have lr : Lin root' := Realize.compose (Realize.back_lin t C.r) lin
    let proj := fun x => join (front t C.r x) (pack l (root' x))
    have lp : Lin proj := join_lin (Realize.front_lin t C.r)
      (Realize.compose lr (pack_lin l))
    let h := fun x => C.embed (proj x)
    have lh : Lin h := Realize.compose lp C.lin
    let B : Piece (t+C.r) := ⟨D,1,h,fun x => f (xorWord C.anchor x),lh⟩
    refine ⟨t+C.r,root',B::bs.map (Realize.weaken C.r),?_,lr,?_,?_,?_,?_⟩
    · have := C.size
      rw [List.map_append,width_append,List.length_cons,Nat.succ_mul ys.length k]
      omega
    · simp [len]
    · intro b hb
      rcases List.mem_cons.mp hb with rfl|mem
      · exact ⟨h,lh,C.anchor,rfl⟩
      · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp mem
        exact Realize.copy_weaken C.r (copies c hc)
    · have joint := combine (pull C.value lp) (pull be (Realize.back_lin t C.r))
      have out : board (B :: bs.map (Realize.weaken C.r)) =
          fun x => f (xorWord C.anchor (C.embed (proj x))) ^^ board bs (back C.r x) := by
        funext x
        rw [board,Realize.board_weaken]
      rw [out]
      simpa only [proj,back_join,observe_pack,evaluate_append,root'] using joint
    · intro x hx
      have z := C.inj (proj x) (hx B (by simp))
      obtain ⟨hz,hlz⟩ := (join_zero (front t C.r x) (pack l (root' x))).mp z
      obtain ⟨sil,last⟩ := bv (back C.r x) <|
        Realize.vanish_weaken bs x (fun b hb => hx b (List.mem_cons_of_mem _ hb))
      refine ⟨?_,fun hroot => Realize.joint_zero x hz (last hroot)⟩
      intro p hp
      rcases List.mem_append.mp hp with hp|hp
      · exact pack_injective l _ hlz p hp
      · exact sil p hp


/-- The product construction for real affine witnesses of a single bit.
    Pairings may be internal to one projected occurrence. -/
theorem realize (charts : Charts pool parts f k fixed A) {n : Nat}
    (h : RepeatAt pool parts n) : T f k fixed n := by
  classical
  obtain ⟨ys,leg,rfl,p⟩ := h
  obtain ⟨m,dim,ps,lab,inj,z⟩ := paired_slots A _ ((pairing _).mp p)
  obtain ⟨t,root,bs,bal,_,len,copies,be,bv⟩ := regroup charts ys leg ps lab
  rw [lab,← dim] at bal
  refine ⟨t,bs,len,by omega,copies,?_,?_,?_⟩
  · intro x hx
    obtain ⟨sil,backzero⟩ := bv x hx
    exact backzero (inj _ sil)
  · intro u v x
    have := be.second u v x
    simpa [mixed,deriv,z] using this
  · intro hf x
    simpa [z] using be.constant hf x

/-- The reverse implication of the parity criterion for actual products,
    with no appeal to an assumed procedure for reconstruction. -/
theorem witness_of_zero [DecidableEq β] {coords : List β}
    (charts : Charts pool parts f k fixed A) (cover : Covered pool parts coords)
    {ys : List ρ} (leg : ys ⊆ pool)
    (zeroSum : addRows (rows parts coords ys) = zero coords.length) :
    T f k fixed ys.length :=
  realize charts ⟨ys,leg,rfl,(paired_iff _ _).mpr ((balanced_sum cover leg).mpr zeroSum)⟩

/-- Conversely, any pairing at a minimal odd count on a catalogue of
    local charts gives the minimum odd zero sublist. No pairing hypothesis
    for *each* odd solution is required, just the decomposition of the
    given extremizer. -/
theorem first_from_pairing [DecidableEq β] {coords : List β} {L : Nat}
    (charts : Charts pool parts f k fixed A) (cover : Covered pool parts coords)
    (odd : L%2 = 1) (first : ∀ n, n%2 = 1 → T f k fixed n → L ≤ n)
    {xs : List ρ} (leg : xs ⊆ pool) (len : xs.length = L)
    (matchParts : Paired (xs.flatMap parts)) :
    (∃ ys : List ρ, ys.Sublist pool ∧ ys.Nodup ∧ ys.length = L ∧
      addRows (rows parts coords ys) = zero coords.length) ∧
    (∀ ys : List ρ, ys.Sublist pool → ys.length%2 = 1 →
      addRows (rows parts coords ys) = zero coords.length → L ≤ ys.length) :=
  minimum_odd cover odd ⟨xs,leg,len,matchParts⟩ (fun n hn rep => first n hn (realize charts rep))

/-- At a minimum odd product, repeated residual types are impossible.
    We prove the deletion reconstruction from separate local charts. -/
theorem first_distinct (charts : Charts pool parts f k fixed A)
    {xs : List ρ} (leg : xs ⊆ pool) (odd : xs.length%2 = 1)
    (matchParts : Paired (xs.flatMap parts))
    (first : ∀ n, n%2 = 1 → T f k fixed n → xs.length ≤ n) :
    xs.Nodup ∧ xs.length ≤ pool.length := by
  classical
  refine Deletion.first_odd_bound pool xs parts (T f k fixed) leg
    ((paired_iff _ _).mp matchParts) odd first ?_
  intro a l m r eq bal
  apply realize charts
  refine ⟨l++m++r,?_,rfl,(paired_iff _ _).mpr bal⟩
  intro y hy
  apply leg
  rw [eq]
  simp only [List.mem_append,List.mem_cons] at hy ⊢
  grind

/-- The remaining hypotheses of the upper estimate are the local charts,
    a paired decomposition of a minimum witness, and the single-width
    lift counts. No a priori bound on the minimum witness length occurs. -/
theorem first_bound (charts : Charts pool parts f k fixed A)
    {xs : List ρ} (leg : xs ⊆ pool) (odd : xs.length%2 = 1)
    (matchParts : Paired (xs.flatMap parts))
    (first : ∀ n, n%2 = 1 → T f k fixed n → xs.length ≤ n)
    {alpha : Nat} (size : alpha + 2*k = 2*D) (hd : alpha ≤ D)
    (count : Nat → Nat) (hl : liftBound D alpha count)
    (catalogue : pool.length ≤ ((List.range (alpha/2+1)).map count).sum) :
    xs.length < 8*2^((alpha+1)^2 / 8) ∧
    xs.length < 8*2^((D+1)^2 / 8) := by
  have le := Nat.le_trans (first_distinct charts leg odd matchParts first).2 catalogue
  exact ⟨first_odd_ceiling D alpha xs.length count hd (by omega) hl le,
    width_ceiling D alpha xs.length count hd (by omega) hl le⟩

/-- Any matching of the original pieces with pair-invariant labels
    yields a permutation to adjacent equal pairs of residual occurrences. -/
theorem matching_paired {xs : List ρ} {bs : List (Piece m)} {e : Nat}
    (lab : Piece m → β) (mat : Matching e bs) (hr : EvenLabels.RigidLabels e bs lab)
    (layout : (bs.map lab).Perm (xs.flatMap parts)) : Paired (xs.flatMap parts) := by
  classical
  apply (pairing _).mpr
  intro b
  rw [← layout.count_eq b]
  exact EvenLabels.matching_labels bs mat lab (EvenLabels.pair_label hr) b

theorem first_rank [DecidableEq β] {coords : List β}
    (charts : Charts pool parts f k fixed A) (cover : Covered pool parts coords)
    {xs : List ρ} (leg : xs ⊆ pool) (odd : xs.length%2 = 1)
    (matchParts : Paired (xs.flatMap parts))
    (first : ∀ n, n%2 = 1 → T f k fixed n → xs.length ≤ n) :
    xs.length ≤ rowRank ((rows parts coords pool).map tagged) ∧
    xs.length ≤ coords.length + 1 := by
  obtain ⟨ys,sub,_,par,le,hz⟩ :=
    rank_subset cover ⟨xs.length,odd,xs,leg,rfl,matchParts⟩
  have h := Nat.le_trans (first _ par (witness_of_zero charts cover sub.subset hz)) le
  exact ⟨h,Nat.le_trans h (Nat.sub_le _ _)⟩

def group (pool : List ρ) (codim : ρ → Nat) (c : Nat) :=
  pool.countP (fun a => decide (codim a = c))

theorem group_total (pool : List ρ) (codim : ρ → Nat) (n : Nat) :
    ((List.range n).map (group pool codim)).sum =
    pool.countP (fun a => decide (codim a < n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.sum_append,ih]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,group]
    clear ih
    induction pool with
    | nil => rfl
    | cons a pool ht =>
      simp only [List.countP_cons,decide_eq_true_eq]
      split <;> split <;> split <;> omega

/-- A geometric matching for the extremizer suffices. Grouping the
    complete catalogue by codimension now supplies its total count. -/
theorem bound_of_matching (charts : Charts pool parts f k fixed A)
    {xs : List ρ} (leg : xs ⊆ pool) (odd : xs.length%2 = 1)
    {bs : List (Piece m)} {e : Nat}
    (lab : Piece m → β) (mat : Matching e bs) (hr : EvenLabels.RigidLabels e bs lab)
    (layout : (bs.map lab).Perm (xs.flatMap parts))
    (first : ∀ n, n%2 = 1 → T f k fixed n → xs.length ≤ n)
    {alpha : Nat} (size : alpha + 2*k = 2*D) (hd : alpha ≤ D)
    (codim : ρ → Nat) (cap : ∀ a ∈ pool, 2*codim a ≤ alpha)
    (hl : liftBound D alpha (group pool codim)) :
    xs.length < 8*2^((alpha+1)^2 / 8) ∧
    xs.length < 8*2^((D+1)^2 / 8) := by
  apply first_bound charts leg odd (matching_paired lab mat hr layout) first size hd _ hl
  rw [group_total]
  apply Nat.le_of_eq
  symm
  apply List.countP_eq_length.mpr
  intro a ha
  specialize cap a ha
  exact decide_eq_true (by omega)

end Coordinates
end Slice.ResidualParity

