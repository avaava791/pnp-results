import Catalogue

namespace PNP
open Turing
set_option autoImplicit false
set_option maxHeartbeats 1000000

/- A zero-work-tape finite machine can memorize all words of any given sample.
   No assumption about P vs NP enters this construction. -/
abbrev Word := List Bool
def pref (L : List Word) : List Word := [] :: L.flatMap List.inits
abbrev Prefix (L : List Word) := {a : Word // a ∈ pref L}

def atStart (L : List Word) : Prefix L := ⟨[],by simp [pref]⟩
def trieTr (L : List Word) (out : Word → Bool)
    (q : Prefix L) (u : Option Bool) (_ : Fin 0 → Option Bool) :
    Action 0 Bool (Prefix L) :=
  match u with
  | none => ⟨.zero,Fin.elim0,some (out q.val),none⟩
  | some b =>
    if h : q.val ++ [b] ∈ pref L then
      ⟨.pos,Fin.elim0,none,some ⟨q.val ++ [b],h⟩⟩
    else ⟨.zero,Fin.elim0,some false,none⟩

def trie (L : List Word) (out : Word → Bool) : MultiTapeTM 0 Bool (Prefix L) :=
  MultiTapeTM.ofTr (atStart L) (trieTr L out)

variable {L : List Word} {w : Word}

def prefixAt (hw : w ∈ L) (i : ℕ) : Prefix L :=
  ⟨w.take i,List.mem_cons.mpr (.inr (List.mem_flatMap.mpr
    ⟨w,hw,(List.mem_inits _ _).mpr (List.take_prefix _ _)⟩))⟩

theorem trie_prefix (out : Word → Bool) (hw : w ∈ L) (i : ℕ) (hi : i ≤ w.length) :
    let M := trie L out
    let cf := M.runFrom (M.initCfg w) i
    cf.state = some (prefixAt hw i) ∧ cf.inputPos.val = 1 + i ∧ cf.output = [] := by
  induction i with
  | zero =>
    refine ⟨rfl,?_,rfl⟩
    change (1 : Fin (w.length+2)).val = 1 + 0
    simp
  | succ i ih =>
    let M := trie L out
    let z := M.runFrom (M.initCfg w) i
    obtain ⟨hs,hp,ho⟩ := ih (by omega)
    have read : z.inputSymbol = some w[i] := inputSymbolInner i hp hi
    have hm : (prefixAt hw i).val ++ [w[i]] ∈ pref L := by
      change w.take i ++ [w[i]] ∈ pref L
      rw [List.take_append_getElem hi]
      exact (prefixAt hw (i+1)).property
    have hstep : M.runFrom (M.initCfg w) (i+1) = M.step z :=
      Function.iterate_succ_apply' _ _ _
    change (M.runFrom (M.initCfg w) (i+1)).state = _ ∧
      (M.runFrom (M.initCfg w) (i+1)).inputPos.val = _ ∧
      (M.runFrom (M.initCfg w) (i+1)).output = _
    change z.state = some (prefixAt hw i) at hs
    rw [hstep, MultiTapeTM.step_of_state hs]
    change z.inputPos.val = 1+i at hp
    change z.output = [] at ho
    simp only [show M = MultiTapeTM.ofTr (atStart L) (trieTr L out) from rfl,
      MultiTapeTM.tr_ofTr, read, trieTr, dite_eq_left hm, Action.apply, ho]
    refine ⟨?_,?_,rfl⟩
    · congr 1
      apply Subtype.ext
      exact List.take_append_getElem hi
    · simp [moveInputPos,SignType.cast,hp]
      split <;> simp_all <;> omega

theorem trie_end (out : Word → Bool) (hw : w ∈ L) :
    let M := trie L out
    Ended (M.runFrom (M.initCfg w) (w.length+1)) (out w) := by
  let M := trie L out
  let z := M.runFrom (M.initCfg w) w.length
  obtain ⟨hs,hp,ho⟩ := trie_prefix out hw w.length le_rfl
  have read : z.inputSymbol = none :=
    inputSymbol_eq_none_of_boundary (.inr (hp.trans (Nat.add_comm ..)))
  have hstep : M.runFrom (M.initCfg w) (w.length+1) = M.step z :=
    Function.iterate_succ_apply' _ _ _
  change Ended (M.runFrom (M.initCfg w) (w.length+1)) _
  change z.state = some (prefixAt hw w.length) at hs
  rw [hstep, MultiTapeTM.step_of_state hs]
  change z.output = [] at ho
  simp only [show M = MultiTapeTM.ofTr (atStart L) (trieTr L out) from rfl,
     MultiTapeTM.tr_ofTr, read, trieTr, Ended, Action.apply,ho,prefixAt,List.take_length]
  exact ⟨trivial,rfl⟩

/-- Any finite pattern of successes and failures (not only successes) is realized
    by one genuine machine with the SAME clock |w|+1 and no work tapes. -/
theorem realize (S : List Formula) (want : Formula → Bool) :
    ∃ (n : ℕ) (u : Fin n) (t : Table 0 n), ∀ φ ∈ S,
      check ⟨0,n,u,t,1,1⟩ φ = want φ := by
  classical
  let L := S.map encodeCNF
  let get : Word → Formula := Function.invFun encodeCNF
  let out : Word → Bool := fun w =>
    if want (get w) then satBit (get w) else !(satBit (get w))
  let M := trie L out
  let _ : Finite (Prefix L) := (pref L).finite_toSet.to_subtype
  obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin (Prefix L)
  obtain ⟨t,ht⟩ := table_exists M e
  refine ⟨n,e M.q₀,t,?_⟩
  intro φ hφ
  apply Bool.eq_iff_iff.mpr
  rw [check_spec, ht]
  have hw : encodeCNF φ ∈ L := List.mem_map.mpr ⟨φ,hφ,rfl⟩
  have h := trie_end out hw
  have eq : clock 1 1 (encodeCNF φ).length = (encodeCNF φ).length + 1 := by simp [clock]
  have g : get (encodeCNF φ) = φ := Function.leftInverse_invFun encode_inj φ
  rw [eq]
  change Ended (M.runFrom (M.initCfg (encodeCNF φ)) ((encodeCNF φ).length + 1)) (out (encodeCNF φ)) at h
  simp only [Ended, Cfg.mapState_state,Cfg.mapState_output,h.1,h.2,Option.map_none]
  cases hu : want φ <;> simp [out,g,hu]

#print axioms trie_end
#print axioms realize
end PNP
