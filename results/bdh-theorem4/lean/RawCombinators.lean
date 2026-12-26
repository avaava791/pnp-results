/- Primitive recursion of the bounded simulator by explicit composition. -/
import RawMachine

namespace MultiBridge
set_option maxHeartbeats 2500000
set_option maxRecDepth 4000
set_option autoImplicit false

section
variable {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]

theorem probe_pr [DecidableEq β] {f : α → β} {l : α → List (β × γ)} {d : α → γ}
    (hf : Primrec f) (hl : Primrec l) (hd : Primrec d) :
    Primrec fun a => probe (f a) (l a) (d a) :=
  Primrec.option_getD.comp (Primrec.listLookup.comp hf hl) hd
end

theorem desc_pr : Primrec desc := Primrec.option_getD.comp Primrec.decode (.const _)

theorem canon_pr : Primrec canon := by
  unfold canon
  exact Primrec.pair (Primrec.nat_sub.comp Primrec.fst Primrec.snd)
    (Primrec.nat_sub.comp Primrec.snd Primrec.fst)

theorem shift_pr : Primrec₂ shift := by
  unfold shift
  apply Primrec₂.mk
  have u : Primrec fun p : Pos × Dir => p.1.1 := Primrec.fst.comp Primrec.fst
  have v : Primrec fun p : Pos × Dir => p.1.2 := Primrec.snd.comp Primrec.fst
  exact Primrec.ite (Primrec.eq.comp Primrec.snd (.const (some true)))
    (Primrec.pair (Primrec.succ.comp u) v)
    (Primrec.ite (Primrec.eq.comp Primrec.snd (.const (some false)))
      (Primrec.pair u (Primrec.succ.comp v)) Primrec.fst)

theorem read_pr : Primrec readCell := by
  unfold readCell
  exact probe_pr (canon_pr.comp Primrec.fst) Primrec.snd (.const none)

theorem write_pr : Primrec₂ writeMove := by
  unfold writeMove
  apply Primrec₂.mk
  have p : Primrec fun z : Tape × Op => z.1.1 := Primrec.fst.comp Primrec.fst
  exact Primrec.pair (shift_pr.comp p (Primrec.snd.comp Primrec.snd))
    (Primrec.list_cons.comp (Primrec.pair (canon_pr.comp p)
      (Primrec.option_getD.comp (Primrec.fst.comp Primrec.snd) (read_pr.comp Primrec.fst)))
      (Primrec.snd.comp Primrec.fst))

theorem symbol_pr : Primrec₂ inSym := by
  unfold inSym
  apply Primrec₂.mk
  exact Primrec.ite (Primrec.eq.comp Primrec.snd (.const 0)) (.const none)
    (Primrec.list_getElem?.comp Primrec.fst (Primrec.nat_sub.comp Primrec.snd (.const 1)))

theorem move_pr : Primrec fun p : ℕ × ℕ × Dir => move p.1 p.2.1 p.2.2 := by
  unfold move
  have i : Primrec fun z : ℕ × ℕ × Dir => z.2.1 := Primrec.fst.comp Primrec.snd
  have d : Primrec fun z : ℕ × ℕ × Dir => z.2.2 := Primrec.snd.comp Primrec.snd
  exact Primrec.ite (Primrec.eq.comp d (.const (some true)))
    (Primrec.nat_min.comp (Primrec.succ.comp Primrec.fst) (Primrec.succ.comp i))
    (Primrec.ite (Primrec.eq.comp d (.const (some false)))
      (Primrec.nat_sub.comp i (.const 1)) i)

theorem read_all_pr : Primrec₂ readAll := by
  unfold readAll
  apply Primrec₂.mk
  refine Primrec.list_map (Primrec.list_range.comp Primrec.fst) ?_
  exact (read_pr.comp ((Primrec.list_getD empty).comp (Primrec.snd.comp Primrec.fst)
    Primrec.snd)).to₂

theorem change_pr : Primrec fun p : ℕ × List Tape × List Op =>
    changeAll p.1 p.2.1 p.2.2 := by
  unfold changeAll
  refine Primrec.list_map (Primrec.list_range.comp Primrec.fst) ?_
  exact (write_pr.comp
    ((Primrec.list_getD empty).comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)
    ((Primrec.list_getD quiet).comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)).to₂

theorem init_pr : Primrec initial := by
  unfold initial
  have h : Primrec fun p : Core => (List.range p.1.1).map (fun _ => empty) :=
    Primrec.list_map (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst)) (.const empty)
  exact Primrec.pair (Primrec.option_some.comp
    (Primrec.nat_mod.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.succ.comp (Primrec.snd.comp Primrec.fst))))
    (Primrec.pair (.const 1) (Primrec.pair h (.const [])))

theorem fetch_pr : Primrec fun p : Core × List Bool × Snap => fetch p.1 p.2.1 p.2.2 := by
  unfold fetch
  have p : Primrec fun a : Core × List Bool × Snap => a.1 := Primrec.fst
  have w : Primrec fun a : Core × List Bool × Snap => a.2.1 := Primrec.fst.comp Primrec.snd
  have s : Primrec fun a : Core × List Bool × Snap => a.2.2 := Primrec.snd.comp Primrec.snd
  exact probe_pr
    (Primrec.pair (Primrec.option_getD.comp (Primrec.fst.comp s) (.const 0))
      (Primrec.pair (symbol_pr.comp w (Primrec.fst.comp (Primrec.snd.comp s)))
        (read_all_pr.comp (Primrec.fst.comp (Primrec.fst.comp p))
          (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp s))))))
    (Primrec.snd.comp (Primrec.snd.comp p)) (.const halt)

theorem act_pr : Primrec fun p : (ℕ × ℕ) × ℕ × Snap × Instr =>
    act p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  unfold act
  let X := (ℕ × ℕ) × ℕ × Snap × Instr
  have h : Primrec fun p : X => p.1 := Primrec.fst
  have n : Primrec fun p : X => p.2.1 := Primrec.fst.comp Primrec.snd
  have s : Primrec fun p : X => p.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have a : Primrec fun p : X => p.2.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have nxt : Primrec fun p : X => p.2.2.2.2.2.2.map (fun q => q % (p.1.2 + 1)) := by
    refine Primrec.option_map (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp a))) ?_
    exact (Primrec.nat_mod.comp Primrec.snd (Primrec.succ.comp
      (Primrec.snd.comp (h.comp Primrec.fst)))).to₂
  exact Primrec.pair nxt (Primrec.pair
    (move_pr.comp (Primrec.pair n (Primrec.pair
      (Primrec.fst.comp (Primrec.snd.comp s)) (Primrec.fst.comp a))))
    (Primrec.pair
      (change_pr.comp (Primrec.pair (Primrec.fst.comp h) (Primrec.pair
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp s)))
        (Primrec.fst.comp (Primrec.snd.comp a)))))
      (Primrec.list_append.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp s)))
        (Primrec.optionToList.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp a)))))))

theorem step_pr : Primrec₂ fun pw : Core × List Bool => step pw.1 pw.2 := by
  unfold step
  apply Primrec₂.mk
  have p : Primrec fun a : (Core × List Bool) × Snap => a.1.1 := Primrec.fst.comp Primrec.fst
  have w : Primrec fun a : (Core × List Bool) × Snap => a.1.2 := Primrec.snd.comp Primrec.fst
  have s : Primrec fun a : (Core × List Bool) × Snap => a.2 := Primrec.snd
  exact Primrec.ite (Primrec.eq.comp (Primrec.fst.comp s) (.const none)) s
    (act_pr.comp (Primrec.pair (Primrec.fst.comp p) (Primrec.pair
      (Primrec.list_length.comp w) (Primrec.pair s
        (fetch_pr.comp (Primrec.pair p (Primrec.pair w s)))))))

theorem power_pr : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := by
  refine (Primrec.nat_rec' (α := ℕ × ℕ) (h := fun p q => q.2 * p.1)
    Primrec.snd (Primrec.const 1) (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd)
      (Primrec.fst.comp Primrec.fst)).to₂).to₂.of_eq ?_
  intro a b
  induction b with
  | zero => simp
  | succ b ih => simp [ih, pow_succ]

theorem result_pr : Primrec₂ result := by
  unfold result
  apply Primrec₂.mk
  refine Primrec.nat_iterate (h := fun p : Desc × List Bool => step p.1.1 p.2)
    ?_ (init_pr.comp (Primrec.fst.comp Primrec.fst)) ?_
  · exact Primrec.nat_mul.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
      (power_pr.comp (Primrec.succ.comp (Primrec.list_length.comp Primrec.snd))
        (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  · exact (step_pr.comp (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.snd.comp Primrec.fst)) Primrec.snd).to₂

theorem ok_pr : PrimrecRel ok := by
  unfold ok
  apply PrimrecRel.mk
  exact PrimrecPred.and (Primrec.eq.comp (Primrec.fst.comp Primrec.fst) (.const none))
    (Primrec.eq.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
      (Primrec.list_cons.comp Primrec.snd (.const [])))

end MultiBridge
