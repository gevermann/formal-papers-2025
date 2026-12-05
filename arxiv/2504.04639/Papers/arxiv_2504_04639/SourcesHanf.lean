module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Larrauri, "Ineffectiveness for
   Search and Undecidability of PCSP Meta-Problems", arXiv:2504.04639,
   https://arxiv.org/abs/2504.04639. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_04639.SourcesBase
import CslibFrontier.Computability.Machines.Turing.TM2.PartrecToTM2
import Mathlib.Computability.PartrecCode
import Mathlib.Computability.TuringMachine.StackTuringMachine
import Mathlib.Computability.TuringMachine.ToPartrec
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Card
import Mathlib.Data.FinEnum

/-!
# Non-Computability of Grid and Super-Grid Homomorphisms (Hanf 1974)

This module proves **Proposition `prop:grid` (3)** (`exists_noncomputable_hom_grid`, Hanf 1974)
and **Proposition `prop:3-grid` (3)** (`exists_noncomputable_hom_superGrid`) of Larrauri
(`arXiv:2504.04639`, `main.tex:523, 1337-1344, 3211-3214`): there exist finite structures `T`
admitting homomorphisms from `Γ` (resp. `Γ^+`) such that no homomorphism is computable.
-/

public section

namespace Papers.arxiv_2504_04639

open Turing StateTransition

section HanfNonComputable

/-- Kleene's recursively inseparable pair of c.e. sets:
`A = {n | φ_n(n) = 0}` and `B = {n | φ_n(n) = 1}`. -/
private def sepA : Set ℕ := {n | (Denumerable.ofNat Nat.Partrec.Code n).eval n = Part.some 0}
private def sepB : Set ℕ := {n | (Denumerable.ofNat Nat.Partrec.Code n).eval n = Part.some 1}

private theorem sepA_disjoint_sepB : Disjoint sepA sepB := by
  rw [Set.disjoint_left]
  intro n hA hB
  have h01 : (Part.some 0 : Part ℕ) = Part.some 1 := hA.symm.trans hB
  exact Nat.zero_ne_one (Part.some_inj.mp h01)

/-- No computable predicate `w : ℕ → Bool` separates `sepA` from `sepB`. -/
private theorem not_computable_separator (w : ℕ → Bool)
    (hA : ∀ n ∈ sepA, w n = true) (hB : ∀ n ∈ sepB, w n = false) :
    ¬ Computable w := by
  intro hw
  let f : ℕ → ℕ := fun n => cond (w n) 1 0
  have hf : Computable f :=
    Computable.cond hw (Computable.const 1) (Computable.const 0)
  have hfPart : Nat.Partrec fun n => (f n : Part ℕ) :=
    Nat.Partrec.of_eq hf fun n => by simp [Part.map_some]
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hfPart
  let n0 : ℕ := Encodable.encode c
  have hev : (Denumerable.ofNat Nat.Partrec.Code n0).eval n0 = Part.some (f n0) := by
    rw [Denumerable.ofNat_encode]
    exact congrFun hc n0
  cases hwn : w n0 with
  | true =>
    have hmemB : n0 ∈ sepB := by
      change (Denumerable.ofNat Nat.Partrec.Code n0).eval n0 = Part.some 1
      rw [hev]; simp [f, hwn]
    have hfalse := hB n0 hmemB
    rw [hwn] at hfalse; cases hfalse
  | false =>
    have hmemA : n0 ∈ sepA := by
      change (Denumerable.ofNat Nat.Partrec.Code n0).eval n0 = Part.some 0
      rw [hev]; simp [f, hwn]
    have htrue := hA n0 hmemA
    rw [hwn] at htrue; cases htrue

/-- Primitive-recursive prefix violation checker on binary codes: given `m : ℕ`, let `bs` be
`(Nat.bits m).reverse.tail`; return `1` iff some `n < bs.length` violates `(sepA, sepB)` within
`bs.length` steps of `evaln`, else `0`. -/
private def checkPrefixNat (m : ℕ) : ℕ :=
  let bs := (Nat.bits m).reverse.tail
  if (List.range bs.length).any fun n =>
      match Nat.Partrec.Code.evaln bs.length (Denumerable.ofNat Nat.Partrec.Code n) n with
      | some 0 => !bs.getD n false
      | some 1 => bs.getD n false
      | _ => false then 1 else 0

private theorem checkPrefixNat_zero_or_one (m : ℕ) :
    checkPrefixNat m = 0 ∨ checkPrefixNat m = 1 := by
  dsimp only [checkPrefixNat]; split_ifs <;> simp

private theorem primrec_checkPrefixNat : Primrec checkPrefixNat := by
  have hbs : Primrec (fun m : ℕ => (Nat.bits m).reverse.tail) :=
    Primrec.list_tail.comp (Primrec.list_reverse.comp PartrecToTM2.primrec_bits)
  have hlen : Primrec (fun m : ℕ => ((Nat.bits m).reverse.tail).length) :=
    Primrec.list_length.comp hbs
  have hrange : Primrec (fun m : ℕ => List.range ((Nat.bits m).reverse.tail).length) :=
    Primrec.list_range.comp hlen
  have htest : Primrec₂ (fun (m n : ℕ) =>
      match Nat.Partrec.Code.evaln ((Nat.bits m).reverse.tail).length
          (Denumerable.ofNat Nat.Partrec.Code n) n with
      | some 0 => !((Nat.bits m).reverse.tail).getD n false
      | some 1 => ((Nat.bits m).reverse.tail).getD n false
      | _ => false) := by
    have hev : Primrec (fun p : ℕ × ℕ =>
        Nat.Partrec.Code.evaln ((Nat.bits p.1).reverse.tail).length
          (Denumerable.ofNat Nat.Partrec.Code p.2) p.2) :=
      Nat.Partrec.Code.primrec_evaln.comp
        (Primrec.pair (Primrec.pair (hlen.comp Primrec.fst)
          (Primrec.ofNat Nat.Partrec.Code |>.comp Primrec.snd)) Primrec.snd)
    have hbit : Primrec (fun p : ℕ × ℕ => ((Nat.bits p.1).reverse.tail).getD p.2 false) :=
      (Primrec.list_getD false).comp (hbs.comp Primrec.fst) Primrec.snd
    refine (Primrec.option_casesOn hev (Primrec.const false)
      (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0))
        (Primrec.not.comp (hbit.comp Primrec.fst))
        (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 1))
          (hbit.comp Primrec.fst) (Primrec.const false))).to₂).of_eq fun p => ?_
    dsimp only
    generalize Nat.Partrec.Code.evaln ((Nat.bits p.1).reverse.tail).length
        (Denumerable.ofNat Nat.Partrec.Code p.2) p.2 = r
    cases r with
    | none => rfl
    | some v =>
      cases v with
      | zero => rfl
      | succ v => cases v <;> rfl
  have hfold_any : ∀ (l : List ℕ) (p : ℕ → Bool),
      l.foldr (fun x acc => p x || acc) false = l.any p := fun l p => by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [List.foldr_cons, List.any_cons, ih]
  have hany : Primrec (fun m : ℕ =>
      (List.range ((Nat.bits m).reverse.tail).length).any fun n =>
        match Nat.Partrec.Code.evaln ((Nat.bits m).reverse.tail).length
            (Denumerable.ofNat Nat.Partrec.Code n) n with
        | some 0 => !((Nat.bits m).reverse.tail).getD n false
        | some 1 => ((Nat.bits m).reverse.tail).getD n false
        | _ => false) := by
    have hfold := Primrec.list_foldr hrange (Primrec.const false)
      (Primrec.or.comp (htest.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd)).to₂
    exact hfold.of_eq fun m => by dsimp only; exact hfold_any _ _
  exact Primrec.ite (Primrec.eq.comp hany (Primrec.const true))
    (Primrec.const 1) (Primrec.const 0)

/-- Fold an LSB-first bit list into a natural number. -/
private def listToNat (l : List Bool) : ℕ :=
  l.foldr Nat.bit 0

/-- Encode a prefix `[w 0, ..., w (k-1)]` as `m` whose `Nat.bits m = [w (k-1), ..., w 0, true]`. -/
private def prefixToNat (w : ℕ → Bool) (k : ℕ) : ℕ :=
  listToNat (((List.range k).map w).reverse ++ [true])

private theorem bits_prefixToNat (w : ℕ → Bool) (k : ℕ) :
    Nat.bits (prefixToNat w k) = ((List.range k).map w).reverse ++ [true] := by
  unfold prefixToNat
  have hof : ∀ l : List Bool, Nat.bits (listToNat (l ++ [true])) = l ++ [true] := by
    intro l
    induction l with
    | nil => simp [listToNat]
    | cons b tl ih =>
      simp only [List.cons_append, listToNat, List.foldr_cons]
      have hne : listToNat (tl ++ [true]) ≠ 0 := by
        intro h0
        have := congrArg Nat.bits h0
        rw [ih] at this
        simp at this
      change Nat.bits (Nat.bit b (listToNat (tl ++ [true]))) = _
      rw [Nat.bits_append_bit _ _ (fun h => absurd h hne), ih]
  exact hof _

private theorem reverse_tail_bits_prefixToNat (w : ℕ → Bool) (k : ℕ) :
    (Nat.bits (prefixToNat w k)).reverse.tail = (List.range k).map w := by
  rw [bits_prefixToNat, List.reverse_append, List.reverse_reverse]
  rfl

private theorem checkPrefixNat_zero_forall_iff (w : ℕ → Bool) :
    (∀ k : ℕ, checkPrefixNat (prefixToNat w k) = 0) ↔
      (∀ n ∈ sepA, w n = true) ∧ (∀ n ∈ sepB, w n = false) := by
  constructor
  · intro hall
    refine ⟨fun n hn => ?_, fun n hn => ?_⟩
    · have h0 : (0 : ℕ) ∈ (Denumerable.ofNat Nat.Partrec.Code n).eval n := by
        rw [hn]; exact Part.mem_some 0
      obtain ⟨s, hs⟩ := Nat.Partrec.Code.evaln_complete.mp h0
      let k := max (n + 1) s
      have hk := hall k
      dsimp only [checkPrefixNat] at hk
      rw [reverse_tail_bits_prefixToNat] at hk
      have hmono := Nat.Partrec.Code.evaln_mono (le_max_right (n + 1) s) hs
      have hnk : n < k := by dsimp only [k]; omega
      have hget : ((List.range k).map w).getD n false = w n := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hnk])]
        simp
      have hlen : ((List.range k).map w).length = k := by simp
      rw [hlen] at hk
      have hmem : n ∈ List.range k := List.mem_range.mpr hnk
      have hany : (List.range k).any (fun m =>
          match Nat.Partrec.Code.evaln k (Denumerable.ofNat Nat.Partrec.Code m) m with
          | some 0 => !((List.range k).map w).getD m false
          | some 1 => ((List.range k).map w).getD m false
          | _ => false) = false := by
        by_contra h
        have ht : _ = true := Bool.eq_true_of_not_eq_false h
        rw [ht] at hk
        simp at hk
      have hfalse := List.any_eq_false.mp hany n hmem
      have heq : Nat.Partrec.Code.evaln k (Denumerable.ofNat Nat.Partrec.Code n) n = some 0 :=
        Option.mem_def.mp hmono
      rw [heq, hget] at hfalse
      cases hw : w n <;> simp_all
    · have h1 : (1 : ℕ) ∈ (Denumerable.ofNat Nat.Partrec.Code n).eval n := by
        rw [hn]; exact Part.mem_some 1
      obtain ⟨s, hs⟩ := Nat.Partrec.Code.evaln_complete.mp h1
      let k := max (n + 1) s
      have hk := hall k
      dsimp only [checkPrefixNat] at hk
      rw [reverse_tail_bits_prefixToNat] at hk
      have hmono := Nat.Partrec.Code.evaln_mono (le_max_right (n + 1) s) hs
      have hnk : n < k := by dsimp only [k]; omega
      have hget : ((List.range k).map w).getD n false = w n := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hnk])]
        simp
      have hlen : ((List.range k).map w).length = k := by simp
      rw [hlen] at hk
      have hmem : n ∈ List.range k := List.mem_range.mpr hnk
      have hany : (List.range k).any (fun m =>
          match Nat.Partrec.Code.evaln k (Denumerable.ofNat Nat.Partrec.Code m) m with
          | some 0 => !((List.range k).map w).getD m false
          | some 1 => ((List.range k).map w).getD m false
          | _ => false) = false := by
        by_contra h
        have ht : _ = true := Bool.eq_true_of_not_eq_false h
        rw [ht] at hk
        simp at hk
      have hfalse := List.any_eq_false.mp hany n hmem
      have heq : Nat.Partrec.Code.evaln k (Denumerable.ofNat Nat.Partrec.Code n) n = some 1 :=
        Option.mem_def.mp hmono
      rw [heq, hget] at hfalse
      cases hw : w n <;> simp_all
  · rintro ⟨hA, hB⟩ k
    dsimp only [checkPrefixNat]
    rw [reverse_tail_bits_prefixToNat]
    have hany : (List.range ((List.range k).map w).length).any (fun n =>
        match Nat.Partrec.Code.evaln ((List.range k).map w).length
            (Denumerable.ofNat Nat.Partrec.Code n) n with
        | some 0 => !((List.range k).map w).getD n false
        | some 1 => ((List.range k).map w).getD n false
        | _ => false) = false := by
      rw [List.any_eq_false]
      intro n hn
      have hlt : n < k := by simpa using hn
      have hget : ((List.range k).map w).getD n false = w n := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hlt])]
        simp
      cases hev : Nat.Partrec.Code.evaln ((List.range k).map w).length
          (Denumerable.ofNat Nat.Partrec.Code n) n with
      | none => simp
      | some v =>
        have hmem : v ∈ (Denumerable.ofNat Nat.Partrec.Code n).eval n :=
          Nat.Partrec.Code.evaln_sound (Option.mem_def.mpr hev)
        cases v with
        | zero =>
          have hsep : n ∈ sepA := Part.eq_some_iff.mpr hmem
          rw [hget, hA n hsep]; simp
        | succ v =>
          cases v with
          | zero =>
            have hsep : n ∈ sepB := Part.eq_some_iff.mpr hmem
            rw [hget, hB n hsep]; simp
          | succ _ => simp
    rw [hany]; rfl

-- Compile `checkPrefixNat` into a fixed finite-state `TM0` machine `checkTM0`.
private theorem exists_checkCode :
    ∃ u : ToPartrec.Code, ∀ m : ℕ, u.eval [m] = Part.some [checkPrefixNat m] := by
  have hf : Partrec fun m : ℕ => (checkPrefixNat m : Part ℕ) :=
    primrec_checkPrefixNat.to_comp
  obtain ⟨u, hu⟩ := ToPartrec.Code.exists_code (Nat.Partrec'.part_iff₁.mpr hf)
  refine ⟨u, fun m => ?_⟩
  have h : u.eval [m] = Part.some [checkPrefixNat m] := by
    have h0 := hu ⟨[m], rfl⟩
    simpa [List.Vector.head] using h0
  exact h

private noncomputable def checkCode : ToPartrec.Code := Classical.choose exists_checkCode

private theorem checkCode_spec (m : ℕ) :
    checkCode.eval [m] = Part.some [checkPrefixNat m] :=
  Classical.choose_spec exists_checkCode m

private abbrev CheckΓ := TM2to1.Γ' PartrecToTM2.K' fun _ => PartrecToTM2.Γ'

private abbrev CheckΛ : Type := PartrecToTM2.Λ'

private noncomputable instance : Inhabited CheckΛ :=
  ⟨PartrecToTM2.trNormal checkCode PartrecToTM2.Cont'.halt⟩

private def checkM₂ :
    CheckΛ → TM2.Stmt (fun _ : PartrecToTM2.K' => PartrecToTM2.Γ')
      CheckΛ (Option PartrecToTM2.Γ') :=
  PartrecToTM2.tr

private noncomputable def checkM₁ := TM2to1.tr checkM₂
private noncomputable def checkM₀ := TM1to0.tr checkM₁

private noncomputable def checkS₁ :=
  TM2to1.trSupp checkM₂ (PartrecToTM2.codeSupp checkCode PartrecToTM2.Cont'.halt : Finset CheckΛ)

private noncomputable def checkS₀ := TM1to0.trStmts checkM₁ checkS₁

private abbrev CheckState : Type := (checkS₀ : Set (TM1to0.Λ' checkM₁))

private theorem checkSupports₀ : TM0.Supports checkM₀ (checkS₀ : Set (TM1to0.Λ' checkM₁)) :=
  TM1to0.tr_supports checkM₁
    (TM2to1.tr_supports checkM₂ (PartrecToTM2.tr_supports checkCode PartrecToTM2.Cont'.halt))

private noncomputable instance : Inhabited CheckState :=
  ⟨⟨default, checkSupports₀.1⟩⟩

private noncomputable def checkTM0 : TM0.Machine CheckΓ CheckState := fun q a =>
  (checkM₀ q.1 a).pmap (fun x hx => (⟨x.1, checkSupports₀.2 hx q.2⟩, x.2)) fun _ h => h

private def checkInput (m : ℕ) : List CheckΓ :=
  TM2to1.trInit (Γ := fun _ : PartrecToTM2.K' => PartrecToTM2.Γ')
    PartrecToTM2.K'.main (PartrecToTM2.trList [m])

private def liftCheckCfg (c : TM0.Cfg CheckΓ CheckState) :
    TM0.Cfg CheckΓ (TM1to0.Λ' checkM₁) :=
  ⟨c.q.1, c.Tape⟩

private theorem step_liftCheckCfg (c : TM0.Cfg CheckΓ CheckState) :
    (TM0.step checkTM0 c).map liftCheckCfg = TM0.step checkM₀ (liftCheckCfg c) := by
  obtain ⟨q, T⟩ := c
  dsimp only [TM0.step, checkTM0, liftCheckCfg]
  rw [Option.map_map, Option.map_pmap]
  dsimp only [Function.comp_def, liftCheckCfg]
  exact Option.pmap_eq_map _ _ _ _

private theorem checkTM0_respects :
    Respects (TM0.step checkTM0) (TM0.step checkM₀) fun c c' => liftCheckCfg c = c' := by
  refine fun_respects.2 fun c => ?_
  have h := step_liftCheckCfg c
  rcases e : TM0.step checkTM0 c with _ | c'
  · rw [e] at h; exact h.symm
  · rw [e] at h; exact Relation.TransGen.single h.symm

private theorem eval_checkTM0_eq (l : List CheckΓ) :
    TM0.eval checkTM0 l = TM0.eval checkM₀ l := by
  simp only [TM0.eval]
  have htr := StateTransition.tr_eval' (TM0.step checkTM0) (TM0.step checkM₀) liftCheckCfg
    checkTM0_respects (TM0.init l)
  change Part.map (fun c => c.Tape.right₀) (eval (TM0.step checkTM0) (TM0.init l)) =
    Part.map (fun c => c.Tape.right₀) (eval (TM0.step checkM₀) (liftCheckCfg (TM0.init l)))
  rw [htr]
  change Part.map (fun c => c.Tape.right₀) (eval (TM0.step checkTM0) (TM0.init l)) =
    Part.map (fun c => c.Tape.right₀)
      (Part.map liftCheckCfg (eval (TM0.step checkTM0) (TM0.init l)))
  rw [Part.map_map]
  rfl

/-- Exact halting-output characterization of `checkTM0`: for every `m : ℕ`, `checkTM0` halts on
`checkInput m` at a final configuration `c` whose cell `+1` (`c.Tape.nth 1`) has `K'.main` symbol
`some Γ'.bit1` iff `checkPrefixNat m = 1`. -/
private theorem checkTM0_halts_and_output (m : ℕ) :
    ∃ c : TM0.Cfg CheckΓ CheckState,
      Reaches (TM0.step checkTM0) (TM0.init (checkInput m)) c ∧
      TM0.step checkTM0 c = none ∧
      ((c.Tape.nth 1).2 PartrecToTM2.K'.main = some PartrecToTM2.Γ'.bit1 ↔
        checkPrefixNat m = 1) := by
  have htm2_eq :
      (TM2.init PartrecToTM2.K'.main (PartrecToTM2.trList [m]) :
        TM2.Cfg (fun _ : PartrecToTM2.K' => PartrecToTM2.Γ') CheckΛ
          (Option PartrecToTM2.Γ')) =
        PartrecToTM2.init checkCode [m] := by
    simp only [TM2.init, PartrecToTM2.init]
    congr 1
    · funext k; cases k <;> rfl
  have htm2 : PartrecToTM2.trList [checkPrefixNat m] ∈
      TM2.eval checkM₂ PartrecToTM2.K'.main (PartrecToTM2.trList [m]) := by
    rw [TM2.eval, htm2_eq]
    have htr := PartrecToTM2.tr_eval checkCode [m]
    change StateTransition.eval (TM2.step checkM₂) _ = _ at htr
    rw [htr, checkCode_spec]
    exact Part.mem_map (fun c : PartrecToTM2.Cfg' => c.stk PartrecToTM2.K'.main)
      (Part.mem_map PartrecToTM2.halt (Part.mem_some [checkPrefixNat m]))
  have hdom : (TM0.eval checkTM0 (checkInput m)).Dom := by
    rw [eval_checkTM0_eq, checkInput, checkM₀, TM1to0.tr_eval, checkM₁, TM2to1.tr_eval_dom]
    exact Part.dom_iff_mem.mpr ⟨_, htm2⟩
  obtain ⟨_, ho⟩ := Part.dom_iff_mem.mp hdom
  rw [TM0.eval, Part.mem_map_iff] at ho
  obtain ⟨c, hc, _⟩ := ho
  obtain ⟨hreach, hhalt⟩ := StateTransition.mem_eval.mp hc
  refine ⟨c, hreach, hhalt, ?_⟩
  have hmem0 : c.Tape.right₀ ∈ TM1.eval checkM₁ (checkInput m) := by
    have h1 : c.Tape.right₀ ∈ TM0.eval checkTM0 (checkInput m) :=
      Part.mem_map _ (StateTransition.mem_eval.mpr ⟨hreach, hhalt⟩)
    rw [eval_checkTM0_eq, checkM₀, TM1to0.tr_eval] at h1
    exact h1
  obtain ⟨S, L', hadd, hproj, hSk⟩ :=
    TM2to1.tr_eval (M := checkM₂) PartrecToTM2.K'.main (PartrecToTM2.trList [m]) hmem0 htm2
  have hnth1 : (c.Tape.nth 1).2 PartrecToTM2.K'.main =
      (L'.map (proj PartrecToTM2.K'.main)).nth 1 := by
    have hr : c.Tape.nth 1 = c.Tape.right₀.nth 1 := by
      rcases c with ⟨_, ⟨hd, L, R⟩⟩; exact R.induction_on fun l => rfl
    rw [hr, ← hadd, TM2to1.addBottom_nth_snd, ListBlank.nth_map]
    rfl
  rw [hnth1, hproj, hSk]
  rcases checkPrefixNat_zero_or_one m with h0 | h1
  · rw [h0]
    simp [PartrecToTM2.trList, PartrecToTM2.trNat, PartrecToTM2.trNum]
  · rw [h1]
    simp [PartrecToTM2.trList, PartrecToTM2.trNat, PartrecToTM2.trNum, PartrecToTM2.trPosNum]

private def symCons : CheckΓ :=
  (true, Function.update (fun _ => none) PartrecToTM2.K'.main (some PartrecToTM2.Γ'.cons))

private def symBit (b : Bool) : CheckΓ :=
  (false, Function.update (fun _ => none) PartrecToTM2.K'.main
    (some (if b then PartrecToTM2.Γ'.bit1 else PartrecToTM2.Γ'.bit0)))

private theorem trInit_cons_cons (a b : PartrecToTM2.Γ') (l : List PartrecToTM2.Γ') :
    (let L' : List CheckΓ := (a :: b :: l).map fun x =>
        (false, Function.update (fun _ => none) PartrecToTM2.K'.main (some x))
     (true, L'.headI.2) :: L'.tail) =
    (true, Function.update (fun _ => none) PartrecToTM2.K'.main (some a)) ::
    (false, Function.update (fun _ => none) PartrecToTM2.K'.main (some b)) ::
    l.map (fun x => (false, Function.update (fun _ => none) PartrecToTM2.K'.main (some x))) :=
  rfl

/-- Compute the exact `checkInput (prefixToNat w k)` list directly from `w`. -/
private theorem input_prefixToNat_eq (w : ℕ → Bool) (k : ℕ) :
    checkInput (prefixToNat w k) =
      symCons :: symBit true :: ((List.range k).map fun i => symBit (w i)) := by
  have hbits : (PartrecToTM2.trList [prefixToNat w k]).reverse =
      PartrecToTM2.Γ'.cons :: PartrecToTM2.Γ'.bit1 ::
        ((List.range k).map fun i =>
          if w i then PartrecToTM2.Γ'.bit1 else PartrecToTM2.Γ'.bit0) := by
    dsimp only [PartrecToTM2.trList]
    rw [PartrecToTM2.trNat_eq_map_bits, bits_prefixToNat]
    simp [List.map_reverse, Function.comp_def]
  dsimp only [checkInput, TM2to1.trInit]
  rw [hbits]
  exact (trInit_cons_cons _ _ _).trans (by rw [List.map_map]; rfl)

private theorem checkInput_prefixToNat_getD (w : ℕ → Bool) (k i : ℕ) :
    (checkInput (prefixToNat w k)).getD i default =
      if i = 0 then symCons
      else if i = 1 then symBit true
      else if i < k + 2 then symBit (w (i - 2))
      else default := by
  rw [input_prefixToNat_eq]
  cases i with
  | zero => rfl
  | succ i =>
    cases i with
    | zero => rfl
    | succ m =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        show m + 2 ≠ 1 by omega, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
      by_cases hm : m < k
      · simp [hm]
      · simp only [show ¬ m + 2 < k + 2 by omega, ↓reduceIte]
        rw [List.getElem?_eq_none (by simp; omega)]; rfl

/-- Tape cell of the separator-checking machine `sepTM`. -/
private structure SepCell where
  oracle : Bool
  counter : Bool
  touched : Bool
  work : FoldSym CheckΓ

private noncomputable instance : DecidableEq SepCell := Classical.decEq _

private noncomputable instance : Fintype SepCell := by
  let _ := Classical.decEq CheckΓ
  let e : SepCell ≃ Bool × Bool × Bool × FoldSym CheckΓ :=
    { toFun c := (c.oracle, c.counter, c.touched, c.work)
      invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
      left_inv c := by cases c; rfl
      right_inv t := by rcases t with ⟨a, b, c, d⟩; rfl }
  exact Fintype.ofEquiv _ e.symm

private inductive SepState where
  | copy0
  | copy1
  | copyLoop
  | copyRewind
  | runCheck (q : CheckState) (isRight : Bool)
  | readNext (isRight : Bool)
  | clearRight
  | clearLeft
  | incSkip0
  | incSkip1
  | incScan
  | incRewind
  | reject

private noncomputable instance : DecidableEq SepState := Classical.decEq _

private noncomputable instance : Fintype SepState := by
  let _ := Classical.decEq CheckState
  let e : SepState ≃ Fin 11 ⊕ (CheckState × Bool) ⊕ Bool :=
    { toFun
        | .copy0 => .inl 0 | .copy1 => .inl 1 | .copyLoop => .inl 2 | .copyRewind => .inl 3
        | .clearRight => .inl 4 | .clearLeft => .inl 5 | .incSkip0 => .inl 6 | .incSkip1 => .inl 7
        | .incScan => .inl 8 | .incRewind => .inl 9 | .reject => .inl 10
        | .runCheck q b => .inr (.inl (q, b))
        | .readNext b => .inr (.inr b)
      invFun
        | .inl ⟨0, _⟩ => .copy0 | .inl ⟨1, _⟩ => .copy1 | .inl ⟨2, _⟩ => .copyLoop
        | .inl ⟨3, _⟩ => .copyRewind | .inl ⟨4, _⟩ => .clearRight | .inl ⟨5, _⟩ => .clearLeft
        | .inl ⟨6, _⟩ => .incSkip0 | .inl ⟨7, _⟩ => .incSkip1 | .inl ⟨8, _⟩ => .incScan
        | .inl ⟨9, _⟩ => .incRewind | .inl ⟨10, _⟩ => .reject
        | .inr (.inl (q, b)) => .runCheck q b
        | .inr (.inr b) => .readNext b
      left_inv s := by cases s <;> rfl
      right_inv x := by
        rcases x with i | ⟨q, b⟩ | b
        · fin_cases i <;> rfl
        · rfl
        · rfl }
  exact Fintype.ofEquiv _ e.symm

private noncomputable def sepTM : OneSideTM SepCell SepState where
  blank := ⟨false, false, false, (false, default, default)⟩
  start := .copy0
  halt := .reject
  step
    | .copy0, c =>
      (⟨c.oracle, c.counter, true, (true, default, symCons)⟩, .copy1, .right)
    | .copy1, c =>
      (⟨c.oracle, c.counter, true, (false, default, symBit true)⟩, .copyLoop, .right)
    | .copyLoop, c =>
      if c.counter then
        (⟨c.oracle, c.counter, true, (false, default, symBit c.oracle)⟩, .copyLoop, .right)
      else
        (⟨c.oracle, c.counter, false, c.work⟩, .copyRewind, .left)
    | .copyRewind, c =>
      if c.work.1 then (c, .runCheck default true, .stay)
      else (c, .copyRewind, .left)
    | .runCheck q b, c =>
      let res := foldStep checkTM0 (.run q b) c.work
      match res.2.1 with
      | .run q' b' =>
        (⟨c.oracle, c.counter, true, res.1⟩, .runCheck q' b', res.2.2)
      | .done b' =>
        if b' then
          (⟨c.oracle, c.counter, true, res.1⟩, .readNext true, .right)
        else if res.1.1 then
          let bad := decide (res.1.2.2.2 PartrecToTM2.K'.main = some PartrecToTM2.Γ'.bit1)
          (⟨c.oracle, c.counter, true, res.1⟩, if bad then .reject else .clearRight, .stay)
        else
          (⟨c.oracle, c.counter, true, res.1⟩, .readNext false, .left)
    | .readNext isRight, c =>
      let sym := if isRight then c.work.2.2 else c.work.2.1
      let bad := decide (sym.2 PartrecToTM2.K'.main = some PartrecToTM2.Γ'.bit1)
      (c, if bad then .reject else .clearRight, .stay)
    | .clearRight, c =>
      if c.touched then (c, .clearRight, .right)
      else (c, .clearLeft, .left)
    | .clearLeft, c =>
      let c' : SepCell := ⟨c.oracle, c.counter, false, (false, default, default)⟩
      if c.work.1 then (c', .incSkip0, .stay)
      else (c', .clearLeft, .left)
    | .incSkip0, c => (c, .incSkip1, .right)
    | .incSkip1, c => (c, .incScan, .right)
    | .incScan, c =>
      if c.counter then (c, .incScan, .right)
      else (⟨c.oracle, true, false, c.work⟩, .incRewind, .left)
    | .incRewind, c =>
      if c.counter then (c, .incRewind, .left)
      else (c, .copy0, .left)
    | .reject, c => (c, .reject, .stay)

private theorem oneCfg_eq {S Q : Type} {t1 t2 : ℕ → S} {h1 h2 : ℕ} {s1 s2 : Q}
    (ht : t1 = t2) (hh : h1 = h2) (hs : s1 = s2) :
    (⟨t1, h1, s1⟩ : OneCfg S Q) = ⟨t2, h2, s2⟩ := by
  subst ht; subst hh; subst hs; rfl

/-- Initial tape for `sepTM` holding an arbitrary infinite binary oracle `w : ℕ → Bool` on cells
`i ≥ 2` (`oracle i = if i ≥ 2 then w (i - 2) else false`). -/
private def sepInitTape (w : ℕ → Bool) (k : ℕ) (i : ℕ) : SepCell :=
  ⟨if 2 ≤ i then w (i - 2) else false,
   decide (2 ≤ i ∧ i < k + 2),
   false,
   (false, default, default)⟩

private theorem sepTM_iter_add (c : OneCfg SepCell SepState) (a b : ℕ) :
    Nat.iterate sepTM.nextCfg (a + b) c =
      Nat.iterate sepTM.nextCfg b (Nat.iterate sepTM.nextCfg a c) := by
  rw [Nat.add_comm, Function.iterate_add_apply]

private theorem sepTM_run_eq_iterate (initTape : ℕ → SepCell) (t : ℕ) :
    sepTM.run initTape t = Nat.iterate sepTM.nextCfg t ⟨initTape, 0, .copy0⟩ := by
  induction t with
  | zero => rfl
  | succ t ih => rw [OneSideTM.run_succ, ih, Function.iterate_succ_apply']

/-- Safe-reachability predicate: `SepSafe c₁ c₂ s` means `sepTM` reaches `c₂` from `c₁` in `s`
steps without ever entering `.reject`. -/
private def SepSafe (c₁ c₂ : OneCfg SepCell SepState) (s : ℕ) : Prop :=
  Nat.iterate sepTM.nextCfg s c₁ = c₂ ∧
  ∀ j ≤ s, (Nat.iterate sepTM.nextCfg j c₁).state ≠ .reject

private theorem sepSafe_step {c₁ c₂ : OneCfg SepCell SepState}
    (hstep : sepTM.nextCfg c₁ = c₂) (h1 : c₁.state ≠ .reject) (h2 : c₂.state ≠ .reject) :
    SepSafe c₁ c₂ 1 := by
  refine ⟨hstep, fun j hj => ?_⟩
  interval_cases j
  · exact h1
  · simpa [hstep] using h2

private theorem sepSafe_trans {c₁ c₂ c₃ : OneCfg SepCell SepState} {a b : ℕ}
    (h1 : SepSafe c₁ c₂ a) (h2 : SepSafe c₂ c₃ b) :
    SepSafe c₁ c₃ (a + b) := by
  refine ⟨by rw [sepTM_iter_add, h1.1, h2.1], fun j hj => ?_⟩
  by_cases hja : j ≤ a
  · exact h1.2 j hja
  · have hEq : j = a + (j - a) := by omega
    rw [hEq, sepTM_iter_add, h1.1]
    exact h2.2 (j - a) (by omega)

private theorem sepSafe_loop (f : ℕ → OneCfg SepCell SepState) (n : ℕ)
    (hstep : ∀ m < n, sepTM.nextCfg (f m) = f (m + 1))
    (hnr : ∀ m ≤ n, (f m).state ≠ .reject) :
    SepSafe (f 0) (f n) n := by
  induction n with
  | zero =>
    exact ⟨rfl, fun j hj => by rw [Nat.le_zero.mp hj]; exact hnr 0 le_rfl⟩
  | succ n ih =>
    have h1 := ih (fun m hm => hstep m (by omega)) (fun m hm => hnr m (by omega))
    exact sepSafe_trans h1
      (sepSafe_step (hstep n (Nat.lt_succ_self n)) (hnr n (by omega)) (hnr (n + 1) le_rfl))

/-- Key round lemma for `sepTM`: starting from round `k` (`sepInitTape w k`, head `0`, state
`copy0`), `sepTM` simulates `checkTM0` on `checkInput (prefixToNat w k)`. -/
private theorem sepTM_round (w : ℕ → Bool) (k : ℕ) :
    (checkPrefixNat (prefixToNat w k) = 0 →
      ∃ step > 0, SepSafe ⟨sepInitTape w k, 0, .copy0⟩ ⟨sepInitTape w (k + 1), 0, .copy0⟩ step) ∧
    (checkPrefixNat (prefixToNat w k) = 1 →
      ∃ step, (Nat.iterate sepTM.nextCfg step ⟨sepInitTape w k, 0, .copy0⟩).state = .reject) := by
  let afterCopyTape (i : ℕ) : SepCell :=
    ⟨if 2 ≤ i then w (i - 2) else false,
     decide (2 ≤ i ∧ i < k + 2),
     decide (i < k + 2),
     foldInitTape (checkInput (prefixToNat w k)) i⟩
  have hcopy_step : SepSafe
      ⟨fun i => if i < 2 then afterCopyTape i else sepInitTape w k i, 2, .copyLoop⟩
      ⟨fun i => if i < k + 2 then afterCopyTape i else sepInitTape w k i, k + 2, .copyLoop⟩ k :=
    sepSafe_loop
      (fun m => ⟨fun i => if i < m + 2 then afterCopyTape i else sepInitTape w k i,
        m + 2, .copyLoop⟩) k
      (fun m hm => by
        have hc : (sepInitTape w k (m + 2)).counter = true := by
          simp only [sepInitTape, decide_eq_true_eq]; omega
        rw [sepTM.nextCfg_of_ne_halt (by simp [sepTM])]
        simp only [sepTM, ↓reduceIte, lt_self_iff_false, hc, OneMove.apply_right]
        apply oneCfg_eq _ rfl rfl
        funext i
        by_cases hi : i = m + 2
        · subst hi
          simp only [↓reduceIte, Nat.lt_succ_self, afterCopyTape, sepInitTape,
            show 2 ≤ m + 2 by omega, show m + 2 < k + 2 by omega, and_self, decide_true,
            foldInitTape_of_ne_zero _ (show m + 2 ≠ 0 by omega), checkInput_prefixToNat_getD,
            show m + 2 ≠ 0 by omega, show m + 2 ≠ 1 by omega]
        · by_cases hlt : i < m + 2
          · simp [hi, hlt, show i < m + 3 by omega]
          · simp [hi, hlt, show ¬ i < m + 3 by omega])
      (fun _ _ => by simp)
  have hcopy0 : SepSafe ⟨sepInitTape w k, 0, .copy0⟩
      ⟨fun i => if i = 0 then afterCopyTape 0 else sepInitTape w k i, 1, .copy1⟩ 1 :=
    sepSafe_step (by
      rw [sepTM.nextCfg_of_ne_halt (by simp [sepTM])]; simp only [sepTM, OneMove.apply_right]
      apply oneCfg_eq _ rfl rfl
      funext i; split_ifs with hi
      · subst hi
        simp only [afterCopyTape, sepInitTape, foldInitTape_zero, checkInput_prefixToNat_getD]
        simp
      · rfl) (by simp) (by simp)
  have hcopy1 : SepSafe ⟨fun i => if i = 0 then afterCopyTape 0 else sepInitTape w k i, 1, .copy1⟩
      ⟨fun i => if i < 2 then afterCopyTape i else sepInitTape w k i, 2, .copyLoop⟩ 1 :=
    sepSafe_step (by
      rw [sepTM.nextCfg_of_ne_halt (by simp [sepTM])]
      simp only [sepTM, ↓reduceIte, one_ne_zero, OneMove.apply_right]
      apply oneCfg_eq _ rfl rfl
      funext i
      by_cases hi1 : i = 1
      · subst hi1
        simp only [afterCopyTape, sepInitTape, foldInitTape_of_ne_zero _ one_ne_zero,
          checkInput_prefixToNat_getD]
        simp
      · by_cases hi0 : i = 0
        · subst hi0; simp
        · simp [hi0, hi1, show ¬ i < 2 by omega]) (by simp) (by simp)
  have hafterCopyEq : (fun i => if i < k + 2 then afterCopyTape i else sepInitTape w k i) =
      afterCopyTape := by
    funext i; split_ifs with hlt
    · rfl
    · simp only [afterCopyTape, sepInitTape, hlt, decide_false,
        foldInitTape_of_ne_zero _ (show i ≠ 0 by omega), checkInput_prefixToNat_getD,
        show i ≠ 0 by omega, show i ≠ 1 by omega, ↓reduceIte]
  rw [hafterCopyEq] at hcopy_step
  have hcopyTurn : SepSafe ⟨afterCopyTape, k + 2, .copyLoop⟩ ⟨afterCopyTape, k +
    1, .copyRewind⟩ 1 :=
    sepSafe_step (by
      have hc : (afterCopyTape (k + 2)).counter = false := by simp [afterCopyTape]
      rw [sepTM.nextCfg_of_ne_halt (by simp [sepTM])]
      simp only [sepTM, ↓reduceIte, hc, Bool.false_eq_true, OneMove.apply_left]
      apply oneCfg_eq _ rfl rfl
      funext i; split_ifs with hi
      · subst hi; simp [afterCopyTape]
      · rfl) (by simp) (by simp)
  have hrewCopy : SepSafe ⟨afterCopyTape, k + 1, .copyRewind⟩
      ⟨afterCopyTape, 0, .copyRewind⟩ (k + 1) := by
    have h := sepSafe_loop (fun d => ⟨afterCopyTape, k + 1 - d, .copyRewind⟩) (k + 1)
      (fun d hd => by
        have hne0 : k + 1 - d ≠ 0 := by omega
        have hw1 : (afterCopyTape (k + 1 - d)).work.1 = false := by simp [afterCopyTape, hne0]
        rw [sepTM.nextCfg_of_ne_halt (by simp [sepTM])]
        simp only [sepTM, ↓reduceIte, hw1, Bool.false_eq_true, OneMove.apply_left]
        apply oneCfg_eq _ (by omega) rfl
        funext i; split_ifs with hi <;> [subst hi; skip] <;> rfl)
      (fun _ _ => by simp)
    simpa only [Nat.sub_zero, Nat.sub_self] using h
  have hrewDone : SepSafe ⟨afterCopyTape, 0, .copyRewind⟩
      ⟨afterCopyTape, 0, .runCheck default true⟩ 1 :=
    sepSafe_step (by
      have hw0 : (afterCopyTape 0).work.1 = true := by simp [afterCopyTape]
      rw [sepTM.nextCfg_of_ne_halt (by simp [sepTM])]
      simp only [sepTM, ↓reduceIte, hw0, OneMove.apply_stay]
      apply oneCfg_eq _ rfl rfl
      funext i; split_ifs with hi <;> [subst hi; skip] <;> rfl) (by simp) (by simp)
  let s1 := 1 + 1 + k + 1 + (k + 1) + 1
  have hphase1 : SepSafe ⟨sepInitTape w k, 0, .copy0⟩
      ⟨afterCopyTape, 0, .runCheck default true⟩ s1 :=
    sepSafe_trans (sepSafe_trans (sepSafe_trans (sepSafe_trans (sepSafe_trans hcopy0 hcopy1)
      hcopy_step) hcopyTurn) hrewCopy) hrewDone
  -- Phase 2: simulate `checkTM0` on `checkInput (prefixToNat w k)` until it halts.
  obtain ⟨cEnd, hreach, hhalt, hout⟩ := checkTM0_halts_and_output (prefixToNat w k)
  have hsim_run : ∀ cCur : TM0.Cfg CheckΓ CheckState,
      Reaches (TM0.step checkTM0) (TM0.init (checkInput (prefixToNat w k))) cCur →
      ∃ (s2 : ℕ) (isRightEnd : Bool) (R : ℕ) (tapeEnd : ℕ → SepCell) (hdEnd : ℕ),
        SepSafe ⟨afterCopyTape, 0, .runCheck default true⟩
          ⟨tapeEnd, hdEnd, .runCheck cCur.q isRightEnd⟩ s2 ∧
        FoldMatch cCur (fun i => (tapeEnd i).work) hdEnd isRightEnd ∧
        (∀ i, (tapeEnd i).oracle = (sepInitTape w k i).oracle ∧
              (tapeEnd i).counter = (sepInitTape w k i).counter) ∧
        (∀ i, (tapeEnd i).touched = decide (i ≤ R)) ∧
        (∀ i, R < i → (tapeEnd i).work = (false, default, default)) ∧
        k + 1 ≤ R ∧ hdEnd ≤ R + 1 := by
    intro cCur hr
    induction hr with
    | refl =>
      refine ⟨0, true, k + 1, afterCopyTape, 0,
        ⟨rfl, fun j hj => by rw [Nat.le_zero.mp hj]; simp⟩,
        foldMatch_init _, fun i => ⟨rfl, rfl⟩,
        fun i => by simp only [afterCopyTape]; apply Bool.eq_iff_iff.mpr; simp; omega,
        fun i hi => by
          have hEq := congrFun hafterCopyEq.symm i
          simp only [show ¬ i < k + 2 by omega, ↓reduceIte] at hEq
          rw [hEq]; rfl,
        le_rfl, Nat.zero_le _⟩
    | @tail cPrev cNext _ hstep ih =>
      obtain ⟨s2, b, R, tp, hd, hsafe, hfm, hoc, htc, hhi, hkR, hhdR⟩ := ih
      have hsim := foldStep_sim checkTM0 hfm
      rw [hstep] at hsim
      obtain ⟨b', hq', hfm'⟩ := hsim
      let res := foldStep checkTM0 (.run cPrev.q b) (tp hd).work
      let tp' : ℕ → SepCell := fun i =>
        if i = hd then ⟨(tp hd).oracle, (tp hd).counter, true, res.1⟩ else tp i
      let hd' := res.2.2.apply hd
      have hstep1 : sepTM.nextCfg ⟨tp, hd, .runCheck cPrev.q b⟩ =
          ⟨tp', hd', .runCheck cNext.q b'⟩ := by
        rw [sepTM.nextCfg_of_ne_halt (by simp [sepTM])]; simp only [sepTM, hq']; rfl
      have hfm'' : FoldMatch cNext (fun i => (tp' i).work) hd' b' := by
        convert hfm' using 2
        dsimp only [tp']; split_ifs <;> rfl
      refine ⟨s2 + 1, b', max R hd, tp', hd',
        sepSafe_trans hsafe (sepSafe_step hstep1 (by simp) (by simp)), hfm'',
        fun i => by dsimp only [tp']; split_ifs with hi <;> [subst hi; skip] <;> exact hoc i,
        fun i => by
          dsimp only [tp']
          by_cases hi : i = hd
          · subst hi; simp
          · simp only [hi, ↓reduceIte, htc i]; apply Bool.eq_iff_iff.mpr; simp; omega,
        fun i hi => by
          dsimp only [tp']
          simp only [show i ≠ hd by omega, ↓reduceIte]
          exact hhi i (by omega),
        le_trans hkR (le_max_left _ _),
        by dsimp only [hd']; cases res.2.2 <;> simp <;> omega⟩
  obtain ⟨s2, isRightEnd, R, tapeEnd, hdEnd, hsafe2, hfmEnd, hocEnd, htcEnd, hhiEnd, hkR,
    hhdEndR⟩ := hsim_run cEnd hreach
  have hsimHalt := foldStep_sim checkTM0 hfmEnd
  rw [hhalt] at hsimHalt
  obtain ⟨hqDone, htapeId, _⟩ := hsimHalt
  let resEnd := foldStep checkTM0 (.run cEnd.q isRightEnd) (tapeEnd hdEnd).work
  have hres1 : resEnd.1 = (tapeEnd hdEnd).work := by
    have := congrFun htapeId hdEnd; simpa [resEnd] using this
  let R1 := max R hdEnd
  let tp1 : ℕ → SepCell := fun i =>
    if i = hdEnd then ⟨(tapeEnd hdEnd).oracle, (tapeEnd hdEnd).counter, true, resEnd.1⟩
    else tapeEnd i
  have htp1_work : ∀ i, (tp1 i).work = (tapeEnd i).work := by
    intro i; dsimp only [tp1]; split_ifs with hi
    · subst hi; exact hres1
    · rfl
  have htp1_oc : ∀ i, (tp1 i).oracle = (sepInitTape w k i).oracle ∧
      (tp1 i).counter = (sepInitTape w k i).counter := fun i => by
    dsimp only [tp1]; split_ifs with hi <;> [subst hi; skip] <;> exact hocEnd i
  have htp1_tc : ∀ i, (tp1 i).touched = decide (i ≤ R1) := fun i => by
    dsimp only [tp1]
    by_cases hi : i = hdEnd
    · subst hi; simp [R1]
    · simp only [hi, ↓reduceIte, htcEnd i]
      apply Bool.eq_iff_iff.mpr; dsimp only [R1]; simp; omega
  have htp1_hi : ∀ i, R1 < i → tp1 i = sepInitTape w k i := fun i hi => by
    have ⟨ho, hc⟩ := htp1_oc i
    have ht : (tp1 i).touched = false := by rw [htp1_tc i]; simp [show ¬ i ≤ R1 by omega]
    have hw : (tp1 i).work = (false, default, default) := by
      rw [htp1_work i]; exact hhiEnd i (by dsimp only [R1] at hi; omega)
    rcases hcell : tp1 i with ⟨o0, c0, t0, w0⟩
    rw [hcell] at ho hc ht hw
    rcases hinit : sepInitTape w k i with ⟨o1, c1, t1, w1⟩
    have ht1 : t1 = false := by
      have := congrArg SepCell.touched hinit; simpa [sepInitTape] using this.symm
    have hw1 : w1 = (false, default, default) := by
      have := congrArg SepCell.work hinit; simpa [sepInitTape] using this.symm
    have ho1 : o0 = o1 := by
      have := congrArg SepCell.oracle hinit; exact ho.trans this
    have hc1 : c0 = c1 := by
      have := congrArg SepCell.counter hinit; exact hc.trans this
    simp only at ht hw
    subst ho1; subst hc1; rw [ht, ht1, hw, hw1]
  have htp1_fm : FoldMatch cEnd (fun i => (tp1 i).work) hdEnd isRightEnd := fun i =>
    (htp1_work i).trans (hfmEnd i)
  let bad : Bool :=
    decide ((cEnd.Tape.nth 1).2 PartrecToTM2.K'.main = some PartrecToTM2.Γ'.bit1)
  have hcheck_phase : ∃ s3 > 0, ∃ hdCheck ≤ R1 + 1,
      Nat.iterate sepTM.nextCfg s3 ⟨tapeEnd, hdEnd, .runCheck cEnd.q isRightEnd⟩ =
        ⟨tp1, hdCheck, if bad then .reject else .clearRight⟩ ∧
      ∀ j < s3, (Nat.iterate sepTM.nextCfg j
        ⟨tapeEnd, hdEnd, .runCheck cEnd.q isRightEnd⟩).state ≠ .reject := by
    cases isRightEnd with
    | true =>
      have hst1 : sepTM.nextCfg ⟨tapeEnd, hdEnd, .runCheck cEnd.q true⟩ =
          ⟨tp1, hdEnd + 1, .readNext true⟩ := by
        rw [sepTM.nextCfg_of_ne_halt (by simp [sepTM])]
        simp only [sepTM, ↓reduceIte, hqDone, OneMove.apply_right]; rfl
      have hsym : (tp1 (hdEnd + 1)).work.2.2 = cEnd.Tape.nth 1 := by
        have h := htp1_fm (hdEnd + 1); simp only [foldAbs_true] at h
        have h1 : (((hdEnd + 1 : ℕ) : ℤ) - (hdEnd : ℤ)) = 1 := by omega
        rw [h, h1]
      have hst2 : sepTM.nextCfg ⟨tp1, hdEnd + 1, .readNext true⟩ =
          ⟨tp1, hdEnd + 1, if bad then .reject else .clearRight⟩ := by
        rw [sepTM.nextCfg_of_ne_halt (by simp [sepTM])]
        simp only [sepTM, ↓reduceIte, OneMove.apply_stay, hsym, bad]
        apply oneCfg_eq _ rfl rfl
        funext i; split_ifs with hi <;> [subst hi; skip] <;> rfl
      refine ⟨2, by omega, hdEnd + 1, by dsimp only [R1]; omega, ?_, fun j hj => ?_⟩
      · simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq, hst1, hst2]
      · interval_cases j
        · simp
        · simp [hst1]
    | false =>
      by_cases h0 : hdEnd = 0
      · subst h0
        have hat0 : resEnd.1.1 = true := by
          have h := hfmEnd 0; dsimp only at h; rw [hres1, h]; rfl
        have hsym : resEnd.1.2.2 = cEnd.Tape.nth 1 := by
          have h := hfmEnd 0; dsimp only at h; rw [hres1, h]; simp
        have hst1 : sepTM.nextCfg ⟨tapeEnd, 0, .runCheck cEnd.q false⟩ =
            ⟨tp1, 0, if bad then .reject else .clearRight⟩ := by
          rw [sepTM.nextCfg_of_ne_halt (by simp [sepTM])]
          have hat0' : (foldStep checkTM0 (.run cEnd.q false) (tapeEnd 0).work).1.1 = true := hat0
          have hsym' : (foldStep checkTM0 (.run cEnd.q false) (tapeEnd 0).work).1.2.2 =
              cEnd.Tape.nth 1 := hsym
          simp only [sepTM, hqDone, Bool.false_eq_true, ↓reduceIte, hat0', hsym', bad,
            OneMove.apply_stay]; rfl
        refine ⟨1, by omega, 0, Nat.zero_le _, by simpa using hst1, fun j hj => ?_⟩
        rw [Nat.lt_one_iff.mp hj]; simp
      · have hat0 : resEnd.1.1 = false := by
          have h := hfmEnd hdEnd; dsimp only at h; rw [hres1, h]; simp [h0]
        have hst1 : sepTM.nextCfg ⟨tapeEnd, hdEnd, .runCheck cEnd.q false⟩ =
            ⟨tp1, hdEnd.pred, .readNext false⟩ := by
          rw [sepTM.nextCfg_of_ne_halt (by simp [sepTM])]
          have hat0' : (foldStep checkTM0 (.run cEnd.q false) (tapeEnd hdEnd).work).1.1 = false :=
            hat0
          simp only [sepTM, ↓reduceIte, hqDone, Bool.false_eq_true, hat0', OneMove.apply_left,
            Nat.pred_eq_sub_one]; rfl
        have hsym : (tp1 hdEnd.pred).work.2.1 = cEnd.Tape.nth 1 := by
          have h := htp1_fm hdEnd.pred; simp only [foldAbs_false] at h
          have h1 : -((hdEnd.pred : ℤ) + 1) - -((hdEnd : ℤ) + 1) = 1 := by
            rw [Nat.pred_eq_sub_one]; omega
          rw [h, h1]
        have hst2 : sepTM.nextCfg ⟨tp1, hdEnd.pred, .readNext false⟩ =
            ⟨tp1, hdEnd.pred, if bad then .reject else .clearRight⟩ := by
          rw [sepTM.nextCfg_of_ne_halt (by simp [sepTM])]
          simp only [sepTM, ↓reduceIte, Bool.false_eq_true, OneMove.apply_stay, hsym, bad]
          apply oneCfg_eq _ rfl rfl
          funext i; split_ifs with hi <;> [subst hi; skip] <;> rfl
        refine ⟨2, by omega, hdEnd.pred, by dsimp only [R1]; rw [Nat.pred_eq_sub_one]; omega,
          ?_, fun j hj => ?_⟩
        · simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq, hst1, hst2]
        · interval_cases j
          · simp
          · simp [hst1]
  obtain ⟨s3, hs3_pos, hdCheck, hhdCheck_le, hiter3, hnr3⟩ := hcheck_phase
  constructor
  · intro hcheck0
    have hbad_false : bad = false := by
      dsimp only [bad]
      rw [decide_eq_false_iff_not, hout, hcheck0]
      exact Nat.zero_ne_one
    rw [hbad_false] at hiter3
    simp only [Bool.false_eq_true, ↓reduceIte] at hiter3
    have hsafe3 : SepSafe ⟨tapeEnd, hdEnd, .runCheck cEnd.q isRightEnd⟩
        ⟨tp1, hdCheck, .clearRight⟩ s3 :=
      ⟨hiter3, fun j hj => by
        by_cases hlt : j < s3
        · exact hnr3 j hlt
        · have hjEq : j = s3 := by omega
          subst hjEq; rw [hiter3]; simp⟩
    have hclearR : SepSafe ⟨tp1, hdCheck, .clearRight⟩
        ⟨tp1, R1 + 1, .clearRight⟩ (R1 + 1 - hdCheck) := by
      have h := sepSafe_loop (fun d => ⟨tp1, hdCheck + d, .clearRight⟩) (R1 + 1 - hdCheck)
        (fun d hd => by
          have ht : (tp1 (hdCheck + d)).touched = true := by
            rw [htp1_tc]; simp [show hdCheck + d ≤ R1 by omega]
          rw [sepTM.nextCfg_of_ne_halt (by simp [sepTM])]
          simp only [sepTM, ↓reduceIte, ht, OneMove.apply_right]
          apply oneCfg_eq _ (by omega) rfl
          funext i; split_ifs with hi <;> [subst hi; skip] <;> rfl)
        (fun _ _ => by simp)
      simpa only [Nat.add_zero, show hdCheck + (R1 + 1 - hdCheck) = R1 + 1 by omega] using h
    have hclearTurn : SepSafe ⟨tp1, R1 + 1, .clearRight⟩ ⟨tp1, R1, .clearLeft⟩ 1 :=
      sepSafe_step (by
        have ht : (tp1 (R1 + 1)).touched = false := by rw [htp1_tc]; simp
        rw [sepTM.nextCfg_of_ne_halt (by simp [sepTM])]
        simp only [sepTM, ↓reduceIte, ht, Bool.false_eq_true, OneMove.apply_left,
          Nat.add_sub_cancel]
        apply oneCfg_eq _ rfl rfl
        funext i; split_ifs with hi <;> [subst hi; skip] <;> rfl) (by simp) (by simp)
    have hclearL : SepSafe ⟨tp1, R1, .clearLeft⟩
        ⟨fun i => if 0 < i then sepInitTape w k i else tp1 i, 0, .clearLeft⟩ R1 := by
      have h := sepSafe_loop
        (fun d => ⟨fun i => if R1 - d < i then sepInitTape w k i else tp1 i, R1 - d, .clearLeft⟩)
        R1
        (fun d hd => by
          have hpos : R1 - d ≠ 0 := by omega
          have hw1 : (tp1 (R1 - d)).work.1 = false := by
            have h := htp1_fm (R1 - d); dsimp only at h; rw [h]; simp [hpos]
          rw [sepTM.nextCfg_of_ne_halt (by simp [sepTM])]
          simp only [sepTM, ↓reduceIte, lt_self_iff_false, hw1, Bool.false_eq_true,
            OneMove.apply_left]
          apply oneCfg_eq _ (by omega) rfl
          funext i
          by_cases hi : i = R1 - d
          · subst hi
            simp only [↓reduceIte, show R1 - (d + 1) < R1 - d by omega]
            have ⟨ho, hc⟩ := htp1_oc (R1 - d)
            rcases hinit : sepInitTape w k (R1 - d) with ⟨o1, c1, t1, w1⟩
            have ht1 : t1 = false := by
              have := congrArg SepCell.touched hinit; simpa [sepInitTape] using this.symm
            have hw1' : w1 = (false, default, default) := by
              have := congrArg SepCell.work hinit; simpa [sepInitTape] using this.symm
            have ho1 : (tp1 (R1 - d)).oracle = o1 := by
              have := congrArg SepCell.oracle hinit; exact ho.trans this
            have hc1 : (tp1 (R1 - d)).counter = c1 := by
              have := congrArg SepCell.counter hinit; exact hc.trans this
            rw [ho1, hc1, ht1, hw1']
          · by_cases hgt : R1 - d < i
            · simp [hi, hgt, show R1 - (d + 1) < i by omega]
            · simp [hi, hgt, show ¬ R1 - (d + 1) < i by omega])
        (fun _ _ => by simp)
      have h0eq : (fun i => if R1 < i then sepInitTape w k i else tp1 i) = tp1 := by
        funext i; split_ifs with hi
        · exact (htp1_hi i hi).symm
        · rfl
      simpa only [Nat.sub_zero, Nat.sub_self, h0eq] using h
    have hclearDone : SepSafe ⟨fun i => if 0 < i then sepInitTape w k i else tp1 i, 0, .clearLeft⟩
        ⟨sepInitTape w k, 0, .incSkip0⟩ 1 :=
      sepSafe_step (by
        have hw0 : (tp1 0).work.1 = true := by
          have h := htp1_fm 0; dsimp only at h; rw [h]; rfl
        rw [sepTM.nextCfg_of_ne_halt (by simp [sepTM])]
        simp only [sepTM, ↓reduceIte, lt_self_iff_false, hw0, OneMove.apply_stay]
        apply oneCfg_eq _ rfl rfl
        funext i
        by_cases hi : i = 0
        · subst hi
          simp only [↓reduceIte]
          have ⟨ho, hc⟩ := htp1_oc 0
          rcases hinit : sepInitTape w k 0 with ⟨o1, c1, t1, w1⟩
          have ht1 : t1 = false := by
            have := congrArg SepCell.touched hinit; simpa [sepInitTape] using this.symm
          have hw1' : w1 = (false, default, default) := by
            have := congrArg SepCell.work hinit; simpa [sepInitTape] using this.symm
          have ho1 : (tp1 0).oracle = o1 := by
            have := congrArg SepCell.oracle hinit; exact ho.trans this
          have hc1 : (tp1 0).counter = c1 := by
            have := congrArg SepCell.counter hinit; exact hc.trans this
          rw [ho1, hc1, ht1, hw1']
        · simp [hi, show 0 < i by omega]) (by simp) (by simp)
    have hinc0 : SepSafe ⟨sepInitTape w k, 0, .incSkip0⟩ ⟨sepInitTape w k, 1, .incSkip1⟩ 1 :=
      sepSafe_step (by
        rw [sepTM.nextCfg_of_ne_halt (by simp [sepTM])]; simp only [sepTM, OneMove.apply_right]
        apply oneCfg_eq _ rfl rfl
        funext i; split_ifs with hi <;> [subst hi; skip] <;> rfl) (by simp) (by simp)
    have hinc1 : SepSafe ⟨sepInitTape w k, 1, .incSkip1⟩ ⟨sepInitTape w k, 2, .incScan⟩ 1 :=
      sepSafe_step (by
        rw [sepTM.nextCfg_of_ne_halt (by simp [sepTM])]; simp only [sepTM, OneMove.apply_right]
        apply oneCfg_eq _ rfl rfl
        funext i; split_ifs with hi <;> [subst hi; skip] <;> rfl) (by simp) (by simp)
    have hincScan : SepSafe ⟨sepInitTape w k, 2, .incScan⟩ ⟨sepInitTape w k, 2 + k, .incScan⟩ k :=
      sepSafe_loop (fun d => ⟨sepInitTape w k, 2 + d, .incScan⟩) k
        (fun d hd => by
          have hc : (sepInitTape w k (2 + d)).counter = true := by
            simp only [sepInitTape, decide_eq_true_eq]; omega
          rw [sepTM.nextCfg_of_ne_halt (by simp [sepTM])]
          simp only [sepTM, ↓reduceIte, hc, OneMove.apply_right]
          apply oneCfg_eq _ (by omega) rfl
          funext i; split_ifs with hi <;> [subst hi; skip] <;> rfl)
        (fun _ _ => by simp)
    have hincWrite : SepSafe ⟨sepInitTape w k, 2 + k, .incScan⟩
        ⟨sepInitTape w (k + 1), k + 1, .incRewind⟩ 1 :=
      sepSafe_step (by
        have hc : (sepInitTape w k (2 + k)).counter = false := by
          simp only [sepInitTape, decide_eq_false_iff_not]; omega
        rw [sepTM.nextCfg_of_ne_halt (by simp [sepTM])]
        simp only [sepTM, ↓reduceIte, hc, Bool.false_eq_true, OneMove.apply_left]
        apply oneCfg_eq _ (by omega) rfl
        funext i
        by_cases hi : i = 2 + k
        · subst hi; simp only [↓reduceIte,
          sepInitTape]; congr 1; apply Bool.eq_iff_iff.mpr; simp; omega
        · simp only [hi, ↓reduceIte, sepInitTape]; congr 1; apply Bool.eq_iff_iff.mpr; simp; omega)
        (by simp) (by simp)
    have hincRew : SepSafe ⟨sepInitTape w (k + 1), k + 1, .incRewind⟩
        ⟨sepInitTape w (k + 1), 1, .incRewind⟩ k := by
      have h := sepSafe_loop (fun d => ⟨sepInitTape w (k + 1), k + 1 - d, .incRewind⟩) k
        (fun d hd => by
          have hc : (sepInitTape w (k + 1) (k + 1 - d)).counter = true := by
            simp only [sepInitTape, decide_eq_true_eq]; omega
          rw [sepTM.nextCfg_of_ne_halt (by simp [sepTM])]
          simp only [sepTM, ↓reduceIte, hc, OneMove.apply_left]
          apply oneCfg_eq _ (by omega) rfl
          funext i; split_ifs with hi <;> [subst hi; skip] <;> rfl)
        (fun _ _ => by simp)
      simpa only [Nat.sub_zero, show k + 1 - k = 1 by omega] using h
    have hincDone : SepSafe ⟨sepInitTape w (k + 1), 1, .incRewind⟩
        ⟨sepInitTape w (k + 1), 0, .copy0⟩ 1 :=
      sepSafe_step (by
        have hc : (sepInitTape w (k + 1) 1).counter = false := by simp [sepInitTape]
        rw [sepTM.nextCfg_of_ne_halt (by simp [sepTM])]
        simp only [sepTM, ↓reduceIte, hc, Bool.false_eq_true, OneMove.apply_left]
        apply oneCfg_eq _ rfl rfl
        funext i; split_ifs with hi <;> [subst hi; skip] <;> rfl) (by simp) (by simp)
    have hall :=
      sepSafe_trans (sepSafe_trans (sepSafe_trans (sepSafe_trans (sepSafe_trans (sepSafe_trans
        (sepSafe_trans (sepSafe_trans (sepSafe_trans (sepSafe_trans (sepSafe_trans (sepSafe_trans
          hphase1 hsafe2) hsafe3) hclearR) hclearTurn) hclearL) hclearDone)
          hinc0) hinc1) hincScan) hincWrite) hincRew) hincDone
    exact ⟨_, by omega, hall⟩
  · intro hcheck1
    have hbad_true : bad = true := by
      dsimp only [bad]; rw [decide_eq_true_iff, hout]; exact hcheck1
    rw [hbad_true] at hiter3
    simp only [↓reduceIte] at hiter3
    refine ⟨(s1 + s2) + s3, ?_⟩
    rw [sepTM_iter_add _ (s1 + s2) s3, sepTM_iter_add _ s1 s2, hphase1.1, hsafe2.1, hiter3]

private theorem sepTM_never_rejects_iff (w : ℕ → Bool) :
    (∀ t : ℕ, (sepTM.run (sepInitTape w 0) t).state ≠ .reject) ↔
      ∀ k : ℕ, checkPrefixNat (prefixToNat w k) = 0 := by
  have hreachK : ∀ k : ℕ, (∀ j < k, checkPrefixNat (prefixToNat w j) = 0) →
      ∃ T : ℕ, k ≤ T ∧
        SepSafe ⟨sepInitTape w 0, 0, .copy0⟩ ⟨sepInitTape w k, 0, .copy0⟩ T := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨0, le_rfl, rfl, fun t ht => by rw [Nat.le_zero.mp ht]; simp⟩
    | succ k ih =>
      intro hall
      obtain ⟨T, hTk, hsafeT⟩ := ih fun j hj => hall j (by omega)
      obtain ⟨step, hstep_pos, hsafeS⟩ := (sepTM_round w k).1 (hall k (Nat.lt_succ_self k))
      exact ⟨T + step, by omega, sepSafe_trans hsafeT hsafeS⟩
  constructor
  · intro hnoRej k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      obtain ⟨T, _, hsafeT⟩ := hreachK k ih
      rcases checkPrefixNat_zero_or_one (prefixToNat w k) with h0 | h1
      · exact h0
      · obtain ⟨step, hrej⟩ := (sepTM_round w k).2 h1
        have hbad := hnoRej (T + step)
        rw [sepTM_run_eq_iterate, sepTM_iter_add, hsafeT.1] at hbad
        exact absurd hrej hbad
  · intro hall t
    obtain ⟨T, hTt, hsafeT⟩ := hreachK t fun j _ => hall j
    rw [sepTM_run_eq_iterate]
    exact hsafeT.2 t hTt

private structure HanfTile where
  cL : WCell SepCell SepState
  cC : WCell SepCell SepState
  cR : WCell SepCell SepState
  isRow0 : Bool

private noncomputable instance : DecidableEq HanfTile := Classical.decEq _

private noncomputable instance : Fintype HanfTile := by
  let e : HanfTile ≃
      WCell SepCell SepState × WCell SepCell SepState × WCell SepCell SepState × Bool :=
    { toFun t := (t.cL, t.cC, t.cR, t.isRow0)
      invFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩
      left_inv t := by cases t; rfl
      right_inv x := by rcases x with ⟨a, b, c, d⟩; rfl }
  exact Fintype.ofEquiv _ e.symm

private noncomputable def isOraclePlain (c : WCell SepCell SepState) : Bool :=
  let _ := Classical.decEq CheckΓ
  match c with
  | .plain s =>
      decide (s.counter = false ∧ s.touched = false ∧ s.work = (false, default, default))
  | _ => false

private def isNonRejectCell (c : WCell SepCell SepState) : Bool :=
  match c with
  | .head .reject _ => false
  | _ => true

private noncomputable def hanfTileValid (t : HanfTile) : Bool :=
  decide (t.cC ≠ .boundary ∧ t.cR ≠ .boundary) &&
  isNonRejectCell t.cC &&
  if t.isRow0 then
    if t.cL = .boundary then
      decide (t.cC = .head .copy0 sepTM.blank ∧ t.cR = .plain sepTM.blank)
    else if t.cL = .head .copy0 sepTM.blank then
      decide (t.cC = .plain sepTM.blank) && isOraclePlain t.cR
    else
      isOraclePlain t.cL && isOraclePlain t.cC && isOraclePlain t.cR
  else true

private noncomputable def hanfOriginTile : HanfTile :=
  ⟨.boundary, .head .copy0 sepTM.blank, .plain sepTM.blank, true⟩

private noncomputable def hanfE1 (t t' : HanfTile) : Bool :=
  decide (t.cC = t'.cL ∧ t.cR = t'.cC ∧ t.isRow0 = t'.isRow0)

private noncomputable def hanfE2 (t t' : HanfTile) : Bool :=
  decide (t'.isRow0 = false ∧ t'.cC = localNext sepTM t.cL t.cC t.cR ∧
    (t'.cL = .boundary ↔ t.cL = .boundary))

private noncomputable def hanfTilesList : List HanfTile :=
  (Finset.univ : Finset HanfTile).toList.filter hanfTileValid

private theorem mem_hanfTilesList {t : HanfTile} :
    t ∈ hanfTilesList ↔ hanfTileValid t = true := by
  simp [hanfTilesList]

private noncomputable def hanfGridStruct : FinRelStruct gridSig where
  size := hanfTilesList.length
  rels
    | .O =>
      ((List.finRange hanfTilesList.length).filter fun i =>
        decide (hanfTilesList[i.val] = hanfOriginTile)).map fin1Sing
    | .E1 =>
      (List.finRange hanfTilesList.length).flatMap fun i =>
        ((List.finRange hanfTilesList.length).filter fun j =>
          hanfE1 hanfTilesList[i.val] hanfTilesList[j.val]).map fun j => fin2Pair i j
    | .E2 =>
      (List.finRange hanfTilesList.length).flatMap fun i =>
        ((List.finRange hanfTilesList.length).filter fun j =>
          hanfE2 hanfTilesList[i.val] hanfTilesList[j.val]).map fun j => fin2Pair i j

private theorem hanfGridStruct_O_iff (i : Fin hanfTilesList.length) :
    fin1Sing i ∈ ((List.finRange hanfTilesList.length).filter fun j =>
      decide (hanfTilesList[j.val] = hanfOriginTile)).map fin1Sing ↔
      hanfTilesList[i.val] = hanfOriginTile := by
  rw [List.mem_map]; constructor
  · rintro ⟨j, hj, hEq⟩; have hij : j = i := congrFun hEq 0; subst hij
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hj; exact hj
  · intro h; exact ⟨i, by simp [h], rfl⟩

private theorem hanfGridStruct_E_iff (rel : HanfTile → HanfTile → Bool)
    (i j : Fin hanfTilesList.length) :
    fin2Pair i j ∈ (List.finRange hanfTilesList.length).flatMap (fun a =>
      ((List.finRange hanfTilesList.length).filter fun b =>
        rel hanfTilesList[a.val] hanfTilesList[b.val]).map fun b => fin2Pair a b) ↔
      rel hanfTilesList[i.val] hanfTilesList[j.val] = true := by
  rw [List.mem_flatMap]; constructor
  · rintro ⟨a, _, hm⟩; rw [List.mem_map] at hm; obtain ⟨b, hb, hEq⟩ := hm
    have ha : a = i := congrFun hEq 0; have hbEq : b = j := congrFun hEq 1
    subst ha; subst hbEq; simp only [List.mem_filter, List.mem_finRange, true_and] at hb; exact hb
  · intro h; exact ⟨i, List.mem_finRange _, List.mem_map.mpr ⟨j, by simp [h], rfl⟩⟩

/-- **Proposition `prop:grid` (3)** (Hanf 1974, `main.tex:523, 3211-3214`):
There exists a finite `Σ_Γ`-structure `T` with `Γ → T` such that no homomorphism `Γ → T` is
computable. -/
theorem exists_noncomputable_hom_grid :
    ∃ T : FinRelStruct gridSig,
      HasHom gridStruct T.toRelStruct ∧
      ¬ ∃ F : RelHom gridStruct T.toRelStruct,
        @Computable GridPt (Fin T.size) _ _ F.toFun := by
  classical
  refine ⟨hanfGridStruct, ?_, ?_⟩
  · let w : ℕ → Bool := fun n => decide (n ∈ sepA)
    have hwA : ∀ n ∈ sepA, w n = true := fun n hn => by
      dsimp only [w]; exact decide_eq_true hn
    have hwB : ∀ n ∈ sepB, w n = false := fun n hn => by
      dsimp only [w]
      exact decide_eq_false (Set.disjoint_right.mp sepA_disjoint_sepB hn)
    have hnoRej : ∀ t : ℕ, (sepTM.run (sepInitTape w 0) t).state ≠ .reject :=
      (sepTM_never_rejects_iff w).mpr ((checkPrefixNat_zero_forall_iff w).mpr ⟨hwA, hwB⟩)
    let compTile (x t : ℕ) : HanfTile :=
      let c := sepTM.run (sepInitTape w 0) t
      ⟨c.cellAtLeft x, c.cellAt x, c.cellAt (x + 1), decide (t = 0)⟩
    have hvalid : ∀ x t : ℕ, hanfTileValid (compTile x t) = true := by
      intro x t
      dsimp only [hanfTileValid, compTile]
      have hcC_nb : (sepTM.run (sepInitTape w 0) t).cellAt x ≠ .boundary :=
        OneCfg.cellAt_ne_boundary _ _
      have hcR_nb : (sepTM.run (sepInitTape w 0) t).cellAt (x + 1) ≠ .boundary :=
        OneCfg.cellAt_ne_boundary _ _
      have hnr : isNonRejectCell ((sepTM.run (sepInitTape w 0) t).cellAt x) = true := by
        rcases OneCfg.cellAt_cases (sepTM.run (sepInitTape w 0) t) x with ⟨_, heq⟩ | ⟨_, heq⟩
        · rw [heq]; simp only [isNonRejectCell]
          cases hst : (sepTM.run (sepInitTape w 0) t).state
          all_goals try rfl
          exact absurd hst (hnoRej t)
        · rw [heq]; rfl
      simp only [hcC_nb, hcR_nb, ne_eq, not_false_eq_true, and_self, decide_true, hnr,
        Bool.true_and]
      cases t with
      | zero =>
        have h0 : ({ tape := sepInitTape w 0, head := 0, state := SepState.copy0 } :
            OneCfg SepCell SepState).cellAt 0 =
            .head .copy0 ⟨false, false, false, (false, default, default)⟩ :=
          OneCfg.cellAt_of_eq _ rfl
        simp only [decide_true, ↓reduceIte]
        cases x with
        | zero => simp [h0, OneCfg.cellAt_of_ne, sepInitTape, sepTM]
        | succ k =>
          cases k with
          | zero => simp [h0, OneCfg.cellAt_of_ne, sepInitTape, sepTM, isOraclePlain]
          | succ m =>
            by_cases hm : m = 0 <;> cases w m <;>
              simp [hm, OneCfg.cellAt_of_ne, sepInitTape, sepTM, isOraclePlain]
      | succ t => simp
    let idxOf (x t : ℕ) : Fin hanfTilesList.length :=
      ⟨hanfTilesList.idxOf (compTile x t),
        List.idxOf_lt_length_iff.mpr (mem_hanfTilesList.mpr (hvalid x t))⟩
    have hgetIdx : ∀ x t : ℕ, hanfTilesList[(idxOf x t).val] = compTile x t := fun _ _ =>
      List.getElem_idxOf _
    refine ⟨⟨fun p => idxOf (p.fst.val - 1) (p.snd.val - 1), fun R tup ht => ?_⟩⟩
    cases R with
    | O =>
      have h0 : tup 0 = ⟨1, 1⟩ := ht
      have hfun : (fun i : Fin 1 => idxOf ((tup i).fst.val - 1) ((tup i).snd.val - 1)) =
          fin1Sing (idxOf 0 0) := by
        funext i; fin_cases i
        change idxOf ((tup 0).fst.val - 1) ((tup 0).snd.val - 1) = idxOf 0 0; rw [h0]; rfl
      change (fun i : Fin 1 => idxOf ((tup i).fst.val - 1) ((tup i).snd.val - 1)) ∈
        ((List.finRange hanfTilesList.length).filter fun j =>
          decide (hanfTilesList[j.val] = hanfOriginTile)).map fin1Sing
      rw [hfun, hanfGridStruct_O_iff, hgetIdx]
      have h0c : ({ tape := sepInitTape w 0, head := 0, state := SepState.copy0 } :
          OneCfg SepCell SepState).cellAt 0 =
          .head .copy0 ⟨false, false, false, (false, default, default)⟩ := OneCfg.cellAt_of_eq _ rfl
      simp [compTile, hanfOriginTile, h0c, OneCfg.cellAt_of_ne, sepInitTape, sepTM]
    | E1 =>
      have h1 : tup 1 = ⟨(tup 0).fst + 1, (tup 0).snd⟩ := ht
      have hfun : (fun i : Fin 2 => idxOf ((tup i).fst.val - 1) ((tup i).snd.val - 1)) =
          fin2Pair (idxOf ((tup 0).fst.val - 1) ((tup 0).snd.val - 1))
            (idxOf ((tup 1).fst.val - 1) ((tup 1).snd.val - 1)) := by
        funext i; fin_cases i <;> rfl
      change (fun i : Fin 2 => idxOf ((tup i).fst.val - 1) ((tup i).snd.val - 1)) ∈
        (List.finRange hanfTilesList.length).flatMap (fun a =>
          ((List.finRange hanfTilesList.length).filter fun b =>
            hanfE1 hanfTilesList[a.val] hanfTilesList[b.val]).map fun b => fin2Pair a b)
      rw [hfun, hanfGridStruct_E_iff hanfE1, hgetIdx, hgetIdx, h1]
      have hpos := (tup 0).fst.pos
      have hsub : ((tup 0).fst + 1 : ℕ+).val - 1 = ((tup 0).fst.val - 1) + 1 := by
        change ((tup 0).fst.val + 1) - 1 = _; omega
      rw [hsub]; simp [hanfE1, compTile]
    | E2 =>
      have h1 : tup 1 = ⟨(tup 0).fst, (tup 0).snd + 1⟩ := ht
      have hfun : (fun i : Fin 2 => idxOf ((tup i).fst.val - 1) ((tup i).snd.val - 1)) =
          fin2Pair (idxOf ((tup 0).fst.val - 1) ((tup 0).snd.val - 1))
            (idxOf ((tup 1).fst.val - 1) ((tup 1).snd.val - 1)) := by
        funext i; fin_cases i <;> rfl
      change (fun i : Fin 2 => idxOf ((tup i).fst.val - 1) ((tup i).snd.val - 1)) ∈
        (List.finRange hanfTilesList.length).flatMap (fun a =>
          ((List.finRange hanfTilesList.length).filter fun b =>
            hanfE2 hanfTilesList[a.val] hanfTilesList[b.val]).map fun b => fin2Pair a b)
      rw [hfun, hanfGridStruct_E_iff hanfE2, hgetIdx, hgetIdx, h1]
      have hpos := (tup 0).snd.pos
      have hsub : ((tup 0).snd + 1 : ℕ+).val - 1 = ((tup 0).snd.val - 1) + 1 := by
        change ((tup 0).snd.val + 1) - 1 = _; omega
      rw [hsub]
      simp only [hanfE2, compTile, Nat.succ_ne_zero, decide_false, OneSideTM.run_succ,
        localNext_eq_cellAt_nextCfg, true_and, decide_eq_true_eq]
      cases (tup 0).fst.val - 1 <;> simp
  · rintro ⟨F, hFcomp⟩
    let toIdx (p : GridPt) : Fin hanfTilesList.length := F p
    let tile (x t : ℕ) : HanfTile :=
      hanfTilesList[(toIdx ⟨⟨x + 1, Nat.succ_pos _⟩, ⟨t + 1, Nat.succ_pos _⟩⟩).val]
    have htile_valid : ∀ x t : ℕ, hanfTileValid (tile x t) = true := fun _ _ =>
      mem_hanfTilesList.mp (List.getElem_mem _)
    have htile_O : tile 0 0 = hanfOriginTile := by
      have h := F.map_rel .O (fin1Sing ⟨1, 1⟩) rfl
      change fin1Sing (toIdx ⟨1, 1⟩) ∈
        ((List.finRange hanfTilesList.length).filter fun j =>
          decide (hanfTilesList[j.val] = hanfOriginTile)).map fin1Sing at h
      exact (hanfGridStruct_O_iff (toIdx ⟨1, 1⟩)).mp h
    have htile_E1 : ∀ x t : ℕ, hanfE1 (tile x t) (tile (x + 1) t) = true := fun x t => by
      let p : GridPt := ⟨⟨x + 1, Nat.succ_pos _⟩, ⟨t + 1, Nat.succ_pos _⟩⟩
      let q : GridPt := ⟨⟨x + 2, Nat.succ_pos _⟩, ⟨t + 1, Nat.succ_pos _⟩⟩
      have h := F.map_rel .E1 (fin2Pair p q) (by change q = ⟨p.fst + 1, p.snd⟩; ext <;> rfl)
      have hfun : (fun i : Fin 2 => toIdx (fin2Pair p q i)) = fin2Pair (toIdx p) (toIdx q) := by
        funext i; fin_cases i <;> rfl
      change (fun i : Fin 2 => toIdx (fin2Pair p q i)) ∈
        (List.finRange hanfTilesList.length).flatMap (fun a =>
          ((List.finRange hanfTilesList.length).filter fun b =>
            hanfE1 hanfTilesList[a.val] hanfTilesList[b.val]).map fun b => fin2Pair a b) at h
      rw [hfun] at h; exact (hanfGridStruct_E_iff hanfE1 (toIdx p) (toIdx q)).mp h
    have htile_E2 : ∀ x t : ℕ, hanfE2 (tile x t) (tile x (t + 1)) = true := fun x t => by
      let p : GridPt := ⟨⟨x + 1, Nat.succ_pos _⟩, ⟨t + 1, Nat.succ_pos _⟩⟩
      let q : GridPt := ⟨⟨x + 1, Nat.succ_pos _⟩, ⟨t + 2, Nat.succ_pos _⟩⟩
      have h := F.map_rel .E2 (fin2Pair p q) (by change q = ⟨p.fst, p.snd + 1⟩; ext <;> rfl)
      have hfun : (fun i : Fin 2 => toIdx (fin2Pair p q i)) = fin2Pair (toIdx p) (toIdx q) := by
        funext i; fin_cases i <;> rfl
      change (fun i : Fin 2 => toIdx (fin2Pair p q i)) ∈
        (List.finRange hanfTilesList.length).flatMap (fun a =>
          ((List.finRange hanfTilesList.length).filter fun b =>
            hanfE2 hanfTilesList[a.val] hanfTilesList[b.val]).map fun b => fin2Pair a b) at h
      rw [hfun] at h; exact (hanfGridStruct_E_iff hanfE2 (toIdx p) (toIdx q)).mp h
    let cellOracle : WCell SepCell SepState → Bool
      | .plain s => s.oracle
      | _ => false
    let w : ℕ → Bool := fun n => cellOracle (tile (n + 2) 0).cC
    have hrow0_flag : ∀ x : ℕ, (tile x 0).isRow0 = true := by
      intro x; induction x with
      | zero => rw [htile_O]; rfl
      | succ x ih =>
        have h1 := htile_E1 x 0; simp only [hanfE1, decide_eq_true_eq] at h1; rw [← h1.2.2, ih]
    have hrow0_cC : ∀ x : ℕ, (tile x 0).cC = (sepTM.run (sepInitTape w 0) 0).cellAt x := by
      intro x; cases x with
      | zero =>
        rw [htile_O]
        have h0 : ({ tape := sepInitTape w 0, head := 0, state := SepState.copy0 } :
            OneCfg SepCell SepState).cellAt 0 =
            .head .copy0 ⟨false, false, false, (false, default, default)⟩ :=
          OneCfg.cellAt_of_eq _ rfl
        simp [hanfOriginTile, sepTM, h0]
      | succ k =>
        cases k with
        | zero =>
          have h1 := htile_E1 0 0
          simp only [hanfE1, htile_O, decide_eq_true_eq] at h1
          rw [← h1.2.1]
          simp [hanfOriginTile, OneCfg.cellAt_of_ne, sepInitTape, sepTM]
        | succ m =>
          have hor : ∀ j : ℕ, isOraclePlain (tile (j + 2) 0).cC = true := by
            intro j
            induction j with
            | zero =>
              have h1 := htile_E1 0 0
              have h2 := htile_E1 1 0
              simp only [hanfE1, htile_O, decide_eq_true_eq] at h1 h2
              have hv1 := htile_valid 1 0
              simp only [hanfTileValid, hrow0_flag 1, ← h1.1, hanfOriginTile, reduceCtorEq,
                ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hv1
              rw [← h2.2.1]
              exact hv1.2.2
            | succ j ih =>
              have h1 := htile_E1 (j + 2) 0
              simp only [hanfE1, decide_eq_true_eq] at h1
              have hv := htile_valid (j + 3) 0
              have hl_or : isOraclePlain (tile (j + 3) 0).cL = true := by
                rw [← h1.1]; exact ih
              have hnb : (tile (j + 3) 0).cL ≠ .boundary := by
                intro hEq; rw [hEq] at hl_or; cases hl_or
              have hnh : (tile (j + 3) 0).cL ≠ .head .copy0 sepTM.blank := by
                intro hEq; rw [hEq] at hl_or; cases hl_or
              simp only [hanfTileValid, hrow0_flag (j + 3), hnb, hnh, ↓reduceIte,
                Bool.and_eq_true] at hv
              exact hv.2.1.2
          have hor_m := hor m
          cases hcC : (tile (m + 2) 0).cC with
          | boundary => rw [hcC] at hor_m; cases hor_m
          | head _ _ => rw [hcC] at hor_m; cases hor_m
          | plain s =>
            rw [hcC] at hor_m
            simp only [isOraclePlain] at hor_m
            have hor_m' := of_decide_eq_true hor_m
            have hs_eq : s = sepInitTape w 0 (m + 2) := by
              rcases s with ⟨so, sc, st, sw⟩
              rcases hor_m' with ⟨hsc, hst, hsw⟩
              simp only at hsc hst hsw
              subst hsc; subst hst; subst hsw
              have hwo : so = w m := by dsimp only [w, cellOracle]; rw [hcC]
              subst hwo
              simp [sepInitTape]
            rw [hs_eq]
            simp [OneCfg.cellAt_of_ne]
    have hdiag : ∀ t x : ℕ,
        (tile x t).cL = (sepTM.run (sepInitTape w 0) t).cellAtLeft x ∧
        (tile x t).cC = (sepTM.run (sepInitTape w 0) t).cellAt x ∧
        (tile x t).cR = (sepTM.run (sepInitTape w 0) t).cellAt (x + 1) := by
      have hfromC : ∀ t : ℕ, (tile 0 t).cL = .boundary →
          (∀ x, (tile x t).cC = (sepTM.run (sepInitTape w 0) t).cellAt x) →
          ∀ x, (tile x t).cL = (sepTM.run (sepInitTape w 0) t).cellAtLeft x ∧
            (tile x t).cC = (sepTM.run (sepInitTape w 0) t).cellAt x ∧
            (tile x t).cR = (sepTM.run (sepInitTape w 0) t).cellAt (x + 1) := by
        intro t hb0 hC x
        have hR : (tile x t).cR = (sepTM.run (sepInitTape w 0) t).cellAt (x + 1) := by
          have h1 := htile_E1 x t
          simp only [hanfE1, decide_eq_true_eq] at h1
          rw [h1.2.1, hC (x + 1)]
        refine ⟨?_, hC x, hR⟩
        cases x with
        | zero => exact hb0
        | succ k =>
          have h1 := htile_E1 k t
          simp only [hanfE1, decide_eq_true_eq] at h1
          rw [← h1.1, hC k]; rfl
      intro t
      induction t with
      | zero => exact hfromC 0 (by rw [htile_O]; rfl) hrow0_cC
      | succ t ih =>
        have hb0 : (tile 0 (t + 1)).cL = .boundary := by
          have h2 := htile_E2 0 t
          simp only [hanfE2, decide_eq_true_eq] at h2
          exact h2.2.2.mpr (ih 0).1
        have hC : ∀ x, (tile x (t + 1)).cC = (sepTM.run (sepInitTape w 0) (t + 1)).cellAt x := by
          intro x
          have h2 := htile_E2 x t
          simp only [hanfE2, decide_eq_true_eq] at h2
          obtain ⟨hL, hC0, hR0⟩ := ih x
          rw [h2.2.1, hL, hC0, hR0, localNext_eq_cellAt_nextCfg]; rfl
        exact hfromC (t + 1) hb0 hC
    have hnoRej : ∀ t : ℕ, (sepTM.run (sepInitTape w 0) t).state ≠ .reject := by
      intro t hrej
      let hd := (sepTM.run (sepInitTape w 0) t).head
      have hnr := (Bool.and_eq_true _ _ |>.mp (htile_valid hd t)).1
      have hnr' := (Bool.and_eq_true _ _ |>.mp hnr).2
      rw [(hdiag t hd).2.1] at hnr'
      dsimp only [hd] at hnr'
      rw [OneCfg.cellAt_head] at hnr'
      simp only [isNonRejectCell, hrej] at hnr'
      cases hnr'
    have hsep := (checkPrefixNat_zero_forall_iff w).mp ((sepTM_never_rejects_iff w).mp hnoRej)
    have hpt : Primrec (fun n : ℕ => (⟨⟨n + 3, Nat.succ_pos _⟩, 1⟩ : GridPt)) :=
      (Primrec.of_equiv_symm (e := GridPt.equivProd) |>.comp
        (Primrec.pair (Primrec.nat_add.comp Primrec.id (Primrec.const 2)) (Primrec.const 0))).of_eq
        fun n => by ext <;> [exact PNat.eq (by simp); rfl]
    have hdec : Primrec (fun i : Fin hanfTilesList.length => cellOracle (hanfTilesList[i.val]).cC)
      :=
      Primrec.dom_finite _
    exact not_computable_separator w hsep.1 hsep.2 (hdec.to_comp.comp (hFcomp.comp hpt.to_comp))

/-- **Proposition `prop:3-grid` (3)** (`main.tex:1337-1344`):
There exists a finite `Σ_{Γ^+}`-structure `T` with `Γ^+ → T` such that no homomorphism `Γ^+ → T`
is computable. -/
theorem exists_noncomputable_hom_superGrid :
    ∃ T : FinRelStruct superGridSig,
      HasHom superGridStruct T.toRelStruct ∧
      ¬ ∃ F : RelHom superGridStruct T.toRelStruct,
        @Computable SuperGridPt (Fin T.size) _ _ F.toFun := by
  obtain ⟨T, hHom, hNoComp⟩ := exists_noncomputable_hom_grid
  exact ⟨liftGridToSuperGrid T, (hasHom_superGrid_lift_iff T).mpr hHom,
    liftGridToSuperGrid_no_comp_hom T hNoComp⟩

end HanfNonComputable

end Papers.arxiv_2504_04639
