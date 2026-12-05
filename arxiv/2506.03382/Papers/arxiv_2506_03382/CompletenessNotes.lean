module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Palazzo, Luca Roversi, "Towards a
   Characterization of Two-way Bijections in a Reversible Computational Model",
   arXiv:2506.03382, https://arxiv.org/abs/2506.03382. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_03382.Completeness

import Mathlib.Data.Fintype.Card

/-!
# Formalization-Notes Edge-Case Analysis for Section 3

This module formalizes the literal macro transcriptions and compiling counterexample / agreement
theorems supporting `README.md` `## Formalization Notes` for Section 3
(`Riscrittura_completezza_PTIME.tex`) of Matteo Palazzo and Luca Roversi (`arXiv:2506.03382`).

## Main definitions

- `Papers.arxiv_2506_03382.literalSimulateTerm`: literal transcription of Listing 4
  (`Riscrittura_completezza_PTIME.tex:84-90`) where line 84 ranges over
  $Q \setminus \{q_{\mathrm{HALT}}\}$.
- `Papers.arxiv_2506_03382.literalRemoveBlanksTerm`: literal transcription of Listing 5
  (`Riscrittura_completezza_PTIME.tex:105-108`) where line 108 filters to symbols in
  $\mathrm{Sym}$.
- `Papers.arxiv_2506_03382.oneStepRightTM`, `internalBlankTM`: concrete polynomial-time Turing
  machines over `Bool` witnessing the two macro edge cases.

## Main results

- `Papers.arxiv_2506_03382.literalSimulate_halted_counterexample`: counterexample to multi-step
  halted invariance when line 84 of Listing 4 omits $q_{\mathrm{HALT}}$.
- `Papers.arxiv_2506_03382.literalRemoveBlanks_internal_blank_counterexample`: counterexample to
  clean simulation for Listing 5 when a general `PTIME TM` halts with an internal blank.
- `Papers.arxiv_2506_03382.literalRemoveBlanks_clean_of_sigma_output`: agreement of Listing 5
  with `CleanlySimulates` whenever the halting tape word lies in $\mathrm{Sym}^*$ (the `FPTIME`
  setting of Corollary 1).
- `Papers.arxiv_2506_03382.homogeneous_monomial_empty_input_counterexample`: counterexample to
  restricting `PTIME TM` step bounds to homogeneous monomials $a x^b$ ($a, b \ge 1$) on the empty
  input word $\epsilon$.
-/

public section

open Function Polynomial

namespace Papers.arxiv_2506_03382

attribute [local instance] TuringMachine.qFintype TuringMachine.qDecEq
attribute [local instance] TuringMachine.gFintype TuringMachine.gDecEq

private theorem eval_push_zero' (n x : ℕ) (φ : Store ℕ) :
    eval (.push n x) (φ, 0) = (Function.update φ x (n :: φ x), 0) := by
  simp

/-! ## 1. Listing 4 Line 84 (`Q \ {q_HALT}` Latching) -/

/-- Literal transcription of Listing 4 (`Riscrittura_completezza_PTIME.tex:84-90`) where line 84
ranges over $Q \setminus \{q_{\mathrm{HALT}}\}$ instead of all of $Q$. -/
@[expose]
noncomputable def literalSimulateTerm {Sym : Type*} [Fintype Sym] (M : TuringMachine Sym)
    (enc : Encoding Sym) : RawTerm ℕ :=
  let Nq := Fintype.card M.Q
  let Ng := Fintype.card M.Γ
  seqList
    [ ifDispatch regQ Nq (fun qi ↦
        if hqi : qi < Nq then
          if (stateEnc M).symm ⟨qi, hqi⟩ = M.qHalt then .skip else .push qi regQStart
        else .skip),
      ifDispatch regRgt Ng (fun ai ↦ .push ai regAStart),
      ifDispatch regQStart Nq (simulateQBranch M enc) ]

/-- Concrete 1-step halting `PTIME TM` over `Bool` moving right once from `q0 = false` into
`qHalt = true`. -/
@[expose]
def oneStepRightTM : TuringMachine Bool where
  Q := Bool
  q0 := false
  qHalt := true
  Γ := Option Bool
  blank := none
  embedSigma := ⟨Option.some, fun _ _ h ↦ Option.some.inj h⟩
  embedSigma_ne_blank := fun _ ↦ Option.some_ne_none _
  δ := fun _ _ ↦ (true, some true, .right)

/-- `oneStepRightTM` is a genuine `PTIME TM` halting within `1 ≤ 2` step on every input. -/
theorem oneStepRightTM_isPTime : oneStepRightTM.IsPTime 2 := by
  intro w
  refine ⟨1, by simp,
    { u := [some true]
      q := true
      v := (w.map Option.some).tail
      no_trailing_blank := (oneStepRightTM.startCfg w).tail_getLast?_ne_blank },
    rfl, Relation.RelatesInSteps.single rfl⟩

/-- **Counterexample for Listing 4 line 84 (`Riscrittura_completezza_PTIME.tex:84`)**: on
`oneStepRightTM` and input `w = [false, false]`, `startCfg w` yields the halting configuration
`cHalt` in `1` step, yet iterating `literalSimulateTerm` along `[1, 1]` (`|[1, 1]| = 2 ≥ 1`) from
a state cleanly simulating `startCfg w` re-fires `q0`'s transition on the second iteration because
`qStart` is not updated when `q = qHalt`, violating `Simulates`. -/
theorem literalSimulate_halted_counterexample :
    let enc : Encoding Bool := Fintype.equivFin Bool
    let w : List Bool := [false, false]
    let cHalt : TMCfg oneStepRightTM :=
      { u := [some true]
        q := true
        v := [some false]
        no_trailing_blank := by simp [oneStepRightTM] }
    let σ₀ : State ℕ :=
      (Function.update
        (Function.update emptyStore regRgt (encodeWord enc w))
        regQ [(stateEnc oneStepRightTM false).val], 0)
    oneStepRightTM.YieldsIn 1 (oneStepRightTM.startCfg w) cHalt ∧
      cHalt.IsHalting ∧
      CleanlySimulates oneStepRightTM enc σ₀ (oneStepRightTM.startCfg w) ∧
      1 ≤ ([1, 1] : Stack).length ∧
      ∀ τ : State ℕ,
        EvalLoop [1, 1] (.single (literalSimulateTerm oneStepRightTM enc)) σ₀ τ →
          ¬ Simulates oneStepRightTM enc τ cHalt := by
  intro enc w cHalt σ₀
  have hstep0 : oneStepRightTM.Step (oneStepRightTM.startCfg w) cHalt := rfl
  have hhalt0 : cHalt.IsHalting := rfl
  refine ⟨Relation.RelatesInSteps.single hstep0, hhalt0, ?_, by decide, ?_⟩
  · refine ⟨State.isSound_mk_zero _, ?_, ?_, ?_⟩
    · simp [σ₀]
    · simp [σ₀]; rfl
    · simp [σ₀]
  · intro τ hloop hsim
    have hτ : τ = evalLoop (.single (literalSimulateTerm oneStepRightTM enc)) [1, 1] σ₀ :=
      ((evalLoop_iff _ _).mp hloop).symm
    subst hτ
    let Nq := Fintype.card oneStepRightTM.Q
    let Ng := Fintype.card oneStepRightTM.Γ
    let q0c := (stateEnc oneStepRightTM false).val
    let qHc := (stateEnc oneStepRightTM true).val
    let af := (gammaEnc oneStepRightTM enc (some false)).val
    let atrue := (gammaEnc oneStepRightTM enc (some true)).val
    have hq0Lt : q0c < Fintype.card oneStepRightTM.Q := (stateEnc oneStepRightTM false).isLt
    have hqHLt : qHc < Fintype.card oneStepRightTM.Q := (stateEnc oneStepRightTM true).isLt
    have hafLt : af < Fintype.card oneStepRightTM.Γ :=
      (gammaEnc oneStepRightTM enc (some false)).isLt
    have hatLt : atrue < Fintype.card oneStepRightTM.Γ :=
      (gammaEnc oneStepRightTM enc (some true)).isLt
    have hq0Sym : (stateEnc oneStepRightTM).symm ⟨q0c, hq0Lt⟩ = false :=
      (stateEnc oneStepRightTM).symm_apply_apply false
    have hqHSym : (stateEnc oneStepRightTM).symm ⟨qHc, hqHLt⟩ = true :=
      (stateEnc oneStepRightTM).symm_apply_apply true
    have hq0NeH : (stateEnc oneStepRightTM).symm ⟨q0c, hq0Lt⟩ ≠ oneStepRightTM.qHalt := by
      rw [hq0Sym]; intro h; cases h
    have hqHEqH : (stateEnc oneStepRightTM).symm ⟨qHc, hqHLt⟩ = oneStepRightTM.qHalt := hqHSym
    have hσ₀rgt : σ₀.1 regRgt = [af, af] := by
      have hw : encodeWord enc w =
          encodeTape oneStepRightTM enc (w.map oneStepRightTM.embedSigma) :=
        (encodeTape_map_embedSigma oneStepRightTM enc w).symm
      have hmap : encodeTape oneStepRightTM enc (w.map oneStepRightTM.embedSigma) = [af, af] := rfl
      rw [hmap] at hw
      simp [σ₀, hw]
    have hδeq : ∀ (q : { q : oneStepRightTM.Q // q ≠ oneStepRightTM.qHalt })
        (a : oneStepRightTM.Γ),
        oneStepRightTM.δ q a = (true, some true, .right) := fun _ _ ↦ rfl
    have hstep1 :
        (eval (literalSimulateTerm oneStepRightTM enc) σ₀).2 = 0 ∧
        (eval (literalSimulateTerm oneStepRightTM enc) σ₀).1 regQ = [qHc, q0c] ∧
        (eval (literalSimulateTerm oneStepRightTM enc) σ₀).1 regQStart = [q0c] ∧
        (eval (literalSimulateTerm oneStepRightTM enc) σ₀).1 regLft = [atrue] ∧
        (eval (literalSimulateTerm oneStepRightTM enc) σ₀).1 regRgt = [af] := by
      let φ₀ : Store ℕ :=
        Function.update (Function.update emptyStore regRgt (encodeWord enc w)) regQ [q0c]
      have hφ₀rgt : φ₀ regRgt = [af, af] := hσ₀rgt
      change (eval (literalSimulateTerm oneStepRightTM enc) (φ₀, 0)).2 = 0 ∧ _
      dsimp only [literalSimulateTerm, seqList]
      rw [eval_seq]
      rw [eval_ifDispatch_of_lt regQ Nq _ φ₀ 0 hq0Lt (by simp [φ₀]) (by
        simp [hq0Lt, hq0NeH, RawTerm.writes])]
      simp only [hq0Lt, ↓reduceDIte, hq0NeH, ↓reduceIte, eval_push_zero']
      set φ₁ := Function.update φ₀ regQStart (q0c :: φ₀ regQStart)
      rw [eval_seq]
      rw [eval_ifDispatch_of_lt regRgt Ng _ φ₁ 0 hafLt
        (by simp [φ₁, hφ₀rgt]) (by simp [RawTerm.writes])]
      rw [eval_push_zero']
      set φ₂ := Function.update φ₁ regAStart (af :: φ₁ regAStart)
      rw [eval_ifDispatch_of_lt regQStart Nq (simulateQBranch oneStepRightTM enc) φ₂ 0 hq0Lt
        (by simp [φ₂, φ₁])
        (simulateQBranch_not_writes oneStepRightTM enc (by decide) q0c)]
      rw [eval_simulateQBranch_of_ne oneStepRightTM enc hq0Lt hq0NeH hafLt φ₂ 0 (by simp [φ₂]),
        hδeq, transitionDirTerm_right]
      rcases eval_transitionRightTerm (tl := [af]) (Fintype.card oneStepRightTM.Γ)
        (gammaEnc oneStepRightTM enc oneStepRightTM.blank).val qHc atrue φ₂ hafLt hatLt
        (fun _ hi ↦ List.mem_singleton.mp hi ▸ hafLt)
        (by simp [φ₂, φ₁, hφ₀rgt]) with ⟨ψ, hψeq, hψq, hψlft, hψqs, _, hψrgt⟩
      rw [hψeq]
      simp [hψq, hψlft, hψqs, hψrgt, φ₂, φ₁, φ₀]
    rcases e1 : eval (literalSimulateTerm oneStepRightTM enc) σ₀ with ⟨μ, err₁⟩
    rw [e1] at hstep1
    rcases hstep1 with ⟨rfl, hμq, hμqs, hμlft, hμrgt⟩
    dsimp only at hμq hμqs hμlft hμrgt
    have hstep2 :
        (eval (literalSimulateTerm oneStepRightTM enc) (μ, 0)).1 regLft = [atrue, atrue] := by
      dsimp only [literalSimulateTerm, seqList]
      rw [eval_seq]
      rw [eval_ifDispatch_of_lt regQ Nq _ μ 0 hqHLt (by simp [hμq]) (by
        simp [hqHLt, hqHEqH, RawTerm.writes])]
      simp only [hqHLt, ↓reduceDIte, hqHEqH, ↓reduceIte, eval_skip, eval_seq]
      rw [eval_ifDispatch_of_lt regRgt Ng _ μ 0 hafLt (by simp [hμrgt])
        (by simp [RawTerm.writes])]
      rw [eval_push_zero']
      set μ₂ := Function.update μ regAStart (af :: μ regAStart)
      rw [eval_ifDispatch_of_lt regQStart Nq (simulateQBranch oneStepRightTM enc) μ₂ 0 hq0Lt
        (by simp [μ₂, hμqs])
        (simulateQBranch_not_writes oneStepRightTM enc (by decide) q0c)]
      rw [eval_simulateQBranch_of_ne oneStepRightTM enc hq0Lt hq0NeH hafLt μ₂ 0 (by simp [μ₂]),
        hδeq, transitionDirTerm_right]
      rcases eval_transitionRightTerm (tl := []) (Fintype.card oneStepRightTM.Γ)
        (gammaEnc oneStepRightTM enc oneStepRightTM.blank).val qHc atrue μ₂ hafLt hatLt
        (fun _ hi ↦ by simp at hi)
        (by simp [μ₂, hμrgt]) with ⟨ν, hνeq, -, hνlft, -, -, -⟩
      rw [hνeq]
      simp [hνlft, μ₂, hμlft]
    have hlftFinal :
        (evalLoop (.single (literalSimulateTerm oneStepRightTM enc)) [1, 1] σ₀).1 regLft =
          [atrue, atrue] := by
      simp [e1, hstep2]
    have hsimLft := hsim.2.1
    rw [hlftFinal] at hsimLft
    have hlen : ([atrue, atrue] : Stack).length =
        (encodeTape oneStepRightTM enc cHalt.u).length :=
      congrArg List.length hsimLft
    have hrhs : (encodeTape oneStepRightTM enc cHalt.u).length = 1 := rfl
    rw [hrhs] at hlen
    exact absurd hlen (by decide)

/-! ## 2. Listing 5 Line 108 (`REMOVE-BLANK` on General `PTIME TM` vs `FPTIME`) -/

/-- Literal transcription of Listing 5 (`Riscrittura_completezza_PTIME.tex:105-108`) where line 108
has `|Sym|` `PUSH` branches followed by `{SKIP}`. -/
@[expose]
def literalRemoveBlanksTerm {Sym : Type*} [Fintype Sym] (M : TuringMachine Sym) : RawTerm ℕ :=
  let Ng := Fintype.card M.Γ
  let Ns := Fintype.card Sym
  .seq
    (.normal [regRgt]
      (.rofLoop regRgt (bodyListRange Ng (fun i ↦ .push i regG1) .skip)))
    (.normal [regG1]
      (.seq
        (.forLoop regG1 (bodyListRange Ng (fun i ↦ .pop i regRgt) .skip))
        (.rofLoop regG1 (bodyListRange Ns (fun i ↦ .push i regRgt) .skip))))

/-- Whenever the halting right-tape word lies in $\mathrm{Sym}^*$ (`cHalt.v = y.map M.embedSigma`,
as in Corollary 1), `literalRemoveBlanksTerm` produces a clean simulation `τ' ≅ cHalt`. -/
theorem literalRemoveBlanks_clean_of_sigma_output {Sym : Type*} [Fintype Sym]
    (M : TuringMachine Sym) (enc : Encoding Sym) {τ : State ℕ} {cHalt : TMCfg M}
    {y : List Sym} (hy : cHalt.v = y.map M.embedSigma)
    (hsim : Simulates M enc τ cHalt) (hg1 : τ.1 regG1 = []) :
    CleanlySimulates M enc (eval (literalRemoveBlanksTerm M) τ) cHalt := by
  rcases τ with ⟨φ, err⟩
  rcases hsim with ⟨herr, hlft, hq, k, hrgt⟩
  rw [State.isSound_iff] at herr
  dsimp only at herr hlft hq hrgt hg1
  subst herr
  let Ng := Fintype.card M.Γ
  let Ns := Fintype.card Sym
  let bl := (gammaEnc M enc M.blank).val
  let s := encodeTape M enc cHalt.v ++ List.replicate k bl
  have hsLt : ∀ i ∈ s, i < Ng := by
    intro i hi
    rcases List.mem_append.mp hi with hm | hm
    · exact mem_encodeTape_lt M enc hm
    · rw [(List.mem_replicate.mp hm).2]; exact (gammaEnc M enc M.blank).isLt
  have hsRevLt : ∀ i ∈ s.reverse, i < Ng := fun i hi ↦ hsLt i (List.mem_reverse.mp hi)
  simp only [literalRemoveBlanksTerm, eval_seq, eval_normal, eval_rofLoop, eval_forLoop]
  have hrgtS : φ regRgt = s := hrgt
  rw [hrgtS, evalLoop_copy_push Ng regG1 s.reverse hsRevLt φ]
  simp only [List.reverse_reverse, hg1, List.append_nil]
  set φ₁ := Function.update φ regG1 s
  have hφ₁g1 : φ₁ regG1 = s := by simp [φ₁]
  have hφ₁rgt : φ₁ regRgt = s := by simp [φ₁, hrgtS]
  rw [hφ₁g1, evalLoop_erase_pop Ng regRgt s hsLt φ₁ hφ₁rgt]
  set φ₂ := Function.update φ₁ regRgt []
  have hφ₂g1 : φ₂ regG1 = s := by simp [φ₂, hφ₁g1]
  dsimp only
  rw [hφ₂g1]
  have hsRevEq : s.reverse = List.replicate k bl ++ (encodeWord enc y).reverse := by
    simp [s, hy, bl]
  rw [hsRevEq, evalLoop_append]
  have hblGe : Ns ≤ bl :=
    card_le_gammaEnc_of_not_mem M enc (fun a ↦ M.embedSigma_ne_blank a)
  have hskipBlanks : ∀ m : ℕ,
      evalLoop (bodyListRange Ns (fun i ↦ .push i regRgt) .skip)
        (List.replicate m bl) (φ₂, 0) = (φ₂, 0) := by
    intro m
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [List.replicate_succ, evalLoop_cons,
        bodyListRange_select_of_ge Ns _ .skip hblGe, eval_skip]
      exact ihm
  rw [hskipBlanks k]
  have hyRevLt : ∀ i ∈ (encodeWord enc y).reverse, i < Ns :=
    fun i hi ↦ mem_encodeWord_lt enc (List.mem_reverse.mp hi)
  rw [evalLoop_copy_push Ns regRgt (encodeWord enc y).reverse hyRevLt φ₂]
  refine ⟨rfl, ?_, ?_, ?_⟩
  · simp [φ₂, φ₁, hlft]
  · simp [φ₂, φ₁, hq]
  · simp [φ₂, hy]

/-- Concrete 2-step `PTIME TM` over `Bool` that halts on `[true, true, true]` with an internal
blank `v = [some true, none, some true]`. -/
@[expose]
def internalBlankTM : TuringMachine Bool where
  Q := Fin 3
  q0 := 0
  qHalt := 2
  Γ := Option Bool
  blank := none
  embedSigma := ⟨Option.some, fun _ _ h ↦ Option.some.inj h⟩
  embedSigma_ne_blank := fun _ ↦ Option.some_ne_none _
  δ := fun ⟨q, _⟩ a ↦
    if q = 0 then (1, a, .right) else (2, none, .left)

/-- `internalBlankTM` is a genuine `PTIME TM` halting in at most `2` steps on every input. -/
theorem internalBlankTM_isPTime : internalBlankTM.IsPTime 2 := by
  intro w
  let c₁ : TMCfg internalBlankTM :=
    { u := [(internalBlankTM.startCfg w).scanned]
      q := (1 : Fin 3)
      v := (w.map Option.some).tail
      no_trailing_blank := (internalBlankTM.startCfg w).tail_getLast?_ne_blank }
  let c₂ : TMCfg internalBlankTM :=
    { u := []
      q := (2 : Fin 3)
      v := trimBlank none ((internalBlankTM.startCfg w).scanned :: none :: c₁.v.tail)
      no_trailing_blank := trimBlank_getLast?_ne_blank none _ }
  have hs1 : internalBlankTM.Step (internalBlankTM.startCfg w) c₁ := rfl
  have hs2 : internalBlankTM.Step c₁ c₂ := rfl
  have hhalt2 : c₂.IsHalting := rfl
  exact ⟨2, by simp, c₂, hhalt2,
    Relation.RelatesInSteps.tail _ _ _ _ (Relation.RelatesInSteps.single hs1) hs2⟩

/-- **Counterexample for Listing 5 line 108 (`Riscrittura_completezza_PTIME.tex:108`)**: on
`internalBlankTM` and input `w = [true, true, true]`, `M` halts at
`cHalt = ([], 2, [some true, none, some true])` with an internal blank, and `literalRemoveBlanks`
drops the internal blank so the resulting state has `|rgt| = 2 ≠ 3` and does not satisfy
`CleanlySimulates`. -/
theorem literalRemoveBlanks_internal_blank_counterexample :
    let enc : Encoding Bool := Fintype.equivFin Bool
    let cHalt : TMCfg internalBlankTM :=
      { u := []
        q := (2 : Fin 3)
        v := [some true, none, some true]
        no_trailing_blank := by simp [internalBlankTM] }
    let τ : State ℕ :=
      (Function.update
        (Function.update emptyStore regRgt (encodeTape internalBlankTM enc cHalt.v))
        regQ [(stateEnc internalBlankTM (2 : Fin 3)).val], 0)
    internalBlankTM.YieldsIn 2 (internalBlankTM.startCfg [true, true, true]) cHalt ∧
      cHalt.IsHalting ∧
      Simulates internalBlankTM enc τ cHalt ∧
      ¬ CleanlySimulates internalBlankTM enc
          (eval (literalRemoveBlanksTerm internalBlankTM) τ) cHalt := by
  intro enc cHalt τ
  let cMid : TMCfg internalBlankTM :=
    { u := [some true]
      q := (1 : Fin 3)
      v := [some true, some true]
      no_trailing_blank := by simp [internalBlankTM] }
  have hs1 : internalBlankTM.Step (internalBlankTM.startCfg [true, true, true]) cMid := rfl
  have hs2 : internalBlankTM.Step cMid cHalt := rfl
  have hhaltC : cHalt.IsHalting := rfl
  refine ⟨Relation.RelatesInSteps.tail _ _ _ _ (Relation.RelatesInSteps.single hs1) hs2,
    hhaltC, ⟨rfl, ?_, ?_, 0, ?_⟩, ?_⟩
  · simp [τ, cHalt]
  · simp [τ, cHalt]
  · simp [τ, cHalt]
  · intro hclean
    let Ng := Fintype.card internalBlankTM.Γ
    let Ns := Fintype.card Bool
    let tCode := (gammaEnc internalBlankTM enc (some true)).val
    let bl := (gammaEnc internalBlankTM enc none).val
    have htLtNs : tCode < Fintype.card Bool := by
      have hval : tCode = (enc true).val :=
        gammaEnc_embedSigma_val internalBlankTM enc true
      rw [hval]
      exact (enc true).isLt
    have hblGeNs : Fintype.card Bool ≤ bl :=
      card_le_gammaEnc_of_not_mem internalBlankTM enc (fun _ ↦ Option.some_ne_none _)
    have htLtNg : tCode < Ng := (gammaEnc internalBlankTM enc (some true)).isLt
    have hblLtNg : bl < Ng := (gammaEnc internalBlankTM enc none).isLt
    have hs : encodeTape internalBlankTM enc cHalt.v = [tCode, bl, tCode] := rfl
    let φ : Store ℕ :=
      Function.update
        (Function.update emptyStore regRgt (encodeTape internalBlankTM enc cHalt.v))
        regQ [(stateEnc internalBlankTM (2 : Fin 3)).val]
    have hφrgt : φ regRgt = [tCode, bl, tCode] := by simp [φ, hs]
    have hφg1 : φ regG1 = [] := by simp [φ]
    have hsLt : ∀ i ∈ ([tCode, bl, tCode] : Stack), i < Ng := by
      intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl
      · exact htLtNg
      · exact hblLtNg
      · exact htLtNg
    have heval :
        (eval (literalRemoveBlanksTerm internalBlankTM) (φ, 0)).1 regRgt = [tCode, tCode] := by
      simp only [literalRemoveBlanksTerm, eval_seq, eval_normal, eval_rofLoop, eval_forLoop]
      have hrevEq : (φ regRgt).reverse = [tCode, bl, tCode] := by simp [hφrgt]
      rw [hrevEq, evalLoop_copy_push Ng regG1 [tCode, bl, tCode] hsLt φ]
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, hφg1,
        List.append_nil]
      set φ₁ := Function.update φ regG1 [tCode, bl, tCode]
      have hφ₁g1 : φ₁ regG1 = [tCode, bl, tCode] := by simp [φ₁]
      have hφ₁rgt : φ₁ regRgt = [tCode, bl, tCode] := by simp [φ₁, hφrgt]
      rw [hφ₁g1, evalLoop_erase_pop Ng regRgt [tCode, bl, tCode] hsLt φ₁ hφ₁rgt]
      set φ₂ := Function.update φ₁ regRgt []
      have hφ₂g1 : ((φ₂, 0).1 regG1).reverse = [tCode, bl, tCode] := by simp [φ₂, hφ₁g1]
      rw [hφ₂g1]
      simp only [evalLoop_cons, evalLoop_nil,
        bodyListRange_select_of_lt (Fintype.card Bool) _ .skip htLtNs,
        bodyListRange_select_of_ge (Fintype.card Bool) _ .skip hblGeNs,
        eval_push_zero', eval_skip]
      simp [φ₂]
    have hcleanRgt : (eval (literalRemoveBlanksTerm internalBlankTM) (φ, 0)).1 regRgt =
        encodeTape internalBlankTM enc cHalt.v := hclean.2.2.2
    rw [heval, hs] at hcleanRgt
    have hlen := congrArg List.length hcleanRgt
    simp at hlen

/-! ## 3. Homogeneous Monomial Assumption on Empty Input (`Riscrittura_completezza_PTIME.tex:18`) -/

/-- **Counterexample for the homogeneous monomial assumption $p(x) = a x^b$
($a, b \in \mathbb{Z}^+$, `Riscrittura_completezza_PTIME.tex:18`)**: no Turing machine with
$q_0 \neq q_{\mathrm{HALT}}$ can halt within $a \cdot |\epsilon|^b = 0$ steps on the empty input
$\epsilon$. -/
theorem homogeneous_monomial_empty_input_counterexample {Sym : Type*} (M : TuringMachine Sym)
    (hne : M.q0 ≠ M.qHalt) (a : ℕ) {b : ℕ} (hb : 0 < b) :
    ¬ M.IsPTime (C a * X ^ b) := by
  intro hpt
  rcases hpt [] with ⟨t, htle, cHalt, hhalt, hy⟩
  have hzero : (C a * X ^ b : Polynomial ℕ).eval ([] : List Sym).length = 0 := by
    simp [zero_pow (Nat.ne_of_gt hb)]
  rw [hzero, Nat.le_zero] at htle
  subst htle
  cases hy
  exact hne hhalt

end Papers.arxiv_2506_03382
