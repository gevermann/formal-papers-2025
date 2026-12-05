module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timon Barlag, Nicolas Fröhlich, Teemu
   Hankala, Miika Hannula, Minna Hirvonen, Vivian Holzapfel, Juha Kontinen, Arne Meier, Laura
   Strieker, "Logic and Computation through the Lens of Semirings", arXiv:2502.12939v1,
   https://arxiv.org/abs/2502.12939v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_12939.ModelCheckingEvalStep
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Structural Induction Verification of Algorithm 1 (`ModelCheckingLoop`)

This module proves end-to-end correctness, space bounds, and `O((B + 1) · W · |φ| · m^q)` time
bounds for the explicit-stack DFS evaluator `evalLoop` (`ModelCheckingEvalDefs`) and the
post-validation evaluation body `evalBodyMC`:

* `runs_evalLoop_subformula`: continuation-passing structural induction over `ψ : FOFormula τ O`.
* `evalBodyMC`, `runs_evalBodyMC`: complete evaluation from `wSepPos` on a validated `PostPhase0`
  tape to `[evalFOPartial bo π s₀ φ₀]` on the `K`-stack at coordinate `0`.
-/

public section

namespace Papers.arxiv_2502_12939

universe u

section LoopHelpers

variable {K : Type u} [CommSemiring K] {bo : BranchOrder K}

/-- Boolean indicator of membership in `O : Set RelOp` for `validateHdr`. -/
noncomputable def allowOpOf (O : Set RelOp) : RelOp → Bool := by
  classical exact fun op => decide (op ∈ O)

theorem allowOpOf_set (O : Set RelOp) : {op | allowOpOf O op = true} = O := by
  classical
  ext op
  simp [allowOpOf]

/-- Whether `O` permits any order comparison (`≤` or `≰`). -/
noncomputable def allowLeOf (O : Set RelOp) : Bool := by
  classical exact decide (.le ∈ O ∨ .nle ∈ O)

omit [CommSemiring K] in
theorem allowLeOf_spec {O : Set RelOp} (hO : bo.AllowsSet O) :
    allowLeOf O = true → bo.AllowsOp .le := by
  classical
  intro h
  simp only [allowLeOf, decide_eq_true_eq] at h
  rcases h with hle | hnle
  · exact hO .le hle
  · have h' := hO .nle hnle
    cases bo with
    | unordered => exact False.elim (BranchOrder.not_allowsOp_unordered_nle h')
    | ordered => exact BranchOrder.allowsOp_ordered .le

private def binOpOfRelOp : RelOp → BinOp
  | .eq => .cmpEq
  | .neq => .cmpNeq
  | .le => .cmpLe
  | .nle => .cmpNle

private theorem allowLeOf_of_cmp {O : Set RelOp} {relOp : RelOp} (hrel : relOp ∈ O) :
    binOpOfRelOp relOp = .cmpLe ∨ binOpOfRelOp relOp = .cmpNle → allowLeOf O = true := by
  classical
  intro h
  simp only [allowLeOf, decide_eq_true_eq]
  cases relOp with
  | eq => simp [binOpOfRelOp] at h
  | neq => simp [binOpOfRelOp] at h
  | le => exact Or.inl hrel
  | nle => exact Or.inr hrel

/-- Maximum extra runtime-environment tape cells needed by quantifier frames during DFS over `ψ`.
-/
def envFrameBudget {τ : RelVocab} {O : Set RelOp} (m : ℕ) : FOFormula τ O → ℕ
  | .eqVar _ _ => 0
  | .neqVar _ _ => 0
  | .relAtom _ _ => 0
  | .negRelAtom _ _ => 0
  | .and φ₁ φ₂ => max (envFrameBudget m φ₁) (envFrameBudget m φ₂)
  | .or φ₁ φ₂ => max (envFrameBudget m φ₁) (envFrameBudget m φ₂)
  | .exists_ x φ => (x + m + 2) + envFrameBudget m φ
  | .forall_ x φ => (x + m + 2) + envFrameBudget m φ
  | .cmp _ _ φ₁ φ₂ => max (envFrameBudget m φ₁) (envFrameBudget m φ₂)

theorem envFrameBudget_le {τ : RelVocab} {O : Set RelOp} (m : ℕ) (ψ : FOFormula τ O) :
    envFrameBudget m ψ ≤ (encodeFormula ψ).length + ψ.quantCount * m := by
  induction ψ with
  | eqVar _ _ | neqVar _ _ | relAtom _ _ | negRelAtom _ _ => simp [envFrameBudget]
  | and φ₁ φ₂ ih1 ih2 | or φ₁ φ₂ ih1 ih2 | cmp _ _ φ₁ φ₂ ih1 ih2 =>
    simp only [envFrameBudget, encodeFormula_and, encodeFormula_or, encodeFormula_cmp,
      FOFormula.quantCount_and, FOFormula.quantCount_or, FOFormula.quantCount_cmp,
      List.length_cons, List.length_append]
    have h1 : φ₁.quantCount * m ≤ (φ₁.quantCount + φ₂.quantCount) * m :=
      Nat.mul_le_mul_right m (Nat.le_add_right _ _)
    have h2 : φ₂.quantCount * m ≤ (φ₁.quantCount + φ₂.quantCount) * m :=
      Nat.mul_le_mul_right m (Nat.le_add_left _ _)
    omega
  | exists_ x φ ih | forall_ x φ ih =>
    simp only [envFrameBudget, encodeFormula_exists, encodeFormula_forall,
      FOFormula.quantCount_exists_, FOFormula.quantCount_forall_, List.length_cons,
      List.length_append, encodeUnary_length]
    have hmul : (1 + φ.quantCount) * m = φ.quantCount * m + m := by ring
    omega

/-- Prefix accumulator over `Fin m`: sum for `isForall = false`, product for `isForall = true`. -/
private def qAccRange {m : ℕ} (isForall : Bool) (f : Fin m → K) (k : ℕ) : K :=
  if isForall then
    ∏ j ∈ Finset.range k, if h : j < m then f ⟨j, h⟩ else 1
  else
    ∑ j ∈ Finset.range k, if h : j < m then f ⟨j, h⟩ else 0

private theorem qAccRange_zero {m : ℕ} (isForall : Bool) (f : Fin m → K) :
    qAccRange isForall f 0 = if isForall then 1 else 0 := by
  cases isForall <;> simp [qAccRange]

private theorem qAccRange_succ {m : ℕ} (isForall : Bool) (f : Fin m → K) (a : Fin m) :
    qAccRange isForall f (a.val + 1) =
      if isForall then qAccRange isForall f a.val * f a else qAccRange isForall f a.val + f a := by
  cases isForall <;> simp [qAccRange, Finset.sum_range_succ, Finset.prod_range_succ, a.isLt]

private theorem qAccRange_full {m : ℕ} (isForall : Bool) (f : Fin m → K) :
    qAccRange isForall f m = if isForall then ∏ a : Fin m, f a else ∑ a : Fin m, f a := by
  cases isForall with
  | false =>
    simp only [qAccRange, Bool.false_eq_true, ↓reduceIte]
    rw [← Fin.sum_univ_eq_sum_range (fun j => if h : j < m then f ⟨j, h⟩ else 0) m]
    exact Finset.sum_congr rfl fun a _ => by simp [a.isLt]
  | true =>
    simp only [qAccRange, ↓reduceIte]
    rw [← Fin.prod_univ_eq_prod_range (fun j => if h : j < m then f ⟨j, h⟩ else 1) m]
    exact Finset.prod_congr rfl fun a _ => by simp [a.isLt]

private theorem evalFOPartial_exists_eq {τ : RelVocab} {O : Set RelOp} {m : ℕ}
    (π : KInterp τ (Fin m) K) (s : List (ℕ × Fin m)) (x : ℕ) (φ : FOFormula τ O) :
    evalFOPartial bo π s (.exists_ x φ) =
      ∑ a : Fin m, evalFOPartial bo π (s ++ [(x, a)]) φ :=
  evalFOPartial_exists_ bo π s x φ

private theorem evalFOPartial_forall_eq {τ : RelVocab} {O : Set RelOp} {m : ℕ}
    (π : KInterp τ (Fin m) K) (s : List (ℕ × Fin m)) (x : ℕ) (φ : FOFormula τ O) :
    evalFOPartial bo π s (.forall_ x φ) =
      ∏ a : Fin m, evalFOPartial bo π (s ++ [(x, a)]) φ :=
  evalFOPartial_forall_ bo π s x φ

private theorem runs_evalLoop_step {allowLe : Bool} {hLe : allowLe = true → bo.AllowsOp .le}
    {regs regsMid regsFin : MCReg → K} {T TMid TFin : ℤ → MCAlpha ⊕ K}
    {h hMid hFin lo₁ hi₁ lo₂ hi₂ : ℤ} {t₁ t₂ : ℕ}
    {g : MCAlpha} (hTh : T h = .inl g) (hg : g ≠ .tok .formStart false)
    (hstep : (evalStep (K := K) (bo := bo) allowLe hLe).Runs regs T h regsMid TMid hMid
      lo₁ hi₁ t₁)
    (hrest : (evalLoop (K := K) (bo := bo) allowLe hLe).Runs regsMid TMid hMid regsFin TFin hFin
      lo₂ hi₂ t₂) :
    (evalLoop (K := K) (bo := bo) allowLe hLe).Runs regs T h regsFin TFin hFin
      (min (min h lo₁) lo₂) (max (max h hi₁) hi₂) (t₁ + t₂ + 1) := by
  rw [evalLoop_eq] at hrest ⊢
  exact FlowProg.runs_whileCell_step (K := K) (bo := bo) (Γ := MCAlpha) (blank := MCAlpha.blank)
    .rZero (fun x => !isSym (.tok .formStart false) x) (evalStep allowLe hLe)
    (by rw [hTh]; simp [hg]) hstep hrest

private theorem hdrBase_not_activeAnc {τ : RelVocab} {m : ℕ} {O : Set RelOp}
    {φ₀ : FOFormula τ O} {s₀ : List (ℕ × Fin m)} {π : KInterp τ (Fin m) K}
    (ctx : EvalCtx τ m O φ₀ s₀ π) {i : ℤ}
    (hi1 : ctx.formStartPos < i) (hi2 : i ≤ ctx.hdrEndPos) :
    isActiveAnc (ctx.hdrBase i) = false := by
  by_cases hE : i = ctx.hdrEndPos
  · rw [hE, ctx.hdrBase_hdrEnd]; rfl
  · set k := (i - (ctx.wSepPos + 1)).toNat
    have hk : k < ctx.toks.length := by
      dsimp only [EvalCtx.hdrEndPos_eq, EvalCtx.formStartPos_eq] at hi1 hi2 hE ⊢; omega
    rw [show i = ctx.wSepPos + 1 + (k : ℤ) by
          dsimp only [EvalCtx.formStartPos_eq] at hi1; omega,
        ctx.hdrBase_tok hk]
    rfl

private theorem hdrBase_ne_formStart_gt {τ : RelVocab} {m : ℕ} {O : Set RelOp}
    {φ₀ : FOFormula τ O} {s₀ : List (ℕ × Fin m)} {π : KInterp τ (Fin m) K}
    (ctx : EvalCtx τ m O φ₀ s₀ π) {i : ℤ}
    (hi1 : ctx.formStartPos < i) (hi2 : i ≤ ctx.hdrEndPos) :
    ctx.hdrBase i ≠ .tok .formStart false :=
  (ValidHdrOverlay.of_hdrBase ctx).no_formStart_gt hi1 hi2

end LoopHelpers

/-! ### Part 1: Continuation-Passing Structural Induction on `evalLoop` -/

section EvalLoopInduction

variable {K : Type u} [CommSemiring K] {bo : BranchOrder K}
variable {τ : RelVocab} {m : ℕ} {O : Set RelOp}
variable {φ₀ : FOFormula τ O} {s₀ : List (ℕ × Fin m)} {π : KInterp τ (Fin m) K}

/-- Continuation-passing specification for evaluating subformula `ψ` inside `evalLoop`. -/
private def SubformulaLoopSpec (hO : bo.AllowsSet O) (ctx : EvalCtx τ m O φ₀ s₀ π)
    (Q : (MCReg → K) → (ℤ → MCAlpha ⊕ K) → ℤ → Prop) (ψ : FOFormula τ O) : Prop :=
  ∀ {A : ℤ → MCAlpha} {stk : List K} {qs : List (ℕ × Fin m)} {T : ℤ → MCAlpha ⊕ K}
    (regs : MCReg → K) {pStart loC hiC : ℤ} {C : ℕ},
    EvalTapeAt ctx A stk qs T →
    ValidHdrOverlay ctx A →
    stk.length + ψ.size ≤ ctx.hdrEndPos.toNat + 2 →
    ctx.formStartPos < pStart →
    pStart + ((encodeFormula ψ).length : ℤ) ≤ ctx.hdrEndPos →
    (∀ i : ℤ, pStart ≤ i → i ≤ ctx.hdrEndPos → A i = ctx.hdrBase i) →
    (∀ i : ℤ, ctx.formStartPos < i → i ≤ ctx.hdrEndPos → isCur (A i) = false) →
    (∀ k : ℕ, (hk : k < (encodeFormula ψ).length) →
      ctx.hdrBase (pStart + (k : ℤ)) = .tok ((encodeFormula ψ)[k]'hk) false) →
    (∀ (regsMid : MCReg → K) (TMid : ℤ → MCAlpha ⊕ K),
      regsMid .rZero = regs .rZero → regsMid .rOne = regs .rOne →
      EvalTapeAt ctx (setCurAt A (pStart + ((encodeFormula ψ).length : ℤ)))
        (evalFOPartial bo π (s₀ ++ qs) ψ :: stk) qs TMid →
      ∃ (regsFin : MCReg → K) (TFin : ℤ → MCAlpha ⊕ K) (hFin : ℤ) (tC : ℕ),
        tC ≤ C ∧ Q regsFin TFin hFin ∧
        (evalLoop (K := K) (bo := bo) (allowLeOf O) (allowLeOf_spec hO)).Runs
          regsMid TMid (pStart + ((encodeFormula ψ).length : ℤ)) regsFin TFin hFin loC hiC tC) →
    ∃ (regsFin : MCReg → K) (TFin : ℤ → MCAlpha ⊕ K) (hFin : ℤ) (tTot : ℕ),
      tTot ≤ 25000 * (ctx.hdrEndPos.toNat + 1) *
        (ctx.hdrEndPos.toNat + ((rtEnvBody s₀ qs).length + envFrameBudget m ψ) + 1) *
        ψ.size * m ^ ψ.quantCount + C ∧
      Q regsFin TFin hFin ∧
      (evalLoop (K := K) (bo := bo) (allowLeOf O) (allowLeOf_spec hO)).Runs
        regs T pStart regsFin TFin hFin
        (min (evalStepLo (stk.length + ψ.size)) loC)
        (max (evalStepHi ctx ((rtEnvBody s₀ qs).length + envFrameBudget m ψ)) hiC) tTot

/-- Factored binary-node inductive step (`and`, `or`, `cmp`). -/
private theorem subformulaLoopSpec_bin (hO : bo.AllowsSet O) (ctx : EvalCtx τ m O φ₀ s₀ π)
    (Q : (MCReg → K) → (ℤ → MCAlpha ⊕ K) → ℤ → Prop)
    (op : BinOp) (hOpAllowed : op = .cmpLe ∨ op = .cmpNle → allowLeOf O = true)
    (ψ φ₁ φ₂ : FOFormula τ O)
    (hEnc : encodeFormula ψ = op.toHdrTok :: (encodeFormula φ₁ ++ encodeFormula φ₂))
    (hSize : ψ.size = φ₁.size + φ₂.size + 1)
    (hQuant : ψ.quantCount = φ₁.quantCount + φ₂.quantCount)
    (hBud : envFrameBudget m ψ = max (envFrameBudget m φ₁) (envFrameBudget m φ₂))
    (hVal : ∀ qs : List (ℕ × Fin m), evalFOPartial bo π (s₀ ++ qs) ψ =
      evalBinOp bo op (evalFOPartial bo π (s₀ ++ qs) φ₁) (evalFOPartial bo π (s₀ ++ qs) φ₂))
    (ih1 : SubformulaLoopSpec hO ctx Q φ₁) (ih2 : SubformulaLoopSpec hO ctx Q φ₂) :
    SubformulaLoopSpec hO ctx Q ψ := by
  have hBge3 := hdrEndPos_ge_three ctx
  have hLe := allowLeOf_spec hO
  set allowLe := allowLeOf O
  intro A stk qs T regs pStart loC hiC C hT hV hdB hp1 hp2 hUnm hNoCur hSeg hCont
  set B := ctx.hdrEndPos.toNat
  set L := (rtEnvBody s₀ qs).length
  set LMax := L + envFrameBudget m ψ
  set W := B + L + 1
  set WMax := B + LMax + 1
  set loψ := evalStepLo (stk.length + ψ.size)
  set hiψ := evalStepHi ctx LMax
  set pMid := pStart + 1 + ((encodeFormula φ₁).length : ℤ)
  set pEnd := pStart + ((encodeFormula ψ).length : ℤ)
  have hlenψ : (encodeFormula ψ).length =
      1 + (encodeFormula φ₁).length + (encodeFormula φ₂).length := by
    rw [hEnc]; simp; omega
  have hlen1Pos : 1 ≤ (encodeFormula φ₁).length :=
    le_trans (FOFormula.size_pos φ₁) (size_le_encodeFormula_length φ₁)
  have hlen2Pos : 1 ≤ (encodeFormula φ₂).length :=
    le_trans (FOFormula.size_pos φ₂) (size_le_encodeFormula_length φ₂)
  have hpEndEq : pEnd = pMid + ((encodeFormula φ₂).length : ℤ) := by
    simp [pEnd, pMid, hlenψ]; omega
  have hAStart : A pStart = .tok op.toHdrTok false := by
    rw [hUnm pStart (le_refl _) (by omega)]
    have h0 := hSeg 0 (by rw [hlenψ]; omega)
    simpa [hEnc] using h0
  have hSeg1 : ∀ k : ℕ, (hk : k < (encodeFormula φ₁).length) →
      ctx.hdrBase (pStart + 1 + (k : ℤ)) = .tok ((encodeFormula φ₁)[k]'hk) false := by
    intro k hk
    rw [show pStart + 1 + (k : ℤ) = pStart + ((k + 1 : ℕ) : ℤ) by omega,
      hSeg (k + 1) (by rw [hlenψ]; omega)]
    simp only [hEnc, List.getElem_cons_succ, List.getElem_append_left hk]
  have hSeg2 : ∀ k : ℕ, (hk : k < (encodeFormula φ₂).length) →
      ctx.hdrBase (pMid + (k : ℤ)) = .tok ((encodeFormula φ₂)[k]'hk) false := by
    intro k hk
    rw [show pMid + (k : ℤ) = pStart + ((1 + (encodeFormula φ₁).length + k : ℕ) : ℤ) by
        simp [pMid]; omega, hSeg _ (by rw [hlenψ]; omega)]
    simp only [hEnc, show 1 + (encodeFormula φ₁).length + k =
      ((encodeFormula φ₁).length + k) + 1 by omega, List.getElem_cons_succ,
      List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  obtain ⟨T1, hT1, hStep1⟩ := runs_evalStep_descendBin (K := K) (bo := bo) allowLe hLe regs op
    hT hp1 (by omega) hAStart
  set A1 := Function.update A pStart (.mBin false op)
  have hV1 : ValidHdrOverlay ctx A1 := hV.update_anc hp1 (by omega) rfl
  have hNoCur1 : ∀ i : ℤ, ctx.formStartPos < i → i ≤ ctx.hdrEndPos → isCur (A1 i) = false := by
    intro i hi1 hi2; dsimp only [A1]
    by_cases h1 : i = pStart
    · subst h1; rw [Function.update_self]; rfl
    · rw [Function.update_of_ne h1]; exact hNoCur i hi1 hi2
  set C2 := 25000 * (B + 1) * WMax * φ₂.size * m ^ φ₂.quantCount + (20 * W + 1) + C
  have hCont1 : ∀ (regs1 : MCReg → K) (T2 : ℤ → MCAlpha ⊕ K),
      regs1 .rZero = regs .rZero → regs1 .rOne = regs .rOne →
      EvalTapeAt ctx (setCurAt A1 pMid) (evalFOPartial bo π (s₀ ++ qs) φ₁ :: stk) qs T2 →
      ∃ (regsFin : MCReg → K) (TFin : ℤ → MCAlpha ⊕ K) (hFin : ℤ) (tC : ℕ),
        tC ≤ (20 * W + 1) + C2 ∧ Q regsFin TFin hFin ∧
        (evalLoop (K := K) (bo := bo) allowLe hLe).Runs regs1 T2 pMid regsFin TFin hFin
          (min loψ loC) (max hiψ hiC) tC := by
    intro regs1 T2 hr1_0 hr1_1 hT2
    obtain ⟨T3, tAsc1, htAsc1, hT3, hStepAsc1⟩ :=
      runs_evalStep_ascendBinFalse (K := K) (bo := bo) allowLe hLe regs1 op hT2 hV1 hp1
        (by simp [pMid]; omega) (by simp [pMid]; omega)
        (by dsimp only [A1]; rw [Function.update_self])
        (by dsimp only [A1]; rw [Function.update_of_ne (by simp [pMid]; omega)]
            exact hUnm pMid (by simp [pMid]; omega) (by simp [pMid]; omega))
        (fun i hi1 hi2 => by
          dsimp only [A1]; rw [Function.update_of_ne (by omega), hUnm i (by omega) (by omega)]
          exact hdrBase_not_activeAnc ctx (by omega) (by omega))
        (fun i hi1 hi2 => hNoCur1 i (by omega) (by omega))
    set A2 := Function.update A pStart (.mBin true op)
    have hA1Upd : Function.update A1 pStart (.mBin true op) = A2 := Function.update_idem ..
    rw [hA1Upd] at hT3
    have hV2 : ValidHdrOverlay ctx A2 := hV.update_anc hp1 (by omega) rfl
    have hNoCur2 : ∀ i : ℤ, ctx.formStartPos < i → i ≤ ctx.hdrEndPos → isCur (A2 i) = false := by
      intro i hi1 hi2; dsimp only [A2]
      by_cases h1 : i = pStart
      · subst h1; rw [Function.update_self]; rfl
      · rw [Function.update_of_ne h1]; exact hNoCur i hi1 hi2
    have hCont2 : ∀ (regs2 : MCReg → K) (T4 : ℤ → MCAlpha ⊕ K),
        regs2 .rZero = regs1 .rZero → regs2 .rOne = regs1 .rOne →
        EvalTapeAt ctx (setCurAt A2 pEnd)
          (evalFOPartial bo π (s₀ ++ qs) φ₂ :: evalFOPartial bo π (s₀ ++ qs) φ₁ :: stk) qs T4 →
        ∃ (regsFin : MCReg → K) (TFin : ℤ → MCAlpha ⊕ K) (hFin : ℤ) (tC2 : ℕ),
          tC2 ≤ (20 * W + 1) + C ∧ Q regsFin TFin hFin ∧
          (evalLoop (K := K) (bo := bo) allowLe hLe).Runs regs2 T4 pEnd regsFin TFin hFin
            (min loψ loC) (max hiψ hiC) tC2 := by
      intro regs2 T4 hr2_0 hr2_1 hT4
      obtain ⟨regs3, T5, tAsc2, hr3_0, hr3_1, htAsc2, hT5, hStepAsc2⟩ :=
        runs_evalStep_ascendBinTrue (K := K) (bo := bo) allowLe hLe regs2 op hOpAllowed hT4 hV2
          (by rw [hSize] at hdB; have := FOFormula.size_pos φ₁;
              have := FOFormula.size_pos φ₂; simp only [List.length_cons]; omega)
          hp1 (by omega) hp2
          (by dsimp only [A2]; rw [Function.update_self])
          (by rw [← hUnm pStart (le_refl _) (by omega), hAStart])
          (by dsimp only [A2]; rw [Function.update_of_ne (by omega)]
              exact hUnm pEnd (by omega) hp2)
          (fun i hi1 hi2 => by
            dsimp only [A2]; rw [Function.update_of_ne (by omega), hUnm i (by omega) (by omega)]
            exact hdrBase_not_activeAnc ctx (by omega) (by omega))
          (fun i hi1 hi2 => hNoCur2 i hi1 (by omega))
      have hA2Rest : Function.update A2 pStart (.tok op.toHdrTok false) = A := by
        funext i; dsimp only [A2]
        by_cases h1 : i = pStart
        · subst h1; rw [Function.update_self, hAStart]
        · rw [Function.update_of_ne h1, Function.update_of_ne h1]
      rw [hA2Rest, ← hVal qs] at hT5
      obtain ⟨regsFin, TFin, hFin, tCF, htCF, hQ, hrunCF⟩ :=
        hCont regs3 T5 (hr3_0.trans (hr2_0.trans hr1_0)) (hr3_1.trans (hr2_1.trans hr1_1)) hT5
      have hT4End : T4 pEnd = .inl (setCurAt A2 pEnd pEnd) :=
        hT4.hdr_eq (by dsimp only [EvalCtx.formStartPos_eq] at hp1; omega) hp2
      have hneF4 : setCurAt A2 pEnd pEnd ≠ .tok .formStart false := by
        intro hc
        have hcur := setCurAt_self_isCur (ctx := ctx) (A := A2) (by omega) hp2
          (by dsimp only [A2]; rw [Function.update_of_ne (by omega)]
              exact hUnm pEnd (by omega) hp2)
        rw [hc] at hcur; simp at hcur
      have hrun2 := (runs_evalLoop_step hT4End hneF4 hStepAsc2 hrunCF).mono_band
        (lo' := min loψ loC) (hi' := max hiψ hiC)
        (by
          have h1 : loψ ≤ evalStepLo (stk.length + 1 + 1) := by
            have := FOFormula.size_pos φ₁; have := FOFormula.size_pos φ₂
            dsimp only [loψ, evalStepLo_eq]; rw [hSize]; omega
          have h2 : loψ ≤ pEnd := by
            have := ctx.piStartPos_ge_one
            dsimp only [loψ, evalStepLo_eq, EvalCtx.formStartPos_eq,
              EvalCtx.wSepPos_eq] at hp1 ⊢; omega
          simp only [List.length_cons] at *; omega)
        (by
          have h1 : evalStepHi ctx L ≤ hiψ := by dsimp only [hiψ, LMax, evalStepHi_eq]; omega
          have h2 : pEnd ≤ hiψ := by dsimp only [hiψ, evalStepHi_eq]; omega
          dsimp only [L] at h1; omega)
      exact ⟨regsFin, TFin, hFin, tAsc2 + tCF + 1, by omega, hQ, hrun2⟩
    obtain ⟨regsFin, TFin, hFin, t2, ht2, hQ, hrun2⟩ :=
      ih2 regs1 hT3 hV2
        (by rw [hSize] at hdB; have := FOFormula.size_pos φ₁; simp only [List.length_cons]; omega)
        (by simp [pMid]; omega) (by rw [← hpEndEq]; exact hp2)
        (fun i hi1 hi2 => by
          dsimp only [A2]; rw [Function.update_of_ne (by simp [pMid] at hi1; omega)]
          exact hUnm i (by simp [pMid] at hi1; omega) hi2)
        hNoCur2 hSeg2 (by simpa [hpEndEq] using hCont2)
    have hT2Mid : T2 pMid = .inl (setCurAt A1 pMid pMid) :=
      hT2.hdr_eq (by dsimp only [EvalCtx.formStartPos_eq] at hp1; simp [pMid]; omega)
        (by simp [pMid]; omega)
    have hneF2 : setCurAt A1 pMid pMid ≠ .tok .formStart false := by
      intro hc
      have hcur := setCurAt_self_isCur (ctx := ctx) (A := A1) (p := pMid) (by simp [pMid]; omega)
        (by simp [pMid]; omega)
        (by dsimp only [A1]; rw [Function.update_of_ne (by simp [pMid]; omega)]
            exact hUnm pMid (by simp [pMid]; omega) (by simp [pMid]; omega))
      rw [hc] at hcur; simp at hcur
    have hrunAsc1 := (runs_evalLoop_step hT2Mid hneF2 hStepAsc1 hrun2).mono_band
      (lo' := min loψ loC) (hi' := max hiψ hiC)
      (by
        have h1 : loψ ≤ evalStepLo (stk.length + 1 + φ₂.size) := by
          have := FOFormula.size_pos φ₁; dsimp only [loψ, evalStepLo_eq]; rw [hSize]; omega
        have h2 : loψ ≤ evalStepLo (stk.length + 1) := by
          have := FOFormula.size_pos φ₁; have := FOFormula.size_pos φ₂
          dsimp only [loψ, evalStepLo_eq]; rw [hSize]; omega
        have h3 : loψ ≤ pMid := by
          have := ctx.piStartPos_ge_one
          dsimp only [loψ, evalStepLo_eq, EvalCtx.formStartPos_eq, EvalCtx.wSepPos_eq,
            pMid] at hp1 ⊢; omega
        simp only [List.length_cons] at *; omega)
      (by
        have h1 : evalStepHi ctx (L + envFrameBudget m φ₂) ≤ hiψ := by
          dsimp only [hiψ, LMax, evalStepHi_eq]; rw [hBud]; omega
        have h2 : evalStepHi ctx L ≤ hiψ := by dsimp only [hiψ, LMax, evalStepHi_eq]; omega
        have h3 : pMid ≤ hiψ := by dsimp only [hiψ, evalStepHi_eq, pMid]; omega
        dsimp only [L] at h1 h2; omega)
    have hW2le : B + (L + envFrameBudget m φ₂) + 1 ≤ WMax := by
      dsimp only [WMax, LMax]; rw [hBud]; omega
    have ht2' : t2 ≤ C2 := by
      have hmul := Nat.mul_le_mul_right (φ₂.size * m ^ φ₂.quantCount)
        (Nat.mul_le_mul_left (25000 * (B + 1)) hW2le)
      have hre : 25000 * (B + 1) * (B + (L + envFrameBudget m φ₂) + 1) * φ₂.size *
          m ^ φ₂.quantCount ≤ 25000 * (B + 1) * WMax * φ₂.size * m ^ φ₂.quantCount := by
        simpa [mul_assoc] using hmul
      dsimp only [C2, B, L] at hre ⊢; omega
    exact ⟨regsFin, TFin, hFin, tAsc1 + t2 + 1, by omega, hQ, hrunAsc1⟩
  obtain ⟨regsFin, TFin, hFin, t1, ht1, hQ, hrun1⟩ :=
    ih1 regs hT1 hV1 (by rw [hSize] at hdB; omega) (by omega)
      (by dsimp only [pMid] at hpEndEq; omega)
      (fun i hi1 hi2 => by
        dsimp only [A1]; rw [Function.update_of_ne (by omega)]
        exact hUnm i (by omega) hi2)
      hNoCur1 hSeg1 hCont1
  have hTh : T pStart = .inl (A pStart) :=
    hT.hdr_eq (by dsimp only [EvalCtx.formStartPos_eq] at hp1; omega) (by omega)
  have hneF : A pStart ≠ .tok .formStart false := by
    rw [hAStart]; cases op <;> simp
  have hrunTot := (runs_evalLoop_step hTh hneF hStep1 hrun1).mono_band
    (lo' := min loψ loC) (hi' := max hiψ hiC)
    (by
      have h1 : loψ ≤ evalStepLo (stk.length + φ₁.size) := by
        dsimp only [loψ, evalStepLo_eq]; rw [hSize]; omega
      have h2 : loψ ≤ evalStepLo stk.length := by
        dsimp only [loψ, evalStepLo_eq]; rw [hSize]; omega
      have h3 : loψ ≤ pStart := by
        have := ctx.piStartPos_ge_one
        dsimp only [loψ, evalStepLo_eq, EvalCtx.formStartPos_eq, EvalCtx.wSepPos_eq] at hp1 ⊢; omega
      omega)
    (by
      have h1 : evalStepHi ctx (L + envFrameBudget m φ₁) ≤ hiψ := by
        dsimp only [hiψ, LMax, evalStepHi_eq]; rw [hBud]; omega
      have h2 : evalStepHi ctx L ≤ hiψ := by dsimp only [hiψ, LMax, evalStepHi_eq]; omega
      have h3 : pStart ≤ hiψ := by dsimp only [hiψ, evalStepHi_eq]; omega
      dsimp only [L] at h1 h2; omega)
  refine ⟨regsFin, TFin, hFin, 3 + t1 + 1, ?_, hQ, hrunTot⟩
  set U := 25000 * (B + 1) * WMax
  have hW1le : B + (L + envFrameBudget m φ₁) + 1 ≤ WMax := by
    dsimp only [WMax, LMax]; rw [hBud]; omega
  have hU1 : 25000 * (B + 1) * (B + (L + envFrameBudget m φ₁) + 1) * φ₁.size *
      m ^ φ₁.quantCount ≤ U * φ₁.size * m ^ (φ₁.quantCount + φ₂.quantCount) :=
    Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hW1le))
      (Nat.pow_le_pow_right ctx.hm (Nat.le_add_right _ _))
  have hU2 : U * φ₂.size * m ^ φ₂.quantCount ≤ U * φ₂.size * m ^ (φ₁.quantCount + φ₂.quantCount) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ctx.hm (Nat.le_add_left _ _))
  have hOver : 40 * W + 6 ≤ U * m ^ (φ₁.quantCount + φ₂.quantCount) := by
    have hpow1 : 1 ≤ m ^ (φ₁.quantCount + φ₂.quantCount) := Nat.one_le_pow _ _ ctx.hm
    have hWle : W ≤ WMax := by dsimp only [W, WMax, LMax]; omega
    have h40 : 40 * W + 6 ≤ U := by
      have hmul : 46 * WMax ≤ U := by
        dsimp only [U]
        calc 46 * WMax = 46 * 1 * WMax := by ring
          _ ≤ 25000 * (B + 1) * WMax := Nat.mul_le_mul_right WMax (by omega)
      omega
    calc 40 * W + 6 ≤ U := h40
      _ = U * 1 := (mul_one U).symm
      _ ≤ U * m ^ (φ₁.quantCount + φ₂.quantCount) := Nat.mul_le_mul_left U hpow1
  have hAlg : U * (φ₁.size + φ₂.size + 1) * m ^ (φ₁.quantCount + φ₂.quantCount) =
      U * φ₁.size * m ^ (φ₁.quantCount + φ₂.quantCount) +
      U * φ₂.size * m ^ (φ₁.quantCount + φ₂.quantCount) +
      U * m ^ (φ₁.quantCount + φ₂.quantCount) := by ring
  rw [hSize, hQuant]
  dsimp only [C2, U, B, L, WMax, LMax] at ht1 hU1 hU2 hOver hAlg ⊢
  clear hStep1 hrun1 hrunTot
  omega

/-- Factored quantifier-node inductive step (`exists_` and `forall_`). -/
private theorem subformulaLoopSpec_quant (hO : bo.AllowsSet O) (ctx : EvalCtx τ m O φ₀ s₀ π)
    (Q : (MCReg → K) → (ℤ → MCAlpha ⊕ K) → ℤ → Prop)
    (isForall : Bool) (x : ℕ) (φ : FOFormula τ O)
    (ih : SubformulaLoopSpec hO ctx Q φ) :
    SubformulaLoopSpec hO ctx Q
      (if isForall then FOFormula.forall_ x φ else .exists_ x φ) := by
  have hBge3 := hdrEndPos_ge_three ctx
  have hLe := allowLeOf_spec hO
  set allowLe := allowLeOf O
  set ψ : FOFormula τ O := if isForall then .forall_ x φ else .exists_ x φ
  have hEnc : encodeFormula ψ =
      (if isForall then HdrTok.tForall else .tExists) ::
        (encodeUnary x ++ .tBody :: encodeFormula φ) := by
    cases isForall <;> rfl
  have hSize : ψ.size = φ.size + 1 := by cases isForall <;> (simp [ψ]; omega)
  have hQuant : ψ.quantCount = φ.quantCount + 1 := by cases isForall <;> (simp [ψ]; omega)
  have hBud : envFrameBudget m ψ = (x + m + 2) + envFrameBudget m φ := by
    cases isForall <;> rfl
  intro A stk qs T regs pStart loC hiC C hT hV hdB hp1 hp2 hUnm hNoCur hSeg hCont
  set B := ctx.hdrEndPos.toNat
  set L := (rtEnvBody s₀ qs).length
  set L' := L + (x + m + 2)
  set LMax := L + envFrameBudget m ψ
  set WMax := B + LMax + 1
  set U := 25000 * (B + 1) * WMax
  set loψ := evalStepLo (stk.length + ψ.size)
  set hiψ := evalStepHi ctx LMax
  set pBody := pStart + 1 + (x : ℤ) + 1
  set pEnd := pStart + ((encodeFormula ψ).length : ℤ)
  have hlenQ : (encodeFormula ψ).length = 1 + x + 1 + (encodeFormula φ).length := by
    rw [hEnc]; simp; omega
  have hlenBodyPos : 1 ≤ (encodeFormula φ).length :=
    le_trans (FOFormula.size_pos φ) (size_le_encodeFormula_length φ)
  have hpEndEq : pEnd = pBody + ((encodeFormula φ).length : ℤ) := by
    simp [pEnd, pBody, hlenQ]; omega
  have hLMaxEq : LMax = L' + envFrameBudget m φ := by
    dsimp only [LMax, L']; rw [hBud]; omega
  have hAStart : A pStart = .tok (if isForall then .tForall else .tExists) false := by
    rw [hUnm pStart (le_refl _) (by omega)]
    have h0 := hSeg 0 (by rw [hlenQ]; omega)
    simpa [hEnc] using h0
  have hxU : ∀ k : ℕ, k < x → A (pStart + 1 + (k : ℤ)) = .tok .uOne false := by
    intro k hk
    rw [hUnm _ (by omega) (by omega),
      show pStart + 1 + (k : ℤ) = pStart + ((k + 1 : ℕ) : ℤ) by omega,
      hSeg (k + 1) (by rw [hlenQ]; omega)]
    simp only [hEnc, List.getElem_cons_succ]
    rw [List.getElem_append_left (by simp [hk])]
    simp [encodeUnary_eq_replicate]
  have hBodyTok : A (pStart + 1 + (x : ℤ)) = .tok .tBody false := by
    rw [hUnm _ (by omega) (by omega),
      show pStart + 1 + (x : ℤ) = pStart + ((x + 1 : ℕ) : ℤ) by omega,
      hSeg (x + 1) (by rw [hlenQ]; omega)]
    simp only [hEnc, List.getElem_cons_succ]
    rw [List.getElem_append_right (by simp)]
    simp
  have hSegBody : ∀ k : ℕ, (hk : k < (encodeFormula φ).length) →
      ctx.hdrBase (pBody + (k : ℤ)) = .tok ((encodeFormula φ)[k]'hk) false := by
    intro k hk
    rw [show pBody + (k : ℤ) = pStart + ((1 + x + 1 + k : ℕ) : ℤ) by simp [pBody]; omega,
      hSeg _ (by rw [hlenQ]; omega)]
    simp only [hEnc, show 1 + x + 1 + k = (x + 1 + k) + 1 by omega, List.getElem_cons_succ]
    rw [List.getElem_append_right (by simp; omega)]
    simp only [encodeUnary_length, show x + 1 + k - x = k + 1 by omega, List.getElem_cons_succ]
  obtain ⟨T1, tDesc, htDesc, hT1, hStepDesc⟩ :=
    runs_evalStep_descendQuant (K := K) (bo := bo) allowLe hLe regs isForall hT hV
      (by rw [hSize] at hdB; omega) hp1 (by simp [pBody] at hpEndEq ⊢; omega)
      hUnm hAStart hxU hBodyTok
  set qMark : MCAlpha := .sym (if isForall then .mQuantAll else .mQuantEx)
  set A1 := Function.update A pStart qMark
  have hV1 : ValidHdrOverlay ctx A1 :=
    hV.update_anc hp1 (by omega) (by cases isForall <;> rfl)
  have hNoCur1 : ∀ i : ℤ, ctx.formStartPos < i → i ≤ ctx.hdrEndPos → isCur (A1 i) = false := by
    intro i hi1 hi2; dsimp only [A1]
    by_cases h1 : i = pStart
    · subst h1; rw [Function.update_self]; cases isForall <;> rfl
    · rw [Function.update_of_ne h1]; exact hNoCur i hi1 hi2
  have hNoAnc1 : ∀ i : ℤ, pStart < i → i ≤ ctx.hdrEndPos → isActiveAnc (A1 i) = false := by
    intro i hi1 hi2; dsimp only [A1]
    rw [Function.update_of_ne (by omega), hUnm i (by omega) hi2]
    exact hdrBase_not_activeAnc ctx (by omega) hi2
  set fVal : Fin m → K := fun a => evalFOPartial bo π (s₀ ++ (qs ++ [(x, a)])) φ
  have hLoopIter : ∀ r : ℕ, r < m →
      ∀ (regsI : MCReg → K) (TI : ℤ → MCAlpha ⊕ K),
        regsI .rZero = regs .rZero → regsI .rOne = regs .rOne →
        EvalTapeAt ctx A1 (qAccRange isForall fVal (m - 1 - r) :: stk)
          (qs ++ [(x, ⟨m - 1 - r, by have := ctx.hm; omega⟩)]) TI →
        ∃ (regsFin : MCReg → K) (TFin : ℤ → MCAlpha ⊕ K) (hFin : ℤ) (tI : ℕ),
          tI ≤ (r + 1) * (U * φ.size * m ^ φ.quantCount + 20 * WMax + 1) + C ∧
          Q regsFin TFin hFin ∧
          (evalLoop (K := K) (bo := bo) allowLe hLe).Runs regsI TI pBody regsFin TFin hFin
            (min loψ loC) (max hiψ hiC) tI := by
    intro r
    induction r with
    | zero =>
      intro hr0 regsI TI hrI0 hrI1 hTI
      set aLast : Fin m := ⟨m - 1 - 0, by omega⟩
      have hLcur : (rtEnvBody s₀ (qs ++ [(x, aLast)])).length = L' := by
        rw [rtEnvBody_snoc, List.length_append, rtQuantFrame_length]
      have hContLast : ∀ (regsM : MCReg → K) (TM : ℤ → MCAlpha ⊕ K),
          regsM .rZero = regsI .rZero → regsM .rOne = regsI .rOne →
          EvalTapeAt ctx (setCurAt A1 pEnd)
            (fVal aLast :: qAccRange isForall fVal aLast.val :: stk) (qs ++ [(x, aLast)]) TM →
          ∃ (regsFin : MCReg → K) (TFin : ℤ → MCAlpha ⊕ K) (hFin : ℤ) (tCL : ℕ),
            tCL ≤ 20 * WMax + 1 + C ∧ Q regsFin TFin hFin ∧
            (evalLoop (K := K) (bo := bo) allowLe hLe).Runs regsM TM pEnd regsFin TFin hFin
              (min loψ loC) (max hiψ hiC) tCL := by
        intro regsM TM hrM0 hrM1 hTM
        have hAsc := runs_evalStep_ascendQuant (K := K) (bo := bo) allowLe hLe regsM isForall
          hTM hV1
          (by rw [hSize] at hdB; have := FOFormula.size_pos φ; simp only [List.length_cons]; omega)
          hp1 (by simp [pBody] at hpEndEq ⊢; omega) hp2
          (by dsimp only [A1, qMark]; rw [Function.update_self])
          (by rw [← hUnm pStart (le_refl _) (by omega), hAStart])
          (fun k hk => by dsimp only [A1]; rw [Function.update_of_ne (by omega)]; exact hxU k hk)
          (by dsimp only [A1]; rw [Function.update_of_ne (by omega)]; exact hBodyTok)
          (by dsimp only [A1]; rw [Function.update_of_ne (by omega)]
              exact hUnm pEnd (by omega) hp2)
          hNoAnc1 hNoCur1
        have hnotLt : ¬ (aLast.val + 1 < m) := by dsimp only [aLast]; omega
        simp only [hnotLt, ↓reduceDIte] at hAsc
        obtain ⟨regsN, TN, tAsc, hrN0, hrN1, htAsc, hTN, hStepAsc⟩ := hAsc
        have hA1Rest : Function.update A1 pStart
            (.tok (if isForall then .tForall else .tExists) false) = A := by
          funext i; dsimp only [A1]
          by_cases h1 : i = pStart
          · subst h1; rw [Function.update_self, hAStart]
          · rw [Function.update_of_ne h1, Function.update_of_ne h1]
        have hAccEq : (if isForall then qAccRange isForall fVal aLast.val * fVal aLast
              else qAccRange isForall fVal aLast.val + fVal aLast) =
            evalFOPartial bo π (s₀ ++ qs) ψ := by
          rw [← qAccRange_succ isForall fVal aLast,
            show aLast.val + 1 = m by dsimp only [aLast]; omega, qAccRange_full]
          cases isForall with
          | false =>
            simp only [ψ, Bool.false_eq_true, ↓reduceIte, evalFOPartial_exists_eq]
            refine Finset.sum_congr rfl fun a _ => ?_
            simp [fVal, List.append_assoc]
          | true =>
            simp only [ψ, ↓reduceIte, evalFOPartial_forall_eq]
            refine Finset.prod_congr rfl fun a _ => ?_
            simp [fVal, List.append_assoc]
        rw [hA1Rest, hAccEq] at hTN
        obtain ⟨regsFin, TFin, hFin, tCF, htCF, hQ, hrunCF⟩ :=
          hCont regsN TN (hrN0.trans (hrM0.trans hrI0)) (hrN1.trans (hrM1.trans hrI1)) hTN
        have hTMEnd : TM pEnd = .inl (setCurAt A1 pEnd pEnd) :=
          hTM.hdr_eq (by dsimp only [EvalCtx.formStartPos_eq] at hp1; omega) hp2
        have hneFM : setCurAt A1 pEnd pEnd ≠ .tok .formStart false := by
          intro hc
          have hcur := setCurAt_self_isCur (ctx := ctx) (A := A1) (by omega) hp2
            (by dsimp only [A1]; rw [Function.update_of_ne (by omega)]
                exact hUnm pEnd (by omega) hp2)
          rw [hc] at hcur; simp at hcur
        have hrunA := (runs_evalLoop_step hTMEnd hneFM hStepAsc hrunCF).mono_band
          (lo' := min loψ loC) (hi' := max hiψ hiC)
          (by
            have h1 : loψ ≤ evalStepLo (stk.length + 1 + 1) := by
              have := FOFormula.size_pos φ; dsimp only [loψ, evalStepLo_eq]; rw [hSize]; omega
            have h2 : loψ ≤ pEnd := by
              have := ctx.piStartPos_ge_one
              dsimp only [loψ, evalStepLo_eq, EvalCtx.formStartPos_eq,
                EvalCtx.wSepPos_eq] at hp1 ⊢; omega
            simp only [List.length_cons] at *; omega)
          (by
            have h1 : evalStepHi ctx (rtEnvBody s₀ (qs ++ [(x, aLast)])).length ≤ hiψ := by
              rw [hLcur]; dsimp only [hiψ, evalStepHi_eq]; omega
            have h2 : pEnd ≤ hiψ := by dsimp only [hiψ, evalStepHi_eq]; omega
            omega)
        have hWcur : B + (rtEnvBody s₀ (qs ++ [(x, aLast)])).length + 1 ≤ WMax := by
          rw [hLcur]; dsimp only [WMax]; omega
        exact ⟨regsFin, TFin, hFin, tAsc + tCF + 1, by omega, hQ, hrunA⟩
      obtain ⟨regsFin, TFin, hFin, tBody, htBody, hQ, hrunBody⟩ :=
        ih regsI hTI hV1 (by rw [hSize] at hdB; simp only [List.length_cons]; omega)
          (by simp [pBody]; omega) (by rw [← hpEndEq]; exact hp2)
          (fun i hi1 hi2 => by
            dsimp only [A1]; rw [Function.update_of_ne (by simp [pBody] at hi1; omega)]
            exact hUnm i (by simp [pBody] at hi1; omega) hi2)
          hNoCur1 hSegBody (by simpa [hpEndEq, fVal, aLast] using hContLast)
      have hrunBody' := hrunBody.mono_band (lo' := min loψ loC) (hi' := max hiψ hiC)
        (by
          have h1 : loψ ≤ evalStepLo (stk.length + 1 + φ.size) := by
            dsimp only [loψ, evalStepLo_eq]; rw [hSize]; omega
          simp only [List.length_cons] at *; omega)
        (by
          have h1 : evalStepHi ctx ((rtEnvBody s₀ (qs ++ [(x, aLast)])).length +
              envFrameBudget m φ) ≤ hiψ := by
            rw [hLcur, ← hLMaxEq]
          omega)
      have htBody' : tBody ≤ 1 * (U * φ.size * m ^ φ.quantCount + 20 * WMax + 1) + C := by
        rw [hLcur, ← hLMaxEq] at htBody
        dsimp only [U, B, WMax] at htBody ⊢; omega
      exact ⟨regsFin, TFin, hFin, tBody, htBody', hQ, hrunBody'⟩
    | succ r ihR =>
      intro hrS regsI TI hrI0 hrI1 hTI
      set aCur : Fin m := ⟨m - 1 - (r + 1), by omega⟩
      have hLcur : (rtEnvBody s₀ (qs ++ [(x, aCur)])).length = L' := by
        rw [rtEnvBody_snoc, List.length_append, rtQuantFrame_length]
      have hltNext : aCur.val + 1 < m := by dsimp only [aCur]; omega
      have haNextEq : (⟨aCur.val + 1, hltNext⟩ : Fin m) = ⟨m - 1 - r, by omega⟩ := by
        ext; dsimp only [aCur]; omega
      have hContStep : ∀ (regsM : MCReg → K) (TM : ℤ → MCAlpha ⊕ K),
          regsM .rZero = regsI .rZero → regsM .rOne = regsI .rOne →
          EvalTapeAt ctx (setCurAt A1 pEnd)
            (fVal aCur :: qAccRange isForall fVal aCur.val :: stk) (qs ++ [(x, aCur)]) TM →
          ∃ (regsFin : MCReg → K) (TFin : ℤ → MCAlpha ⊕ K) (hFin : ℤ) (tCS : ℕ),
            tCS ≤ (20 * WMax + 1) +
              ((r + 1) * (U * φ.size * m ^ φ.quantCount + 20 * WMax + 1) + C) ∧
            Q regsFin TFin hFin ∧
            (evalLoop (K := K) (bo := bo) allowLe hLe).Runs regsM TM pEnd regsFin TFin hFin
              (min loψ loC) (max hiψ hiC) tCS := by
        intro regsM TM hrM0 hrM1 hTM
        have hAsc := runs_evalStep_ascendQuant (K := K) (bo := bo) allowLe hLe regsM isForall
          hTM hV1
          (by rw [hSize] at hdB; have := FOFormula.size_pos φ; simp only [List.length_cons]; omega)
          hp1 (by simp [pBody] at hpEndEq ⊢; omega) hp2
          (by dsimp only [A1, qMark]; rw [Function.update_self])
          (by rw [← hUnm pStart (le_refl _) (by omega), hAStart])
          (fun k hk => by dsimp only [A1]; rw [Function.update_of_ne (by omega)]; exact hxU k hk)
          (by dsimp only [A1]; rw [Function.update_of_ne (by omega)]; exact hBodyTok)
          (by dsimp only [A1]; rw [Function.update_of_ne (by omega)]
              exact hUnm pEnd (by omega) hp2)
          hNoAnc1 hNoCur1
        simp only [hltNext, ↓reduceDIte] at hAsc
        obtain ⟨regsN, TN, tAsc, hrN0, hrN1, htAsc, hTN, hStepAsc⟩ := hAsc
        rw [← qAccRange_succ isForall fVal aCur, haNextEq] at hTN
        obtain ⟨regsFin, TFin, hFin, tNext, htNext, hQ, hrunNext⟩ :=
          ihR (by omega) regsN TN (hrN0.trans (hrM0.trans hrI0)) (hrN1.trans (hrM1.trans hrI1))
            (by simpa [show aCur.val + 1 = m - 1 - r by dsimp only [aCur]; omega] using hTN)
        have hTMEnd : TM pEnd = .inl (setCurAt A1 pEnd pEnd) :=
          hTM.hdr_eq (by dsimp only [EvalCtx.formStartPos_eq] at hp1; omega) hp2
        have hneFM : setCurAt A1 pEnd pEnd ≠ .tok .formStart false := by
          intro hc
          have hcur := setCurAt_self_isCur (ctx := ctx) (A := A1) (by omega) hp2
            (by dsimp only [A1]; rw [Function.update_of_ne (by omega)]
                exact hUnm pEnd (by omega) hp2)
          rw [hc] at hcur; simp at hcur
        have hrunA := (runs_evalLoop_step hTMEnd hneFM hStepAsc hrunNext).mono_band
          (lo' := min loψ loC) (hi' := max hiψ hiC)
          (by
            have h1 : loψ ≤ evalStepLo (stk.length + 1 + 1) := by
              have := FOFormula.size_pos φ; dsimp only [loψ, evalStepLo_eq]; rw [hSize]; omega
            have h2 : loψ ≤ pEnd := by
              have := ctx.piStartPos_ge_one
              dsimp only [loψ, evalStepLo_eq, EvalCtx.formStartPos_eq,
                EvalCtx.wSepPos_eq] at hp1 ⊢; omega
            simp only [List.length_cons] at *; omega)
          (by
            have h1 : evalStepHi ctx (rtEnvBody s₀ (qs ++ [(x, aCur)])).length ≤ hiψ := by
              rw [hLcur]; dsimp only [hiψ, evalStepHi_eq]; omega
            have h2 : pEnd ≤ hiψ := by dsimp only [hiψ, evalStepHi_eq]; omega
            omega)
        have hWcur : B + (rtEnvBody s₀ (qs ++ [(x, aCur)])).length + 1 ≤ WMax := by
          rw [hLcur]; dsimp only [WMax]; omega
        exact ⟨regsFin, TFin, hFin, tAsc + tNext + 1, by omega, hQ, hrunA⟩
      obtain ⟨regsFin, TFin, hFin, tBody, htBody, hQ, hrunBody⟩ :=
        ih regsI hTI hV1 (by rw [hSize] at hdB; simp only [List.length_cons]; omega)
          (by simp [pBody]; omega) (by rw [← hpEndEq]; exact hp2)
          (fun i hi1 hi2 => by
            dsimp only [A1]; rw [Function.update_of_ne (by simp [pBody] at hi1; omega)]
            exact hUnm i (by simp [pBody] at hi1; omega) hi2)
          hNoCur1 hSegBody (by simpa [hpEndEq, fVal] using hContStep)
      have hrunBody' := hrunBody.mono_band (lo' := min loψ loC) (hi' := max hiψ hiC)
        (by
          have h1 : loψ ≤ evalStepLo (stk.length + 1 + φ.size) := by
            dsimp only [loψ, evalStepLo_eq]; rw [hSize]; omega
          simp only [List.length_cons] at *; omega)
        (by
          have h1 : evalStepHi ctx ((rtEnvBody s₀ (qs ++ [(x, aCur)])).length +
              envFrameBudget m φ) ≤ hiψ := by
            rw [hLcur, ← hLMaxEq]
          omega)
      have htBody' : tBody ≤
          (r + 1 + 1) * (U * φ.size * m ^ φ.quantCount + 20 * WMax + 1) + C := by
        rw [hLcur, ← hLMaxEq] at htBody
        have hmul : (r + 1 + 1) * (U * φ.size * m ^ φ.quantCount + 20 * WMax + 1) =
            U * φ.size * m ^ φ.quantCount + (20 * WMax + 1) +
            (r + 1) * (U * φ.size * m ^ φ.quantCount + 20 * WMax + 1) := by ring
        dsimp only [U, B, WMax] at htBody hmul ⊢; omega
      exact ⟨regsFin, TFin, hFin, tBody, htBody', hQ, hrunBody'⟩
  have ha0Eq : (⟨m - 1 - (m - 1), by have := ctx.hm; omega⟩ : Fin m) = ⟨0, ctx.hm⟩ := by
    apply Fin.ext; dsimp only; omega
  obtain ⟨regsFin, TFin, hFin, tLoop, htLoop, hQ, hrunLoop⟩ :=
    hLoopIter (m - 1) (by have := ctx.hm; omega) regs T1 rfl rfl
      (by rw [ha0Eq, Nat.sub_self, qAccRange_zero]; exact hT1)
  have hTh : T pStart = .inl (A pStart) :=
    hT.hdr_eq (by dsimp only [EvalCtx.formStartPos_eq] at hp1; omega) (by omega)
  have hneF : A pStart ≠ .tok .formStart false := by
    rw [hAStart]; cases isForall <;> simp
  have hL1Eq : (rtEnvBody s₀ (qs ++ [(x, ⟨0, ctx.hm⟩)])).length = L' := by
    rw [rtEnvBody_snoc, List.length_append, rtQuantFrame_length]
  have hrunTot := (runs_evalLoop_step hTh hneF hStepDesc hrunLoop).mono_band
    (lo' := min loψ loC) (hi' := max hiψ hiC)
    (by
      have h1 : loψ ≤ evalStepLo stk.length := by
        dsimp only [loψ, evalStepLo_eq]; rw [hSize]; omega
      have h2 : loψ ≤ pStart := by
        have := ctx.piStartPos_ge_one
        dsimp only [loψ, evalStepLo_eq, EvalCtx.formStartPos_eq, EvalCtx.wSepPos_eq] at hp1 ⊢; omega
      omega)
    (by
      have h1 : evalStepHi ctx (rtEnvBody s₀ (qs ++ [(x, ⟨0, ctx.hm⟩)])).length ≤ hiψ := by
        rw [hL1Eq]; dsimp only [hiψ, evalStepHi_eq]; omega
      have h2 : pStart ≤ hiψ := by dsimp only [hiψ, evalStepHi_eq]; omega
      omega)
  refine ⟨regsFin, TFin, hFin, tDesc + tLoop + 1, ?_, hQ, hrunTot⟩
  have hmSub : m - 1 + 1 = m := by have := ctx.hm; omega
  rw [hmSub] at htLoop
  have hW1le : B + (rtEnvBody s₀ (qs ++ [(x, ⟨0, ctx.hm⟩)])).length + 1 ≤ WMax := by
    rw [hL1Eq]; dsimp only [WMax]; omega
  have htDesc' : tDesc ≤ 200 * (B + 1) * WMax :=
    htDesc.trans (Nat.mul_le_mul_left _ hW1le)
  have hOver : 200 * (B + 1) * WMax + 1 + m * (20 * WMax + 1) ≤ U * m ^ (φ.quantCount + 1) := by
    have hpow1 : 1 ≤ m ^ φ.quantCount := Nat.one_le_pow _ _ ctx.hm
    have hm1 : 1 ≤ m := ctx.hm
    have hB1 : 1 ≤ B + 1 := by omega
    have hW1 : 1 ≤ WMax := by dsimp only [WMax]; omega
    have h1 : 200 * (B + 1) * WMax + 1 ≤ 201 * (B + 1) * WMax * m := by
      have h' : 200 * (B + 1) * WMax + 1 ≤ 201 * (B + 1) * WMax := by
        have hpos : 1 ≤ (B + 1) * WMax := Nat.mul_pos hB1 hW1
        have h200 : 200 * (B + 1) * WMax = 200 * ((B + 1) * WMax) := by ring
        have h201 : 201 * (B + 1) * WMax = 201 * ((B + 1) * WMax) := by ring
        omega
      exact h'.trans (Nat.le_mul_of_pos_right _ hm1)
    have h2 : m * (20 * WMax + 1) ≤ 21 * (B + 1) * WMax * m := by
      have h' : 20 * WMax + 1 ≤ 21 * (B + 1) * WMax := by
        have : 21 * WMax ≤ 21 * (B + 1) * WMax := by
          calc 21 * WMax = 21 * 1 * WMax := by ring
            _ ≤ 21 * (B + 1) * WMax := Nat.mul_le_mul_right WMax (by omega)
        omega
      calc m * (20 * WMax + 1) = (20 * WMax + 1) * m := mul_comm _ _
        _ ≤ 21 * (B + 1) * WMax * m := Nat.mul_le_mul_right m h'
    have h3 : 222 * (B + 1) * WMax * m ≤ U * (m ^ φ.quantCount * m) := by
      dsimp only [U]
      have ha : 222 * (B + 1) * WMax ≤ 25000 * (B + 1) * WMax :=
        Nat.mul_le_mul_right WMax (Nat.mul_le_mul_right (B + 1) (by omega))
      have hb : m ≤ m ^ φ.quantCount * m := Nat.le_mul_of_pos_left m hpow1
      exact Nat.mul_le_mul ha hb
    rw [pow_succ]
    have hSum : 201 * (B + 1) * WMax * m + 21 * (B + 1) * WMax * m =
        222 * (B + 1) * WMax * m := by ring
    omega
  have hAlg : m * (U * φ.size * m ^ φ.quantCount + 20 * WMax + 1) =
      U * φ.size * m ^ (φ.quantCount + 1) + m * (20 * WMax + 1) := by
    rw [pow_succ]; ring
  have hTot : U * (φ.size + 1) * m ^ (φ.quantCount + 1) =
      U * φ.size * m ^ (φ.quantCount + 1) + U * m ^ (φ.quantCount + 1) := by ring
  rw [hSize, hQuant]
  dsimp only [U, B, WMax] at htLoop htDesc' hOver hAlg hTot ⊢
  clear hStepDesc hrunLoop hrunTot
  omega

/-- Main continuation-passing structural induction theorem for `evalLoop`. -/
theorem runs_evalLoop_subformula (hO : bo.AllowsSet O) (ctx : EvalCtx τ m O φ₀ s₀ π)
    (Q : (MCReg → K) → (ℤ → MCAlpha ⊕ K) → ℤ → Prop) (ψ : FOFormula τ O) :
    ∀ {A : ℤ → MCAlpha} {stk : List K} {qs : List (ℕ × Fin m)} {T : ℤ → MCAlpha ⊕ K}
      (regs : MCReg → K) {pStart loC hiC : ℤ} {C : ℕ},
      EvalTapeAt ctx A stk qs T →
      ValidHdrOverlay ctx A →
      stk.length + ψ.size ≤ ctx.hdrEndPos.toNat + 2 →
      ctx.formStartPos < pStart →
      pStart + ((encodeFormula ψ).length : ℤ) ≤ ctx.hdrEndPos →
      (∀ i : ℤ, pStart ≤ i → i ≤ ctx.hdrEndPos → A i = ctx.hdrBase i) →
      (∀ i : ℤ, ctx.formStartPos < i → i ≤ ctx.hdrEndPos → isCur (A i) = false) →
      (∀ k : ℕ, (hk : k < (encodeFormula ψ).length) →
        ctx.hdrBase (pStart + (k : ℤ)) = .tok ((encodeFormula ψ)[k]'hk) false) →
      let pEnd := pStart + ((encodeFormula ψ).length : ℤ)
      let val := evalFOPartial bo π (s₀ ++ qs) ψ
      let B := ctx.hdrEndPos.toNat
      let LMax := (rtEnvBody s₀ qs).length + envFrameBudget m ψ
      let WMax := B + LMax + 1
      let loψ := evalStepLo (stk.length + ψ.size)
      let hiψ := evalStepHi ctx LMax
      (∀ (regsMid : MCReg → K) (TMid : ℤ → MCAlpha ⊕ K),
        regsMid .rZero = regs .rZero → regsMid .rOne = regs .rOne →
        EvalTapeAt ctx (setCurAt A pEnd) (val :: stk) qs TMid →
        ∃ (regsFin : MCReg → K) (TFin : ℤ → MCAlpha ⊕ K) (hFin : ℤ) (tC : ℕ),
          tC ≤ C ∧ Q regsFin TFin hFin ∧
          (evalLoop (K := K) (bo := bo) (allowLeOf O) (allowLeOf_spec hO)).Runs
            regsMid TMid pEnd regsFin TFin hFin loC hiC tC) →
      ∃ (regsFin : MCReg → K) (TFin : ℤ → MCAlpha ⊕ K) (hFin : ℤ) (tTot : ℕ),
        tTot ≤ 25000 * (B + 1) * WMax * ψ.size * m ^ ψ.quantCount + C ∧
        Q regsFin TFin hFin ∧
        (evalLoop (K := K) (bo := bo) (allowLeOf O) (allowLeOf_spec hO)).Runs
          regs T pStart regsFin TFin hFin (min loψ loC) (max hiψ hiC) tTot := by
  have hBge3 := hdrEndPos_ge_three ctx
  have hLe := allowLeOf_spec hO
  set allowLe := allowLeOf O
  change SubformulaLoopSpec hO ctx Q ψ
  induction ψ with
  | eqVar x y =>
    intro A stk qs T regs pStart loC hiC C hT hV hdB hp1 hp2 hUnm _ hSeg hCont
    set pEnd := pStart + ((encodeFormula (FOFormula.eqVar (τ := τ) (O := O) x y)).length : ℤ)
    have hpEndEq : pEnd = pStart + 1 + (x : ℤ) + 1 + (y : ℤ) + 1 := by
      simp [pEnd]; omega
    obtain ⟨TMid, t1, ht1, hTMid, hstep⟩ :=
      runs_evalStep_descendEqVar (K := K) (bo := bo) allowLe hLe regs false hT hV
        (by simp only [FOFormula.size_eqVar] at hdB; omega) hp1 (by rw [← hpEndEq]; exact hp2)
        hUnm hSeg
    simp only [Bool.false_eq_true, ↓reduceIte] at hTMid hstep
    rw [← hpEndEq] at hTMid hstep
    obtain ⟨regsFin, TFin, hFin, tC, htC, hQ, hrunC⟩ := hCont regs TMid rfl rfl hTMid
    have hTh : T pStart = .inl (A pStart) :=
      hT.hdr_eq (by dsimp only [EvalCtx.formStartPos_eq] at hp1; omega) (by omega)
    have hneF : A pStart ≠ .tok .formStart false := by
      rw [hUnm pStart (le_refl _) (by omega)]
      exact hdrBase_ne_formStart_gt ctx hp1 (by omega)
    have hrun := (runs_evalLoop_step hTh hneF hstep hrunC).mono_band
      (lo' := min (evalStepLo (stk.length + (FOFormula.eqVar (τ := τ) (O := O) x y).size)) loC)
      (hi' := max (evalStepHi ctx ((rtEnvBody s₀ qs).length +
        envFrameBudget m (FOFormula.eqVar (τ := τ) (O := O) x y))) hiC)
      (by
        have h1 : evalStepLo (stk.length + (FOFormula.eqVar (τ := τ) (O := O) x y).size) ≤
            evalStepLo stk.length := by simp only [evalStepLo_eq, FOFormula.size_eqVar]; omega
        have h2 : evalStepLo (stk.length + (FOFormula.eqVar (τ := τ) (O := O) x y).size) ≤
            pStart := by
          have := ctx.piStartPos_ge_one
          dsimp only [evalStepLo_eq, EvalCtx.formStartPos_eq, EvalCtx.wSepPos_eq] at hp1 ⊢; omega
        omega)
      (by
        have h1 : pStart ≤ evalStepHi ctx ((rtEnvBody s₀ qs).length + 0) := by
          dsimp only [evalStepHi_eq]; omega
        dsimp only [envFrameBudget, evalStepHi_eq] at h1 ⊢; omega)
    refine ⟨regsFin, TFin, hFin, t1 + tC + 1, ?_, hQ, hrun⟩
    simp only [envFrameBudget, add_zero, FOFormula.size_eqVar, FOFormula.quantCount_eqVar,
      pow_zero, mul_one]
    have hBW : 1 ≤ (ctx.hdrEndPos.toNat + 1) *
        (ctx.hdrEndPos.toNat + (rtEnvBody s₀ qs).length + 1) := Nat.mul_pos (by omega) (by omega)
    have hA1 : 2500 * (ctx.hdrEndPos.toNat + 1) *
        (ctx.hdrEndPos.toNat + (rtEnvBody s₀ qs).length + 1) =
        2500 * ((ctx.hdrEndPos.toNat + 1) *
          (ctx.hdrEndPos.toNat + (rtEnvBody s₀ qs).length + 1)) := by ring
    have hA2 : 25000 * (ctx.hdrEndPos.toNat + 1) *
        (ctx.hdrEndPos.toNat + (rtEnvBody s₀ qs).length + 1) =
        25000 * ((ctx.hdrEndPos.toNat + 1) *
          (ctx.hdrEndPos.toNat + (rtEnvBody s₀ qs).length + 1)) := by ring
    omega
  | neqVar x y =>
    intro A stk qs T regs pStart loC hiC C hT hV hdB hp1 hp2 hUnm _ hSeg hCont
    set pEnd := pStart + ((encodeFormula (FOFormula.neqVar (τ := τ) (O := O) x y)).length : ℤ)
    have hpEndEq : pEnd = pStart + 1 + (x : ℤ) + 1 + (y : ℤ) + 1 := by
      simp [pEnd]; omega
    obtain ⟨TMid, t1, ht1, hTMid, hstep⟩ :=
      runs_evalStep_descendEqVar (K := K) (bo := bo) allowLe hLe regs true hT hV
        (by simp only [FOFormula.size_neqVar] at hdB; omega) hp1 (by rw [← hpEndEq]; exact hp2)
        hUnm hSeg
    simp only [↓reduceIte] at hTMid hstep
    rw [← hpEndEq] at hTMid hstep
    obtain ⟨regsFin, TFin, hFin, tC, htC, hQ, hrunC⟩ := hCont regs TMid rfl rfl hTMid
    have hTh : T pStart = .inl (A pStart) :=
      hT.hdr_eq (by dsimp only [EvalCtx.formStartPos_eq] at hp1; omega) (by omega)
    have hneF : A pStart ≠ .tok .formStart false := by
      rw [hUnm pStart (le_refl _) (by omega)]
      exact hdrBase_ne_formStart_gt ctx hp1 (by omega)
    have hrun := (runs_evalLoop_step hTh hneF hstep hrunC).mono_band
      (lo' := min (evalStepLo (stk.length + (FOFormula.neqVar (τ := τ) (O := O) x y).size)) loC)
      (hi' := max (evalStepHi ctx ((rtEnvBody s₀ qs).length +
        envFrameBudget m (FOFormula.neqVar (τ := τ) (O := O) x y))) hiC)
      (by
        have h1 : evalStepLo (stk.length + (FOFormula.neqVar (τ := τ) (O := O) x y).size) ≤
            evalStepLo stk.length := by simp only [evalStepLo_eq, FOFormula.size_neqVar]; omega
        have h2 : evalStepLo (stk.length + (FOFormula.neqVar (τ := τ) (O := O) x y).size) ≤
            pStart := by
          have := ctx.piStartPos_ge_one
          dsimp only [evalStepLo_eq, EvalCtx.formStartPos_eq, EvalCtx.wSepPos_eq] at hp1 ⊢; omega
        omega)
      (by
        have h1 : pStart ≤ evalStepHi ctx ((rtEnvBody s₀ qs).length + 0) := by
          dsimp only [evalStepHi_eq]; omega
        dsimp only [envFrameBudget, evalStepHi_eq] at h1 ⊢; omega)
    refine ⟨regsFin, TFin, hFin, t1 + tC + 1, ?_, hQ, hrun⟩
    simp only [envFrameBudget, add_zero, FOFormula.size_neqVar, FOFormula.quantCount_neqVar,
      pow_zero, mul_one]
    have hBW : 1 ≤ (ctx.hdrEndPos.toNat + 1) *
        (ctx.hdrEndPos.toNat + (rtEnvBody s₀ qs).length + 1) := Nat.mul_pos (by omega) (by omega)
    have hA1 : 2500 * (ctx.hdrEndPos.toNat + 1) *
        (ctx.hdrEndPos.toNat + (rtEnvBody s₀ qs).length + 1) =
        2500 * ((ctx.hdrEndPos.toNat + 1) *
          (ctx.hdrEndPos.toNat + (rtEnvBody s₀ qs).length + 1)) := by ring
    have hA2 : 25000 * (ctx.hdrEndPos.toNat + 1) *
        (ctx.hdrEndPos.toNat + (rtEnvBody s₀ qs).length + 1) =
        25000 * ((ctx.hdrEndPos.toNat + 1) *
          (ctx.hdrEndPos.toNat + (rtEnvBody s₀ qs).length + 1)) := by ring
    omega
  | relAtom R vs =>
    intro A stk qs T regs pStart loC hiC C hT hV hdB hp1 hp2 hUnm _ hSeg hCont
    set pEnd := pStart + ((encodeFormula (FOFormula.relAtom (τ := τ) (O := O) R vs)).length : ℤ)
    have hpEndEq : pEnd = pStart + 1 + (R.val : ℤ) + ((encodeVarTuple vs).length : ℤ) := by
      simp [pEnd]; omega
    obtain ⟨regsMid, TMid, t1, hr0, hr1, ht1, hTMid, hstep⟩ :=
      runs_evalStep_descendRelAtom (K := K) (bo := bo) allowLe hLe regs false hT hV
        (by simp only [FOFormula.size_relAtom] at hdB; omega) hp1 (by rw [← hpEndEq]; exact hp2)
        hUnm hSeg
    simp only [Bool.false_eq_true, ↓reduceIte] at hTMid hstep
    rw [← hpEndEq] at hTMid hstep
    obtain ⟨regsFin, TFin, hFin, tC, htC, hQ, hrunC⟩ := hCont regsMid TMid hr0 hr1 hTMid
    have hTh : T pStart = .inl (A pStart) :=
      hT.hdr_eq (by dsimp only [EvalCtx.formStartPos_eq] at hp1; omega) (by omega)
    have hneF : A pStart ≠ .tok .formStart false := by
      rw [hUnm pStart (le_refl _) (by omega)]
      exact hdrBase_ne_formStart_gt ctx hp1 (by omega)
    have hrun := (runs_evalLoop_step hTh hneF hstep hrunC).mono_band
      (lo' := min (evalStepLo (stk.length + (FOFormula.relAtom (τ := τ) (O := O) R vs).size)) loC)
      (hi' := max (evalStepHi ctx ((rtEnvBody s₀ qs).length +
        envFrameBudget m (FOFormula.relAtom (τ := τ) (O := O) R vs))) hiC)
      (by
        have h1 : evalStepLo (stk.length + (FOFormula.relAtom (τ := τ) (O := O) R vs).size) ≤
            evalStepLo stk.length := by simp only [evalStepLo_eq, FOFormula.size_relAtom]; omega
        have h2 : evalStepLo (stk.length + (FOFormula.relAtom (τ := τ) (O := O) R vs).size) ≤
            pStart := by
          have := ctx.piStartPos_ge_one
          dsimp only [evalStepLo_eq, EvalCtx.formStartPos_eq, EvalCtx.wSepPos_eq] at hp1 ⊢; omega
        omega)
      (by
        have h1 : pStart ≤ evalStepHi ctx ((rtEnvBody s₀ qs).length + 0) := by
          dsimp only [evalStepHi_eq]; omega
        dsimp only [envFrameBudget, evalStepHi_eq] at h1 ⊢; omega)
    refine ⟨regsFin, TFin, hFin, t1 + tC + 1, ?_, hQ, hrun⟩
    simp only [envFrameBudget, add_zero, FOFormula.size_relAtom, FOFormula.quantCount_relAtom,
      pow_zero, mul_one]
    have hBW : 1 ≤ (ctx.hdrEndPos.toNat + 1) *
        (ctx.hdrEndPos.toNat + (rtEnvBody s₀ qs).length + 1) := Nat.mul_pos (by omega) (by omega)
    have hA1 : 20000 * (ctx.hdrEndPos.toNat + 1) *
        (ctx.hdrEndPos.toNat + (rtEnvBody s₀ qs).length + 1) =
        20000 * ((ctx.hdrEndPos.toNat + 1) *
          (ctx.hdrEndPos.toNat + (rtEnvBody s₀ qs).length + 1)) := by ring
    have hA2 : 25000 * (ctx.hdrEndPos.toNat + 1) *
        (ctx.hdrEndPos.toNat + (rtEnvBody s₀ qs).length + 1) =
        25000 * ((ctx.hdrEndPos.toNat + 1) *
          (ctx.hdrEndPos.toNat + (rtEnvBody s₀ qs).length + 1)) := by ring
    omega
  | negRelAtom R vs =>
    intro A stk qs T regs pStart loC hiC C hT hV hdB hp1 hp2 hUnm _ hSeg hCont
    set pEnd := pStart + ((encodeFormula (FOFormula.negRelAtom (τ := τ) (O := O) R vs)).length : ℤ)
    have hpEndEq : pEnd = pStart + 1 + (R.val : ℤ) + ((encodeVarTuple vs).length : ℤ) := by
      simp [pEnd]; omega
    obtain ⟨regsMid, TMid, t1, hr0, hr1, ht1, hTMid, hstep⟩ :=
      runs_evalStep_descendRelAtom (K := K) (bo := bo) allowLe hLe regs true hT hV
        (by simp only [FOFormula.size_negRelAtom] at hdB; omega) hp1 (by rw [← hpEndEq]; exact hp2)
        hUnm hSeg
    simp only [↓reduceIte] at hTMid hstep
    rw [← hpEndEq] at hTMid hstep
    obtain ⟨regsFin, TFin, hFin, tC, htC, hQ, hrunC⟩ := hCont regsMid TMid hr0 hr1 hTMid
    have hTh : T pStart = .inl (A pStart) :=
      hT.hdr_eq (by dsimp only [EvalCtx.formStartPos_eq] at hp1; omega) (by omega)
    have hneF : A pStart ≠ .tok .formStart false := by
      rw [hUnm pStart (le_refl _) (by omega)]
      exact hdrBase_ne_formStart_gt ctx hp1 (by omega)
    have hrun := (runs_evalLoop_step hTh hneF hstep hrunC).mono_band
      (lo' := min (evalStepLo (stk.length +
        (FOFormula.negRelAtom (τ := τ) (O := O) R vs).size)) loC)
      (hi' := max (evalStepHi ctx ((rtEnvBody s₀ qs).length +
        envFrameBudget m (FOFormula.negRelAtom (τ := τ) (O := O) R vs))) hiC)
      (by
        have h1 : evalStepLo (stk.length + (FOFormula.negRelAtom (τ := τ) (O := O) R vs).size) ≤
            evalStepLo stk.length := by simp only [evalStepLo_eq, FOFormula.size_negRelAtom]; omega
        have h2 : evalStepLo (stk.length + (FOFormula.negRelAtom (τ := τ) (O := O) R vs).size) ≤
            pStart := by
          have := ctx.piStartPos_ge_one
          dsimp only [evalStepLo_eq, EvalCtx.formStartPos_eq, EvalCtx.wSepPos_eq] at hp1 ⊢; omega
        omega)
      (by
        have h1 : pStart ≤ evalStepHi ctx ((rtEnvBody s₀ qs).length + 0) := by
          dsimp only [evalStepHi_eq]; omega
        dsimp only [envFrameBudget, evalStepHi_eq] at h1 ⊢; omega)
    refine ⟨regsFin, TFin, hFin, t1 + tC + 1, ?_, hQ, hrun⟩
    simp only [envFrameBudget, add_zero, FOFormula.size_negRelAtom, FOFormula.quantCount_negRelAtom,
      pow_zero, mul_one]
    have hBW : 1 ≤ (ctx.hdrEndPos.toNat + 1) *
        (ctx.hdrEndPos.toNat + (rtEnvBody s₀ qs).length + 1) := Nat.mul_pos (by omega) (by omega)
    have hA1 : 20000 * (ctx.hdrEndPos.toNat + 1) *
        (ctx.hdrEndPos.toNat + (rtEnvBody s₀ qs).length + 1) =
        20000 * ((ctx.hdrEndPos.toNat + 1) *
          (ctx.hdrEndPos.toNat + (rtEnvBody s₀ qs).length + 1)) := by ring
    have hA2 : 25000 * (ctx.hdrEndPos.toNat + 1) *
        (ctx.hdrEndPos.toNat + (rtEnvBody s₀ qs).length + 1) =
        25000 * ((ctx.hdrEndPos.toNat + 1) *
          (ctx.hdrEndPos.toNat + (rtEnvBody s₀ qs).length + 1)) := by ring
    omega
  | and φ₁ φ₂ ih1 ih2 =>
    exact subformulaLoopSpec_bin hO ctx Q .and (by rintro (h | h) <;> cases h)
      (.and φ₁ φ₂) φ₁ φ₂ rfl (by simp; omega) (by simp) rfl
      (fun _ => by simp) ih1 ih2
  | or φ₁ φ₂ ih1 ih2 =>
    exact subformulaLoopSpec_bin hO ctx Q .or (by rintro (h | h) <;> cases h)
      (.or φ₁ φ₂) φ₁ φ₂ rfl (by simp; omega) (by simp) rfl
      (fun _ => by simp) ih1 ih2
  | cmp relOp hrelOp φ₁ φ₂ ih1 ih2 =>
    exact subformulaLoopSpec_bin hO ctx Q (binOpOfRelOp relOp) (allowLeOf_of_cmp hrelOp)
      (.cmp relOp hrelOp φ₁ φ₂) φ₁ φ₂ (by cases relOp <;> rfl) (by simp; omega) (by simp) rfl
      (fun _ => by cases relOp <;> simp [binOpOfRelOp]) ih1 ih2
  | exists_ x φ ih =>
    change SubformulaLoopSpec hO ctx Q (if false then .forall_ x φ else .exists_ x φ)
    exact subformulaLoopSpec_quant hO ctx Q false x φ ih
  | forall_ x φ ih =>
    change SubformulaLoopSpec hO ctx Q (if true then .forall_ x φ else .exists_ x φ)
    exact subformulaLoopSpec_quant hO ctx Q true x φ ih

end EvalLoopInduction

/-! ### Part 2: Post-Validation Evaluation Core (`evalBodyMC`) -/

section EvalBody

variable {K : Type u} [CommSemiring K] {bo : BranchOrder K}

/-- Post-validation Algorithm 1 body: copy static environment to runtime workspace, enter `φ₀`,
run `evalLoop`, and scan left to `.kSep` (`0`) with `[evalFOPartial bo π s₀ φ₀]` on the `K`-stack.
-/
def evalBodyMC (allowLe : Bool) (hLe : allowLe = true → bo.AllowsOp .le) : MCProg K bo :=
  (copyEnvToWork.toMCProg).seq <|
  (mcScanR (isSym (.tok .formStart false))).seq <|
  (mcMove .left).seq <|
  (evalLoop allowLe hLe).seq <|
  mcScanL (isSym (.sym .kSep))

theorem runs_evalBodyMC {τ : RelVocab} {m : ℕ} {O : Set RelOp} (hO : bo.AllowsSet O)
    {φ₀ : FOFormula τ O} {s₀ : List (ℕ × Fin m)} {π : KInterp τ (Fin m) K}
    (ctx : EvalCtx τ m O φ₀ s₀ π) (regs : MCReg → K) :
    let B := ctx.hdrEndPos.toNat
    let LTop := (rtEnvBody s₀ []).length + envFrameBudget m φ₀
    let WTop := B + LTop + 1
    let lo := evalStepLo (φ₀.size + 1)
    let hi := evalStepHi ctx LTop
    ∃ (regsFin : MCReg → K) (TFin : ℤ → MCAlpha ⊕ K) (t : ℕ),
      regsFin .rZero = regs .rZero ∧ regsFin .rOne = regs .rOne ∧
      t ≤ 26000 * (B + 1) * WTop * φ₀.size * m ^ φ₀.quantCount ∧
      KStackAt TFin [evalFOPartial bo π s₀ φ₀] ∧
      (evalBodyMC (K := K) (bo := bo) (allowLeOf O) (allowLeOf_spec hO)).Runs
        regs ctx.TBase ctx.wSepPos regsFin TFin 0 lo hi t := by
  dsimp only
  set B := ctx.hdrEndPos.toNat
  set L0 := (rtEnvBody s₀ []).length
  set LTop := L0 + envFrameBudget m φ₀
  set WTop := B + LTop + 1
  set lo := evalStepLo (φ₀.size + 1)
  set hi := evalStepHi ctx LTop
  have hBge3 := hdrEndPos_ge_three ctx
  have htokB := toks_le_hdrEndPos ctx
  have hL0_eq : L0 = (encodeEnv s₀).length := by
    simp [L0, rtEnvBody_nil, rtStaticEnv_length]
  have hEnvLeToks : (encodeEnv s₀).length ≤ ctx.toks.length := by
    have := ctx.toks_length_eq; dsimp only [EvalCtx.posF_eq, EvalCtx.posE_eq] at *; omega
  have hSizeLeToks : φ₀.size ≤ ctx.toks.length := by
    have h1 := size_le_encodeFormula_length φ₀
    have h2 := ctx.toks_length_eq; omega
  have hhiCopy : ctx.hdrEndPos + 2 + ((encodeEnv s₀).length : ℤ) ≤ hi := by
    dsimp only [hi, evalStepHi_eq, LTop]; rw [hL0_eq]; omega
  -- Step 1: `copyEnvToWork`.
  obtain ⟨tCopy, htCopy, hCopySym⟩ := runs_copyEnvToWork (A := ctx.hdrBase) (wSepPos := ctx.wSepPos)
    (τ := τ) (m := m) (φ := φ₀) (s₀ := s₀) ctx.hdrBase_wSep
    (fun k hk => ctx.hdrBase_tok hk) ctx.hdrBase_hdrEnd
  have hCopyM := (SymProg.runs_toMCProg (K := K) (bo := bo) copyEnvToWork hCopySym regs ctx.TBase
    (fun i hi1 _ => by
      by_cases hle : i ≤ ctx.hdrEndPos
      · by_cases hw : i = ctx.wSepPos
        · subst hw; rw [ctx.hdrBase_wSep]
          have := ctx.hP.hwSep; rw [ctx.pi_length] at this; exact this
        · set k := (i - (ctx.wSepPos + 1)).toNat
          by_cases hE : i = ctx.hdrEndPos
          · subst hE; rw [ctx.hdrBase_hdrEnd]
            have := ctx.hP.hhdrEnd; rw [ctx.pi_length] at this; exact this
          · have hk : k < ctx.toks.length := by
              dsimp only [EvalCtx.hdrEndPos_eq] at hle hE; omega
            have hik : i = ctx.wSepPos + 1 + (k : ℤ) := by omega
            rw [hik, ctx.hdrBase_tok hk]
            have := ctx.hP.htoks k hk; rw [ctx.pi_length] at this; exact this
      · rw [ctx.hdrBase_blank (by omega)]
        have := ctx.hP.hbl i (by
          dsimp only [EvalCtx.hdrEndPos_eq, EvalCtx.wSepPos_eq, EvalCtx.toks_eq] at hle
          rw [ctx.pi_length]; omega)
        exact this)).mono_band
    (lo' := lo) (hi' := hi)
    (by have := ctx.piStartPos_ge_one; dsimp only [lo, evalStepLo_eq, EvalCtx.wSepPos_eq]; omega)
    (by dsimp only [EvalCtx.hdrEndPos_eq, EvalCtx.toks_eq] at hhiCopy ⊢; omega)
  set T1 := fun i =>
    if ctx.wSepPos ≤ i ∧ i ≤ ctx.hdrEndPos + 2 + ((encodeEnv s₀).length : ℤ) then
      .inl (rtEnvTape ctx.hdrBase ctx.hdrEndPos s₀ [] i)
    else ctx.TBase i
  have hT1 : EvalTapeAt ctx ctx.hdrBase [] [] T1 := by
    refine ⟨?_, ?_, ?_⟩
    · exact ctx.hP.hstk.congr_nonpos fun i hi => by
        dsimp only [T1]
        rw [ite_eq_right_iff.mpr (fun h => by
          have := ctx.piStartPos_ge_one; dsimp only [EvalCtx.wSepPos_eq] at h; omega)]
    · intro i hi1 hi2
      dsimp only [T1]
      rw [ite_eq_right_iff.mpr (fun h => by omega)]
    · intro i hi'
      dsimp only [T1]
      by_cases hle : i ≤ ctx.hdrEndPos + 2 + ((encodeEnv s₀).length : ℤ)
      · rw [ite_eq_left_iff.mpr (fun h => absurd ⟨hi', hle⟩ h)]
      · rw [ite_eq_right_iff.mpr (fun h => by omega)]
        rw [rtEnvTape_gt _ _ _ _ (by rw [← hL0_eq] at hle; omega),
          ctx.hdrBase_blank (by omega)]
        have := ctx.hP.hbl i (by
          dsimp only [EvalCtx.hdrEndPos_eq, EvalCtx.wSepPos_eq, EvalCtx.toks_eq] at hle
          rw [ctx.pi_length]; omega)
        exact this
  -- Step 2: scan right to `formStartPos`, then move `+1` to `formStartPos + 1`.
  set dF := (ctx.formStartPos - ctx.wSepPos).toNat
  have hdF : ctx.wSepPos + (dF : ℤ) = ctx.formStartPos := by
    dsimp only [dF, EvalCtx.formStartPos_eq]; omega
  have hScanF : (mcScanR (K := K) (bo := bo) (isSym (.tok .formStart false))).Runs regs T1
      ctx.wSepPos regs T1 ctx.formStartPos lo hi (dF + 1) := by
    have hr := FlowProg.runs_scanRight (K := K) (bo := bo) (blank := MCAlpha.blank)
      .rZero (isSym (.tok .formStart false)) regs T1 ctx.wSepPos dF
      (fun k hk => by
        rw [hT1.hdr_eq (by omega) (by have := ctx.formStartPos_lt_hdrEndPos; omega)]
        simp only [isSym_inl_decide, decide_eq_false_iff_not]
        by_cases hk0 : k = 0
        · subst hk0; simp only [Nat.cast_zero, add_zero, ctx.hdrBase_wSep]; simp
        · set q := k - 1
          have hq : q < ctx.posF := by dsimp only [dF, EvalCtx.formStartPos_eq] at hk; omega
          have hqLt : q < ctx.toks.length := by have := ctx.toks_length_eq; omega
          rw [show ctx.wSepPos + (k : ℤ) = ctx.wSepPos + 1 + (q : ℤ) by omega,
            ctx.hdrBase_tok hqLt]
          intro hc
          have htk := (MCAlpha.tok.inj hc).1
          have hsub : ctx.toks = ((HdrTok.domStart :: encodeUnary m) ++
              (.vocabStart :: encodeVocab τ) ++ (.envStart :: encodeEnv s₀)) ++
              (.formStart :: encodeFormula φ₀) := by
            simp [EvalCtx.toks_eq, encodeHdrBody_eq, List.append_assoc]
          have hlenP : ((HdrTok.domStart :: encodeUnary m) ++
              (.vocabStart :: encodeVocab τ) ++ (.envStart :: encodeEnv s₀)).length = ctx.posF := by
            simp [EvalCtx.posF_eq, EvalCtx.posE_eq, encodeUnary_eq_replicate]; omega
          have hmem : ctx.toks[q]'hqLt ∈ ((HdrTok.domStart :: encodeUnary m) ++
              (.vocabStart :: encodeVocab τ) ++ (.envStart :: encodeEnv s₀)) := by
            have hget : ctx.toks[q]'hqLt = (((HdrTok.domStart :: encodeUnary m) ++
                (.vocabStart :: encodeVocab τ) ++ (.envStart :: encodeEnv s₀))[q]'(by
                  rw [hlenP]; exact hq)) := by
              simp only [hsub]; exact List.getElem_append_left (by rw [hlenP]; exact hq)
            rw [hget]; exact List.getElem_mem _
          rw [htk] at hmem
          simp only [List.mem_append, List.mem_cons] at hmem
          rcases hmem with ((h | h) | (h | h)) | (h | h)
          · exact absurd h (by decide)
          · simp [encodeUnary_eq_replicate] at h
          · exact absurd h (by decide)
          · rcases encodeVocab_mem_tokens h with h' | h' <;> exact absurd h' (by decide)
          · exact absurd h (by decide)
          · rcases encodeEnv_mem_tokens h with h' | h' | h' <;> exact absurd h' (by decide))
      (by rw [hdF, hT1.hdr_eq (by dsimp only [EvalCtx.formStartPos_eq]; omega)
            (le_of_lt ctx.formStartPos_lt_hdrEndPos), ctx.hdrBase_formStart]; simp)
    rw [hdF] at hr
    exact hr.mono_band
      (by have := ctx.piStartPos_ge_one; dsimp only [lo, evalStepLo_eq, EvalCtx.wSepPos_eq]; omega)
      (by have := ctx.formStartPos_lt_hdrEndPos; dsimp only [hi, evalStepHi_eq]; omega)
  have hMoveF : (mcMove (K := K) (bo := bo) .left).Runs regs T1 ctx.formStartPos regs T1
      (ctx.formStartPos + 1) lo hi 1 := by
    have hm := FlowProg.runs_move (K := K) (bo := bo) (Γ := MCAlpha) (blank := MCAlpha.blank)
      .rZero .left regs T1 ctx.formStartPos
    simp only [KTMShift.delta_left] at hm
    exact hm.mono_band
      (by have := ctx.piStartPos_ge_one
          dsimp only [lo, evalStepLo_eq, EvalCtx.formStartPos_eq, EvalCtx.wSepPos_eq]; omega)
      (by have := ctx.formStartPos_lt_hdrEndPos; dsimp only [hi, evalStepHi_eq]; omega)
  -- Step 3: `evalLoop` via `runs_evalLoop_subformula`.
  have hpEndTop : ctx.formStartPos + 1 + ((encodeFormula φ₀).length : ℤ) = ctx.hdrEndPos := by
    have := ctx.toks_length_eq
    dsimp only [EvalCtx.hdrEndPos_eq, EvalCtx.formStartPos_eq]; omega
  have hSegTop : ∀ k : ℕ, (hk : k < (encodeFormula φ₀).length) →
      ctx.hdrBase (ctx.formStartPos + 1 + (k : ℤ)) = .tok ((encodeFormula φ₀)[k]'hk) false := by
    intro k hk
    have hk' : ctx.posF + 1 + k < ctx.toks.length := by have := ctx.toks_length_eq; omega
    rw [show ctx.formStartPos + 1 + (k : ℤ) = ctx.wSepPos + 1 + ((ctx.posF + 1 + k : ℕ) : ℤ) by
        dsimp only [EvalCtx.formStartPos_eq]; omega, ctx.hdrBase_tok hk']
    have hlenP : ((HdrTok.domStart :: encodeUnary m) ++ (HdrTok.vocabStart :: encodeVocab τ) ++
        (HdrTok.envStart :: encodeEnv s₀) ++ [HdrTok.formStart]).length = ctx.posF + 1 := by
      simp [EvalCtx.posF_eq, EvalCtx.posE_eq, encodeUnary_eq_replicate]; omega
    have hsub : ctx.toks = ((HdrTok.domStart :: encodeUnary m) ++
        (HdrTok.vocabStart :: encodeVocab τ) ++ (HdrTok.envStart :: encodeEnv s₀) ++
        [HdrTok.formStart]) ++ encodeFormula φ₀ := by
      simp [EvalCtx.toks_eq, encodeHdrBody_eq, List.append_assoc]
    congr 1
    simp only [hsub]
    rw [List.getElem_append_right (by rw [hlenP]; omega)]
    simp only [hlenP, Nat.add_sub_cancel_left]
  have hV0 := ValidHdrOverlay.of_hdrBase ctx
  have hNoCur0 : ∀ i : ℤ, ctx.formStartPos < i → i ≤ ctx.hdrEndPos →
      isCur (ctx.hdrBase i) = false := by
    intro i hi1 hi2
    by_cases hE : i = ctx.hdrEndPos
    · rw [hE, ctx.hdrBase_hdrEnd]; rfl
    · set k := (i - (ctx.wSepPos + 1)).toNat
      have hk : k < ctx.toks.length := by
        dsimp only [EvalCtx.hdrEndPos_eq, EvalCtx.formStartPos_eq] at hi1 hi2 hE ⊢; omega
      rw [show i = ctx.wSepPos + 1 + (k : ℤ) by
            dsimp only [EvalCtx.formStartPos_eq] at hi1; omega,
          ctx.hdrBase_tok hk]; rfl
  set val₀ := evalFOPartial bo π s₀ φ₀
  set QRoot : (MCReg → K) → (ℤ → MCAlpha ⊕ K) → ℤ → Prop := fun rF TF hF =>
    rF .rZero = regs .rZero ∧ rF .rOne = regs .rOne ∧ hF = ctx.formStartPos ∧
    EvalTapeAt ctx ctx.hdrBase [val₀] [] TF
  have hContRoot : ∀ (regsM : MCReg → K) (TM : ℤ → MCAlpha ⊕ K),
      regsM .rZero = regs .rZero → regsM .rOne = regs .rOne →
      EvalTapeAt ctx (setCurAt ctx.hdrBase ctx.hdrEndPos) [val₀] [] TM →
      ∃ (regsFin : MCReg → K) (TFin : ℤ → MCAlpha ⊕ K) (hFin : ℤ) (tR : ℕ),
        tR ≤ 20 * WTop + 2 ∧ QRoot regsFin TFin hFin ∧
        (evalLoop (K := K) (bo := bo) (allowLeOf O) (allowLeOf_spec hO)).Runs
          regsM TM ctx.hdrEndPos regsFin TFin hFin lo hi tR := by
    intro regsM TM hrM0 hrM1 hTM
    obtain ⟨TFin, tAsc, htAsc, hTFin, hStepAsc⟩ :=
      runs_evalStep_ascendFormStart (K := K) (bo := bo) (allowLeOf O) (allowLeOf_spec hO) regsM hTM
        hV0 ctx.formStartPos_lt_hdrEndPos (le_refl _) rfl
        (fun i hi1 hi2 => hdrBase_not_activeAnc ctx hi1 (le_of_lt hi2))
        (fun i hi1 hi2 => hNoCur0 i hi1 (le_of_lt hi2))
    have hStop := (FlowProg.runs_whileCell_stop (K := K) (bo := bo) (Γ := MCAlpha)
      (blank := MCAlpha.blank) .rZero (fun x => !isSym (.tok .formStart false) x)
      (evalStep (allowLeOf O) (allowLeOf_spec hO)) regsM TFin ctx.formStartPos
      (by
        rw [hTFin.hdr_eq (by dsimp only [EvalCtx.formStartPos_eq]; omega)
          (le_of_lt ctx.formStartPos_lt_hdrEndPos), ctx.hdrBase_formStart]
        simp)).mono_band
      (lo' := lo) (hi' := hi)
      (by have := ctx.piStartPos_ge_one
          dsimp only [lo, evalStepLo_eq, EvalCtx.formStartPos_eq, EvalCtx.wSepPos_eq]; omega)
      (by have := ctx.formStartPos_lt_hdrEndPos; dsimp only [hi, evalStepHi_eq]; omega)
    have hTMEnd : TM ctx.hdrEndPos = .inl (.sym .hdrEndCur) := by
      rw [hTM.hdr_eq (by
        have := ctx.formStartPos_lt_hdrEndPos
        dsimp only [EvalCtx.formStartPos_eq] at this; omega) (le_refl _)]
      simp [setCurAt_eq, ctx.hdrBase_hdrEnd]
    have hrun := (runs_evalLoop_step hTMEnd (by simp) hStepAsc hStop).mono_band
      (lo' := lo) (hi' := hi)
      (by
        have h1 : lo ≤ evalStepLo 1 := by
          have := FOFormula.size_pos φ₀; dsimp only [lo, evalStepLo_eq]; omega
        have h2 : lo ≤ ctx.hdrEndPos := by
          have := ctx.piStartPos_ge_one; dsimp only [lo, evalStepLo_eq]; omega
        simp only [List.length_cons, List.length_nil, zero_add] at *; omega)
      (by
        have h1 : evalStepHi ctx L0 ≤ hi := by dsimp only [hi, LTop, evalStepHi_eq]; omega
        have h2 : ctx.hdrEndPos ≤ hi := by dsimp only [hi, evalStepHi_eq]; omega
        dsimp only [L0] at h1; omega)
    have hW0 : B + L0 + 1 ≤ WTop := by dsimp only [WTop, LTop]; omega
    exact ⟨regsM, TFin, ctx.formStartPos, tAsc + 1 + 1, by omega,
      ⟨hrM0, hrM1, rfl, hTFin⟩, hrun⟩
  obtain ⟨regsFin, TFin, hFin, tLoop, htLoop, ⟨hrF0, hrF1, hhF, hTFin⟩, hLoop⟩ :=
    runs_evalLoop_subformula (K := K) (bo := bo) hO ctx QRoot φ₀ regs (loC := lo) (hiC := hi)
      (C := 20 * WTop + 2) hT1 hV0 (by simp only [List.length_nil, zero_add]; omega)
      (by omega) (by omega) (fun _ _ _ => rfl) hNoCur0 hSegTop
      (by simpa [hpEndTop, val₀] using hContRoot)
  subst hhF
  have hLoop' := hLoop.mono_band (lo' := lo) (hi' := hi)
    (by simp only [List.length_nil, zero_add, lo, evalStepLo_eq]; omega)
    (by dsimp only [hi, LTop, L0]; exact max_le (le_refl _) (le_refl _))
  -- Step 4: scan left from `formStartPos` to `.kSep` (`0`).
  have hScanK := (hTFin.runs_scanL_kSep (bo := bo) (h := ctx.formStartPos) hV0 regsFin
    (by have := ctx.piStartPos_ge_one; dsimp only [EvalCtx.formStartPos_eq,
      EvalCtx.wSepPos_eq]; omega)
    (by have := ctx.formStartPos_lt_hdrEndPos; omega)).mono_band
    (lo' := lo) (hi' := hi)
    (by dsimp only [lo, evalStepLo_eq]; omega)
    (by have := ctx.formStartPos_lt_hdrEndPos; dsimp only [hi, evalStepHi_eq]; omega)
  have hTotRun := hCopyM.seq (hScanF.seq (hMoveF.seq (hLoop'.seq hScanK)))
  refine ⟨regsFin, TFin, _, hrF0, hrF1, ?_, hTFin.hstk, hTotRun⟩
  -- Time arithmetic: `tCopy + (dF + 1) + 1 + tLoop + (formStartPos.toNat + 1) ≤ 26000 * ...`.
  have hCopyBound : tCopy ≤ 20 * (B + 1) * WTop := by
    have h1 : (encodeEnv s₀).length ≤ B := by omega
    have h2 : 4 * (encodeHdrBody τ m φ₀ s₀).length + 12 ≤ 16 * WTop := by
      change 4 * ctx.toks.length + 12 ≤ 16 * WTop; dsimp only [WTop, B]; omega
    have hmul : (encodeEnv s₀).length * (4 * (encodeHdrBody τ m φ₀ s₀).length + 12) ≤
        B * (16 * WTop) := Nat.mul_le_mul h1 h2
    have h16 : B * (16 * WTop) + 16 * WTop = 16 * (B + 1) * WTop := by ring
    have hle : 16 * (B + 1) * WTop ≤ 20 * (B + 1) * WTop :=
      Nat.mul_le_mul_right WTop (Nat.mul_le_mul_right (B + 1) (by omega))
    omega
  have hMisc : (dF + 1) + 1 + (20 * WTop + 2) + (ctx.formStartPos.toNat + 1) ≤
      50 * (B + 1) * WTop := by
    have hdFle : dF ≤ B := by
      have := ctx.formStartPos_lt_hdrEndPos; have := ctx.piStartPos_ge_one
      dsimp only [dF, B, EvalCtx.formStartPos_eq, EvalCtx.wSepPos_eq] at *; omega
    have hFposLe : ctx.formStartPos.toNat ≤ B := by
      have := ctx.formStartPos_lt_hdrEndPos; dsimp only [B]; omega
    have hBW : 25 * WTop ≤ 25 * (B + 1) * WTop := by
      calc 25 * WTop = 25 * 1 * WTop := by ring
        _ ≤ 25 * (B + 1) * WTop := Nat.mul_le_mul_right WTop (by omega)
    have h2550 : 25 * (B + 1) * WTop ≤ 50 * (B + 1) * WTop :=
      Nat.mul_le_mul_right WTop (Nat.mul_le_mul_right (B + 1) (by omega))
    dsimp only [WTop] at hBW h2550 ⊢; omega
  have hPosMul : 1 ≤ φ₀.size * m ^ φ₀.quantCount :=
    Nat.mul_pos (FOFormula.size_pos φ₀) (Nat.one_le_pow _ _ ctx.hm)
  have h70 : 20 * (B + 1) * WTop + 50 * (B + 1) * WTop ≤ 1000 * (B + 1) * WTop := by
    have hA : 20 * (B + 1) * WTop = 20 * ((B + 1) * WTop) := by ring
    have hB : 50 * (B + 1) * WTop = 50 * ((B + 1) * WTop) := by ring
    have hC : 1000 * (B + 1) * WTop = 1000 * ((B + 1) * WTop) := by ring
    omega
  have h1000 : 1000 * (B + 1) * WTop ≤ 1000 * (B + 1) * WTop * (φ₀.size * m ^ φ₀.quantCount) :=
    Nat.le_mul_of_pos_right _ hPosMul
  have h26 : 25000 * (B + 1) * WTop * φ₀.size * m ^ φ₀.quantCount +
      1000 * (B + 1) * WTop * (φ₀.size * m ^ φ₀.quantCount) =
      26000 * (B + 1) * WTop * φ₀.size * m ^ φ₀.quantCount := by ring
  dsimp only [B, WTop, LTop, L0] at htLoop hCopyBound hMisc h70 h1000 h26 ⊢
  clear hCopyM hScanF hMoveF hLoop hLoop' hScanK hTotRun
  omega

end EvalBody

end Papers.arxiv_2502_12939
