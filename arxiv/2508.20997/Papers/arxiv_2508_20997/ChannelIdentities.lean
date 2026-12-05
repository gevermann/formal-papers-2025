module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siyao Li, Shuangyang Li, Giuseppe Caire,
   "On the Sensing Capacity of Gaussian "Beam-Pointing" Channels with Block Memory and
   Feedback", arXiv:2508.20997, https://arxiv.org/abs/2508.20997. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Siyao Li, Shuangyang Li, Giuseppe Caire,
"On the Sensing Capacity of Gaussian "Beam-Pointing" Channels with Block Memory and Feedback",
arXiv:2508.20997 (v1), https://arxiv.org/abs/2508.20997. Original paper copyright (c) 2025 the
author(s), licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv_2508_20997/README.md.
-/

public import Papers.arxiv_2508_20997.PhysicalChannel
public import Papers.arxiv_2508_20997.SystemModel

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Sensing-Rate Entropy Identities and Indicator Data-Processing (`arXiv:2508.20997`, Section II)

Formalization of the mutual-information / conditional-entropy relations (`lines 266–268`) and the
true-alignment indicator data-processing inequality (`line 332`), together with physical GBP AWGN
counterexamples characterizing exact validity conditions, from Siyao Li, Shuangyang Li, and
Giuseppe Caire, *On the Sensing Capacity of Gaussian "Beam-Pointing" Channels with Block Memory and
Feedback* (`arXiv:2508.20997v1`).

## Main declarations

- `Papers.arxiv_2508_20997.blockSensingRate_le_log_sub_condEntropy`,
  `Papers.arxiv_2508_20997.blockSensingRate_eq_log_sub_condEntropy_of_indep`,
  `Papers.arxiv_2508_20997.blockSensingRate_singleSlot_eq_log_sub_condEntropy`,
  `Papers.arxiv_2508_20997.exists_adaptive_blockSensingRate_lt_log_sub_condEntropy`.
- `Papers.arxiv_2508_20997.condMutualInfo_le_indicator_of_markov`,
  `Papers.arxiv_2508_20997.blockSensingRate_le_indicator_of_factor`,
  `Papers.arxiv_2508_20997.exists_unequal_power_dpi_counterexample`.

## Source correspondence

- Entropy relation (lines 266–268): `blockSensingRate_le_log_sub_condEntropy`,
  `blockSensingRate_eq_log_sub_condEntropy_of_indep`,
  `blockSensingRate_singleSlot_eq_log_sub_condEntropy`,
  `exists_adaptive_blockSensingRate_lt_log_sub_condEntropy`.
- Alignment indicator DPI (line 332): `condMutualInfo_le_indicator_of_markov`,
  `blockSensingRate_le_indicator_of_factor`, `exists_unequal_power_dpi_counterexample`.

## Formalization Notes

1. **Feedback-policy sensing rate vs. `H(S) - H(S | X^Q, Z^Q)` (lines 266–268)**: Under adaptive
   causal feedback (`Q ≥ 2`), `S` need not be independent of `X^Q`, so `I(S; Z^Q | X^Q) ≤ H(S) -
   H(S | X^Q, Z^Q)` holds with equality when `S ⟂ X^Q` (e.g., `Q = 1`), and strict inequality
   occurs on the physical GBP AWGN channel
   (`exists_adaptive_blockSensingRate_lt_log_sub_condEntropy`).
2. **Alignment indicator DPI condition (line 332)**: `I(S; Z^Q | X^Q) ≤ I(S; T^Q | X^Q)` requires
   `Z^Q` to factor through `(X^Q, T^Q)` given `S`, failing on the physical GBP AWGN channel when
   unequal nonzero beam powers force `T ≡ true` while energy-threshold feedback distinguishes beam
   energies (`exists_unequal_power_dpi_counterexample`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory MeasureTheory ProbabilityTheory Set TauCeti.Probability

namespace Papers.arxiv_2508_20997

section SensingIdentitiesAndDPI

private lemma shannonEntropy_state_blockJointPMF {M Q : ℕ} [NeZero M] {X : Type*} [Finite X]
    [MeasurableSpace X] [MeasurableSingletonClass X] (K : X → Fin M → PMF Bool)
    (π : CausalInputPolicy Q X) :
    shannonEntropyRVReal (fun p : Fin M × (Fin Q → X) × (Fin Q → Bool) ↦ p.1)
      (blockJointPMF M K π).toMeasure = Real.log M := by
  rw [shannonEntropyRVReal_def, PMF.toMeasure_map (hf := Measurable.of_discrete),
    map_fst_blockJointPMF, shannonEntropyReal_toMeasure, pmfShannonEntropyReal_def]
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  simp only [PMF.uniformFintype_apply, Fintype.card_fin, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, Real.negMulLog, Real.log_inv, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  field_simp [hM]

private lemma blockSensingRate_eq_condEntropy_sub {M Q : ℕ} [NeZero M] {X : Type*} [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X] (K : X → Fin M → PMF Bool)
    (π : CausalInputPolicy Q X) :
    blockSensingRate M K π =
      condEntropyRVReal (fun p ↦ p.1) (fun p ↦ p.2.1) (blockJointPMF M K π).toMeasure -
        condEntropyRVReal (fun p ↦ p.1) (fun p ↦ (p.2.1, p.2.2))
          (blockJointPMF M K π).toMeasure := by
  let P := (blockJointPMF M K π).toMeasure
  have h1 : blockSensingRate M K π = condEntropyRVReal (fun p ↦ p.1) (fun p ↦ p.2.1) P -
      condEntropyRVReal (fun p ↦ p.1) (fun p ↦ (p.2.2, p.2.1)) P := by
    rw [blockSensingRate_def, condMutualInfoRVReal_eq_cond_sub Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]
  have hswap : condEntropyRVReal (fun p ↦ p.1) (fun p ↦ (p.2.2, p.2.1)) P =
      condEntropyRVReal (fun p ↦ p.1) (fun p ↦ (p.2.1, p.2.2)) P := by
    change condEntropyRVReal (fun p ↦ p.1)
      (MeasurableEquiv.prodComm ∘ fun p ↦ (p.2.1, p.2.2)) P = _
    exact condEntropyRVReal_comp_equiv_right MeasurableEquiv.prodComm
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
  rw [h1, hswap]

/-- **Upper bound vs. `log M - H(S | X^Q, Z^Q)` (lines 266–268)**:
`I(S; Z^Q | X^Q) ≤ log M - H(S | X^Q, Z^Q)` always holds, with strict inequality possible under
adaptive feedback (`Q ≥ 2`). -/
theorem blockSensingRate_le_log_sub_condEntropy {M Q : ℕ} [NeZero M] {X : Type*} [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X] (K : X → Fin M → PMF Bool)
    (π : CausalInputPolicy Q X) :
    blockSensingRate M K π ≤
      Real.log M - condEntropyRVReal (fun p ↦ p.1) (fun p ↦ (p.2.1, p.2.2))
        (blockJointPMF M K π).toMeasure := by
  let P := (blockJointPMF M K π).toMeasure
  have h1 := blockSensingRate_eq_condEntropy_sub K π
  have hle := condEntropyRVReal_le_shannonEntropyRVReal (U := fun p ↦ p.1) (V := fun p ↦ p.2.1)
    (P := P) Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
  have hS := shannonEntropy_state_blockJointPMF K π
  linarith

/-- **Equality when `S ⟂ X^Q` (lines 266–268)**: whenever the state `S` and channel input sequence
`X^Q` are independent under `blockJointPMF M K π`, `I(S; Z^Q | X^Q) = log M - H(S | X^Q, Z^Q)`. -/
theorem blockSensingRate_eq_log_sub_condEntropy_of_indep {M Q : ℕ} [NeZero M] {X : Type*}
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X] (K : X → Fin M → PMF Bool)
    (π : CausalInputPolicy Q X)
    (hindep : (fun p : Fin M × (Fin Q → X) × (Fin Q → Bool) ↦ p.1)
      ⟂ᵢ[(blockJointPMF M K π).toMeasure] (fun p ↦ p.2.1)) :
    blockSensingRate M K π =
      Real.log M - condEntropyRVReal (fun p ↦ p.1) (fun p ↦ (p.2.1, p.2.2))
        (blockJointPMF M K π).toMeasure := by
  let P := (blockJointPMF M K π).toMeasure
  have h1 := blockSensingRate_eq_condEntropy_sub K π
  have heq := (condEntropyRVReal_eq_shannonEntropyRVReal_iff (U := fun p ↦ p.1)
    (V := fun p ↦ p.2.1) (P := P) Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable).2 hindep
  have hS := shannonEntropy_state_blockJointPMF K π
  linarith

/-- For a single-slot block ($\mathsf{Q} = 1$), `S ⟂ X_1` holds automatically, so
`I(S; Z_1 | X_1) = log M - H(S | X_1, Z_1)`. -/
theorem blockSensingRate_singleSlot_eq_log_sub_condEntropy {M : ℕ} [NeZero M] {X : Type*}
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X] (K : X → Fin M → PMF Bool)
    (π : CausalInputPolicy 1 X) :
    blockSensingRate M K π =
      Real.log M - condEntropyRVReal (fun p ↦ p.1) (fun p ↦ (p.2.1, p.2.2))
        (blockJointPMF M K π).toMeasure := by
  let P := (blockJointPMF M K π).toMeasure
  let W₀ : Fin M × (Fin 1 → X) × (Fin 1 → Bool) →
      (Fin (0 : Fin 1).1 → X) × (Fin (0 : Fin 1).1 → Bool) :=
    fun p ↦ (fun k ↦ p.2.1 ⟨k.1, k.2.trans (0 : Fin 1).2⟩,
      fun k ↦ p.2.2 ⟨k.1, k.2.trans (0 : Fin 1).2⟩)
  have h1 : condMutualInfoRVReal (fun p ↦ p.1) (fun p ↦ p.2.1 (0 : Fin 1)) W₀ P = 0 :=
    blockJointPMF_condIndep_state_input K π 0
  let e1 : (Fin 1 → X) ≃ᵐ X :=
    ⟨Equiv.funUnique (Fin 1) X, Measurable.of_discrete, Measurable.of_discrete⟩
  have hconst_fn : W₀ = fun _ ↦ (Fin.elim0, Fin.elim0) := by
    funext p; ext1 <;> funext k <;> exact Fin.elim0 k
  have hc0 : condEntropyRVReal (fun p : Fin M × (Fin 1 → X) × (Fin 1 → Bool) ↦ p.1) W₀ P =
      shannonEntropyRVReal (fun p ↦ p.1) P := by
    rw [hconst_fn, condEntropyRVReal_const_right _ Measurable.of_discrete.aemeasurable]
  have hc2 := condMutualInfoRVReal_eq_cond_sub
    (U := fun p : Fin M × (Fin 1 → X) × (Fin 1 → Bool) ↦ p.1)
    (V := fun p ↦ p.2.1 (0 : Fin 1)) (W := W₀) (P := P)
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable
  have hle_prod := condEntropyRVReal_le_comp_right
    (U := fun p : Fin M × (Fin 1 → X) × (Fin 1 → Bool) ↦ p.1)
    (V := fun p ↦ (p.2.1 (0 : Fin 1), W₀ p)) (P := P)
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    (h := Prod.fst) Measurable.of_discrete
  have hprod_fst :
      (Prod.fst ∘ fun p : Fin M × (Fin 1 → X) × (Fin 1 → Bool) ↦ (p.2.1 (0 : Fin 1), W₀ p)) =
        fun p ↦ p.2.1 (0 : Fin 1) := rfl
  rw [hprod_fst] at hle_prod
  have hcomp : condEntropyRVReal (fun p : Fin M × (Fin 1 → X) × (Fin 1 → Bool) ↦ p.1)
      (fun p ↦ p.2.1) P =
      condEntropyRVReal (fun p ↦ p.1) (fun p ↦ p.2.1 (0 : Fin 1)) P := by
    have : (fun p : Fin M × (Fin 1 → X) × (Fin 1 → Bool) ↦ p.2.1 (0 : Fin 1)) =
        e1 ∘ fun p ↦ p.2.1 := rfl
    rw [this]
    exact (condEntropyRVReal_comp_equiv_right e1 Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable).symm
  have hc1 : condEntropyRVReal (fun p : Fin M × (Fin 1 → X) × (Fin 1 → Bool) ↦ p.1)
      (fun p ↦ p.2.1) P ≤ shannonEntropyRVReal (fun p ↦ p.1) P :=
    condEntropyRVReal_le_shannonEntropyRVReal Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable
  have heq : condEntropyRVReal (fun p : Fin M × (Fin 1 → X) × (Fin 1 → Bool) ↦ p.1)
      (fun p ↦ p.2.1) P = shannonEntropyRVReal (fun p ↦ p.1) P := by
    change condEntropyRVReal (fun p ↦ p.1) (fun p ↦ (p.2.1 0, W₀ p)) P ≤ _ at hle_prod
    linarith
  exact blockSensingRate_eq_log_sub_condEntropy_of_indep K π
    ((condEntropyRVReal_eq_shannonEntropyRVReal_iff Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable).1 heq)

/-- **Strict gap counterexample for adaptive feedback on the physical GBP AWGN channel
(`lines 266–268` note)**: for $M = 2$, $\mathsf{Q} = 2$, $q = 1$, threshold $\nu = 3$
($2\nu = 6$, $0 < P_{\mathrm{FA}} < 1/2$), and budget $B = 16$, there exist a physical two-matrix
codebook `mat : Fin 2 → Matrix (Fin 2) (Fin 1) ℂ` (with `mat 0 = 0` and `mat 1` probing beam $0$
at $0 < P_{\mathrm{MD}} < 1/2$) and an admissible adaptive causal policy $\pi$ such that
$I(\underline{S}; Z^2 \mid \underline{X}^2) < \log 2 - H(\underline{S} \mid \underline{X}^2,
Z^2)$. -/
theorem exists_adaptive_blockSensingRate_lt_log_sub_condEntropy :
    ∃ (mat : Fin 2 → Matrix (Fin 2) (Fin 1) ℂ) (π : CausalInputPolicy 2 (Fin 2)),
      let K : Fin 2 → Fin 2 → PMF Bool := fun x s ↦ gbpMatrixFeedbackPMF 3 (mat x) s
      let cost : Fin 2 → ℝ := fun x ↦ gbpMatrixPower (mat x)
      mat 0 = 0 ∧
      0 < (K 0 0 true).toReal ∧ (K 0 0 true).toReal < 1 / 2 ∧
      0 < (K 1 0 false).toReal ∧ (K 1 0 false).toReal < 1 / 2 ∧
      π ∈ admissibleMarginalPolicies 2 2 K cost 16 ∧
      blockSensingRate 2 K π <
        Real.log 2 - condEntropyRVReal (fun p ↦ p.1) (fun p ↦ (p.2.1, p.2.2))
          (blockJointPMF 2 K π).toMeasure := by
  let X₁ : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun s _ ↦ if s = 0 then 4 else 0
  let mat : Fin 2 → Matrix (Fin 2) (Fin 1) ℂ := fun x ↦ if x = 0 then 0 else X₁
  let K : Fin 2 → Fin 2 → PMF Bool := fun x s ↦ gbpMatrixFeedbackPMF 3 (mat x) s
  let cost : Fin 2 → ℝ := fun x ↦ gbpMatrixPower (mat x)
  let π : CausalInputPolicy 2 (Fin 2) := fun t _ z_prev ↦
    match t with
    | ⟨0, _⟩ => PMF.pure 1
    | ⟨1, _⟩ => PMF.pure (if z_prev 0 then 1 else 0)
  have hK0_fa : (K 0 0 true).toReal = 1 - cdf (chiSquaredMeasure 2) 6 := by
    have hr0 : mat 0 0 = 0 := by ext k; simp [mat]
    have h := gbpMatrixFeedbackPMF_zero_row_toReal_true 3 (mat 0) 0 hr0
    rwa [show (2 : ℝ) * (1 : ℕ) = 2 by norm_num, show (2 : ℝ) * 3 = 6 by norm_num] at h
  have hK1_md : (K 1 0 false).toReal = cdf (noncentralChiSquaredMeasure 2 32) 6 := by
    have h := gbpMatrixFeedbackPMF_toReal_false 3 (mat 1) 0
    have hnorm : (2 : ℝ) * ∑ k : Fin 1, Complex.normSq (mat 1 0 k) = 32 := by
      simp [mat, X₁, Complex.normSq_ofNat]; norm_num
    have hnn : (⟨2 * ∑ k : Fin 1, Complex.normSq (mat 1 0 k),
        mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)⟩ : ℝ≥0) =
        32 := NNReal.eq hnorm
    rw [hnn, show (2 : ℝ) * (1 : ℕ) = 2 by norm_num, show (2 : ℝ) * 3 = 6 by norm_num] at h
    exact h
  have hK1_s1_fa : (K 1 1 true).toReal = 1 - cdf (chiSquaredMeasure 2) 6 := by
    have hr0 : mat 1 1 = 0 := by ext k; fin_cases k; simp [mat, X₁]
    have h := gbpMatrixFeedbackPMF_zero_row_toReal_true 3 (mat 1) 1 hr0
    rwa [show (2 : ℝ) * (1 : ℕ) = 2 by norm_num, show (2 : ℝ) * 3 = 6 by norm_num] at h
  have hK1_s0_det : (K 1 0 true).toReal = 1 - cdf (noncentralChiSquaredMeasure 2 32) 6 := by
    have hsum : (K 1 0 true).toReal + (K 1 0 false).toReal = 1 := by
      simpa [Fintype.sum_bool] using (K 1 0).sum_toReal_eq_one
    linarith [hK1_md]
  have hfa_bds := one_sub_cdf_chiSquaredMeasure_two_six_bounds
  have hmd_bds := cdf_noncentralChiSquaredMeasure_two_thirty_two_six_bounds
  have hadm : π ∈ admissibleMarginalPolicies 2 2 K cost 16 := by
    rw [mem_admissibleMarginalPolicies_iff]
    intro j
    have hcost_le : ∀ x : Fin 2, cost x ≤ 16 := fun x ↦ by
      fin_cases x
      · simp [cost, mat]
      · simp [cost, mat, X₁, gbpMatrixPower_def, Fin.sum_univ_two, Complex.normSq_ofNat]; norm_num
    calc ∑ p : Fin 2 × (Fin 2 → Fin 2) × (Fin 2 → Bool),
          (blockJointPMF 2 K π p).toReal * cost (p.2.1 j)
        ≤ ∑ p : Fin 2 × (Fin 2 → Fin 2) × (Fin 2 → Bool),
            (blockJointPMF 2 K π p).toReal * 16 :=
          Finset.sum_le_sum fun p _ ↦
            mul_le_mul_of_nonneg_left (hcost_le (p.2.1 j)) ENNReal.toReal_nonneg
      _ = (∑ p, (blockJointPMF 2 K π p).toReal) * 16 := (Finset.sum_mul _ _ 16).symm
      _ = 16 := by rw [(blockJointPMF 2 K π).sum_toReal_eq_one, one_mul]
  let P := (blockJointPMF 2 K π).toMeasure
  have hSX_eval : ∀ s : Fin 2,
      P.real ((fun p ↦ p.1) ⁻¹' {s} ∩ (fun p ↦ p.2.1) ⁻¹' {![1, 1]}) =
        (1 / 2 : ℝ) * (K 1 s true).toReal := fun s ↦ by
    have hdisj : Pairwise fun z₁ z₂ : Fin 2 → Bool ↦
        Disjoint ((fun p : Fin 2 × (Fin 2 → Fin 2) × (Fin 2 → Bool) ↦ p.1) ⁻¹' {s} ∩
            (fun p ↦ p.2.1) ⁻¹' {![1, 1]} ∩ (fun p ↦ p.2.2) ⁻¹' {z₁})
          ((fun p ↦ p.1) ⁻¹' {s} ∩ (fun p ↦ p.2.1) ⁻¹' {![1, 1]} ∩ (fun p ↦ p.2.2) ⁻¹' {z₂}) :=
      fun _ _ hz ↦ Set.disjoint_left.2 fun _ hp₁ hp₂ ↦ hz (hp₁.2.symm.trans hp₂.2)
    have hunion : (⋃ z : Fin 2 → Bool,
        (fun p : Fin 2 × (Fin 2 → Fin 2) × (Fin 2 → Bool) ↦ p.1) ⁻¹' {s} ∩
          (fun p ↦ p.2.1) ⁻¹' {![1, 1]} ∩ (fun p ↦ p.2.2) ⁻¹' {z}) =
        (fun p ↦ p.1) ⁻¹' {s} ∩ (fun p ↦ p.2.1) ⁻¹' {![1, 1]} := by ext p; simp
    conv_lhs => rw [← hunion]
    rw [measureReal_iUnion_fintype hdisj (fun _ ↦ MeasurableSet.of_discrete)]
    have hsing : ∀ z : Fin 2 → Bool,
        P.real ((fun p : Fin 2 × (Fin 2 → Fin 2) × (Fin 2 → Bool) ↦ p.1) ⁻¹' {s} ∩
            (fun p ↦ p.2.1) ⁻¹' {![1, 1]} ∩ (fun p ↦ p.2.2) ⁻¹' {z}) =
          if z 0 then (1 / 2 : ℝ) * ((K 1 s true).toReal * (K 1 s (z 1)).toReal) else 0 :=
      fun z ↦ by
        have hpre : (fun p : Fin 2 × (Fin 2 → Fin 2) × (Fin 2 → Bool) ↦ p.1) ⁻¹' {s} ∩
            (fun p ↦ p.2.1) ⁻¹' {![1, 1]} ∩ (fun p ↦ p.2.2) ⁻¹' {z} = {(s, ![1, 1], z)} := by
          ext ⟨s', x', z'⟩
          simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, Prod.mk.injEq]; tauto
        rw [hpre, Measure.real,
          (blockJointPMF 2 K π).toMeasure_apply_singleton _ (measurableSet_singleton _),
          blockJointPMF_apply, directedPolicyProb_def, Fin.prod_univ_two, Fin.prod_univ_two]
        have hd0 : π 0 (fun k ↦ (![1, 1] : Fin 2 → Fin 2) ⟨k.1, k.2.trans (0 : Fin 2).2⟩)
            (fun k ↦ z ⟨k.1, k.2.trans (0 : Fin 2).2⟩) 1 = 1 := by
          change PMF.pure (1 : Fin 2) 1 = 1; simp
        have hd1 : π 1 (fun k ↦ (![1, 1] : Fin 2 → Fin 2) ⟨k.1, k.2.trans (1 : Fin 2).2⟩)
            (fun k ↦ z ⟨k.1, k.2.trans (1 : Fin 2).2⟩) 1 = if z 0 then 1 else 0 := by
          change PMF.pure (if z 0 then (1 : Fin 2) else 0) 1 = _
          cases z 0 <;> simp
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hd0 hd1 ⊢
        rw [hd0, one_mul, hd1]
        cases hz0 : z 0
        · simp
        · simp only [↓reduceIte, mul_one, ENNReal.toReal_mul, ENNReal.toReal_inv, Nat.cast_ofNat]
          norm_num
    simp_rw [hsing]
    rw [← (Fin.consEquiv fun _ : Fin 2 ↦ Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Fin.consEquiv_apply, Fin.cons_zero, ↓reduceIte, Bool.false_eq_true,
      Finset.sum_const_zero, add_zero, Fin.cons_one]
    rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool]
    simp only [Equiv.funUnique_symm_apply]
    have hsum1 : (K 1 s true).toReal + (K 1 s false).toReal = 1 := by
      simpa [Fintype.sum_bool] using (K 1 s).sum_toReal_eq_one
    calc (1 / 2 : ℝ) * ((K 1 s true).toReal * (K 1 s true).toReal) +
          (1 / 2 : ℝ) * ((K 1 s true).toReal * (K 1 s false).toReal)
        = (1 / 2 : ℝ) * (K 1 s true).toReal * ((K 1 s true).toReal + (K 1 s false).toReal) := by
          ring
      _ = (1 / 2 : ℝ) * (K 1 s true).toReal := by rw [hsum1, mul_one]
  have hI_pos : 0 < condMutualInfoRVReal (fun p ↦ p.1) (fun p ↦ p.2.1) (fun _ ↦ ()) P := by
    have hnn := condMutualInfoRVReal_nonneg (U := fun p ↦ p.1) (V := fun p ↦ p.2.1)
      (W := fun _ ↦ ()) (P := P) Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    refine lt_of_le_of_ne hnn fun h0 ↦ ?_
    have heq := (condMutualInfoRVReal_eq_zero_iff Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable).1 h0.symm
      0 ![1, 1] ()
    have hU : (fun _ : Fin 2 × (Fin 2 → Fin 2) × (Fin 2 → Bool) ↦ ()) ⁻¹' {()} = Set.univ := by
      ext p; simp
    rw [← Set.inter_assoc, hU, Set.inter_univ, Set.inter_univ, Set.inter_univ, probReal_univ,
      mul_one] at heq
    have hS0 : P.real ((fun p ↦ p.1) ⁻¹' {(0 : Fin 2)}) = 1 / 2 := by
      rw [Measure.real_def, ← Measure.map_apply Measurable.of_discrete (measurableSet_singleton 0),
        PMF.toMeasure_map (hf := Measurable.of_discrete), map_fst_blockJointPMF,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton 0),
        PMF.uniformFintype_apply, Fintype.card_fin]
      norm_num
    have hX11 : P.real ((fun p ↦ p.2.1) ⁻¹' {![1, 1]}) =
        (1 / 2 : ℝ) * (K 1 0 true).toReal + (1 / 2 : ℝ) * (K 1 1 true).toReal := by
      have hdisj : Pairwise fun s₁ s₂ : Fin 2 ↦
          Disjoint ((fun p : Fin 2 × (Fin 2 → Fin 2) × (Fin 2 → Bool) ↦ p.1) ⁻¹' {s₁} ∩
              (fun p ↦ p.2.1) ⁻¹' {![1, 1]})
            ((fun p ↦ p.1) ⁻¹' {s₂} ∩ (fun p ↦ p.2.1) ⁻¹' {![1, 1]}) :=
        fun _ _ hs ↦ Set.disjoint_left.2 fun _ hp₁ hp₂ ↦ hs (hp₁.1.symm.trans hp₂.1)
      have hunion : (⋃ s : Fin 2,
          (fun p : Fin 2 × (Fin 2 → Fin 2) × (Fin 2 → Bool) ↦ p.1) ⁻¹' {s} ∩
            (fun p ↦ p.2.1) ⁻¹' {![1, 1]}) = (fun p ↦ p.2.1) ⁻¹' {![1, 1]} := by ext p; simp
      conv_lhs => rw [← hunion]
      rw [measureReal_iUnion_fintype hdisj (fun _ ↦ MeasurableSet.of_discrete), Fin.sum_univ_two,
        hSX_eval 0, hSX_eval 1]
    rw [hSX_eval 0, hS0, hX11] at heq
    linarith [hK1_s0_det, hK1_s1_fa, hfa_bds.2, hmd_bds.2]
  have hsub := condMutualInfoRVReal_eq_cond_sub
    (U := fun p : Fin 2 × (Fin 2 → Fin 2) × (Fin 2 → Bool) ↦ p.1)
    (V := fun p ↦ p.2.1) (W := fun _ ↦ ()) (P := P)
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable
  have hc0 : condEntropyRVReal (fun p : Fin 2 × (Fin 2 → Fin 2) × (Fin 2 → Bool) ↦ p.1)
      (fun _ ↦ ()) P = shannonEntropyRVReal (fun p ↦ p.1) P :=
    condEntropyRVReal_const_right _ Measurable.of_discrete.aemeasurable
  have hcomp : condEntropyRVReal (fun p : Fin 2 × (Fin 2 → Fin 2) × (Fin 2 → Bool) ↦ p.1)
      (fun p ↦ (p.2.1, ())) P =
      condEntropyRVReal (fun p : Fin 2 × (Fin 2 → Fin 2) × (Fin 2 → Bool) ↦ p.1)
        (fun p ↦ p.2.1) P := by
    let e : (Fin 2 → Fin 2) × Unit ≃ᵐ (Fin 2 → Fin 2) :=
      ⟨Equiv.prodPUnit _, Measurable.of_discrete, Measurable.of_discrete⟩
    change condEntropyRVReal _ _ P = condEntropyRVReal _ (e ∘ fun p ↦ (p.2.1, ())) P
    exact (condEntropyRVReal_comp_equiv_right e Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable).symm
  have hS := shannonEntropy_state_blockJointPMF K π
  have hrate := blockSensingRate_eq_condEntropy_sub K π
  refine ⟨mat, π, rfl, ?_, ?_, ?_, ?_, hadm, ?_⟩
  · linarith [hK0_fa, hfa_bds.1]
  · linarith [hK0_fa, hfa_bds.2]
  · linarith [hK1_md, hmd_bds.1]
  · linarith [hK1_md, hmd_bds.2]
  · rw [hc0, hcomp] at hsub
    have hS2 : shannonEntropyRVReal (fun p : Fin 2 × (Fin 2 → Fin 2) × (Fin 2 → Bool) ↦ p.1) P =
        Real.log 2 := by simpa using hS
    linarith [hI_pos, hsub, hS2, hrate]

/-- **Conditional data-processing inequality via Markov chain (line 332)**: whenever
$S - (X, T) - Z$ holds ($I(S; Z \mid X, T) = 0$), we have $I(S; Z \mid X) \le I(S; T \mid X)$. -/
theorem condMutualInfo_le_indicator_of_markov {Ω α β γ δ : Type*} [MeasurableSpace Ω]
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    [MeasurableSpace δ] [MeasurableSingletonClass δ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Ω → α} {X : Ω → β} {T : Ω → γ} {Z : Ω → δ}
    (hS : AEMeasurable S P) (hX : AEMeasurable X P)
    (hT : AEMeasurable T P) (hZ : AEMeasurable Z P)
    (hmarkov : condMutualInfoRVReal S Z (fun ω ↦ (X ω, T ω)) P = 0) :
    condMutualInfoRVReal S Z X P ≤ condMutualInfoRVReal S T X P := by
  have h1 := condMutualInfoRVReal_eq_cond_sub hS hZ hX
  have h2 := condMutualInfoRVReal_eq_cond_sub hS hT hX
  have hm := condMutualInfoRVReal_eq_cond_sub hS hZ (hX.prodMk hT)
  rw [hmarkov] at hm
  have hdrop : condEntropyRVReal S (fun ω ↦ (X ω, T ω)) P =
      condEntropyRVReal S (fun ω ↦ (Z ω, (X ω, T ω))) P := by linarith
  have hswap1 : condEntropyRVReal S (fun ω ↦ (T ω, X ω)) P =
      condEntropyRVReal S (fun ω ↦ (X ω, T ω)) P := by
    change condEntropyRVReal S (MeasurableEquiv.prodComm ∘ fun ω ↦ (X ω, T ω)) P = _
    exact condEntropyRVReal_comp_equiv_right MeasurableEquiv.prodComm hS (hX.prodMk hT)
  have hswap2 : condEntropyRVReal S (fun ω ↦ (Z ω, (X ω, T ω))) P =
      condEntropyRVReal S (fun ω ↦ (T ω, (Z ω, X ω))) P := by
    let e : (δ × (β × γ)) ≃ᵐ (γ × (δ × β)) :=
      ⟨{ toFun := fun ⟨z, x, t⟩ ↦ (t, z, x)
         invFun := fun ⟨t, z, x⟩ ↦ (z, x, t)
         left_inv := fun ⟨_, _, _⟩ ↦ rfl
         right_inv := fun ⟨_, _, _⟩ ↦ rfl },
       Measurable.of_discrete, Measurable.of_discrete⟩
    change _ = condEntropyRVReal S (e ∘ fun ω ↦ (Z ω, (X ω, T ω))) P
    exact (condEntropyRVReal_comp_equiv_right e hS (hZ.prodMk (hX.prodMk hT))).symm
  have hle : condEntropyRVReal S (fun ω ↦ (T ω, (Z ω, X ω))) P ≤
      condEntropyRVReal S (fun ω ↦ (Z ω, X ω)) P :=
    condEntropyRVReal_prod_right_le hS hT (hZ.prodMk hX)
  linarith

private lemma blockJointPMF_fiber_real {M Q : ℕ} [NeZero M] {X : Type*}
    [MeasurableSpace X] [MeasurableSingletonClass X] (K : X → Fin M → PMF Bool)
    (π : CausalInputPolicy Q X) (T : Fin M → X → Bool) (s : Fin M) (x : Fin Q → X)
    (t z : Fin Q → Bool) (w : ℝ)
    (hw : ∀ s' : Fin M, (fun j ↦ T s' (x j)) = t →
      ((M : ℝ≥0∞)⁻¹ * directedPolicyProb π x z * ∏ j : Fin Q, K (x j) s' (z j)).toReal = w) :
    (blockJointPMF M K π).toMeasure.real
        ((fun p ↦ p.1) ⁻¹' {s} ∩ ((fun p ↦ p.2.2) ⁻¹' {z} ∩
          (fun p ↦ (p.2.1, fun j ↦ T p.1 (p.2.1 j))) ⁻¹' {(x, t)})) =
      if (fun j ↦ T s (x j)) = t then w else 0 := by
  classical
  let P := (blockJointPMF M K π).toMeasure
  split_ifs with hst
  · have hset : (fun p : Fin M × (Fin Q → X) × (Fin Q → Bool) ↦ p.1) ⁻¹' {s} ∩
        ((fun p ↦ p.2.2) ⁻¹' {z} ∩
          (fun p ↦ (p.2.1, fun j ↦ T p.1 (p.2.1 j))) ⁻¹' {(x, t)}) = {(s, x, z)} := by
      ext ⟨s', x', z'⟩
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, Prod.mk.injEq]
      exact ⟨fun ⟨rfl, rfl, rfl, _⟩ ↦ ⟨rfl, rfl, rfl⟩,
        fun ⟨rfl, rfl, rfl⟩ ↦ ⟨rfl, rfl, rfl, hst⟩⟩
    rw [hset, Measure.real,
      (blockJointPMF M K π).toMeasure_apply_singleton _ (measurableSet_singleton _),
      blockJointPMF_apply, hw s hst]
  · have hset : (fun p : Fin M × (Fin Q → X) × (Fin Q → Bool) ↦ p.1) ⁻¹' {s} ∩
        ((fun p ↦ p.2.2) ⁻¹' {z} ∩
          (fun p ↦ (p.2.1, fun j ↦ T p.1 (p.2.1 j))) ⁻¹' {(x, t)}) = ∅ := by
      ext ⟨s', x', z'⟩
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, Prod.mk.injEq,
        mem_empty_iff_false, iff_false, not_and]
      rintro rfl rfl rfl hst'
      exact hst hst'
    simp [hset]

/-- **Indicator DPI for beam-alignment-factored channels (line 332)**: if the finite codebook
$X$ maps via `rowAction : X → Matrix (Fin M) (Fin q) ℂ` and $K(x, s)$ depends on $s$ solely through
`(x, trueAlignmentIndicator q s (rowAction x))`, then
$I(\underline{S}; Z^{\mathsf{Q}} \mid \underline{X}^{\mathsf{Q}}) \le
I(\underline{S}; T^{\mathsf{Q}} \mid \underline{X}^{\mathsf{Q}})$. -/
theorem blockSensingRate_le_indicator_of_factor {M Q q : ℕ} [NeZero M] {X : Type*} [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (rowAction : X → Matrix (Fin M) (Fin q) ℂ)
    (K : X → Fin M → PMF Bool) (K_ind : X → Bool → PMF Bool)
    (hfac : ∀ x s, K x s = K_ind x (trueAlignmentIndicator q s (rowAction x)))
    (π : CausalInputPolicy Q X) :
    let P := (blockJointPMF M K π).toMeasure
    blockSensingRate M K π ≤
      condMutualInfoRVReal (fun p ↦ p.1)
        (fun p ↦ trueAlignmentSeq q p.1 (fun j ↦ rowAction (p.2.1 j))) (fun p ↦ p.2.1) P := by
  classical
  let P := (blockJointPMF M K π).toMeasure
  let T_elt : Fin M → X → Bool := fun s x ↦ trueAlignmentIndicator q s (rowAction x)
  let S_fn : Fin M × (Fin Q → X) × (Fin Q → Bool) → Fin M := fun p ↦ p.1
  let X_fn : Fin M × (Fin Q → X) × (Fin Q → Bool) → (Fin Q → X) := fun p ↦ p.2.1
  let T_fn : Fin M × (Fin Q → X) × (Fin Q → Bool) → (Fin Q → Bool) :=
    fun p ↦ fun j ↦ T_elt p.1 (p.2.1 j)
  let Z_fn : Fin M × (Fin Q → X) × (Fin Q → Bool) → (Fin Q → Bool) := fun p ↦ p.2.2
  have hmarkov : condMutualInfoRVReal S_fn Z_fn (fun p ↦ (X_fn p, T_fn p)) P = 0 := by
    rw [condMutualInfoRVReal_eq_zero_iff Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]
    intro s z ⟨x, t⟩
    let w : (Fin Q → Bool) → ℝ := fun z' ↦
      ((M : ℝ≥0∞)⁻¹ * directedPolicyProb π x z' * ∏ j : Fin Q, K_ind (x j) (t j) (z' j)).toReal
    have hw : ∀ z' s', (fun j ↦ T_elt s' (x j)) = t →
        ((M : ℝ≥0∞)⁻¹ * directedPolicyProb π x z' * ∏ j : Fin Q, K (x j) s' (z' j)).toReal =
          w z' := fun z' s' hs' ↦ by
      have hprod : (∏ j : Fin Q, K (x j) s' (z' j)) = ∏ j : Fin Q, K_ind (x j) (t j) (z' j) :=
        Finset.prod_congr rfl fun j _ ↦ by
          have hj := congrFun hs' j
          dsimp only [T_elt] at hj
          rw [hfac, hj]
      rw [hprod]
    have h_szxt : P.real (S_fn ⁻¹' {s} ∩ (Z_fn ⁻¹' {z} ∩ (fun p ↦ (X_fn p, T_fn p)) ⁻¹' {(x, t)})) =
        if (fun j ↦ T_elt s (x j)) = t then w z else 0 :=
      blockJointPMF_fiber_real K π T_elt s x t z (w z) (hw z)
    have hpart_z : ∀ (s' : Fin M),
        P.real (S_fn ⁻¹' {s'} ∩ (fun p ↦ (X_fn p, T_fn p)) ⁻¹' {(x, t)}) =
          ∑ z' : Fin Q → Bool,
            P.real (S_fn ⁻¹' {s'} ∩ (Z_fn ⁻¹' {z'} ∩
              (fun p ↦ (X_fn p, T_fn p)) ⁻¹' {(x, t)})) := fun s' ↦ by
      have hdisj : Pairwise fun z₁ z₂ : Fin Q → Bool ↦
          Disjoint (S_fn ⁻¹' {s'} ∩ (Z_fn ⁻¹' {z₁} ∩ (fun p ↦ (X_fn p, T_fn p)) ⁻¹' {(x, t)}))
            (S_fn ⁻¹' {s'} ∩ (Z_fn ⁻¹' {z₂} ∩ (fun p ↦ (X_fn p, T_fn p)) ⁻¹' {(x, t)})) :=
        fun _ _ hz ↦ Set.disjoint_left.2 fun _ hp₁ hp₂ ↦ hz (hp₁.2.1.symm.trans hp₂.2.1)
      have hunion : (⋃ z' : Fin Q → Bool,
          S_fn ⁻¹' {s'} ∩ (Z_fn ⁻¹' {z'} ∩ (fun p ↦ (X_fn p, T_fn p)) ⁻¹' {(x, t)})) =
          S_fn ⁻¹' {s'} ∩ (fun p ↦ (X_fn p, T_fn p)) ⁻¹' {(x, t)} := by ext p; simp [Z_fn]
      conv_lhs => rw [← hunion]
      rw [measureReal_iUnion_fintype hdisj (fun _ ↦ MeasurableSet.of_discrete)]
    have h_sxt' : ∀ s' : Fin M,
        P.real (S_fn ⁻¹' {s'} ∩ (fun p ↦ (X_fn p, T_fn p)) ⁻¹' {(x, t)}) =
          if (fun j ↦ T_elt s' (x j)) = t then ∑ z' : Fin Q → Bool, w z' else 0 := by
      intro s'; rw [hpart_z s']
      trans ∑ z' : Fin Q → Bool, if (fun j ↦ T_elt s' (x j)) = t then w z' else 0
      · exact Finset.sum_congr rfl fun z' _ ↦
          blockJointPMF_fiber_real K π T_elt s' x t z' (w z') (hw z')
      · split_ifs <;> simp
    have hpart_s : ∀ A : Set (Fin M × (Fin Q → X) × (Fin Q → Bool)),
        P.real A = ∑ s' : Fin M, P.real (S_fn ⁻¹' {s'} ∩ A) := fun A ↦ by
      have hdisj : Pairwise fun s₁ s₂ : Fin M ↦
          Disjoint (S_fn ⁻¹' {s₁} ∩ A) (S_fn ⁻¹' {s₂} ∩ A) :=
        fun _ _ hs ↦ Set.disjoint_left.2 fun _ hp₁ hp₂ ↦ hs (hp₁.1.symm.trans hp₂.1)
      have hunion : (⋃ s' : Fin M, S_fn ⁻¹' {s'} ∩ A) = A := by ext p; simp [S_fn]
      conv_lhs => rw [← hunion]
      rw [measureReal_iUnion_fintype hdisj (fun _ ↦ MeasurableSet.of_discrete)]
    let countT : ℝ := (Finset.univ.filter fun s' : Fin M ↦ (fun j ↦ T_elt s' (x j)) = t).card
    have h_zxt :
        P.real (Z_fn ⁻¹' {z} ∩ (fun p ↦ (X_fn p, T_fn p)) ⁻¹' {(x, t)}) = countT * w z := by
      rw [hpart_s]
      trans ∑ s' : Fin M, if (fun j ↦ T_elt s' (x j)) = t then w z else 0
      · exact Finset.sum_congr rfl fun s' _ ↦
          blockJointPMF_fiber_real K π T_elt s' x t z (w z) (hw z)
      · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have h_xt : P.real ((fun p ↦ (X_fn p, T_fn p)) ⁻¹' {(x, t)}) =
        countT * ∑ z' : Fin Q → Bool, w z' := by
      rw [hpart_s]; simp_rw [h_sxt', ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      dsimp only [countT]
    rw [h_szxt, h_sxt' s, h_xt, h_zxt]
    split_ifs <;> ring
  exact condMutualInfo_le_indicator_of_markov Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable hmarkov

/-- **Counterexample to unguarded indicator DPI on the physical GBP AWGN channel (`line 332`
note)**: for $M = 2$, $q = 1$, $\mathsf{Q} = 1$, and threshold $\nu = 3$ ($2\nu = 6$,
$P_{\mathrm{FA}} < 1/2$), probing both beams simultaneously with distinct nonzero amplitudes
($1$ on beam $0$ and $4$ on beam $1$) forces `trueAlignmentIndicator` to be identically `true`
($I(\underline{S}; T^1 \mid \underline{X}^1) = 0$), while the physical energy-threshold feedback
kernel `gbpMatrixFeedbackPMF 3` achieves $0 < I(\underline{S}; Z^1 \mid \underline{X}^1)$. -/
theorem exists_unequal_power_dpi_counterexample :
    ∃ (rowAction : Fin 1 → Matrix (Fin 2) (Fin 1) ℂ) (π : CausalInputPolicy 1 (Fin 1)),
      let K : Fin 1 → Fin 2 → PMF Bool := fun x s ↦ gbpMatrixFeedbackPMF 3 (rowAction x) s
      1 - cdf (chiSquaredMeasure 2) (2 * 3) < 1 / 2 ∧
      (∀ (x : Fin 1) (s : Fin 2), trueAlignmentIndicator 1 s (rowAction x) = true) ∧
      condMutualInfoRVReal (fun p ↦ p.1)
        (fun p ↦ trueAlignmentSeq 1 p.1 (fun j ↦ rowAction (p.2.1 j))) (fun p ↦ p.2.1)
        (blockJointPMF 2 K π).toMeasure = 0 ∧
      0 < blockSensingRate 2 K π ∧
      condMutualInfoRVReal (fun p ↦ p.1)
        (fun p ↦ trueAlignmentSeq 1 p.1 (fun j ↦ rowAction (p.2.1 j))) (fun p ↦ p.2.1)
        (blockJointPMF 2 K π).toMeasure < blockSensingRate 2 K π := by
  let X₀ : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun s _ ↦ if s = 0 then 1 else 4
  let rowAction : Fin 1 → Matrix (Fin 2) (Fin 1) ℂ := fun _ ↦ X₀
  let K : Fin 1 → Fin 2 → PMF Bool := fun x s ↦ gbpMatrixFeedbackPMF 3 (rowAction x) s
  let π : CausalInputPolicy 1 (Fin 1) := fun _ _ _ ↦ PMF.pure 0
  have hfa : 1 - cdf (chiSquaredMeasure 2) (2 * 3) < 1 / 2 := by
    rw [show (2 : ℝ) * 3 = 6 by norm_num]
    linarith [one_sub_cdf_chiSquaredMeasure_two_six_bounds.2]
  have hT_true : ∀ (x : Fin 1) (s : Fin 2), trueAlignmentIndicator 1 s (rowAction x) = true := by
    intro _ s
    rw [trueAlignmentIndicator_eq_true_iff_of_pos one_pos]
    fin_cases s
    · intro h; simpa [rowAction, X₀] using congrFun h 0
    · intro h; simpa [rowAction, X₀] using congrFun h 0
  let P := (blockJointPMF 2 K π).toMeasure
  have hT_const : (fun p : Fin 2 × (Fin 1 → Fin 1) × (Fin 1 → Bool) ↦
      trueAlignmentSeq 1 p.1 (fun j ↦ rowAction (p.2.1 j))) = fun _ _ ↦ true := by
    funext p j; simp [trueAlignmentSeq_apply, hT_true]
  have hI_T : condMutualInfoRVReal (fun p ↦ p.1)
      (fun p ↦ trueAlignmentSeq 1 p.1 (fun j ↦ rowAction (p.2.1 j))) (fun p ↦ p.2.1) P = 0 := by
    rw [hT_const, condMutualInfoRVReal_eq_cond_sub Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]
    have hle1 := condEntropyRVReal_le_comp_right
      (U := fun p : Fin 2 × (Fin 1 → Fin 1) × (Fin 1 → Bool) ↦ p.1)
      (V := fun p ↦ (fun _ : Fin 1 ↦ true, p.2.1)) (P := P)
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
      (h := Prod.snd) Measurable.of_discrete
    have hle2 := condEntropyRVReal_le_comp_right
      (U := fun p : Fin 2 × (Fin 1 → Fin 1) × (Fin 1 → Bool) ↦ p.1)
      (V := fun p ↦ p.2.1) (P := P)
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
      (h := fun x : Fin 1 → Fin 1 ↦ (fun _ : Fin 1 ↦ true, x)) Measurable.of_discrete
    have hcomp1 : (Prod.snd ∘ fun p : Fin 2 × (Fin 1 → Fin 1) × (Fin 1 → Bool) ↦
        (fun _ : Fin 1 ↦ true, p.2.1)) = fun p ↦ p.2.1 := rfl
    have hcomp2 : ((fun x : Fin 1 → Fin 1 ↦ (fun _ : Fin 1 ↦ true, x)) ∘
        fun p : Fin 2 × (Fin 1 → Fin 1) × (Fin 1 → Bool) ↦ p.2.1) =
        fun p ↦ (fun _ : Fin 1 ↦ true, p.2.1) := rfl
    rw [hcomp1] at hle1; rw [hcomp2] at hle2; linarith
  have hK0_false : (19 / 60 : ℝ) < (K 0 0 false).toReal := by
    have h := gbpMatrixFeedbackPMF_toReal_false 3 (rowAction 0) 0
    have hnorm : (2 : ℝ) * ∑ k : Fin 1, Complex.normSq (rowAction 0 0 k) = 2 := by
      simp [rowAction, X₀]
    have hnn : (⟨2 * ∑ k : Fin 1, Complex.normSq (rowAction 0 0 k),
        mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)⟩ : ℝ≥0) =
        2 := NNReal.eq hnorm
    rw [hnn, show (2 : ℝ) * (1 : ℕ) = 2 by norm_num, show (2 : ℝ) * 3 = 6 by norm_num] at h
    have hsum := hasSum_cdf_noncentralChiSquaredMeasure (k := 2) (by norm_num) 2 6
    have hw_nn : ∀ n : ℕ, 0 ≤ (Real.exp (-(2 : ℝ) / 2) * ((2 : ℝ) / 2) ^ n / (n.factorial : ℝ)) *
        cdf (chiSquaredMeasure (2 + 2 * (n : ℝ))) 6 := fun n ↦ by
      let _ := isProbabilityMeasure_chiSquaredMeasure (by positivity : (0 : ℝ) ≤ 2 + 2 * (n : ℝ))
      exact mul_nonneg (by positivity) (cdf_nonneg _ _)
    have hle0 := sum_le_hasSum ({0} : Finset ℕ) (fun n _ ↦ hw_nn n) hsum
    rw [Finset.sum_singleton] at hle0
    have hsimp0 : Real.exp (-1) * cdf (chiSquaredMeasure 2) 6 =
        Real.exp (-(2 : ℝ) / 2) * ((2 : ℝ) / 2) ^ 0 / ((0 : ℕ).factorial : ℝ) *
          cdf (chiSquaredMeasure (2 + 2 * ((0 : ℕ) : ℝ))) 6 := by norm_num [Nat.factorial]
    have hexp_gt : (1 / 3 : ℝ) < Real.exp (-1) := by
      rw [Real.exp_neg]
      exact (lt_inv_comm₀ (by norm_num) (Real.exp_pos 1)).2 (by linarith [Real.exp_one_lt_d9])
    have hc6 : (19 / 20 : ℝ) ≤ cdf (chiSquaredMeasure 2) 6 := by
      linarith [one_sub_cdf_chiSquaredMeasure_two_six_bounds.2]
    have hmul : (19 / 60 : ℝ) < Real.exp (-1) * cdf (chiSquaredMeasure 2) 6 :=
      calc (19 / 60 : ℝ) = (1 / 3) * (19 / 20) := by norm_num
        _ < Real.exp (-1) * (19 / 20) := mul_lt_mul_of_pos_right hexp_gt (by norm_num)
        _ ≤ Real.exp (-1) * cdf (chiSquaredMeasure 2) 6 :=
          mul_le_mul_of_nonneg_left hc6 (Real.exp_pos (-1)).le
    change (19 / 60 : ℝ) < (gbpMatrixFeedbackPMF 3 (rowAction 0) 0 false).toReal
    rw [h]
    exact hmul.trans_le (hsimp0.symm ▸ hle0)
  have hK1_false : (K 0 1 false).toReal ≤ 1 / 20 := by
    have h := gbpMatrixFeedbackPMF_toReal_false 3 (rowAction 0) 1
    have hnorm : (2 : ℝ) * ∑ k : Fin 1, Complex.normSq (rowAction 0 1 k) = 32 := by
      simp [rowAction, X₀, Complex.normSq_ofNat]; norm_num
    have hnn : (⟨2 * ∑ k : Fin 1, Complex.normSq (rowAction 0 1 k),
        mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)⟩ : ℝ≥0) =
        32 := NNReal.eq hnorm
    rw [hnn, show (2 : ℝ) * (1 : ℕ) = 2 by norm_num, show (2 : ℝ) * 3 = 6 by norm_num] at h
    change (gbpMatrixFeedbackPMF 3 (rowAction 0) 1 false).toReal ≤ 1 / 20
    rw [h]
    exact cdf_noncentralChiSquaredMeasure_two_thirty_two_six_bounds.2
  have hrate_pos : 0 < blockSensingRate 2 K π := by
    rw [blockSensingRate_def]
    have hnn := condMutualInfoRVReal_nonneg (U := fun p ↦ p.1) (V := fun p ↦ p.2.2)
      (W := fun p ↦ p.2.1) (P := P) Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    refine lt_of_le_of_ne hnn fun h0 ↦ ?_
    have heq := (condMutualInfoRVReal_eq_zero_iff Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable).1 h0.symm
      0 (fun _ ↦ false) (fun _ ↦ 0)
    have hX_univ : (fun p : Fin 2 × (Fin 1 → Fin 1) × (Fin 1 → Bool) ↦ p.2.1) ⁻¹'
        {fun _ ↦ 0} = Set.univ := by
      ext ⟨_, x, _⟩; simp only [mem_preimage, mem_singleton_iff, mem_univ, iff_true]
      funext j; exact Subsingleton.elim _ _
    rw [hX_univ, Set.inter_univ, Set.inter_univ, probReal_univ, mul_one] at heq
    have hsing : ∀ (s : Fin 2) (zb : Bool),
        P.real ((fun p ↦ p.1) ⁻¹' {s} ∩ (fun p ↦ p.2.2) ⁻¹' {fun _ ↦ zb}) =
          (1 / 2 : ℝ) * (K 0 s zb).toReal := fun s zb ↦ by
      have hset : (fun p : Fin 2 × (Fin 1 → Fin 1) × (Fin 1 → Bool) ↦ p.1) ⁻¹' {s} ∩
          (fun p ↦ p.2.2) ⁻¹' {fun _ ↦ zb} = {(s, fun _ ↦ 0, fun _ ↦ zb)} := by
        ext ⟨s', x', z'⟩
        simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, Prod.mk.injEq]
        refine ⟨fun ⟨rfl, rfl⟩ ↦ ⟨rfl, funext fun _ ↦ Subsingleton.elim _ _, rfl⟩,
          fun ⟨rfl, _, rfl⟩ ↦ ⟨rfl, rfl⟩⟩
      rw [hset, Measure.real,
        (blockJointPMF 2 K π).toMeasure_apply_singleton _ (measurableSet_singleton _),
        blockJointPMF_apply, directedPolicyProb_def, Fin.prod_univ_one, Fin.prod_univ_one]
      have hd0 : π 0 (fun k ↦ (fun _ : Fin 1 ↦ (0 : Fin 1)) ⟨k.1, k.2.trans (0 : Fin 1).2⟩)
          (fun k ↦ (fun _ : Fin 1 ↦ zb) ⟨k.1, k.2.trans (0 : Fin 1).2⟩) 0 = 1 := by
        change PMF.pure (0 : Fin 1) 0 = 1; simp
      rw [hd0, mul_one, ENNReal.toReal_mul, ENNReal.toReal_inv, Nat.cast_ofNat]
      norm_num
    have hS0 : P.real ((fun p ↦ p.1) ⁻¹' {(0 : Fin 2)}) = 1 / 2 := by
      rw [Measure.real_def, ← Measure.map_apply Measurable.of_discrete (measurableSet_singleton 0),
        PMF.toMeasure_map (hf := Measurable.of_discrete), map_fst_blockJointPMF,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton 0),
        PMF.uniformFintype_apply, Fintype.card_fin]
      norm_num
    have hZf : P.real ((fun p ↦ p.2.2) ⁻¹' {fun _ : Fin 1 ↦ false}) =
        (1 / 2 : ℝ) * (K 0 0 false).toReal + (1 / 2 : ℝ) * (K 0 1 false).toReal := by
      have hdisj : Pairwise fun s₁ s₂ : Fin 2 ↦
          Disjoint ((fun p : Fin 2 × (Fin 1 → Fin 1) × (Fin 1 → Bool) ↦ p.1) ⁻¹' {s₁} ∩
              (fun p ↦ p.2.2) ⁻¹' {fun _ ↦ false})
            ((fun p ↦ p.1) ⁻¹' {s₂} ∩ (fun p ↦ p.2.2) ⁻¹' {fun _ ↦ false}) :=
        fun _ _ hs ↦ Set.disjoint_left.2 fun _ hp₁ hp₂ ↦ hs (hp₁.1.symm.trans hp₂.1)
      have hunion : (⋃ s : Fin 2,
          (fun p : Fin 2 × (Fin 1 → Fin 1) × (Fin 1 → Bool) ↦ p.1) ⁻¹' {s} ∩
            (fun p ↦ p.2.2) ⁻¹' {fun _ ↦ false}) =
          (fun p ↦ p.2.2) ⁻¹' {fun _ ↦ false} := by ext p; simp
      conv_lhs => rw [← hunion]
      rw [measureReal_iUnion_fintype hdisj (fun _ ↦ MeasurableSet.of_discrete), Fin.sum_univ_two,
        hsing 0 false, hsing 1 false]
    rw [hsing 0 false, hS0, hZf] at heq
    linarith
  exact ⟨rowAction, π, hfa, hT_true, hI_T, hrate_pos, by rwa [hI_T]⟩

end SensingIdentitiesAndDPI

end Papers.arxiv_2508_20997

end
