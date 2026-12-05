module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samya Praharaj, Koulik Khamaru, "On
   Instability of Minimax Optimal Optimism-Based Bandit Algorithms", arXiv:2511.18750 (v1),
   https://arxiv.org/abs/2511.18750. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_18750.BatchedNonNormality
public import Papers.arxiv_2511_18750.BatchedWeakLimits
public import TauCeti.Probability.Distributions.Gaussian.Basic

import Papers.arxiv_2511_18750.BatchedConcentration
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Appendix B Errata and Degenerate Normal Cases for Batched Bandits

This module formalizes the verified discrepancies and degenerate boundary cases in Appendix B
(`append-instab-non-norm`, `main.tex:1655-1827`) of `arXiv:2511.18750v1`.

## Main declarations

* `Papers.«arxiv-2511.18750».thompson_literal_normal_of_const_pi`,
  `Papers.«arxiv-2511.18750».thompson_literal_mean_zero_of_symm_clip`: errata showing the literal
  Thompson limit formula in `main.tex:1711` is `N(0, 1)` for constant `π_*` and mean-zero for
  symmetric clipping `π_min + π_max = 1`, whereas `thompsonLimitRV` has negative mean.
* `Papers.«arxiv-2511.18750».etcLimitRV_one_law`,
  `Papers.«arxiv-2511.18750».thompsonLimitRV_diag_law`,
  `Papers.«arxiv-2511.18750».ucbLimitRV_half_law`: degenerate parameter values (`ε = 1`,
  `π_min = π_max`, `π_max = 1/2`) yielding standard normal limits.
* `Papers.«arxiv-2511.18750».etc_literal_scaling_erratum`,
  `Papers.«arxiv-2511.18750».ucb_literal_scaling_erratum`,
  `Papers.«arxiv-2511.18750».batched_epoch2_half_pull_sub_tendsto`: scaling errata showing
  `n_{0,T}/T` concentrates around `1/4 + p₂(T)/2` rather than `1/4 + ε/2` or `1/4 + (1 - π_max)`
  (`main.tex:1755, 1765, 1773, 1780, 1822-1823`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2511_18750

section AppendixBErrata

private theorem stdGaussian_map_inner_eq_gaussianReal {v : EuclideanSpace ℝ (Fin 4)}
    (hv : ‖v‖ = 1) :
    (stdGaussian (EuclideanSpace ℝ (Fin 4))).map (fun z ↦ inner ℝ v z) = gaussianReal 0 1 := by
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin 4)) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 4))) v
  have hL : (fun z ↦ inner ℝ v z) = ⇑L := rfl
  have hvar : Var[L; stdGaussian (EuclideanSpace ℝ (Fin 4))] = 1 := by
    rw [variance_dual_stdGaussian]; simp [L, hv]
  have hmap := IsGaussian.map_eq_gaussianReal (μ := stdGaussian (EuclideanSpace ℝ (Fin 4))) L
  simp only [integral_strongDual_stdGaussian, hvar, Real.toNNReal_one] at hmap
  rwa [hL]

/-- **Appendix B Erratum (`main.tex:1711`)**: for any constant `π_* ∈ [0, 1]` (in particular
`(0, 1)`), the literal formula printed in `main.tex:1711` has law `gaussianReal 0 1`! -/
theorem thompson_literal_normal_of_const_pi {piStar : ℝ} (h0 : 0 ≤ piStar) (h1 : piStar ≤ 1) :
    (stdGaussian (EuclideanSpace ℝ (Fin 4))).map (thompsonLiteralRV (fun _ ↦ piStar)) =
      gaussianReal 0 1 := by
  let c0 := √((1 / 2 + 1 - piStar) / (1 + 2 * piStar)) * √(1 / 2)
  let c1 := √((1 / 2 + piStar) / (3 - 2 * piStar)) * √(1 / 2)
  let c2 := √((1 / 2 + 1 - piStar) / (1 + 2 * piStar)) * √piStar
  let c3 := √((1 / 2 + piStar) / (3 - 2 * piStar)) * √(1 - piStar)
  let v : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![c0, -c1, c2, -c3]
  have hinner : thompsonLiteralRV (fun _ ↦ piStar) = fun z ↦ inner ℝ v z := by
    ext z; simp only [thompsonLiteralRV_apply, v, Fin.sum_univ_four, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, inner, RCLike.re_to_real, star_trivial]
    dsimp [c0, c1, c2, c3]; ring
  have hv_sq : ‖v‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
    have hv0 : v.ofLp 0 = c0 := rfl
    have hv1 : v.ofLp 1 = -c1 := rfl
    have hv2 : v.ofLp 2 = c2 := rfl
    have hv3 : v.ofLp 3 = -c3 := rfl
    rw [hv0, hv1, hv2, hv3, neg_sq, neg_sq]
    have h02 : c0 ^ 2 + c2 ^ 2 = (3 / 2 - piStar) / 2 := by
      dsimp [c0, c2]; rw [mul_pow, mul_pow,
        Real.sq_sqrt (div_nonneg (by linarith) (by linarith)),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2), Real.sq_sqrt h0]
      field_simp [show (1 + 2 * piStar : ℝ) ≠ 0 by linarith]; ring
    have h13 : c1 ^ 2 + c3 ^ 2 = (1 / 2 + piStar) / 2 := by
      dsimp [c1, c3]; rw [mul_pow, mul_pow,
        Real.sq_sqrt (div_nonneg (by linarith) (by linarith)),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2), Real.sq_sqrt (by linarith)]
      field_simp [show (3 - 2 * piStar : ℝ) ≠ 0 by linarith]; ring
    linarith
  have hv : ‖v‖ = 1 := by nlinarith [norm_nonneg v, hv_sq]
  rw [hinner]
  exact stdGaussian_map_inner_eq_gaussianReal hv

/-- **Appendix B Erratum (`main.tex:1711`, symmetric random clipping)**: even when `π_*` is the
random limiting clipped posterior `thompsonClipProb piMin piMax` with `π_min + π_max = 1`, the
literal formula in `main.tex:1711` is odd under `(Z₁, Z₂, Z₃, Z₄) ↦ (Z₂, Z₁, Z₄, Z₃)` and hence
has expectation `0`, whereas the true limit `thompsonLimitRV piMin piMax` has negative mean. -/
theorem thompson_literal_mean_zero_of_symm_clip {piMin piMax : ℝ} (h0 : 0 < piMin)
    (hlt : piMin < piMax) (h1 : piMax < 1) (hsymm : piMin + piMax = 1) :
    (∫ z, thompsonLiteralRV (thompsonClipProb piMin piMax) z
        ∂(stdGaussian (EuclideanSpace ℝ (Fin 4))) = 0) ∧
      (∫ z, thompsonLimitRV piMin piMax z ∂(stdGaussian (EuclideanSpace ℝ (Fin 4))) < 0) := by
  let swapLin : EuclideanSpace ℝ (Fin 4) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    { toFun := fun z ↦ WithLp.toLp 2 ![z.ofLp 1, z.ofLp 0, z.ofLp 3, z.ofLp 2]
      invFun := fun z ↦ WithLp.toLp 2 ![z.ofLp 1, z.ofLp 0, z.ofLp 3, z.ofLp 2]
      left_inv := fun z ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun z ↦ by ext i; fin_cases i <;> rfl
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }
  let swap4 : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    LinearIsometryEquiv.ofBounds swapLin
      (fun x ↦ by
        rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
          EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_four]
        change x.ofLp 1 ^ 2 + x.ofLp 0 ^ 2 + x.ofLp 3 ^ 2 + x.ofLp 2 ^ 2 ≤
          x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 + x.ofLp 2 ^ 2 + x.ofLp 3 ^ 2
        linarith)
      (fun y ↦ by
        rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
          EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_four]
        change y.ofLp 1 ^ 2 + y.ofLp 0 ^ 2 + y.ofLp 3 ^ 2 + y.ofLp 2 ^ 2 ≤
          y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2 + y.ofLp 2 ^ 2 + y.ofLp 3 ^ 2
        linarith)
  have hpi_swap (z : EuclideanSpace ℝ (Fin 4)) :
      thompsonClipProb piMin piMax (swap4 z) = 1 - thompsonClipProb piMin piMax z := by
    have hs0 : (swap4 z).ofLp 0 = z.ofLp 1 := rfl
    have hs1 : (swap4 z).ofLp 1 = z.ofLp 0 := rfl
    simp only [thompsonClipProb_def, hs0, hs1]
    rw [show (z.ofLp 1 - z.ofLp 0) / √2 = -((z.ofLp 0 - z.ofLp 1) / √2) by ring,
      TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
    set c := cdf (gaussianReal 0 1) ((z.ofLp 0 - z.ofLp 1) / √2)
    have hp1 : piMin = 1 - piMax := by linarith
    have hp2 : piMax = 1 - piMin := by linarith
    rcases le_or_gt c piMin with hcm | hcm
    · rw [min_eq_right (hcm.trans hlt.le), max_eq_left hcm,
        min_eq_left (by linarith : piMax ≤ 1 - c), max_eq_right hlt.le]; linarith
    · rcases le_or_gt piMax c with hcp | hcp
      · rw [min_eq_left hcp, max_eq_right hlt.le,
          min_eq_right (by linarith : 1 - c ≤ piMax), max_eq_left (by linarith)]; linarith
      · rw [min_eq_right hcp.le, max_eq_right hcm.le,
          min_eq_right (by linarith : 1 - c ≤ piMax), max_eq_right (by linarith)]
  have hodd (z : EuclideanSpace ℝ (Fin 4)) :
      thompsonLiteralRV (thompsonClipProb piMin piMax) (swap4 z) =
        - thompsonLiteralRV (thompsonClipProb piMin piMax) z := by
    rw [thompsonLiteralRV_apply, thompsonLiteralRV_apply, hpi_swap z]
    have hs0 : (swap4 z).ofLp 0 = z.ofLp 1 := rfl
    have hs1 : (swap4 z).ofLp 1 = z.ofLp 0 := rfl
    have hs2 : (swap4 z).ofLp 2 = z.ofLp 3 := rfl
    have hs3 : (swap4 z).ofLp 3 = z.ofLp 2 := rfl
    rw [hs0, hs1, hs2, hs3]
    set p := thompsonClipProb piMin piMax z
    have h1_p : 1 / 2 + 1 - (1 - p) = 1 / 2 + p := by ring
    have h2_p : 1 + 2 * (1 - p) = 3 - 2 * p := by ring
    have h3_p : 1 / 2 + (1 - p) = 1 / 2 + 1 - p := by ring
    have h4_p : 3 - 2 * (1 - p) = 1 + 2 * p := by ring
    have h5_p : 1 - (1 - p) = p := by ring
    rw [h1_p, h2_p, h3_p, h4_p, h5_p]; ring
  have hmeas : Measurable (thompsonLiteralRV (thompsonClipProb piMin piMax)) := by
    have hc : ∀ i : Fin 4, Measurable fun z : EuclideanSpace ℝ (Fin 4) ↦ z.ofLp i :=
      fun i ↦ (PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) i).measurable
    have hp := measurable_thompsonClipProb piMin piMax
    rw [show thompsonLiteralRV (thompsonClipProb piMin piMax) = fun z ↦
        √((1 / 2 + 1 - thompsonClipProb piMin piMax z) /
          (1 + 2 * thompsonClipProb piMin piMax z)) *
          (√(1 / 2) * z.ofLp 0 + √(thompsonClipProb piMin piMax z) * z.ofLp 2) -
        √((1 / 2 + thompsonClipProb piMin piMax z) /
          (3 - 2 * thompsonClipProb piMin piMax z)) *
          (√(1 / 2) * z.ofLp 1 + √(1 - thompsonClipProb piMin piMax z) * z.ofLp 3)
      from funext fun z ↦ thompsonLiteralRV_apply _ z]
    exact ((Real.continuous_sqrt.measurable.comp
        (((measurable_const.sub hp).div (measurable_const.add (hp.const_mul 2))))).mul
        ((measurable_const.mul (hc 0)).add
          ((Real.continuous_sqrt.measurable.comp hp).mul (hc 2)))).sub
      ((Real.continuous_sqrt.measurable.comp
        (((measurable_const.add hp).div (measurable_const.sub (hp.const_mul 2))))).mul
        ((measurable_const.mul (hc 1)).add
          ((Real.continuous_sqrt.measurable.comp (measurable_const.sub hp)).mul (hc 3))))
  have hint_eq : ∫ z, thompsonLiteralRV (thompsonClipProb piMin piMax) z
      ∂(stdGaussian (EuclideanSpace ℝ (Fin 4))) =
      ∫ z, thompsonLiteralRV (thompsonClipProb piMin piMax) (swap4 z)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin 4))) := by
    conv_lhs => rw [← stdGaussian_map swap4,
      integral_map swap4.continuous.measurable.aemeasurable hmeas.aestronglyMeasurable]
  simp_rw [hodd, integral_neg] at hint_eq
  exact ⟨by linarith, (thompsonLimitRV_not_gaussianReal h0 hlt h1).1⟩

/-- **Degenerate normal case (`ε = 1` for ETC)**: `etcLimitRV 1` has law `gaussianReal 0 1`. -/
theorem etcLimitRV_one_law :
    (stdGaussian (EuclideanSpace ℝ (Fin 4))).map (etcLimitRV 1) = gaussianReal 0 1 := by
  let v : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![√(1 / 2 : ℝ), 0, -√(1 / 2 : ℝ), 0]
  have hv0 : v.ofLp 0 = √(1 / 2 : ℝ) := rfl
  have hv1 : v.ofLp 1 = 0 := rfl
  have hv2 : v.ofLp 2 = -√(1 / 2 : ℝ) := rfl
  have hv3 : v.ofLp 3 = 0 := rfl
  have hinner : etcLimitRV 1 = fun z ↦ inner ℝ v z := by
    ext z; simp only [etcLimitRV_apply, Fin.sum_univ_four, inner, RCLike.re_to_real, star_trivial,
      hv0, hv1, hv2, hv3]
    norm_num; ring
  have hv_sq : ‖v‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, hv0, hv1, hv2, hv3]
    norm_num [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hv : ‖v‖ = 1 := by nlinarith [norm_nonneg v, hv_sq]
  rw [hinner]
  exact stdGaussian_map_inner_eq_gaussianReal hv

/-- **Degenerate normal case (`π_min = π_max` for Thompson)**: for `π₀ ∈ [0, 1]`,
`thompsonLimitRV pi0 pi0` has law `gaussianReal 0 1`. -/
theorem thompsonLimitRV_diag_law {pi0 : ℝ} (h0 : 0 ≤ pi0) :
    (stdGaussian (EuclideanSpace ℝ (Fin 4))).map (thompsonLimitRV pi0 pi0) = gaussianReal 0 1 := by
  let v : EuclideanSpace ℝ (Fin 4) :=
    WithLp.toLp 2 ![√((1 / 2) / (1 / 2 + pi0)), 0, √(pi0 / (1 / 2 + pi0)), 0]
  have hv0 : v.ofLp 0 = √((1 / 2) / (1 / 2 + pi0)) := rfl
  have hv1 : v.ofLp 1 = 0 := rfl
  have hv2 : v.ofLp 2 = √(pi0 / (1 / 2 + pi0)) := rfl
  have hv3 : v.ofLp 3 = 0 := rfl
  have hinner : thompsonLimitRV pi0 pi0 = fun z ↦ inner ℝ v z := by
    ext z; simp only [thompsonLimitRV_apply, thompsonClipProb_def, Fin.sum_univ_four, inner,
      RCLike.re_to_real, star_trivial, hv0, hv1, hv2, hv3]
    have hclip : ∀ x : ℝ, max pi0 (min pi0 x) = pi0 := fun x ↦ by
      rcases le_or_gt x pi0 with h | h
      · rw [min_eq_right h, max_eq_left h]
      · rw [min_eq_left h.le, max_self]
    rw [hclip]; ring
  have hv_sq : ‖v‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, hv0, hv1, hv2, hv3]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    field_simp [show (1 / 2 + pi0 : ℝ) ≠ 0 by linarith]
  have hv : ‖v‖ = 1 := by nlinarith [norm_nonneg v, hv_sq]
  rw [hinner]
  exact stdGaussian_map_inner_eq_gaussianReal hv

/-- **Degenerate normal case (`π_max = 1/2` for UCB)**: `ucbLimitRV (1 / 2)` has law
`gaussianReal 0 1`. -/
theorem ucbLimitRV_half_law :
    (stdGaussian (EuclideanSpace ℝ (Fin 4))).map (ucbLimitRV (1 / 2)) = gaussianReal 0 1 := by
  let v : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![√(1 / 2 : ℝ), 0, √(1 / 2 : ℝ), 0]
  have hv0 : v.ofLp 0 = √(1 / 2 : ℝ) := rfl
  have hv1 : v.ofLp 1 = 0 := rfl
  have hv2 : v.ofLp 2 = √(1 / 2 : ℝ) := rfl
  have hv3 : v.ofLp 3 = 0 := rfl
  have hinner : ucbLimitRV (1 / 2) = fun z ↦ inner ℝ v z := by
    ext z; simp only [ucbLimitRV_apply, Fin.sum_univ_four, inner, RCLike.re_to_real, star_trivial,
      hv0, hv1, hv2, hv3]
    norm_num; ring
  have hv_sq : ‖v‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, hv0, hv1, hv2, hv3]
    norm_num [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hv : ‖v‖ = 1 := by nlinarith [norm_nonneg v, hv_sq]
  rw [hinner]
  exact stdGaussian_map_inner_eq_gaussianReal hv

private theorem batched_pull_concentrates_away_from_literal {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p2 : ℕ → Ω → ℝ} {ep1Act : ℕ → Ω → Fin 2}
    {tape : Fin 2 → ℕ → Ω → ℝ} {U : ℕ → Ω → ℝ}
    (hp2_bounds : ∀ T ω, p2 T ω ∈ Set.Icc (0 : ℝ) 1)
    (hp2_local : ∀ T k, k ≤ T / 2 → ∃ f : Ω → ℝ,
      Measurable[(⨆ s < T / 2, MeasurableSpace.comap (ep1Act s) inferInstance) ⊔
        ((⨆ j < k, MeasurableSpace.comap (tape 0 j) inferInstance) ⊔
         (⨆ j < T / 2 - k, MeasurableSpace.comap (tape 1 j) inferInstance))] f ∧
      ∀ ω, pullCount ep1Act 0 (T / 2) ω = k → p2 T ω = f ω)
    (hep1_meas : ∀ s, Measurable (ep1Act s))
    (hep1_law : ∀ s, P.real {ω | ep1Act s ω = 0} = 1 / 2)
    (hep1_indep : iIndepFun ep1Act P)
    (htape_meas : ∀ a j, Measurable (tape a j))
    (hU_meas : ∀ j, Measurable (U j))
    (hU_law : ∀ j, HasLaw (U j) (uniformMeasure 0 1) P)
    (hU_indep : iIndepFun U P)
    (hind_ep1_tape_U : Indep (⨆ s, MeasurableSpace.comap (ep1Act s) inferInstance)
      ((⨆ p : Fin 2 × ℕ, MeasurableSpace.comap (tape p.1 p.2) inferInstance) ⊔
        (⨆ j, MeasurableSpace.comap (U j) inferInstance)) P)
    (hind_tape_U : Indep (⨆ p : Fin 2 × ℕ, MeasurableSpace.comap (tape p.1 p.2) inferInstance)
      (⨆ j, MeasurableSpace.comap (U j) inferInstance) P)
    {cLit δ gap : ℝ} (hgap : δ < gap)
    (hfar : ∀ T ω, gap ≤ |(1 / 4 + p2 T ω / 2) - cLit|) :
    Tendsto (fun T ↦ P.real {ω | δ <
        |(pullCount (batchedAct p2 ep1Act U T) 0 T ω : ℝ) / (T : ℝ) - cLit|})
      atTop (𝓝 1) := by
  have hconc := ep2_pull_div_sub_tendsto_of_local hp2_bounds hp2_local hep1_meas hep1_law
    hep1_indep htape_meas hU_meas hU_law hU_indep hind_ep1_tape_U hind_tape_U (show 0 < gap - δ by
      linarith)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hconc)
    tendsto_const_nhds ?_ (Eventually.of_forall fun _ ↦ measureReal_le_one)
  filter_upwards with T
  have hsub : {ω | |(pullCount (batchedAct p2 ep1Act U T) 0 T ω : ℝ) / (T : ℝ) -
      (1 / 4 + p2 T ω / 2)| < gap - δ} ⊆
      {ω | δ < |(pullCount (batchedAct p2 ep1Act U T) 0 T ω : ℝ) / (T : ℝ) - cLit|} :=
    fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq] at hω ⊢
      have h1 := hfar T ω
      have htri : |(1 / 4 + p2 T ω / 2) - cLit| ≤
          |(pullCount (batchedAct p2 ep1Act U T) 0 T ω : ℝ) / (T : ℝ) -
            (1 / 4 + p2 T ω / 2)| +
          |(pullCount (batchedAct p2 ep1Act U T) 0 T ω : ℝ) / (T : ℝ) - cLit| := by
        rw [abs_sub_comm ((pullCount _ 0 T ω : ℝ) / (T : ℝ)) (1 / 4 + p2 T ω / 2)]
        exact abs_sub_le (1 / 4 + p2 T ω / 2) ((pullCount _ 0 T ω : ℝ) / (T : ℝ)) cLit
      linarith
  have hcomp := measureReal_mono (μ := P) hsub
  have hcompl : P.real {ω | |(pullCount (batchedAct p2 ep1Act U T) 0 T ω : ℝ) / (T : ℝ) -
      (1 / 4 + p2 T ω / 2)| < gap - δ} =
      1 - P.real {ω | gap - δ ≤ |(pullCount (batchedAct p2 ep1Act U T) 0 T ω : ℝ) / (T : ℝ) -
        (1 / 4 + p2 T ω / 2)|} := by
    have hmPast :
        (⨆ s, MeasurableSpace.comap (ep1Act s) inferInstance) ⊔
          (⨆ p : Fin 2 × ℕ, MeasurableSpace.comap (tape p.1 p.2) inferInstance) ≤ mΩ :=
      sup_le (iSup_le fun s ↦ measurable_iff_comap_le.mp (hep1_meas s))
        (iSup_le fun p ↦ measurable_iff_comap_le.mp (htape_meas p.1 p.2))
    have hp2_m : ∀ T', Measurable (p2 T') := fun T' ↦
      (measurable_p2_of_local hp2_local T').mono hmPast le_rfl
    have hm : MeasurableSet {ω | gap - δ ≤
        |(pullCount (batchedAct p2 ep1Act U T) 0 T ω : ℝ) / (T : ℝ) -
          (1 / 4 + p2 T ω / 2)|} :=
      measurableSet_le measurable_const (continuous_abs.measurable.comp
        (((measurable_pullCount_cast (fun s ↦ measurable_batchedAct
          hp2_m hep1_meas hU_meas T s) 0 T).div_const _).sub
          (measurable_const.add ((hp2_m T).div_const 2))))
    have heq : {ω | |(pullCount (batchedAct p2 ep1Act U T) 0 T ω : ℝ) / (T : ℝ) -
          (1 / 4 + p2 T ω / 2)| < gap - δ} =
        {ω | gap - δ ≤ |(pullCount (batchedAct p2 ep1Act U T) 0 T ω : ℝ) / (T : ℝ) -
          (1 / 4 + p2 T ω / 2)|}ᶜ := by
      ext ω; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
    rw [heq, measureReal_compl (μ := P) hm, probReal_univ]
  linarith

/-- **Scaling Erratum for ETC (`main.tex:1755, 1765, 1773`)**: `n_{0,T} / T` concentrates around
`1/4 + p₂(T)/2` (i.e., `1/4 + ε/4` and `3/4 - ε/4`), NOT `1/4 + ε/2`. Consequently, for all
`ε ∈ (0, 2) \ {2/3}` and `0 < δ < min (ε / 4) |1 / 2 - 3 * ε / 4|`, the probability
`P(|n_{0,T}/T - (1/4 + ε/2)| > δ)` converges to `1` rather than `1/2` (`main.tex:1755`). -/
theorem etc_literal_scaling_erratum {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ep1Act : ℕ → Ω → Fin 2} {tape : Fin 2 → ℕ → Ω → ℝ}
    {U : ℕ → Ω → ℝ}
    (hep1_meas : ∀ s, Measurable (ep1Act s))
    (hep1_law : ∀ s, P.real {ω | ep1Act s ω = 0} = 1 / 2)
    (hep1_indep : iIndepFun ep1Act P)
    (htape_meas : ∀ a j, Measurable (tape a j))
    (hU_meas : ∀ j, Measurable (U j))
    (hU_law : ∀ j, HasLaw (U j) (uniformMeasure 0 1) P)
    (hU_indep : iIndepFun U P)
    (hind_ep1_tape_U : Indep (⨆ s, MeasurableSpace.comap (ep1Act s) inferInstance)
      ((⨆ p : Fin 2 × ℕ, MeasurableSpace.comap (tape p.1 p.2) inferInstance) ⊔
        (⨆ j, MeasurableSpace.comap (U j) inferInstance)) P)
    (hind_tape_U : Indep (⨆ p : Fin 2 × ℕ, MeasurableSpace.comap (tape p.1 p.2) inferInstance)
      (⨆ j, MeasurableSpace.comap (U j) inferInstance) P)
    {eps δ : ℝ} (heps : eps ∈ Set.Ioo (0 : ℝ) 2)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) (min (eps / 4) |1 / 2 - 3 * eps / 4|)) :
    Tendsto (fun T ↦ P.real {ω | δ <
        |(pullCount (batchedAct (etcProb2 eps tape ep1Act) ep1Act U T) 0 T ω : ℝ) / (T : ℝ) -
          (1 / 4 + eps / 2)|})
      atTop (𝓝 1) := by
  refine batched_pull_concentrates_away_from_literal
    (fun T ω ↦ etcProb2_mem_Icc heps.1.le heps.2.le _ _ T ω) (etcProb2_local eps tape ep1Act)
    hep1_meas hep1_law hep1_indep htape_meas hU_meas hU_law hU_indep hind_ep1_tape_U hind_tape_U
    hδ.2 fun T ω ↦ ?_
  rw [etcProb2_def]; split_ifs
  · have hid : (1 / 4 + (1 - eps / 2) / 2) - (1 / 4 + eps / 2) = 1 / 2 - 3 * eps / 4 := by ring
    rw [hid]; exact min_le_right _ _
  · have hid : (1 / 4 + eps / 2 / 2) - (1 / 4 + eps / 2) = -(eps / 4) := by ring
    rw [hid, abs_neg, abs_of_pos (by linarith [heps.1] : (0 : ℝ) < eps / 4)]
    exact min_le_left _ _

/-- **Scaling Erratum for batched UCB (`main.tex:1780`)**: `n_{0,T} / T` concentrates around
`1/4 + p₂(T)/2` (`1/4 + π_max/2` and `3/4 - π_max/2`), NOT `1/4 + (1 - π_max)`. For all
`π_max ∈ (1/2, 1) \ {2/3}` and `0 < δ < min ((1 - π_max) / 2) |3 * π_max / 2 - 1|`,
`P(|n_{0,T}/T - (1/4 + 1 - π_max)| > δ) → 1`. -/
theorem ucb_literal_scaling_erratum {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ep1Act : ℕ → Ω → Fin 2} {tape : Fin 2 → ℕ → Ω → ℝ}
    {U : ℕ → Ω → ℝ}
    (hep1_meas : ∀ s, Measurable (ep1Act s))
    (hep1_law : ∀ s, P.real {ω | ep1Act s ω = 0} = 1 / 2)
    (hep1_indep : iIndepFun ep1Act P)
    (htape_meas : ∀ a j, Measurable (tape a j))
    (hU_meas : ∀ j, Measurable (U j))
    (hU_law : ∀ j, HasLaw (U j) (uniformMeasure 0 1) P)
    (hU_indep : iIndepFun U P)
    (hind_ep1_tape_U : Indep (⨆ s, MeasurableSpace.comap (ep1Act s) inferInstance)
      ((⨆ p : Fin 2 × ℕ, MeasurableSpace.comap (tape p.1 p.2) inferInstance) ⊔
        (⨆ j, MeasurableSpace.comap (U j) inferInstance)) P)
    (hind_tape_U : Indep (⨆ p : Fin 2 × ℕ, MeasurableSpace.comap (tape p.1 p.2) inferInstance)
      (⨆ j, MeasurableSpace.comap (U j) inferInstance) P)
    {piMax δ : ℝ} (hpi : piMax ∈ Set.Ioo (1 / 2 : ℝ) 1)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) (min ((1 - piMax) / 2) |3 * piMax / 2 - 1|)) :
    Tendsto (fun T ↦ P.real {ω | δ <
        |(pullCount (batchedAct (batchedUCBProb2 piMax tape ep1Act) ep1Act U T) 0 T ω : ℝ) /
          (T : ℝ) - (1 / 4 + (1 - piMax))|})
      atTop (𝓝 1) := by
  refine batched_pull_concentrates_away_from_literal
    (fun T ω ↦ batchedUCBProb2_mem_Icc (by linarith [hpi.1]) hpi.2.le _ _ T ω)
    (batchedUCBProb2_local piMax tape ep1Act)
    hep1_meas hep1_law hep1_indep htape_meas hU_meas hU_law hU_indep hind_ep1_tape_U hind_tape_U
    hδ.2 fun T ω ↦ ?_
  rw [batchedUCBProb2_def]; split_ifs
  · have hid : (1 / 4 + piMax / 2) - (1 / 4 + (1 - piMax)) = 3 * piMax / 2 - 1 := by ring
    rw [hid]; exact min_le_right _ _
  · have hid : (1 / 4 + (1 - piMax) / 2) - (1 / 4 + (1 - piMax)) = -((1 - piMax) / 2) := by ring
    rw [hid, abs_neg, abs_of_pos (by linarith [hpi.2] : (0 : ℝ) < (1 - piMax) / 2)]
    exact min_le_left _ _

/-- **Scaling Erratum for Epoch-2 half-horizon fraction (`main.tex:1765, 1773, 1822-1823`)**:
for any two-epoch batched policy (in particular ETC, UCB, and clipped Thompson sampling), the
Epoch-2 contribution `(n_{0,T} - n_{1,0}) / T` to `n_{0,T} / T` concentrates around `p₂(T) / 2`
(not `p₂(T)`, `ε / 2`, or `π_max`). -/
theorem batched_epoch2_half_pull_sub_tendsto {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p2 : ℕ → Ω → ℝ} {ep1Act : ℕ → Ω → Fin 2}
    {tape : Fin 2 → ℕ → Ω → ℝ} {U : ℕ → Ω → ℝ}
    (hp2_bounds : ∀ T ω, p2 T ω ∈ Set.Icc (0 : ℝ) 1)
    (hp2_local : ∀ T k, k ≤ T / 2 → ∃ f : Ω → ℝ,
      Measurable[(⨆ s < T / 2, MeasurableSpace.comap (ep1Act s) inferInstance) ⊔
        ((⨆ j < k, MeasurableSpace.comap (tape 0 j) inferInstance) ⊔
         (⨆ j < T / 2 - k, MeasurableSpace.comap (tape 1 j) inferInstance))] f ∧
      ∀ ω, pullCount ep1Act 0 (T / 2) ω = k → p2 T ω = f ω)
    (hep1_meas : ∀ s, Measurable (ep1Act s))
    (hep1_law : ∀ s, P.real {ω | ep1Act s ω = 0} = 1 / 2)
    (hep1_indep : iIndepFun ep1Act P)
    (htape_meas : ∀ a j, Measurable (tape a j))
    (hU_meas : ∀ j, Measurable (U j))
    (hU_law : ∀ j, HasLaw (U j) (uniformMeasure 0 1) P)
    (hU_indep : iIndepFun U P)
    (hind_ep1_tape_U : Indep (⨆ s, MeasurableSpace.comap (ep1Act s) inferInstance)
      ((⨆ p : Fin 2 × ℕ, MeasurableSpace.comap (tape p.1 p.2) inferInstance) ⊔
        (⨆ j, MeasurableSpace.comap (U j) inferInstance)) P)
    (hind_tape_U : Indep (⨆ p : Fin 2 × ℕ, MeasurableSpace.comap (tape p.1 p.2) inferInstance)
      (⨆ j, MeasurableSpace.comap (U j) inferInstance) P)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun T ↦ P.real {ω | ε ≤
        |((pullCount (batchedAct p2 ep1Act U T) 0 T ω -
          pullCount ep1Act 0 (T / 2) ω : ℕ) : ℝ) / (T : ℝ) - p2 T ω / 2|})
      atTop (𝓝 0) := by
  have h1 := ep1_pullCount_tendsto_half hep1_meas hep1_law hep1_indep 0 (by positivity : 0 < ε / 2)
  have h2 := ep2_pull_div_sub_tendsto_of_local hp2_bounds hp2_local hep1_meas hep1_law hep1_indep
    htape_meas hU_meas hU_law hU_indep hind_ep1_tape_U hind_tape_U (by positivity : 0 < ε / 4)
  rw [Metric.tendsto_nhds]; intro η hη
  filter_upwards [h1.eventually (gt_mem_nhds (by positivity : 0 < η / 2)),
    h2.eventually (gt_mem_nhds (by positivity : 0 < η / 2)),
    eventually_ge_atTop (max 2 (⌈4 / ε⌉₊ + 1))] with T hT1 hT2 hT_ge
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsub : {ω | ε ≤ |((pullCount (batchedAct p2 ep1Act U T) 0 T ω -
      pullCount ep1Act 0 (T / 2) ω : ℕ) : ℝ) / (T : ℝ) - p2 T ω / 2|} ⊆
      {ω | ε / 2 ≤ |(pullCount ep1Act 0 (T / 2) ω : ℝ) / ((T / 2 : ℕ) : ℝ) - 1 / 2|} ∪
      {ω | ε / 4 ≤ |(pullCount (batchedAct p2 ep1Act U T) 0 T ω : ℝ) / (T : ℝ) -
        (1 / 4 + p2 T ω / 2)|} := by
    intro ω hω; by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot hω
    have hsplit : ((pullCount (batchedAct p2 ep1Act U T) 0 T ω -
        pullCount ep1Act 0 (T / 2) ω : ℕ) : ℝ) =
        (pullCount (batchedAct p2 ep1Act U T) 0 T ω : ℝ) -
          (pullCount ep1Act 0 (T / 2) ω : ℝ) := by
      have hle : pullCount ep1Act 0 (T / 2) ω ≤ pullCount (batchedAct p2 ep1Act U T) 0 T ω := by
        rw [pullCount_batchedAct_total]; exact Nat.le_add_right _ _
      exact Nat.cast_sub hle
    have hm1_pos : (0 : ℝ) < ((T / 2 : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.div_pos (by omega) (by decide))
    have hid : ((pullCount (batchedAct p2 ep1Act U T) 0 T ω -
        pullCount ep1Act 0 (T / 2) ω : ℕ) : ℝ) / (T : ℝ) - p2 T ω / 2 =
        ((pullCount (batchedAct p2 ep1Act U T) 0 T ω : ℝ) / (T : ℝ) - (1 / 4 + p2 T ω / 2)) -
        (((T / 2 : ℕ) : ℝ) / (T : ℝ)) *
          ((pullCount ep1Act 0 (T / 2) ω : ℝ) / ((T / 2 : ℕ) : ℝ) - 1 / 2) -
        (((T / 2 : ℕ) : ℝ) / (T : ℝ) - 1 / 2) * (1 / 2) := by
      rw [hsplit]; field_simp [hT_pos.ne', hm1_pos.ne']; ring
    have hm1_le : ((T / 2 : ℕ) : ℝ) / (T : ℝ) ≤ 1 := by
      rw [div_le_one hT_pos]; exact_mod_cast Nat.div_le_self T 2
    have hm1_err : |((T / 2 : ℕ) : ℝ) / (T : ℝ) - 1 / 2| * (1 / 2) < ε / 4 := by
      have h1_lt : |((T / 2 : ℕ) : ℝ) / (T : ℝ) - 1 / 2| ≤ 1 / (T : ℝ) := by
        have hle1 : ((T / 2 : ℕ) : ℝ) * 2 ≤ (T : ℝ) := by exact_mod_cast Nat.div_mul_le_self T 2
        have hgt1 : (T : ℝ) < 2 * (((T / 2 : ℕ) : ℝ) + 1) := by
          exact_mod_cast Nat.lt_mul_div_succ T (by decide)
        rw [abs_le]; constructor <;>
          [rw [le_sub_iff_add_le]; rw [sub_le_iff_le_add]] <;> field_simp [hT_pos.ne'] <;> linarith
      have hT_inv : 1 / (T : ℝ) < ε / 4 := by
        have h4 : (4 / ε : ℝ) < (T : ℝ) := lt_of_le_of_lt (Nat.le_ceil (4 / ε))
          (by exact_mod_cast (by omega : ⌈4 / ε⌉₊ < T))
        rw [div_lt_iff₀ hT_pos]; linarith [(div_lt_iff₀ hε).mp h4]
      linarith
    have hbd : |((pullCount (batchedAct p2 ep1Act U T) 0 T ω -
        pullCount ep1Act 0 (T / 2) ω : ℕ) : ℝ) / (T : ℝ) - p2 T ω / 2| < ε := by
      rw [hid]
      refine ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)).trans_lt ?_
      rw [abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hT_pos.le), abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have h2 := mul_le_mul_of_nonneg_right hm1_le
        (abs_nonneg ((pullCount ep1Act 0 (T / 2) ω : ℝ) / ((T / 2 : ℕ) : ℝ) - 1 / 2))
      linarith [hnot.1, hnot.2, hm1_err, h2]
    exact not_le_of_gt hbd hω
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans_lt (by linarith)

end AppendixBErrata

end Papers.arxiv_2511_18750
