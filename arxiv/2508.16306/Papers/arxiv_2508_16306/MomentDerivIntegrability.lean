module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nishant Jain, Tong Zhang, "A Sharp
   KL-Convergence Analysis for Diffusion Models under Minimal Assumptions", arXiv:2508.16306
   (v1), https://arxiv.org/abs/2508.16306v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_16306.JacobianDeriv

/-!
# Interval Integrability of Rescaled Score Moment Derivatives (`arXiv:2508.16306v1`)

This module proves uniform-in-time interval integrability on `[a, b] ⊂ (0, ∞)` for the weighted
material-derivative second moment `u ↦ e^{4u} E_{q_u}[‖s'_r(u, z)‖^2]` and for the weighted time
derivatives of `E_{q_u}[‖s_r‖^2]`, `E_{q_u}[‖∇ s_r‖_F^2]`, and `E_{q_u}[‖s_r‖^4]` used in the
Fundamental Theorem of Calculus integration of `Lemma A.17` into `Lemma A.18`, under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2508_16306.intervalIntegrable_expected_norm_rescaledScoreMaterialDeriv_sq`:
  interval integrability of `u ↦ e^{4u} E_{q_u}[‖s'_r(u, z)‖^2]` on `[a, b] ⊂ (0, ∞)`.
* `Papers.arxiv_2508_16306.intervalIntegrable_deriv_moments`: interval integrability of the
  three time-derivative moment integrands on `[a, b] ⊂ (0, ∞)`.

## Source correspondence

* `main.tex`, Lemma A.18 (,
  lines 960–993).

## Formalization Notes

None (regularity support for integrating Lemma A.17 over `[t_{k-2}, t_k]`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Topology ContDiff Filter
open scoped ENNReal Matrix.Norms.Frobenius RealInnerProductSpace

namespace Papers.arxiv_2508_16306

private lemma continuousOn_rescaledScoreMaterialDeriv_local {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData] :
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      rescaledScoreMaterialDeriv pData p.1 p.2) {p | 0 < p.1} := by
  let S : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun p ↦ rescaledScore pData p.1 p.2
  have hopen : IsOpen {p : ℝ × EuclideanSpace ℝ (Fin d) | 0 < p.1} :=
    isOpen_lt continuous_const continuous_fst
  have hfd_cont : ContinuousOn (fun p ↦ fderiv ℝ S p) {p | 0 < p.1} :=
    (contDiffOn_rescaledScore pData).continuousOn_fderiv_of_isOpen hopen (by simp)
  have hvf_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      ((1 : ℝ), rescaledPFODEField pData p.1 p.2)) {p | 0 < p.1} := by
    refine continuousOn_const.prodMk ?_
    rw [show (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ rescaledPFODEField pData p.1 p.2) =
        fun p ↦ -Real.exp (2 * p.1) • rescaledScore pData p.1 p.2 from
      funext fun p ↦ rescaledPFODEField_apply pData p.1 p.2]
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).neg.continuousOn.smul
      (contDiffOn_rescaledScore pData).continuousOn
  have heval : ContinuousOn (fun p ↦ fderiv ℝ S p (1, rescaledPFODEField pData p.1 p.2))
      {p | 0 < p.1} := hfd_cont.clm_apply hvf_cont
  refine heval.congr fun p hp ↦ ?_
  rcases p with ⟨u, w⟩
  have hu : 0 < u := hp
  dsimp only
  have hS_diff : DifferentiableAt ℝ S (u, w) :=
    ((contDiffOn_rescaledScore pData).contDiffAt (hopen.mem_nhds hu)).differentiableAt (by simp)
  have hsplit : (1, rescaledPFODEField pData u w) =
      ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d))) +
        ((0 : ℝ), rescaledPFODEField pData u w) := by
    ext <;> simp
  rw [rescaledScoreMaterialDeriv_def, hsplit, map_add]
  have hdt : fderiv ℝ S (u, w) (1, 0) = deriv (fun τ ↦ rescaledScore pData τ w) u := by
    have hp' : HasDerivAt (fun τ ↦ (τ, w)) ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d))) u := by
      simpa using ((hasDerivAt_id u).hasFDerivAt.prodMk
        (hasDerivAt_const u w).hasFDerivAt).hasDerivAt
    have h1 : HasDerivAt (fun τ ↦ S (τ, w)) (fderiv ℝ S (u, w) (1, 0)) u := by
      simpa [Function.comp_def] using (hS_diff.hasFDerivAt.comp u hp'.hasFDerivAt).hasDerivAt
    exact h1.deriv.symm
  have hdz : fderiv ℝ S (u, w) (0, rescaledPFODEField pData u w) =
      fderiv ℝ (rescaledScore pData u) w (rescaledPFODEField pData u w) := by
    have h1 : HasFDerivAt (fun x ↦ S (u, x))
        ((fderiv ℝ S (u, w)).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) w :=
      hS_diff.hasFDerivAt.comp w (hasFDerivAt_prodMk_right u w)
    simpa [ContinuousLinearMap.comp_apply] using
      congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) ↦
        L (rescaledPFODEField pData u w)) h1.fderiv.symm
  rw [hdt, hdz]

/-- Interval integrability of `u ↦ e^{4u} E_{q_u}[‖s'_r(u, z)‖^2]` on any compact subinterval
`[a, b] ⊂ (0, ∞)`. -/
theorem intervalIntegrable_expected_norm_rescaledScoreMaterialDeriv_sq {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun u ↦ Real.exp (4 * u) *
      ∫ z, ‖rescaledScoreMaterialDeriv pData u z‖ ^ 2 ∂rescaledMarginal pData u) volume a b := by
  obtain ⟨C, _, hC⟩ := pointwise_bounds_posteriorCubeMoment pData ha hab
  obtain ⟨M, _, hM⟩ := rescaledDensity_mul_posterior_pow_le pData ha hab 3 6
  let B : ℝ := Real.exp (8 * b) * (C + C ^ 2) ^ 2 * M
  have hpt_bd : ∀ u ∈ Icc a b,
      0 ≤ Real.exp (4 * u) *
        ∫ z, ‖rescaledScoreMaterialDeriv pData u z‖ ^ 2 ∂rescaledMarginal pData u ∧
      Real.exp (4 * u) *
        ∫ z, ‖rescaledScoreMaterialDeriv pData u z‖ ^ 2 ∂rescaledMarginal pData u ≤ B := by
    intro u hu
    have hu_pos : 0 < u := ha.trans_le hu.1
    refine ⟨mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ ↦ sq_nonneg _), ?_⟩
    rw [integral_rescaledMarginal_eq pData hu_pos, ← integral_const_mul]
    have hdom_int : Integrable
        (fun z ↦ B * convGaussPDF pData (2 * rescaledVariance b) z) volume :=
      (integrable_convGaussPDF pData
        (mul_pos two_pos (rescaledVariance_pos (ha.trans_le hab)))).const_mul B
    have hlhs_int : Integrable (fun z ↦ Real.exp (4 * u) *
        (rescaledDensity pData u z * ‖rescaledScoreMaterialDeriv pData u z‖ ^ 2)) volume := by
      have hint := (integrable_rescaledScoreMaterialDeriv_terms pData hu_pos).2.2.2
      have hq_meas : Measurable (fun z ↦ ENNReal.ofReal (rescaledDensity pData u z)) :=
        ENNReal.measurable_ofReal.comp (contDiff_rescaledDensity pData hu_pos).continuous.measurable
      rw [rescaledMarginal_eq_withDensity pData hu_pos,
        integrable_withDensity_iff_integrable_smul₀' hq_meas.aemeasurable
          (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hint
      exact (hint.congr (Filter.Eventually.of_forall fun z ↦ by
        dsimp only
        rw [ENNReal.toReal_ofReal (rescaledDensity_nonneg pData u z), smul_eq_mul])).const_mul _
    have hmono : ∫ z, Real.exp (4 * u) *
        (rescaledDensity pData u z * ‖rescaledScoreMaterialDeriv pData u z‖ ^ 2) ∂volume ≤
        ∫ z, B * convGaussPDF pData (2 * rescaledVariance b) z ∂volume := by
      refine integral_mono hlhs_int hdom_int fun z ↦ ?_
      obtain ⟨hs, hj, _, hlap, _, _⟩ := hC u hu z
      have hjs : ‖(rescaledScoreJacobian pData u z).toEuclideanLin (rescaledScore pData u z)‖ ≤
          C ^ 2 * (posteriorCubeMoment pData u z) ^ 3 := by
        calc _ ≤ ‖rescaledScoreJacobian pData u z‖ * ‖rescaledScore pData u z‖ :=
              norm_jacobian_mul_score_le pData u z
          _ ≤ (C * (posteriorCubeMoment pData u z) ^ 2) * (C * posteriorCubeMoment pData u z) :=
              mul_le_mul hj hs (norm_nonneg _) (by positivity)
          _ = C ^ 2 * (posteriorCubeMoment pData u z) ^ 3 := by ring
      have hmat : ‖rescaledScoreMaterialDeriv pData u z‖ ≤
          Real.exp (2 * b) * (C + C ^ 2) * (posteriorCubeMoment pData u z) ^ 3 := by
        rw [rescaledScoreMaterialDeriv_eq pData hu_pos z, norm_smul,
          Real.norm_of_nonneg (Real.exp_pos _).le]
        have htri := (norm_add_le _ _).trans (add_le_add hlap hjs)
        calc Real.exp (2 * u) *
              ‖vecLaplacian (rescaledScore pData u) z +
                (rescaledScoreJacobian pData u z).toEuclideanLin (rescaledScore pData u z)‖
            ≤ Real.exp (2 * b) *
                ((C + C ^ 2) * (posteriorCubeMoment pData u z) ^ 3) :=
              mul_le_mul (Real.exp_le_exp.mpr (by linarith [hu.2]))
                (htri.trans_eq (by ring)) (norm_nonneg _) (Real.exp_pos _).le
          _ = Real.exp (2 * b) * (C + C ^ 2) * (posteriorCubeMoment pData u z) ^ 3 := by ring
      have hsq : ‖rescaledScoreMaterialDeriv pData u z‖ ^ 2 ≤
          Real.exp (4 * b) * (C + C ^ 2) ^ 2 * (posteriorCubeMoment pData u z) ^ 6 := by
        calc ‖rescaledScoreMaterialDeriv pData u z‖ ^ 2
            ≤ (Real.exp (2 * b) * (C + C ^ 2) * (posteriorCubeMoment pData u z) ^ 3) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hmat 2
          _ = (Real.exp (2 * b)) ^ 2 * (C + C ^ 2) ^ 2 * (posteriorCubeMoment pData u z) ^ 6 := by
              ring
          _ = Real.exp (4 * b) * (C + C ^ 2) ^ 2 * (posteriorCubeMoment pData u z) ^ 6 := by
              rw [← Real.exp_nat_mul]; congr 3; ring
      have hMz : rescaledDensity pData u z * (posteriorCubeMoment pData u z) ^ 6 ≤
          M * convGaussPDF pData (2 * rescaledVariance b) z := by
        simpa [posteriorCubeMoment_def] using hM u hu z
      have hexp8 : Real.exp (4 * b) * Real.exp (4 * b) = Real.exp (8 * b) := by
        rw [← Real.exp_add]; congr 1; ring
      calc Real.exp (4 * u) *
            (rescaledDensity pData u z * ‖rescaledScoreMaterialDeriv pData u z‖ ^ 2)
          ≤ Real.exp (4 * b) *
              (rescaledDensity pData u z *
                (Real.exp (4 * b) * (C + C ^ 2) ^ 2 * (posteriorCubeMoment pData u z) ^ 6)) :=
            mul_le_mul (Real.exp_le_exp.mpr (by linarith [hu.2]))
              (mul_le_mul_of_nonneg_left hsq (rescaledDensity_nonneg pData u z))
              (mul_nonneg (rescaledDensity_nonneg pData u z) (sq_nonneg _)) (Real.exp_pos _).le
        _ = Real.exp (8 * b) * (C + C ^ 2) ^ 2 *
              (rescaledDensity pData u z * (posteriorCubeMoment pData u z) ^ 6) := by
            linear_combination (C + C ^ 2) ^ 2 * rescaledDensity pData u z *
              (posteriorCubeMoment pData u z) ^ 6 * hexp8
        _ ≤ Real.exp (8 * b) * (C + C ^ 2) ^ 2 *
              (M * convGaussPDF pData (2 * rescaledVariance b) z) :=
            mul_le_mul_of_nonneg_left hMz (by positivity)
        _ = B * convGaussPDF pData (2 * rescaledVariance b) z := by dsimp only [B]; ring
    refine hmono.trans_eq ?_
    rw [integral_const_mul, integral_convGaussPDF pData
      (mul_pos two_pos (rescaledVariance_pos (ha.trans_le hab))), mul_one]
  have hmeas_fn : AEStronglyMeasurable
      (fun u ↦ Real.exp (4 * u) *
        ∫ z, ‖rescaledScoreMaterialDeriv pData u z‖ ^ 2 ∂rescaledMarginal pData u)
      (volume.restrict (Ioc a b)) := by
    have hsub : Icc a b ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d))) ⊆ {p | 0 < p.1} :=
      fun _ hp ↦ ha.trans_le hp.1.1
    have hcont_joint : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        Real.exp (4 * p.1) * (rescaledDensity pData p.1 p.2 *
          ‖rescaledScoreMaterialDeriv pData p.1 p.2‖ ^ 2)) (Icc a b ×ˢ univ) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).continuousOn.mul
        (((contDiffOn_rescaledDensity pData).continuousOn.mono hsub).mul
          (((continuousOn_rescaledScoreMaterialDeriv_local pData).mono hsub).norm.pow 2))
    have haesm : AEStronglyMeasurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        Real.exp (4 * p.1) * (rescaledDensity pData p.1 p.2 *
          ‖rescaledScoreMaterialDeriv pData p.1 p.2‖ ^ 2))
        ((volume.restrict (Ioc a b)).prod volume) := by
      rw [Measure.restrict_prod_eq_prod_univ]
      exact (hcont_joint.mono (prod_mono_left Ioc_subset_Icc_self)).aestronglyMeasurable
        (measurableSet_Ioc.prod MeasurableSet.univ)
    refine haesm.integral_prod_right'.congr ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun u hu ↦ ?_)
    dsimp only
    rw [integral_rescaledMarginal_eq pData (ha.trans hu.1), ← integral_const_mul]
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  refine Integrable.of_bound hmeas_fn B ?_
  refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun u hu ↦ ?_)
  have h := hpt_bd u (Ioc_subset_Icc_self hu)
  rw [Real.norm_of_nonneg h.1]
  exact h.2

private lemma abs_integral_rescaledMarginal_le_of_posteriorSix {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {b u M K : ℝ} (hu : 0 < u) (hK0 : 0 ≤ K)
    (hM : ∀ z, rescaledDensity pData u z * (posteriorCubeMoment pData u z) ^ 6 ≤
      M * convGaussPDF pData (2 * rescaledVariance b) z)
    (hb : 0 < b) {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Integrable g (rescaledMarginal pData u))
    (hg_bdd : ∀ z, |g z| ≤ K * (posteriorCubeMoment pData u z) ^ 6) :
    |∫ z, g z ∂rescaledMarginal pData u| ≤ K * M := by
  let w : ℝ := 2 * rescaledVariance b
  have hw : 0 < w := mul_pos two_pos (rescaledVariance_pos hb)
  have hconv_int : Integrable (convGaussPDF pData w) volume := integrable_convGaussPDF pData hw
  rw [integral_rescaledMarginal_eq pData hu]
  have hq_meas : Measurable (fun z ↦ ENNReal.ofReal (rescaledDensity pData u z)) :=
    ENNReal.measurable_ofReal.comp (contDiff_rescaledDensity pData hu).continuous.measurable
  have hq_int : Integrable (fun z ↦ rescaledDensity pData u z * g z) volume := by
    rw [rescaledMarginal_eq_withDensity pData hu,
      integrable_withDensity_iff_integrable_smul₀' hq_meas.aemeasurable
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hg
    exact hg.congr (Filter.Eventually.of_forall fun z ↦ by
      dsimp only
      rw [ENNReal.toReal_ofReal (rescaledDensity_nonneg pData u z), smul_eq_mul])
  have hdom_int : Integrable (fun z ↦ (K * M) * convGaussPDF pData w z) volume :=
    hconv_int.const_mul (K * M)
  have hmono : ∫ z, ‖rescaledDensity pData u z * g z‖ ∂volume ≤
      ∫ z, (K * M) * convGaussPDF pData w z ∂volume := by
    refine integral_mono hq_int.norm hdom_int fun z ↦ ?_
    have hq0 := rescaledDensity_nonneg pData u z
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hq0]
    calc rescaledDensity pData u z * |g z|
        ≤ rescaledDensity pData u z * (K * (posteriorCubeMoment pData u z) ^ 6) :=
          mul_le_mul_of_nonneg_left (hg_bdd z) hq0
      _ = K * (rescaledDensity pData u z * (posteriorCubeMoment pData u z) ^ 6) := by ring
      _ ≤ K * (M * convGaussPDF pData w z) := mul_le_mul_of_nonneg_left (hM z) hK0
      _ = K * M * convGaussPDF pData w z := by ring
  refine abs_integral_le_integral_abs.trans (hmono.trans_eq ?_)
  rw [integral_const_mul, integral_convGaussPDF pData hw, mul_one]

private lemma intervalIntegrable_deriv_score_sq_local {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun u ↦ Real.exp (2 * u) *
      deriv (fun τ ↦ ∫ z, ‖rescaledScore pData τ z‖ ^ 2 ∂rescaledMarginal pData τ) u)
      volume a b := by
  obtain ⟨C, _, hC⟩ := pointwise_bounds_posteriorCubeMoment pData ha hab
  obtain ⟨M, _, hM⟩ := rescaledDensity_mul_posterior_pow_le pData ha hab 3 6
  let df : ℝ → ℝ := fun u ↦ deriv
    (fun τ ↦ ∫ z, ‖rescaledScore pData τ z‖ ^ 2 ∂rescaledMarginal pData τ) u
  have hmeas : AEStronglyMeasurable (fun u ↦ Real.exp (2 * u) * df u)
      (volume.restrict (Ioc a b)) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.mul
      (measurable_deriv _)).aestronglyMeasurable
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  refine Integrable.of_bound hmeas (2 * Real.exp (4 * b) * (C ^ 2 * M)) ?_
  refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun u hu ↦ ?_)
  have hu_icc : u ∈ Icc a b := Ioc_subset_Icc_self hu
  have hu_pos : 0 < u := ha.trans hu.1
  have hdf : df u = -2 * Real.exp (2 * u) *
      ∫ z, ‖rescaledScoreJacobian pData u z‖ ^ 2 ∂rescaledMarginal pData u :=
    (hasDerivAt_integral_norm_rescaledScore_sq pData hu_pos).deriv
  have hJ_bd : |∫ z, ‖rescaledScoreJacobian pData u z‖ ^ 2 ∂rescaledMarginal pData u| ≤
      C ^ 2 * M := by
    refine abs_integral_rescaledMarginal_le_of_posteriorSix pData hu_pos (sq_nonneg C)
      (fun z ↦ by simpa [posteriorCubeMoment_def] using hM u hu_icc z) (ha.trans_le hab)
      (integrable_frob_rescaledScoreJacobian_sq pData hu_pos) fun z ↦ ?_
    have hP1 := one_le_posteriorCubeMoment pData hu_pos z
    have hJ2 := pow_le_pow_left₀ (norm_nonneg _) (hC u hu_icc z).2.1 2
    have hP46 : (posteriorCubeMoment pData u z) ^ 4 ≤ (posteriorCubeMoment pData u z) ^ 6 :=
      pow_le_pow_right₀ hP1 (by omega)
    rw [abs_of_nonneg (sq_nonneg _)]
    calc ‖rescaledScoreJacobian pData u z‖ ^ 2
        ≤ (C * (posteriorCubeMoment pData u z) ^ 2) ^ 2 := hJ2
      _ = C ^ 2 * (posteriorCubeMoment pData u z) ^ 4 := by ring
      _ ≤ C ^ 2 * (posteriorCubeMoment pData u z) ^ 6 :=
          mul_le_mul_of_nonneg_left hP46 (sq_nonneg C)
  have hexp : Real.exp (2 * u) * Real.exp (2 * u) ≤ Real.exp (4 * b) := by
    rw [← Real.exp_add, show 2 * u + 2 * u = 4 * u by ring]
    exact Real.exp_le_exp.mpr (by linarith [hu.2])
  change |Real.exp (2 * u) * df u| ≤ _
  rw [hdf, abs_mul, abs_of_pos (Real.exp_pos _), abs_mul, abs_mul, abs_neg,
    abs_of_nonneg zero_le_two, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (2 * u) * (2 * Real.exp (2 * u) *
        |∫ z, ‖rescaledScoreJacobian pData u z‖ ^ 2 ∂rescaledMarginal pData u|)
      = 2 * (Real.exp (2 * u) * Real.exp (2 * u)) *
          |∫ z, ‖rescaledScoreJacobian pData u z‖ ^ 2 ∂rescaledMarginal pData u| := by ring
    _ ≤ 2 * Real.exp (4 * b) * (C ^ 2 * M) :=
        mul_le_mul (by linarith) hJ_bd (abs_nonneg _) (by positivity)

private lemma intervalIntegrable_deriv_jac_sq_local {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun u ↦ Real.exp (4 * u) *
      deriv (fun τ ↦ ∫ z, ‖rescaledScoreJacobian pData τ z‖ ^ 2 ∂rescaledMarginal pData τ) u)
      volume a b := by
  obtain ⟨C, hC0, hC⟩ := pointwise_bounds_posteriorCubeMoment pData ha hab
  obtain ⟨M, _, hM⟩ := rescaledDensity_mul_posterior_pow_le pData ha hab 3 6
  let w : ℝ := 2 * rescaledVariance b
  have hw : 0 < w := mul_pos two_pos (rescaledVariance_pos (ha.trans_le hab))
  have hconv_int : Integrable (convGaussPDF pData w) volume := integrable_convGaussPDF pData hw
  let df : ℝ → ℝ := fun u ↦ deriv
    (fun τ ↦ ∫ z, ‖rescaledScoreJacobian pData τ z‖ ^ 2 ∂rescaledMarginal pData τ) u
  have hmeas : AEStronglyMeasurable (fun u ↦ Real.exp (4 * u) * df u)
      (volume.restrict (Ioc a b)) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.mul
      (measurable_deriv _)).aestronglyMeasurable
  let B₂ : ℝ := Real.exp (6 * b) * (C ^ 3 * M + 2 * C ^ 2 * M + 6 * C ^ 3 * M + 4 * C ^ 4 * M)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  refine Integrable.of_bound hmeas B₂ ?_
  refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun u hu ↦ ?_)
  have hu_icc : u ∈ Icc a b := Ioc_subset_Icc_self hu
  have hu_pos : 0 < u := ha.trans hu.1
  have hM_u : ∀ z, rescaledDensity pData u z * (posteriorCubeMoment pData u z) ^ 6 ≤
      M * convGaussPDF pData w z := fun z ↦ by
    simpa [posteriorCubeMoment_def, w] using hM u hu_icc z
  have hdf : df u = Real.exp (2 * u) *
      ((∫ z, scalarLaplacian (rescaledDensity pData u) z *
          ‖rescaledScoreJacobian pData u z‖ ^ 2) -
        2 * ∫ z, ‖vecLaplacian (rescaledScore pData u) z‖ ^ 2 ∂rescaledMarginal pData u -
        3 * ∫ z, ⟪vecLaplacian (rescaledScore pData u) z,
          gradient (fun w ↦ ‖rescaledScore pData u w‖ ^ 2) z⟫ ∂rescaledMarginal pData u -
        ∫ z, ‖gradient (fun w ↦ ‖rescaledScore pData u w‖ ^ 2) z‖ ^ 2
          ∂rescaledMarginal pData u) :=
    (hasDerivAt_integral_frob_rescaledScoreJacobian_sq pData hu_pos).deriv
  have hT0_bd : |∫ z, scalarLaplacian (rescaledDensity pData u) z *
      ‖rescaledScoreJacobian pData u z‖ ^ 2| ≤ C ^ 3 * M := by
    have hint_T0 := integrable_scalarLaplacian_rescaledDensity_mul_jacobian_sq pData hu_pos
    have hdom : Integrable (fun z ↦ (C ^ 3 * M) * convGaussPDF pData w z) volume :=
      hconv_int.const_mul (C ^ 3 * M)
    have hmono : ∫ z, ‖scalarLaplacian (rescaledDensity pData u) z *
        ‖rescaledScoreJacobian pData u z‖ ^ 2‖ ∂volume ≤
        ∫ z, (C ^ 3 * M) * convGaussPDF pData w z ∂volume := by
      refine integral_mono hint_T0.norm hdom fun z ↦ ?_
      have hq_pos := rescaledDensity_pos pData hu_pos z
      have hP1 := one_le_posteriorCubeMoment pData hu_pos z
      have hdq := (hC u hu_icc z).2.2.2.2.2
      have hjac := (hC u hu_icc z).2.1
      have hlap_div : |scalarLaplacian (rescaledDensity pData u) z / rescaledDensity pData u z| ≤
          C * posteriorCubeMoment pData u z := by
        have hrel : scalarLaplacian (rescaledDensity pData u) z / rescaledDensity pData u z =
            Real.exp (-2 * u) *
              (deriv (fun τ ↦ rescaledDensity pData τ z) u / rescaledDensity pData u z) := by
          rw [deriv_rescaledDensity_eq_exp_mul_scalarLaplacian pData hu_pos z, ← mul_div_assoc,
            ← mul_assoc, ← Real.exp_add, show -2 * u + 2 * u = 0 by ring, Real.exp_zero, one_mul]
        rw [hrel, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hexp_le : Real.exp (-2 * u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        exact (mul_le_mul hexp_le hdq (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      have hJ2 : ‖rescaledScoreJacobian pData u z‖ ^ 2 ≤
          C ^ 2 * (posteriorCubeMoment pData u z) ^ 4 :=
        (pow_le_pow_left₀ (norm_nonneg _) hjac 2).trans_eq (by ring)
      have hP56 : (posteriorCubeMoment pData u z) ^ 5 ≤ (posteriorCubeMoment pData u z) ^ 6 :=
        pow_le_pow_right₀ hP1 (by omega)
      have hlap_abs : |scalarLaplacian (rescaledDensity pData u) z| ≤
          rescaledDensity pData u z * (C * posteriorCubeMoment pData u z) := by
        rw [show scalarLaplacian (rescaledDensity pData u) z =
            rescaledDensity pData u z *
              (scalarLaplacian (rescaledDensity pData u) z / rescaledDensity pData u z) by
          field_simp [hq_pos.ne'], abs_mul, abs_of_pos hq_pos]
        exact mul_le_mul_of_nonneg_left hlap_div hq_pos.le
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (sq_nonneg ‖rescaledScoreJacobian pData u z‖)]
      calc |scalarLaplacian (rescaledDensity pData u) z| * ‖rescaledScoreJacobian pData u z‖ ^ 2
          ≤ (rescaledDensity pData u z * (C * posteriorCubeMoment pData u z)) *
              (C ^ 2 * (posteriorCubeMoment pData u z) ^ 4) :=
            mul_le_mul hlap_abs hJ2 (sq_nonneg _) (by positivity)
        _ = C ^ 3 * (rescaledDensity pData u z * (posteriorCubeMoment pData u z) ^ 5) := by ring
        _ ≤ C ^ 3 * (rescaledDensity pData u z * (posteriorCubeMoment pData u z) ^ 6) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hP56 hq_pos.le) (by positivity)
        _ ≤ C ^ 3 * (M * convGaussPDF pData w z) :=
            mul_le_mul_of_nonneg_left (hM_u z) (by positivity)
        _ = (C ^ 3 * M) * convGaussPDF pData w z := by ring
    refine abs_integral_le_integral_abs.trans (hmono.trans_eq ?_)
    rw [integral_const_mul, integral_convGaussPDF pData hw, mul_one]
  have ha_bd : |∫ z, ‖vecLaplacian (rescaledScore pData u) z‖ ^ 2 ∂rescaledMarginal pData u| ≤
      C ^ 2 * M := by
    refine abs_integral_rescaledMarginal_le_of_posteriorSix pData hu_pos (sq_nonneg C) hM_u
      (ha.trans_le hab) (integrable_rescaledScoreMaterialDeriv_terms pData hu_pos).1 fun z ↦ ?_
    rw [abs_of_nonneg (sq_nonneg _)]
    exact (pow_le_pow_left₀ (norm_nonneg _) (hC u hu_icc z).2.2.2.1 2).trans_eq (by ring)
  have hb_bd : |∫ z, ‖gradient (fun w ↦ ‖rescaledScore pData u w‖ ^ 2) z‖ ^ 2
      ∂rescaledMarginal pData u| ≤ 4 * C ^ 4 * M := by
    have hint_b : Integrable (fun z ↦ ‖gradient (fun w ↦ ‖rescaledScore pData u w‖ ^ 2) z‖ ^ 2)
        (rescaledMarginal pData u) :=
      (integrable_norm_rescaledScore_rpow_mul_gradient_norm_sq pData (m := 4) (by norm_num)
        hu_pos).congr (Filter.Eventually.of_forall fun z ↦ by
        dsimp only; rw [sub_self, Real.rpow_zero, one_mul])
    refine abs_integral_rescaledMarginal_le_of_posteriorSix pData hu_pos (by positivity) hM_u
      (ha.trans_le hab) hint_b fun z ↦ ?_
    rw [gradient_norm_rescaledScore_sq pData hu_pos z, norm_smul,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2), abs_of_nonneg (sq_nonneg _)]
    obtain ⟨hs, hj, _, _, _, _⟩ := hC u hu_icc z
    have hjs : ‖(rescaledScoreJacobian pData u z).toEuclideanLin (rescaledScore pData u z)‖ ≤
        C ^ 2 * (posteriorCubeMoment pData u z) ^ 3 :=
      (norm_jacobian_mul_score_le pData u z).trans
        ((mul_le_mul hj hs (norm_nonneg _) (by positivity)).trans_eq (by ring))
    have h4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hjs 2)
      (by norm_num : (0 : ℝ) ≤ 4)
    calc (2 * ‖(rescaledScoreJacobian pData u z).toEuclideanLin (rescaledScore pData u z)‖) ^ 2
        = 4 * ‖(rescaledScoreJacobian pData u z).toEuclideanLin (rescaledScore pData u z)‖ ^ 2 :=
          by ring
      _ ≤ 4 * (C ^ 2 * (posteriorCubeMoment pData u z) ^ 3) ^ 2 := h4
      _ = 4 * C ^ 4 * (posteriorCubeMoment pData u z) ^ 6 := by ring
  have hab_bd : |∫ z, ⟪vecLaplacian (rescaledScore pData u) z,
      gradient (fun w ↦ ‖rescaledScore pData u w‖ ^ 2) z⟫ ∂rescaledMarginal pData u| ≤
      2 * C ^ 3 * M := by
    refine abs_integral_rescaledMarginal_le_of_posteriorSix pData hu_pos (by positivity) hM_u
      (ha.trans_le hab) (integrable_vecLaplacian_inner_grad_norm_sq pData hu_pos) fun z ↦ ?_
    obtain ⟨hs, hj, _, hlap, _, _⟩ := hC u hu_icc z
    have hjs : ‖(rescaledScoreJacobian pData u z).toEuclideanLin (rescaledScore pData u z)‖ ≤
        C ^ 2 * (posteriorCubeMoment pData u z) ^ 3 :=
      (norm_jacobian_mul_score_le pData u z).trans
        ((mul_le_mul hj hs (norm_nonneg _) (by positivity)).trans_eq (by ring))
    have hP0 : 0 ≤ posteriorCubeMoment pData u z := by
      linarith [one_le_posteriorCubeMoment pData hu_pos z]
    rw [gradient_norm_rescaledScore_sq pData hu_pos z, real_inner_smul_right]
    calc |2 * ⟪vecLaplacian (rescaledScore pData u) z,
          (rescaledScoreJacobian pData u z).toEuclideanLin (rescaledScore pData u z)⟫|
        = 2 * |⟪vecLaplacian (rescaledScore pData u) z,
            (rescaledScoreJacobian pData u z).toEuclideanLin (rescaledScore pData u z)⟫| := by
          rw [abs_mul, abs_of_nonneg zero_le_two]
      _ ≤ 2 * (‖vecLaplacian (rescaledScore pData u) z‖ *
            ‖(rescaledScoreJacobian pData u z).toEuclideanLin (rescaledScore pData u z)‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) zero_le_two
      _ ≤ 2 * ((C * (posteriorCubeMoment pData u z) ^ 3) *
            (C ^ 2 * (posteriorCubeMoment pData u z) ^ 3)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hlap hjs (norm_nonneg _) (mul_nonneg hC0 (pow_nonneg hP0 3)))
            zero_le_two
      _ = 2 * C ^ 3 * (posteriorCubeMoment pData u z) ^ 6 := by ring
  have hexp : Real.exp (4 * u) * Real.exp (2 * u) ≤ Real.exp (6 * b) := by
    rw [← Real.exp_add, show 4 * u + 2 * u = 6 * u by ring]
    exact Real.exp_le_exp.mpr (by linarith [hu.2])
  have hsum_bd : |((∫ z, scalarLaplacian (rescaledDensity pData u) z *
        ‖rescaledScoreJacobian pData u z‖ ^ 2) -
      2 * ∫ z, ‖vecLaplacian (rescaledScore pData u) z‖ ^ 2 ∂rescaledMarginal pData u -
      3 * ∫ z, ⟪vecLaplacian (rescaledScore pData u) z,
        gradient (fun w ↦ ‖rescaledScore pData u w‖ ^ 2) z⟫ ∂rescaledMarginal pData u -
      ∫ z, ‖gradient (fun w ↦ ‖rescaledScore pData u w‖ ^ 2) z‖ ^ 2
        ∂rescaledMarginal pData u)| ≤
      C ^ 3 * M + 2 * C ^ 2 * M + 6 * C ^ 3 * M + 4 * C ^ 4 * M := by
    have hs1 : |2 * ∫ z, ‖vecLaplacian (rescaledScore pData u) z‖ ^ 2 ∂rescaledMarginal pData u| ≤
        2 * C ^ 2 * M := by
      rw [abs_mul, abs_of_nonneg zero_le_two]
      linarith
    have hs2 : |3 * ∫ z, ⟪vecLaplacian (rescaledScore pData u) z,
          gradient (fun w ↦ ‖rescaledScore pData u w‖ ^ 2) z⟫ ∂rescaledMarginal pData u| ≤
        6 * C ^ 3 * M := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
      linarith
    have s1 := (abs_sub _ _).trans (add_le_add hT0_bd hs1)
    have s2 := (abs_sub _ _).trans (add_le_add s1 hs2)
    exact (abs_sub _ _).trans (add_le_add s2 hb_bd)
  change |Real.exp (4 * u) * df u| ≤ _
  rw [hdf, abs_mul, abs_of_pos (Real.exp_pos _), abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (4 * u) * (Real.exp (2 * u) * |_|)
      = (Real.exp (4 * u) * Real.exp (2 * u)) * |_| := by ring
    _ ≤ Real.exp (6 * b) * (C ^ 3 * M + 2 * C ^ 2 * M + 6 * C ^ 3 * M + 4 * C ^ 4 * M) :=
        mul_le_mul hexp hsum_bd (abs_nonneg _) (by positivity)

private lemma intervalIntegrable_deriv_score_four_local {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun u ↦ Real.exp (4 * u) *
      deriv (fun τ ↦ ∫ z, ‖rescaledScore pData τ z‖ ^ 4 ∂rescaledMarginal pData τ) u)
      volume a b := by
  obtain ⟨C, _, hC⟩ := pointwise_bounds_posteriorCubeMoment pData ha hab
  obtain ⟨M, _, hM⟩ := rescaledDensity_mul_posterior_pow_le pData ha hab 3 6
  let df : ℝ → ℝ := fun u ↦ deriv
    (fun τ ↦ ∫ z, ‖rescaledScore pData τ z‖ ^ 4 ∂rescaledMarginal pData τ) u
  have hmeas : AEStronglyMeasurable (fun u ↦ Real.exp (4 * u) * df u)
      (volume.restrict (Ioc a b)) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.mul
      (measurable_deriv _)).aestronglyMeasurable
  let B₃ : ℝ := Real.exp (6 * b) * (4 * C ^ 4 * M + 8 * C ^ 4 * M)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  refine Integrable.of_bound hmeas B₃ ?_
  refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun u hu ↦ ?_)
  have hu_icc : u ∈ Icc a b := Ioc_subset_Icc_self hu
  have hu_pos : 0 < u := ha.trans hu.1
  have hM_u : ∀ z, rescaledDensity pData u z * (posteriorCubeMoment pData u z) ^ 6 ≤
      M * convGaussPDF pData (2 * rescaledVariance b) z := fun z ↦ by
    simpa [posteriorCubeMoment_def] using hM u hu_icc z
  have hd := hasDerivAt_integral_norm_rescaledScore_rpow pData (m := 4) (by norm_num) hu_pos
  have heq : (fun τ ↦ ∫ z, ‖rescaledScore pData τ z‖ ^ (4 : ℝ) ∂rescaledMarginal pData τ) =
      fun τ ↦ ∫ z, ‖rescaledScore pData τ z‖ ^ 4 ∂rescaledMarginal pData τ :=
    funext fun τ ↦ integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
      dsimp only; rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast])
  rw [heq] at hd
  have hX4_bd : |∫ z, ‖rescaledScore pData u z‖ ^ ((4 : ℝ) - 2) *
      ‖rescaledScoreJacobian pData u z‖ ^ 2 ∂rescaledMarginal pData u| ≤ C ^ 4 * M := by
    refine abs_integral_rescaledMarginal_le_of_posteriorSix pData hu_pos (by positivity) hM_u
      (ha.trans_le hab)
      (integrable_norm_rescaledScore_rpow_mul_jacobian_sq pData (m := 4) (by norm_num) hu_pos)
      fun z ↦ ?_
    rw [show (4 : ℝ) - 2 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    obtain ⟨hs, hj, _, _, _, _⟩ := hC u hu_icc z
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hs 2
    have h2 := pow_le_pow_left₀ (norm_nonneg _) hj 2
    exact (mul_le_mul h1 h2 (sq_nonneg _) (by positivity)).trans_eq (by ring)
  have hX4'_bd : |∫ z, ‖rescaledScore pData u z‖ ^ ((4 : ℝ) - 4) *
      ‖gradient (fun w ↦ ‖rescaledScore pData u w‖ ^ 2) z‖ ^ 2
        ∂rescaledMarginal pData u| ≤ 4 * C ^ 4 * M := by
    refine abs_integral_rescaledMarginal_le_of_posteriorSix pData hu_pos (by positivity) hM_u
      (ha.trans_le hab)
      (integrable_norm_rescaledScore_rpow_mul_gradient_norm_sq pData (m := 4)
        (by norm_num) hu_pos) fun z ↦ ?_
    rw [sub_self, Real.rpow_zero, one_mul, abs_of_nonneg (sq_nonneg _),
      gradient_norm_rescaledScore_sq pData hu_pos z, norm_smul,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
    obtain ⟨hs, hj, _, _, _, _⟩ := hC u hu_icc z
    have hjs : ‖(rescaledScoreJacobian pData u z).toEuclideanLin (rescaledScore pData u z)‖ ≤
        C ^ 2 * (posteriorCubeMoment pData u z) ^ 3 :=
      (norm_jacobian_mul_score_le pData u z).trans
        ((mul_le_mul hj hs (norm_nonneg _) (by positivity)).trans_eq (by ring))
    have h4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hjs 2)
      (by norm_num : (0 : ℝ) ≤ 4)
    calc (2 * ‖(rescaledScoreJacobian pData u z).toEuclideanLin (rescaledScore pData u z)‖) ^ 2
        = 4 * ‖(rescaledScoreJacobian pData u z).toEuclideanLin (rescaledScore pData u z)‖ ^ 2 :=
          by ring
      _ ≤ 4 * (C ^ 2 * (posteriorCubeMoment pData u z) ^ 3) ^ 2 := h4
      _ = 4 * C ^ 4 * (posteriorCubeMoment pData u z) ^ 6 := by ring
  have hexp : Real.exp (4 * u) * Real.exp (2 * u) ≤ Real.exp (6 * b) := by
    rw [← Real.exp_add, show 4 * u + 2 * u = 6 * u by ring]
    exact Real.exp_le_exp.mpr (by linarith [hu.2])
  have hdf : df u = Real.exp (2 * u) *
      (-4 * ∫ z, ‖rescaledScore pData u z‖ ^ ((4 : ℝ) - 2) *
          ‖rescaledScoreJacobian pData u z‖ ^ 2 ∂rescaledMarginal pData u -
        4 * (4 - 2) / 4 * ∫ z, ‖rescaledScore pData u z‖ ^ ((4 : ℝ) - 4) *
          ‖gradient (fun w ↦ ‖rescaledScore pData u w‖ ^ 2) z‖ ^ 2
            ∂rescaledMarginal pData u) := hd.deriv
  change |Real.exp (4 * u) * df u| ≤ _
  rw [hdf, abs_mul, abs_of_pos (Real.exp_pos _), abs_mul, abs_of_pos (Real.exp_pos _)]
  have hsub_bd : |-4 * ∫ z, ‖rescaledScore pData u z‖ ^ ((4 : ℝ) - 2) *
        ‖rescaledScoreJacobian pData u z‖ ^ 2 ∂rescaledMarginal pData u -
      4 * (4 - 2) / 4 * ∫ z, ‖rescaledScore pData u z‖ ^ ((4 : ℝ) - 4) *
        ‖gradient (fun w ↦ ‖rescaledScore pData u w‖ ^ 2) z‖ ^ 2
          ∂rescaledMarginal pData u| ≤ 4 * C ^ 4 * M + 8 * C ^ 4 * M := by
    have ht1 : |-4 * ∫ z, ‖rescaledScore pData u z‖ ^ ((4 : ℝ) - 2) *
          ‖rescaledScoreJacobian pData u z‖ ^ 2 ∂rescaledMarginal pData u| ≤ 4 * C ^ 4 * M := by
      rw [abs_mul, abs_neg, abs_of_nonneg zero_le_four]
      linarith
    have ht2 : |4 * (4 - 2) / 4 * ∫ z, ‖rescaledScore pData u z‖ ^ ((4 : ℝ) - 4) *
          ‖gradient (fun w ↦ ‖rescaledScore pData u w‖ ^ 2) z‖ ^ 2
            ∂rescaledMarginal pData u| ≤ 8 * C ^ 4 * M := by
      rw [show (4 : ℝ) * (4 - 2) / 4 = 2 by norm_num, abs_mul, abs_of_nonneg zero_le_two]
      linarith
    exact (abs_sub _ _).trans (add_le_add ht1 ht2)
  calc Real.exp (4 * u) * (Real.exp (2 * u) * |_|)
      = (Real.exp (4 * u) * Real.exp (2 * u)) * |_| := by ring
    _ ≤ Real.exp (6 * b) * (4 * C ^ 4 * M + 8 * C ^ 4 * M) :=
        mul_le_mul hexp hsub_bd (abs_nonneg _) (by positivity)

/-- Interval integrability of the three weighted score-moment derivative integrands on any compact
subinterval `[a, b] ⊂ (0, ∞)`. -/
theorem intervalIntegrable_deriv_moments {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun u ↦ Real.exp (2 * u) *
        deriv (fun τ ↦ ∫ z, ‖rescaledScore pData τ z‖ ^ 2 ∂rescaledMarginal pData τ) u)
        volume a b ∧
    IntervalIntegrable (fun u ↦ Real.exp (4 * u) *
        deriv (fun τ ↦ ∫ z, ‖rescaledScoreJacobian pData τ z‖ ^ 2 ∂rescaledMarginal pData τ) u)
        volume a b ∧
    IntervalIntegrable (fun u ↦ Real.exp (4 * u) *
        deriv (fun τ ↦ ∫ z, ‖rescaledScore pData τ z‖ ^ 4 ∂rescaledMarginal pData τ) u)
        volume a b :=
  ⟨intervalIntegrable_deriv_score_sq_local pData ha hab,
   intervalIntegrable_deriv_jac_sq_local pData ha hab,
   intervalIntegrable_deriv_score_four_local pData ha hab⟩

end Papers.arxiv_2508_16306

end
