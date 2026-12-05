module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luo Long, Coralia Cartis, Paz Fink Shustin,
   "Nonlinear Dimensionality Reduction Techniques for Bayesian Optimization", arXiv:2510.15435,
   https://arxiv.org/abs/2510.15435. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ConditionalProbability
public import Papers.arxiv_2510_15435.Defs

import Mathlib.Analysis.MeanInequalities
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# Average-to-Uniform Reconstruction and Certified Representation Gap

This module formalizes the average-to-uniform conversion, uniform reconstruction within the
conditioned Bayesian optimization latent region, and certified upper bound on the fixed-VAE
representation gap from Luo Long, Coralia Cartis, and Paz Fink Shustin, *Nonlinear Dimensionality
Reduction Techniques for Bayesian Optimization* (`arXiv:2510.15435`).

## Main declarations

* Average-to-uniform conversion under a local lower-mass condition:
  `average_to_uniform_pointwise`, `average_to_uniform_bound`, `optimalLocalRadius`,
  `optimalLocalRadius_def`, `optimalLocalRadius_pos`, `avgToUniformConst`,
  `avgToUniformConst_def`, `average_to_uniform_closed_form`.
* Lipschitz continuity of population reconstruction loss and conditioned encoder reconstruction
  control: `abs_popReconLoss_sub_le`, `sup_popReconLoss_le`, `condEncoderReconLoss`,
  `condEncoderReconLoss_def`, `condEncoderReconLoss_apply`, `condEncoderReconLoss_nonneg`,
  `condEncoderReconLoss_le_div`, `condEncoderReconLoss_le_diam`,
  `condEncoderReconLoss_le_uniformReconCert`, `uniform_reconstruction_in_region`.
* Certified upper bound on the fixed-VAE representation gap:
  `certified_representation_gap`.

## Source correspondence

Formalizes Appendix C.1 and Appendix C.2 of `sn-article.tex`
(`arXiv:2510.15435`):

* `\label{lem:average-to-uniform}`:
  `average_to_uniform_pointwise`, `average_to_uniform_bound`, `optimalLocalRadius`,
  `avgToUniformConst`, `average_to_uniform_closed_form`.
* `\label{lem:uniform-reconstruction-in-region}`:
  `abs_popReconLoss_sub_le`, `sup_popReconLoss_le`, `condEncoderReconLoss`,
  `condEncoderReconLoss_le_div`, `condEncoderReconLoss_le_diam`,
  `condEncoderReconLoss_le_uniformReconCert`, `uniform_reconstruction_in_region`.
* `\label{prop:certified-representation-gap}`:
  `certified_representation_gap`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2510_15435

/-! ### 1. Average-to-Uniform Conversion -/

section AverageToUniform

variable {D : ℕ}

/-- Pointwise average-to-uniform conversion under a local lower-mass condition: if a nonnegative
`K_u`-Lipschitz function `u` on a measurable set `M` has set integral at most `ε` under a finite
measure `μ` satisfying `μ (ball x ρ ∩ M) ≥ c_μ * ρ ^ m_dim`, then
`u x ≤ K_u * ρ + ε / (c_μ * ρ ^ m_dim)` for every `x ∈ M` and `ρ ∈ (0, ρ₀]`. -/
theorem average_to_uniform_pointwise
    {μ : Measure (EuclideanSpace ℝ (Fin D))} [IsFiniteMeasure μ]
    {M : Set (EuclideanSpace ℝ (Fin D))} (hM : MeasurableSet M)
    {u : EuclideanSpace ℝ (Fin D) → ℝ} {K_u c_μ m_dim ρ₀ ε : ℝ}
    (hKu : 0 ≤ K_u) (hc : 0 < c_μ)
    (hmass : ∀ x ∈ M, ∀ ρ ∈ Set.Ioc 0 ρ₀,
      ENNReal.ofReal (c_μ * ρ ^ m_dim) ≤ μ (Metric.ball x ρ ∩ M))
    (hu_nonneg : ∀ x ∈ M, 0 ≤ u x)
    (hu_lip : ∀ x ∈ M, ∀ y ∈ M, |u x - u y| ≤ K_u * ‖x - y‖)
    (hu_int : IntegrableOn u M μ) (hint_le : ∫ x in M, u x ∂μ ≤ ε)
    {x : EuclideanSpace ℝ (Fin D)} (hx : x ∈ M) {ρ : ℝ} (hρ : ρ ∈ Set.Ioc 0 ρ₀) :
    u x ≤ K_u * ρ + ε / (c_μ * ρ ^ m_dim) := by
  have hρpos : 0 < ρ := hρ.1
  have hden_pos : 0 < c_μ * ρ ^ m_dim := mul_pos hc (Real.rpow_pos_of_pos hρpos m_dim)
  set c : ℝ := max (u x - K_u * ρ) 0
  have hc_nonneg : 0 ≤ c := le_max_right _ _
  have hBM : MeasurableSet (Metric.ball x ρ ∩ M) := Metric.isOpen_ball.measurableSet.inter hM
  have hpoint : ∀ y ∈ Metric.ball x ρ ∩ M, c ≤ u y := by
    intro y ⟨hyB, hyM⟩
    refine max_le ?_ (hu_nonneg y hyM)
    have hdist : ‖x - y‖ ≤ ρ := by
      rw [← dist_eq_norm, dist_comm]
      exact (Metric.mem_ball.mp hyB).le
    have hlip : u x - u y ≤ K_u * ρ :=
      (le_abs_self _).trans ((hu_lip x hx y hyM).trans (mul_le_mul_of_nonneg_left hdist hKu))
    linarith
  have hmass_real : c_μ * ρ ^ m_dim ≤ μ.real (Metric.ball x ρ ∩ M) := by
    rw [measureReal_def]
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ _)).mp (hmass x hx ρ hρ)
  have hint_sub : ∫ y in Metric.ball x ρ ∩ M, u y ∂μ ≤ ∫ y in M, u y ∂μ :=
    setIntegral_mono_set hu_int (ae_restrict_of_forall_mem hM hu_nonneg)
      (Eventually.of_forall Set.inter_subset_right)
  have hint_const : ∫ _ in Metric.ball x ρ ∩ M, c ∂μ ≤ ∫ y in Metric.ball x ρ ∩ M, u y ∂μ :=
    setIntegral_mono_on (integrableOn_const (measure_ne_top μ _))
      (hu_int.mono_set Set.inter_subset_right) hBM hpoint
  rw [setIntegral_const, smul_eq_mul] at hint_const
  have hcore : (c_μ * ρ ^ m_dim) * c ≤ ε :=
    (mul_le_mul_of_nonneg_right hmass_real hc_nonneg).trans
      (hint_const.trans (hint_sub.trans hint_le))
  have hc_le : c ≤ ε / (c_μ * ρ ^ m_dim) := by
    rw [le_div_iff₀ hden_pos, mul_comm]
    exact hcore
  have hsub : u x - K_u * ρ ≤ ε / (c_μ * ρ ^ m_dim) := (le_max_left _ _).trans hc_le
  linarith

/-- Uniform average-to-uniform bound: under the hypotheses of `average_to_uniform_pointwise`
with `M.Nonempty` and `0 < ρ₀`, the supremum `sSup (u '' M)` is bounded above by
`avgToUniformInf K_u c_μ m_dim ρ₀ ε`. -/
theorem average_to_uniform_bound
    {μ : Measure (EuclideanSpace ℝ (Fin D))} [IsFiniteMeasure μ]
    {M : Set (EuclideanSpace ℝ (Fin D))} (hM : MeasurableSet M) (hMne : M.Nonempty)
    {u : EuclideanSpace ℝ (Fin D) → ℝ} {K_u c_μ m_dim ρ₀ ε : ℝ}
    (hKu : 0 ≤ K_u) (hc : 0 < c_μ) (hρ₀ : 0 < ρ₀)
    (hmass : ∀ x ∈ M, ∀ ρ ∈ Set.Ioc 0 ρ₀,
      ENNReal.ofReal (c_μ * ρ ^ m_dim) ≤ μ (Metric.ball x ρ ∩ M))
    (hu_nonneg : ∀ x ∈ M, 0 ≤ u x)
    (hu_lip : ∀ x ∈ M, ∀ y ∈ M, |u x - u y| ≤ K_u * ‖x - y‖)
    (hu_int : IntegrableOn u M μ) (hint_le : ∫ x in M, u x ∂μ ≤ ε) :
    sSup (u '' M) ≤ avgToUniformInf K_u c_μ m_dim ρ₀ ε := by
  refine le_avgToUniformInf hρ₀ fun ρ hρ ↦ csSup_le (hMne.image u) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact average_to_uniform_pointwise hM hKu hc hmass hu_nonneg hu_lip hu_int hint_le hx hρ

/-- Optimal balancing radius `ρ_* = (m_dim * ε / (c_μ * K_u)) ^ ((m_dim + 1)⁻¹)` minimizing
`ρ ↦ K_u * ρ + ε / (c_μ * ρ ^ m_dim)` over `(0, ∞)`. -/
noncomputable def optimalLocalRadius (K_u c_μ m_dim ε : ℝ) : ℝ :=
  (m_dim * ε / (c_μ * K_u)) ^ ((m_dim + 1)⁻¹)

/-- Definitional unfolding of `optimalLocalRadius`. -/
theorem optimalLocalRadius_def (K_u c_μ m_dim ε : ℝ) :
    optimalLocalRadius K_u c_μ m_dim ε = (m_dim * ε / (c_μ * K_u)) ^ ((m_dim + 1)⁻¹) :=
  (rfl)

/-- The optimal balancing radius is strictly positive when `K_u`, `c_μ`, `m_dim`, and `ε` are
strictly positive. -/
theorem optimalLocalRadius_pos {K_u c_μ m_dim ε : ℝ}
    (hKu : 0 < K_u) (hc : 0 < c_μ) (hm : 0 < m_dim) (hε : 0 < ε) :
    0 < optimalLocalRadius K_u c_μ m_dim ε := by
  rw [optimalLocalRadius_def]
  exact Real.rpow_pos_of_pos (by positivity) _

/-- Dimensional constant `C_m = (m_dim + 1) * m_dim ^ (-(m_dim / (m_dim + 1)))` appearing in the
closed-form average-to-uniform conversion bound. -/
noncomputable def avgToUniformConst (m_dim : ℝ) : ℝ :=
  (m_dim + 1) * m_dim ^ (-(m_dim / (m_dim + 1)))

/-- Definitional unfolding of `avgToUniformConst`. -/
theorem avgToUniformConst_def (m_dim : ℝ) :
    avgToUniformConst m_dim = (m_dim + 1) * m_dim ^ (-(m_dim / (m_dim + 1))) :=
  (rfl)

/-- Closed-form evaluation of `avgToUniformInf`: when `ε`, `K_u`, `c_μ`, and `m_dim` are strictly
positive and the optimal balancing radius satisfies `optimalLocalRadius K_u c_μ m_dim ε ≤ ρ₀`,
the infimum over `ρ ∈ (0, ρ₀]` equals
`avgToUniformConst m_dim * K_u ^ (m_dim / (m_dim + 1)) * (ε / c_μ) ^ ((m_dim + 1)⁻¹)`. -/
theorem average_to_uniform_closed_form {K_u c_μ m_dim ρ₀ ε : ℝ}
    (hε : 0 < ε) (hKu : 0 < K_u) (hc : 0 < c_μ) (hm : 0 < m_dim)
    (hρ_le : optimalLocalRadius K_u c_μ m_dim ε ≤ ρ₀) :
    avgToUniformInf K_u c_μ m_dim ρ₀ ε =
      avgToUniformConst m_dim * K_u ^ (m_dim / (m_dim + 1)) * (ε / c_μ) ^ ((m_dim + 1)⁻¹) := by
  have hm1 : 0 < m_dim + 1 := by linarith
  have hm1_ne : m_dim + 1 ≠ 0 := hm1.ne'
  set p : ℝ := (m_dim + 1)⁻¹
  set q : ℝ := m_dim / (m_dim + 1)
  have hp_pos : 0 < p := inv_pos.mpr hm1
  have hq_pos : 0 < q := div_pos hm hm1
  have hqp : q + p = 1 := by
    simp only [p, q]
    field_simp [hm1_ne]
  have hmp : m_dim * p = q := by
    simp only [p, q, div_eq_mul_inv]
  have hρs_pos : 0 < optimalLocalRadius K_u c_μ m_dim ε :=
    optimalLocalRadius_pos hKu hc hm hε
  have hρ₀_pos : 0 < ρ₀ := hρs_pos.trans_le hρ_le
  refine le_antisymm ?_ ?_
  · refine (avgToUniformInf_le hKu.le hc.le hε.le ⟨hρs_pos, hρ_le⟩).trans_eq ?_
    set t : ℝ := m_dim * ε / (c_μ * K_u)
    have ht_pos : 0 < t := by positivity
    have ht_eq : t = m_dim * (ε / c_μ) / K_u := by
      simp only [t]
      ring
    have hεc_pos : 0 < ε / c_μ := div_pos hε hc
    have hρs_eq : optimalLocalRadius K_u c_μ m_dim ε = t ^ p := optimalLocalRadius_def _ _ _ _
    have hterm1 : K_u * t ^ p = m_dim ^ p * K_u ^ q * (ε / c_μ) ^ p := by
      rw [ht_eq, Real.div_rpow (mul_nonneg hm.le hεc_pos.le) hKu.le,
        Real.mul_rpow hm.le hεc_pos.le]
      have hKu_split : K_u = K_u ^ q * K_u ^ p := by
        rw [← Real.rpow_add hKu, hqp, Real.rpow_one]
      have hKup_ne : K_u ^ p ≠ 0 := (Real.rpow_pos_of_pos hKu p).ne'
      conv_lhs => arg 1; rw [hKu_split]
      field_simp [hKup_ne]
    have hterm2 : ε / (c_μ * (t ^ p) ^ m_dim) = m_dim ^ (-q) * K_u ^ q * (ε / c_μ) ^ p := by
      rw [← Real.rpow_mul ht_pos.le, mul_comm p m_dim, hmp, ht_eq,
        Real.div_rpow (mul_nonneg hm.le hεc_pos.le) hKu.le,
        Real.mul_rpow hm.le hεc_pos.le, Real.rpow_neg hm.le]
      have hεc_split : ε / c_μ = (ε / c_μ) ^ q * (ε / c_μ) ^ p := by
        rw [← Real.rpow_add hεc_pos, hqp, Real.rpow_one]
      have hmq_ne : m_dim ^ q ≠ 0 := (Real.rpow_pos_of_pos hm q).ne'
      have hεcq_ne : (ε / c_μ) ^ q ≠ 0 := (Real.rpow_pos_of_pos hεc_pos q).ne'
      have hKuq_ne : K_u ^ q ≠ 0 := (Real.rpow_pos_of_pos hKu q).ne'
      rw [← div_div]
      conv_lhs => arg 1; rw [hεc_split]
      field_simp [hmq_ne, hεcq_ne, hKuq_ne]
    have hsum_m : m_dim ^ p + m_dim ^ (-q) = avgToUniformConst m_dim := by
      rw [avgToUniformConst_def]
      have hp_eq : p = 1 + (-q) := by linarith
      rw [hp_eq, Real.rpow_add hm, Real.rpow_one]
      ring
    rw [hρs_eq, hterm1, hterm2]
    calc
      m_dim ^ p * K_u ^ q * (ε / c_μ) ^ p + m_dim ^ (-q) * K_u ^ q * (ε / c_μ) ^ p
          = (m_dim ^ p + m_dim ^ (-q)) * K_u ^ q * (ε / c_μ) ^ p := by ring
      _ = avgToUniformConst m_dim * K_u ^ q * (ε / c_μ) ^ p := by rw [hsum_m]
  · refine le_avgToUniformInf hρ₀_pos fun ρ hρ ↦ ?_
    have hρpos : 0 < ρ := hρ.1
    have hεc_pos : 0 < ε / c_μ := div_pos hε hc
    have hρm_pos : 0 < ρ ^ m_dim := Real.rpow_pos_of_pos hρpos m_dim
    set a : ℝ := (m_dim + 1) / m_dim * (K_u * ρ)
    set b : ℝ := (m_dim + 1) * (ε / (c_μ * ρ ^ m_dim))
    have ha_nonneg : 0 ≤ a := by positivity
    have hb_nonneg : 0 ≤ b := by positivity
    have hamgm :=
      Real.geom_mean_le_arith_mean2_weighted hq_pos.le hp_pos.le ha_nonneg hb_nonneg hqp
    have hrhs : q * a + p * b = K_u * ρ + ε / (c_μ * ρ ^ m_dim) := by
      simp only [p, q, a, b]
      have hm_ne : m_dim ≠ 0 := hm.ne'
      field_simp [hm1_ne, hm_ne]
    have ha_pow : a ^ q = (m_dim + 1) ^ q * m_dim ^ (-q) * K_u ^ q * ρ ^ q := by
      have ha_rw : a = ((m_dim + 1) * m_dim⁻¹) * K_u * ρ := by
        simp only [a, div_eq_mul_inv]
        ring
      rw [ha_rw, Real.mul_rpow (by positivity) hρpos.le,
        Real.mul_rpow (by positivity) hKu.le,
        Real.mul_rpow hm1.le (inv_nonneg.mpr hm.le),
        Real.inv_rpow hm.le, ← Real.rpow_neg hm.le]
    have hb_pow : b ^ p = (m_dim + 1) ^ p * (ε / c_μ) ^ p * ρ ^ (-q) := by
      have hb_rw : b = (m_dim + 1) * (ε / c_μ) * (ρ ^ m_dim)⁻¹ := by
        simp only [b]
        field_simp [hc.ne', hρm_pos.ne']
      rw [hb_rw, Real.mul_rpow (by positivity) (inv_nonneg.mpr hρm_pos.le),
        Real.mul_rpow hm1.le hεc_pos.le, Real.inv_rpow hρm_pos.le, ← Real.rpow_neg hρm_pos.le,
        ← Real.rpow_mul hρpos.le, mul_neg, hmp]
    have hlhs : a ^ q * b ^ p = avgToUniformConst m_dim * K_u ^ q * (ε / c_μ) ^ p := by
      rw [ha_pow, hb_pow, avgToUniformConst_def]
      have hm1_pow : (m_dim + 1) ^ q * (m_dim + 1) ^ p = m_dim + 1 := by
        rw [← Real.rpow_add hm1, hqp, Real.rpow_one]
      have hρ_cancel : ρ ^ q * ρ ^ (-q) = 1 := by
        rw [← Real.rpow_add hρpos, add_neg_cancel, Real.rpow_zero]
      calc
        (m_dim + 1) ^ q * m_dim ^ (-q) * K_u ^ q * ρ ^ q *
            ((m_dim + 1) ^ p * (ε / c_μ) ^ p * ρ ^ (-q))
            = ((m_dim + 1) ^ q * (m_dim + 1) ^ p) * m_dim ^ (-q) * K_u ^ q *
                (ε / c_μ) ^ p * (ρ ^ q * ρ ^ (-q)) := by ring
        _ = (m_dim + 1) * m_dim ^ (-q) * K_u ^ q * (ε / c_μ) ^ p * 1 := by
              rw [hm1_pow, hρ_cancel]
        _ = (m_dim + 1) * m_dim ^ (-q) * K_u ^ q * (ε / c_μ) ^ p := mul_one _
    rw [hlhs, hrhs] at hamgm
    exact hamgm

end AverageToUniform

/-! ### 2. Uniform Reconstruction within the Conditioned Latent Region -/

section UniformReconstruction

variable {D d : ℕ}

private lemma cond_eq_smul_restrict {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {s : Set α} (hs : MeasurableSet s) :
    μ[|s] = (μ s)⁻¹ • μ.restrict s := by
  ext t _
  rw [ProbabilityTheory.cond_apply hs, smul_apply, Measure.restrict_apply' hs,
    Set.inter_comm, smul_eq_mul]

/-- Lipschitz continuity of the population reconstruction loss `x ↦ popReconLoss r m s x`:
for a `K_θ`-Lipschitz decoder `r` and a diagonal Gaussian encoder `(m, s)` with strictly positive
standard deviations whose parameter map is `K_φ`-Lipschitz,
`|popReconLoss r m s x - popReconLoss r m s y| ≤ (1 + K_φ * K_θ) * ‖x - y‖`. -/
theorem abs_popReconLoss_sub_le
    {r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D)}
    {m s : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin d)}
    {K_θ : NNReal} (hr : LipschitzWith K_θ r)
    (hs : ∀ x j, 0 < s x j)
    {K_φ : ℝ}
    (hLip : ∀ x y, Real.sqrt (‖m x - m y‖ ^ 2 + ‖s x - s y‖ ^ 2) ≤ K_φ * ‖x - y‖)
    (x y : EuclideanSpace ℝ (Fin D)) :
    |popReconLoss r m s x - popReconLoss r m s y| ≤ (1 + K_φ * (K_θ : ℝ)) * ‖x - y‖ := by
  rw [popReconLoss_apply, popReconLoss_apply]
  set μx := diagGaussian (m x) (s x)
  set μy := diagGaussian (m y) (s y)
  have hInt_xx : Integrable (fun z ↦ ‖x - r z‖) μx :=
    integrable_norm_sub_decoder_diagGaussian_of_lipschitzWith hr x (m x) (s x)
  have hInt_xy : Integrable (fun z ↦ ‖x - r z‖) μy :=
    integrable_norm_sub_decoder_diagGaussian_of_lipschitzWith hr x (m y) (s y)
  have hInt_yy : Integrable (fun z ↦ ‖y - r z‖) μy :=
    integrable_norm_sub_decoder_diagGaussian_of_lipschitzWith hr y (m y) (s y)
  have hterm1 : |∫ z, ‖x - r z‖ ∂μx - ∫ z, ‖x - r z‖ ∂μy| ≤ (K_θ : ℝ) * (K_φ * ‖x - y‖) := by
    by_cases hKθ0 : (K_θ : ℝ) = 0
    · have hconst : ∀ z, ‖x - r z‖ = ‖x - r 0‖ := fun z ↦ by
        have hsub := abs_norm_sub_decoder_le hr x z 0
        rw [hKθ0, zero_mul] at hsub
        exact sub_eq_zero.mp (abs_nonpos_iff.mp hsub)
      simp only [hconst, integral_const, probReal_univ, one_smul, sub_self, abs_zero, hKθ0,
        zero_mul, le_refl]
    · have hKθ_pos : 0 < (K_θ : ℝ) := lt_of_le_of_ne K_θ.coe_nonneg (Ne.symm hKθ0)
      set ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ (K_θ : ℝ)⁻¹ * ‖x - r z‖
      have hψ_lip : LipschitzWith 1 ψ := by
        refine LipschitzWith.of_dist_le_mul fun z z' ↦ ?_
        rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm]
        dsimp only [ψ]
        rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hKθ_pos)]
        calc
          (K_θ : ℝ)⁻¹ * |‖x - r z‖ - ‖x - r z'‖|
              ≤ (K_θ : ℝ)⁻¹ * ((K_θ : ℝ) * ‖z - z'‖) :=
                mul_le_mul_of_nonneg_left (abs_norm_sub_decoder_le hr x z z')
                  (inv_nonneg.mpr hKθ_pos.le)
          _ = ‖z - z'‖ := inv_mul_cancel_left₀ hKθ_pos.ne' _
      have hψ_x : Integrable ψ μx := hInt_xx.const_mul _
      have hψ_y : Integrable ψ μy := hInt_xy.const_mul _
      have hW1 : TauCeti.wassersteinEDist 1 μx μy ≤ ENNReal.ofReal (K_φ * ‖x - y‖) :=
        wassersteinEDist_one_diagGaussian_le (hs x) (hs y) (hLip x y)
      have hKφ_nonneg : 0 ≤ K_φ * ‖x - y‖ := (Real.sqrt_nonneg _).trans (hLip x y)
      have hpos_le : ∫ z, ψ z ∂μx - ∫ z, ψ z ∂μy ≤ K_φ * ‖x - y‖ :=
        (ENNReal.ofReal_le_ofReal_iff hKφ_nonneg).mp
          ((TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hψ_lip hψ_x hψ_y).trans
            hW1)
      have hneg_le : -(∫ z, ψ z ∂μx - ∫ z, ψ z ∂μy) ≤ K_φ * ‖x - y‖ := by
        have hkr :=
          (TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hψ_lip.neg hψ_x.neg
            hψ_y.neg).trans hW1
        have hkr_real := (ENNReal.ofReal_le_ofReal_iff hKφ_nonneg).mp hkr
        simp only [Pi.neg_apply, integral_neg] at hkr_real
        linarith
      have habs_ψ : |∫ z, ψ z ∂μx - ∫ z, ψ z ∂μy| ≤ K_φ * ‖x - y‖ :=
        abs_le.mpr ⟨by linarith, hpos_le⟩
      have hscale :
          ∫ z, ‖x - r z‖ ∂μx - ∫ z, ‖x - r z‖ ∂μy =
            (K_θ : ℝ) * (∫ z, ψ z ∂μx - ∫ z, ψ z ∂μy) := by
        dsimp only [ψ]
        rw [integral_const_mul, integral_const_mul, ← mul_sub,
          mul_inv_cancel_left₀ hKθ_pos.ne']
      rw [hscale, abs_mul, abs_of_pos hKθ_pos]
      exact mul_le_mul_of_nonneg_left habs_ψ hKθ_pos.le
  have hterm2 : |∫ z, ‖x - r z‖ ∂μy - ∫ z, ‖y - r z‖ ∂μy| ≤ ‖x - y‖ := by
    rw [← integral_sub hInt_xy hInt_yy]
    calc
      |∫ z, (‖x - r z‖ - ‖y - r z‖) ∂μy|
          ≤ ∫ z, |‖x - r z‖ - ‖y - r z‖| ∂μy := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun z ↦ ‖x - r z‖ - ‖y - r z‖)
      _ ≤ ∫ _, ‖x - y‖ ∂μy := by
            refine integral_mono (hInt_xy.sub hInt_yy).abs (integrable_const _) fun z ↦ ?_
            calc
              |‖x - r z‖ - ‖y - r z‖| ≤ ‖(x - r z) - (y - r z)‖ := abs_norm_sub_norm_le _ _
              _ = ‖x - y‖ := by rw [sub_sub_sub_cancel_right]
      _ = ‖x - y‖ := by simp
  have hsplit :
      ∫ z, ‖x - r z‖ ∂μx - ∫ z, ‖y - r z‖ ∂μy =
        (∫ z, ‖x - r z‖ ∂μx - ∫ z, ‖x - r z‖ ∂μy) +
          (∫ z, ‖x - r z‖ ∂μy - ∫ z, ‖y - r z‖ ∂μy) := by
    ring
  rw [hsplit]
  calc
    |(∫ z, ‖x - r z‖ ∂μx - ∫ z, ‖x - r z‖ ∂μy) +
        (∫ z, ‖x - r z‖ ∂μy - ∫ z, ‖y - r z‖ ∂μy)|
        ≤ |∫ z, ‖x - r z‖ ∂μx - ∫ z, ‖x - r z‖ ∂μy| +
            |∫ z, ‖x - r z‖ ∂μy - ∫ z, ‖y - r z‖ ∂μy| := abs_add_le _ _
    _ ≤ (K_θ : ℝ) * (K_φ * ‖x - y‖) + ‖x - y‖ := add_le_add hterm1 hterm2
    _ = (1 + K_φ * (K_θ : ℝ)) * ‖x - y‖ := by ring

private lemma continuous_popReconLoss
    {r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D)}
    {m s : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin d)}
    {K_θ : NNReal} (hr : LipschitzWith K_θ r)
    (hs : ∀ x j, 0 < s x j)
    {K_φ : ℝ} (hKφ : 0 ≤ K_φ)
    (hLip : ∀ x y, Real.sqrt (‖m x - m y‖ ^ 2 + ‖s x - s y‖ ^ 2) ≤ K_φ * ‖x - y‖) :
    Continuous (popReconLoss r m s) := by
  have hL : LipschitzWith ⟨1 + K_φ * (K_θ : ℝ), by positivity⟩ (popReconLoss r m s) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.dist_eq, dist_eq_norm]
      exact abs_popReconLoss_sub_le hr hs hLip x y
  exact hL.continuous

/-- Uniform upper bound on the unconditioned population reconstruction loss `popReconLoss r m s`
over a nonempty compact set `M` under the local lower-mass condition. -/
theorem sup_popReconLoss_le
    {r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D)}
    {m s : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin d)}
    {μ : Measure (EuclideanSpace ℝ (Fin D))} [IsFiniteMeasure μ]
    {M : Set (EuclideanSpace ℝ (Fin D))} (hM : IsCompact M) (hMne : M.Nonempty)
    {K_θ : NNReal} (hr : LipschitzWith K_θ r)
    (hs : ∀ x j, 0 < s x j)
    {K_φ c_μ m_dim ρ₀ ε_bar : ℝ} (hKφ : 0 ≤ K_φ)
    (hLip : ∀ x y, Real.sqrt (‖m x - m y‖ ^ 2 + ‖s x - s y‖ ^ 2) ≤ K_φ * ‖x - y‖)
    (hc : 0 < c_μ) (hρ₀ : 0 < ρ₀)
    (hmass : ∀ x ∈ M, ∀ ρ ∈ Set.Ioc 0 ρ₀,
      ENNReal.ofReal (c_μ * ρ ^ m_dim) ≤ μ (Metric.ball x ρ ∩ M))
    (hint_le : ∫ x in M, popReconLoss r m s x ∂μ ≤ ε_bar) :
    sSup (popReconLoss r m s '' M) ≤
      avgToUniformInf (1 + K_φ * (K_θ : ℝ)) c_μ m_dim ρ₀ ε_bar := by
  have hcont : Continuous (popReconLoss r m s) := continuous_popReconLoss hr hs hKφ hLip
  exact average_to_uniform_bound hM.isClosed.measurableSet hMne (by positivity) hc hρ₀ hmass
    (fun x _ ↦ popReconLoss_nonneg r m s x)
    (fun x _ y _ ↦ abs_popReconLoss_sub_le hr hs hLip x y)
    (hcont.continuousOn.integrableOn_compact hM) hint_le

/-- Expected reconstruction error `E_{Z ~ q_φ(· | x, Z ∈ R₀)}[‖x - r(Z)‖]` under the diagonal
Gaussian encoder conditioned on the latent region `R₀`. -/
noncomputable def condEncoderReconLoss
    (r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D))
    (m s : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin d))
    (R₀ : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  ∫ z, ‖x - r z‖ ∂((diagGaussian (m x) (s x))[|R₀])

/-- Definitional unfolding of `condEncoderReconLoss`. -/
theorem condEncoderReconLoss_def
    (r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D))
    (m s : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin d))
    (R₀ : Set (EuclideanSpace ℝ (Fin d))) :
    condEncoderReconLoss r m s R₀ =
      fun x ↦ ∫ z, ‖x - r z‖ ∂((diagGaussian (m x) (s x))[|R₀]) :=
  (rfl)

/-- Pointwise evaluation of `condEncoderReconLoss`. -/
@[simp]
theorem condEncoderReconLoss_apply
    (r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D))
    (m s : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin d))
    (R₀ : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin D)) :
    condEncoderReconLoss r m s R₀ x =
      ∫ z, ‖x - r z‖ ∂((diagGaussian (m x) (s x))[|R₀]) :=
  (rfl)

/-- The conditioned encoder reconstruction loss is always nonnegative. -/
theorem condEncoderReconLoss_nonneg
    (r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D))
    (m s : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin d))
    (R₀ : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin D)) :
    0 ≤ condEncoderReconLoss r m s R₀ x :=
  integral_nonneg fun _ ↦ norm_nonneg _

/-- Conditioning penalty: if the measurable latent region `R₀` carries encoder mass at least
`β₀ > 0` at `x` and the decoder `r` is Lipschitz, then
`condEncoderReconLoss r m s R₀ x ≤ popReconLoss r m s x / β₀`. -/
theorem condEncoderReconLoss_le_div
    {r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D)}
    {m s : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin d)}
    {R₀ : Set (EuclideanSpace ℝ (Fin d))} (hR₀ : MeasurableSet R₀)
    {K_θ : NNReal} (hr : LipschitzWith K_θ r)
    {β₀ : ℝ} (hβ₀ : 0 < β₀)
    {x : EuclideanSpace ℝ (Fin D)}
    (hmass : ENNReal.ofReal β₀ ≤ diagGaussian (m x) (s x) R₀) :
    condEncoderReconLoss r m s R₀ x ≤ popReconLoss r m s x / β₀ := by
  set q := diagGaussian (m x) (s x)
  have hInt : Integrable (fun z ↦ ‖x - r z‖) q :=
    integrable_norm_sub_decoder_diagGaussian_of_lipschitzWith hr x (m x) (s x)
  have hβ_le : β₀ ≤ (q R₀).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top q R₀)).mp hmass
  have hinv_le : ((q R₀).toReal)⁻¹ ≤ β₀⁻¹ := inv_anti₀ hβ₀ hβ_le
  have hset_le : ∫ z in R₀, ‖x - r z‖ ∂q ≤ popReconLoss r m s x := by
    rw [popReconLoss_apply]
    exact setIntegral_le_integral hInt (Eventually.of_forall fun _ ↦ norm_nonneg _)
  rw [condEncoderReconLoss_apply, cond_eq_smul_restrict q hR₀, integral_smul_measure,
    smul_eq_mul, ENNReal.toReal_inv, div_eq_inv_mul]
  calc
    ((q R₀).toReal)⁻¹ * ∫ z in R₀, ‖x - r z‖ ∂q
        ≤ ((q R₀).toReal)⁻¹ * popReconLoss r m s x :=
          mul_le_mul_of_nonneg_left hset_le (inv_nonneg.mpr ENNReal.toReal_nonneg)
    _ ≤ β₀⁻¹ * popReconLoss r m s x :=
          mul_le_mul_of_nonneg_right hinv_le (popReconLoss_nonneg r m s x)

/-- If `x ∈ X`, `r` maps into a bounded set `X`, then the conditioned encoder reconstruction loss
at `x` is bounded above by `Metric.diam X`. -/
theorem condEncoderReconLoss_le_diam
    {r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D)}
    (m s : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin d))
    (R₀ : Set (EuclideanSpace ℝ (Fin d)))
    {X : Set (EuclideanSpace ℝ (Fin D))} {x : EuclideanSpace ℝ (Fin D)}
    (hx : x ∈ X) (hrX : ∀ z, r z ∈ X) (hX : Bornology.IsBounded X) :
    condEncoderReconLoss r m s R₀ x ≤ Metric.diam X := by
  rw [condEncoderReconLoss_apply]
  set q := diagGaussian (m x) (s x)
  by_cases hq : q R₀ = 0
  · rw [cond_eq_zero_of_meas_eq_zero hq, integral_zero_measure]
    exact Metric.diam_nonneg
  · have : IsProbabilityMeasure (q[|R₀]) := cond_isProbabilityMeasure hq
    by_cases hint : Integrable (fun z ↦ ‖x - r z‖) (q[|R₀])
    · calc
        ∫ z, ‖x - r z‖ ∂(q[|R₀])
            ≤ ∫ _, Metric.diam X ∂(q[|R₀]) :=
              integral_mono hint (integrable_const _) fun z ↦ by
                simpa only [dist_eq_norm] using Metric.dist_le_diam_of_mem hX hx (hrX z)
        _ = Metric.diam X := by simp
    · rw [integral_undef hint]
      exact Metric.diam_nonneg

/-- Pointwise uniform reconstruction bound in the conditioned latent region `R₀`: for every
`x ∈ M`, `condEncoderReconLoss r m s R₀ x` is bounded above by `uniformReconCert`. -/
theorem condEncoderReconLoss_le_uniformReconCert
    {r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D)}
    {m s : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin d)}
    {μ : Measure (EuclideanSpace ℝ (Fin D))} [IsFiniteMeasure μ]
    {X M : Set (EuclideanSpace ℝ (Fin D))} {R₀ : Set (EuclideanSpace ℝ (Fin d))}
    (hX : Bornology.IsBounded X) (hMX : M ⊆ X) (hM : IsCompact M)
    {K_θ : NNReal} (hr : LipschitzWith K_θ r) (hrX : ∀ z, r z ∈ X)
    (hs : ∀ x j, 0 < s x j)
    {K_φ c_μ m_dim ρ₀ ε_bar β₀ : ℝ} (hKφ : 0 ≤ K_φ)
    (hLip : ∀ x y, Real.sqrt (‖m x - m y‖ ^ 2 + ‖s x - s y‖ ^ 2) ≤ K_φ * ‖x - y‖)
    (hc : 0 < c_μ) (hρ₀ : 0 < ρ₀)
    (hmass : ∀ x ∈ M, ∀ ρ ∈ Set.Ioc 0 ρ₀,
      ENNReal.ofReal (c_μ * ρ ^ m_dim) ≤ μ (Metric.ball x ρ ∩ M))
    (hR₀ : IsCompact R₀) (hβ₀ : 0 < β₀)
    (hR₀_mass : ∀ x ∈ M, ENNReal.ofReal β₀ ≤ diagGaussian (m x) (s x) R₀)
    (hint_le : ∫ x in M, popReconLoss r m s x ∂μ ≤ ε_bar)
    {x : EuclideanSpace ℝ (Fin D)} (hx : x ∈ M) :
    condEncoderReconLoss r m s R₀ x ≤
      uniformReconCert (Metric.diam X) β₀ K_φ (K_θ : ℝ) c_μ m_dim ρ₀ ε_bar := by
  rw [uniformReconCert_def]
  refine le_min (condEncoderReconLoss_le_diam m s R₀ (hMX hx) hrX hX) ?_
  have hcont : Continuous (popReconLoss r m s) := continuous_popReconLoss hr hs hKφ hLip
  have hpop_le :
      popReconLoss r m s x ≤ avgToUniformInf (1 + K_φ * (K_θ : ℝ)) c_μ m_dim ρ₀ ε_bar :=
    (le_csSup (hM.image hcont).bddAbove (Set.mem_image_of_mem _ hx)).trans
      (sup_popReconLoss_le hM ⟨x, hx⟩ hr hs hKφ hLip hc hρ₀ hmass hint_le)
  calc
    condEncoderReconLoss r m s R₀ x
        ≤ popReconLoss r m s x / β₀ :=
          condEncoderReconLoss_le_div hR₀.isClosed.measurableSet hr hβ₀ (hR₀_mass x hx)
    _ = β₀⁻¹ * popReconLoss r m s x := div_eq_inv_mul _ _
    _ ≤ β₀⁻¹ * avgToUniformInf (1 + K_φ * (K_θ : ℝ)) c_μ m_dim ρ₀ ε_bar :=
          mul_le_mul_of_nonneg_left hpop_le (inv_nonneg.mpr hβ₀.le)

/-- Uniform reconstruction bound over the support `M` within the conditioned latent region `R₀`:
the supremum of `condEncoderReconLoss r m s R₀` over `M` is bounded above by
`uniformReconCert`. -/
theorem uniform_reconstruction_in_region
    {r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D)}
    {m s : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin d)}
    {μ : Measure (EuclideanSpace ℝ (Fin D))} [IsFiniteMeasure μ]
    {X M : Set (EuclideanSpace ℝ (Fin D))} {R₀ : Set (EuclideanSpace ℝ (Fin d))}
    (hX : Bornology.IsBounded X) (hMX : M ⊆ X) (hM : IsCompact M) (hMne : M.Nonempty)
    {K_θ : NNReal} (hr : LipschitzWith K_θ r) (hrX : ∀ z, r z ∈ X)
    (hs : ∀ x j, 0 < s x j)
    {K_φ c_μ m_dim ρ₀ ε_bar β₀ : ℝ} (hKφ : 0 ≤ K_φ)
    (hLip : ∀ x y, Real.sqrt (‖m x - m y‖ ^ 2 + ‖s x - s y‖ ^ 2) ≤ K_φ * ‖x - y‖)
    (hc : 0 < c_μ) (hρ₀ : 0 < ρ₀)
    (hmass : ∀ x ∈ M, ∀ ρ ∈ Set.Ioc 0 ρ₀,
      ENNReal.ofReal (c_μ * ρ ^ m_dim) ≤ μ (Metric.ball x ρ ∩ M))
    (hR₀ : IsCompact R₀) (hβ₀ : 0 < β₀)
    (hR₀_mass : ∀ x ∈ M, ENNReal.ofReal β₀ ≤ diagGaussian (m x) (s x) R₀)
    (hint_le : ∫ x in M, popReconLoss r m s x ∂μ ≤ ε_bar) :
    sSup (condEncoderReconLoss r m s R₀ '' M) ≤
      uniformReconCert (Metric.diam X) β₀ K_φ (K_θ : ℝ) c_μ m_dim ρ₀ ε_bar := by
  refine csSup_le (hMne.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact condEncoderReconLoss_le_uniformReconCert hX hMX hM hr hrX hs hKφ hLip hc hρ₀ hmass
    hR₀ hβ₀ hR₀_mass hint_le hx

end UniformReconstruction

/-! ### 3. Certified Representation Gap -/

section RepresentationGapBound

variable {D d : ℕ}

/-- Certified two-sided bound on the fixed-VAE representation gap: under Lipschitz continuity of
`f` on the nonempty compact domain `X`, decoder feasibility `r(z) ∈ X`, encoder regularity, local
lower-mass control on `M ⊆ X`, positive encoder mass `β₀` on the compact latent region `R₀`, and
the population reconstruction bound `∫ x in M, popReconLoss r m s x ∂μ ≤ ε_bar`, we have
`0 ≤ representationGap f X r R₀` and
`representationGap f X r R₀ ≤ L_f * (setDist M (ambientMinimizers f X) + uniformReconCert ...)`. -/
theorem certified_representation_gap
    {f : EuclideanSpace ℝ (Fin D) → ℝ}
    {X M : Set (EuclideanSpace ℝ (Fin D))}
    {r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D)}
    {m s : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin d)}
    {μ : Measure (EuclideanSpace ℝ (Fin D))} [IsFiniteMeasure μ]
    {R₀ : Set (EuclideanSpace ℝ (Fin d))}
    {L_f K_θ : NNReal} {K_φ c_μ m_dim ρ₀ ε_bar β₀ : ℝ}
    (hX : IsCompact X) (hXne : X.Nonempty) (hf : LipschitzOnWith L_f f X)
    (hMX : M ⊆ X) (hM : IsCompact M) (hMne : M.Nonempty)
    (hr : LipschitzWith K_θ r) (hrX : ∀ z, r z ∈ X)
    (hs : ∀ x j, 0 < s x j) (hKφ : 0 ≤ K_φ)
    (hLip : ∀ x y, Real.sqrt (‖m x - m y‖ ^ 2 + ‖s x - s y‖ ^ 2) ≤ K_φ * ‖x - y‖)
    (hc : 0 < c_μ) (hρ₀ : 0 < ρ₀)
    (hmass : ∀ x ∈ M, ∀ ρ ∈ Set.Ioc 0 ρ₀,
      ENNReal.ofReal (c_μ * ρ ^ m_dim) ≤ μ (Metric.ball x ρ ∩ M))
    (hR₀ : IsCompact R₀) (hβ₀ : 0 < β₀)
    (hR₀_mass : ∀ x ∈ M, ENNReal.ofReal β₀ ≤ diagGaussian (m x) (s x) R₀)
    (hint_le : ∫ x in M, popReconLoss r m s x ∂μ ≤ ε_bar) :
    0 ≤ representationGap f X r R₀ ∧
      representationGap f X r R₀ ≤
        (L_f : ℝ) *
          (setDist M (ambientMinimizers f X) +
            uniformReconCert (Metric.diam X) β₀ K_φ (K_θ : ℝ) c_μ m_dim ρ₀ ε_bar) := by
  obtain ⟨hMinNe, hMinCompact⟩ := ambientMinimizers_compact_nonempty hX hXne hf.continuousOn
  obtain ⟨x_M, hx_M, xStar, hxStar, hdist_eq⟩ :=
    exists_dist_eq_setDist hM hMne hMinCompact hMinNe
  have hxStarX : xStar ∈ X := (mem_ambientMinimizers_iff.mp hxStar).1
  have hfStar : f xStar = ambientInfimum f X := (mem_ambientMinimizers_iff.mp hxStar).2
  have hX_bdd : BddBelow (f '' X) := (hX.image_of_continuousOn hf.continuousOn).bddBelow
  set q := diagGaussian (m x_M) (s x_M)
  have hq_ne : q R₀ ≠ 0 :=
    ((ENNReal.ofReal_pos.mpr hβ₀).trans_le (hR₀_mass x_M hx_M)).ne'
  have hR₀ne : R₀.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    exact hq_ne (by rw [h, measure_empty])
  refine ⟨representationGap_nonneg hR₀ne (fun z _ ↦ hrX z) hX_bdd, ?_⟩
  set ν := q[|R₀]
  have : IsProbabilityMeasure ν := cond_isProbabilityMeasure hq_ne
  have hfr_cont : Continuous (fun z ↦ f (r z)) :=
    hf.continuousOn.comp_continuous hr.continuous hrX
  have hInt_f : Integrable (fun z ↦ f (r z) - f xStar) ν := by
    refine Integrable.of_bound (hfr_cont.sub continuous_const).aestronglyMeasurable
      ((L_f : ℝ) * Metric.diam X) (.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, ← Real.dist_eq]
    exact (hf.dist_le_mul (r z) (hrX z) xStar hxStarX).trans
      (mul_le_mul_of_nonneg_left
        (Metric.dist_le_diam_of_mem hX.isBounded (hrX z) hxStarX) L_f.coe_nonneg)
  have hInt_distStar : Integrable (fun z ↦ ‖r z - xStar‖) ν := by
    refine Integrable.of_bound (hr.continuous.sub continuous_const).norm.aestronglyMeasurable
      (Metric.diam X) (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _), ← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem hX.isBounded (hrX z) hxStarX
  have hInt_distM : Integrable (fun z ↦ ‖x_M - r z‖) ν := by
    refine Integrable.of_bound (continuous_const.sub hr.continuous).norm.aestronglyMeasurable
      (Metric.diam X) (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _), ← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem hX.isBounded (hMX hx_M) (hrX z)
  have hgap_le_int : representationGap f X r R₀ ≤ ∫ z, (f (r z) - f xStar) ∂ν := by
    rw [representationGap_def, ← hfStar]
    have hlat_bdd : BddBelow (latentObjective f r '' R₀) :=
      bddBelow_latentObjective_image (fun z _ ↦ hrX z) hX_bdd
    calc
      latentInfimum f r R₀ - f xStar
          = ∫ _, (latentInfimum f r R₀ - f xStar) ∂ν := by simp
      _ ≤ ∫ z, (f (r z) - f xStar) ∂ν := by
            refine integral_mono_ae (integrable_const _) hInt_f ?_
            exact (ProbabilityTheory.ae_cond_mem hR₀.isClosed.measurableSet).mono fun z hz ↦
              sub_le_sub_right (latentInfimum_le hlat_bdd hz) (f xStar)
  have hint_lip : ∫ z, (f (r z) - f xStar) ∂ν ≤ (L_f : ℝ) * ∫ z, ‖r z - xStar‖ ∂ν := by
    rw [← integral_const_mul]
    refine integral_mono hInt_f (hInt_distStar.const_mul _) fun z ↦ ?_
    have hlip := hf.dist_le_mul (r z) (hrX z) xStar hxStarX
    rw [Real.dist_eq, dist_eq_norm] at hlip
    exact (le_abs_self _).trans hlip
  have htri :
      ∫ z, ‖r z - xStar‖ ∂ν ≤
        setDist M (ambientMinimizers f X) + condEncoderReconLoss r m s R₀ x_M := by
    calc
      ∫ z, ‖r z - xStar‖ ∂ν
          ≤ ∫ z, (‖x_M - r z‖ + dist x_M xStar) ∂ν := by
            refine integral_mono hInt_distStar (hInt_distM.add (integrable_const _)) fun z ↦ ?_
            rw [dist_eq_norm]
            calc
              ‖r z - xStar‖ = ‖(r z - x_M) + (x_M - xStar)‖ := by abel_nf
              _ ≤ ‖r z - x_M‖ + ‖x_M - xStar‖ := norm_add_le _ _
              _ = ‖x_M - r z‖ + ‖x_M - xStar‖ := by rw [norm_sub_rev]
      _ = (∫ z, ‖x_M - r z‖ ∂ν) + dist x_M xStar := by
            rw [integral_add hInt_distM (integrable_const _)]
            simp
      _ = setDist M (ambientMinimizers f X) + condEncoderReconLoss r m s R₀ x_M := by
            rw [hdist_eq, condEncoderReconLoss_apply, add_comm]
  have hcert :
      condEncoderReconLoss r m s R₀ x_M ≤
        uniformReconCert (Metric.diam X) β₀ K_φ (K_θ : ℝ) c_μ m_dim ρ₀ ε_bar :=
    condEncoderReconLoss_le_uniformReconCert hX.isBounded hMX hM hr hrX hs hKφ hLip hc hρ₀
      hmass hR₀ hβ₀ hR₀_mass hint_le hx_M
  calc
    representationGap f X r R₀
        ≤ ∫ z, (f (r z) - f xStar) ∂ν := hgap_le_int
    _ ≤ (L_f : ℝ) * ∫ z, ‖r z - xStar‖ ∂ν := hint_lip
    _ ≤ (L_f : ℝ) *
          (setDist M (ambientMinimizers f X) + condEncoderReconLoss r m s R₀ x_M) :=
          mul_le_mul_of_nonneg_left htri L_f.coe_nonneg
    _ ≤ (L_f : ℝ) *
          (setDist M (ambientMinimizers f X) +
            uniformReconCert (Metric.diam X) β₀ K_φ (K_θ : ℝ) c_μ m_dim ρ₀ ε_bar) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl hcert) L_f.coe_nonneg

end RepresentationGapBound

end Papers.arxiv_2510_15435
