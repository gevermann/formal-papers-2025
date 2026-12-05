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

public import Papers.arxiv_2508_16306.ScoreDomination

import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Score Regularity, Leibniz Differentiation, and Material Derivative (`arXiv:2508.16306v1`)

This module provides the reusable Leibniz differentiation theorem for expectations under
`rescaledMarginal pData t`, a posterior-cube-moment integrability criterion for `rescaledMarginal`,
and the spatial expansion of `E_{q_t}[‖s'_r(t, z)‖^2]` (`Lemma A.10`), all under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2508_16306.hasDerivAt_integral_rescaledDensity_mul`: Leibniz rule for
  `t ↦ ∫ z, Φ t z ∂rescaledMarginal pData t` under uniform `convGaussPDF` domination.
* `Papers.arxiv_2508_16306.integrable_rescaledMarginal_of_posteriorCube_bound`:
  `q_t`-integrability from polynomial bounds in `posteriorCubeMoment`.
* `Papers.arxiv_2508_16306.integrable_rescaledScoreMaterialDeriv_terms`,
  `Papers.arxiv_2508_16306.integral_norm_rescaledScoreMaterialDeriv_sq`: `Lemma A.10`
  (spatial expansion of `E_{q_t}[‖s'_r(t, z)‖^2]`).

## Source correspondence

* `main.tex`, Lemma A.10 (, lines
  702–723).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Topology ContDiff
open scoped ENNReal Matrix.Norms.Frobenius RealInnerProductSpace

namespace Papers.arxiv_2508_16306

private theorem continuous_finset_sum_local {α E ι : Type*} [TopologicalSpace α]
    [TopologicalSpace E] [AddCommMonoid E] [ContinuousAdd E]
    (s : Finset ι) {f : ι → α → E} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Reusable Leibniz differentiation theorem for `τ ↦ ∫ z, Φ τ z ∂rescaledMarginal pData τ`
under uniform `convGaussPDF` domination on `(a, b) ∋ t`. -/
theorem hasDerivAt_integral_rescaledDensity_mul {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {a b t : ℝ} (ha : 0 < a) (hat : a < t) (htb : t < b)
    {Φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hΦ_meas : ∀ τ ∈ Ioo a b, AEStronglyMeasurable (Φ τ) volume)
    (hΦ'_meas : AEStronglyMeasurable (fun z ↦ deriv (fun τ ↦ Φ τ z) t) volume)
    (hΦ_diff : ∀ τ ∈ Ioo a b, ∀ z, DifferentiableAt ℝ (fun s ↦ Φ s z) τ)
    {M : ℝ}
    (hΦ_bdd : ∀ z, ‖rescaledDensity pData t z * Φ t z‖ ≤
      M * convGaussPDF pData (2 * rescaledVariance b) z)
    (hΦ'_bdd : ∀ τ ∈ Ioo a b, ∀ z,
      ‖deriv (fun s ↦ rescaledDensity pData s z) τ * Φ τ z +
        rescaledDensity pData τ z * deriv (fun s ↦ Φ s z) τ‖ ≤
        M * convGaussPDF pData (2 * rescaledVariance b) z) :
    HasDerivAt (fun τ ↦ ∫ z, Φ τ z ∂rescaledMarginal pData τ)
      (∫ z, (deriv (fun τ ↦ rescaledDensity pData τ z) t * Φ t z +
        rescaledDensity pData t z * deriv (fun τ ↦ Φ τ z) t)) t := by
  have ht : 0 < t := lt_trans ha hat
  have hb : 0 < b := lt_trans ht htb
  have hopen_t : IsOpen {p : ℝ × EuclideanSpace ℝ (Fin d) | 0 < p.1} :=
    isOpen_lt continuous_const continuous_fst
  have hF_meas : ∀ᶠ τ in 𝓝 t,
      AEStronglyMeasurable (fun z ↦ rescaledDensity pData τ z * Φ τ z) volume := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨hat, htb⟩] with τ hτ
    have hq_cont : Continuous (rescaledDensity pData τ) :=
      (contDiff_rescaledDensity pData (lt_trans ha hτ.1)).continuous
    exact hq_cont.aestronglyMeasurable.mul (hΦ_meas τ hτ)
  have hbound_int : Integrable (fun z ↦ M * convGaussPDF pData (2 * rescaledVariance b) z) volume :=
    (integrable_convGaussPDF pData (mul_pos two_pos (rescaledVariance_pos hb))).const_mul M
  have hF_int : Integrable (fun z ↦ rescaledDensity pData t z * Φ t z) volume :=
    hbound_int.mono'
      ((contDiff_rescaledDensity pData ht).continuous.aestronglyMeasurable.mul
        (hΦ_meas t ⟨hat, htb⟩))
      (Filter.Eventually.of_forall hΦ_bdd)
  have hF'_meas : AEStronglyMeasurable
      (fun z ↦ deriv (fun τ ↦ rescaledDensity pData τ z) t * Φ t z +
        rescaledDensity pData t z * deriv (fun τ ↦ Φ τ z) t) volume := by
    have hdt_cont : Continuous (fun z ↦ deriv (fun τ ↦ rescaledDensity pData τ z) t) := by
      have heq : (fun z ↦ deriv (fun τ ↦ rescaledDensity pData τ z) t) =
          fun z ↦ Real.exp (2 * t) *
            ∑ i : Fin d, coordDeriv i (coordDeriv i (rescaledDensity pData t)) z :=
        funext fun z ↦ by
          rw [deriv_rescaledDensity_eq_exp_mul_scalarLaplacian pData ht z, scalarLaplacian_def]
      rw [heq]
      refine continuous_const.mul (continuous_finset_sum_local Finset.univ fun i _ ↦ ?_)
      exact (contDiff_coordDeriv_of_contDiff
        (contDiff_coordDeriv_of_contDiff (contDiff_rescaledDensity pData ht) i) i).continuous
    exact (hdt_cont.aestronglyMeasurable.mul (hΦ_meas t ⟨hat, htb⟩)).add
      ((contDiff_rescaledDensity pData ht).continuous.aestronglyMeasurable.mul hΦ'_meas)
  have hdiff : ∀ᵐ z ∂volume, ∀ τ ∈ Ioo a b,
      HasDerivAt (fun s ↦ rescaledDensity pData s z * Φ s z)
        (deriv (fun s ↦ rescaledDensity pData s z) τ * Φ τ z +
          rescaledDensity pData τ z * deriv (fun s ↦ Φ s z) τ) τ :=
    Filter.Eventually.of_forall fun z τ hτ ↦ by
      have hq_diff : DifferentiableAt ℝ (fun s ↦ rescaledDensity pData s z) τ :=
        (((contDiffOn_rescaledDensity pData).contDiffAt
          (hopen_t.mem_nhds (x := (τ, z)) (lt_trans ha hτ.1))).comp τ
          (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
      exact hq_diff.hasDerivAt.mul (hΦ_diff τ hτ z).hasDerivAt
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (isOpen_Ioo.mem_nhds ⟨hat, htb⟩) hF_meas hF_int hF'_meas
    (Filter.Eventually.of_forall fun z τ hτ ↦ hΦ'_bdd τ hτ z) hbound_int hdiff).2
  refine hmain.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ⟨hat, htb⟩] with τ hτ
  have hτ_pos : 0 < τ := lt_trans ha hτ.1
  have hτ_meas : Measurable (fun z ↦ ENNReal.ofReal (rescaledDensity pData τ z)) :=
    ENNReal.measurable_ofReal.comp (contDiff_rescaledDensity pData hτ_pos).continuous.measurable
  rw [rescaledMarginal_eq_withDensity pData hτ_pos,
    integral_withDensity_eq_integral_toReal_smul hτ_meas
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (rescaledDensity_nonneg pData τ z), smul_eq_mul]

/-- Any measurable function bounded polynomially in `posteriorCubeMoment pData t z` is integrable
with respect to `rescaledMarginal pData t` for `t > 0`. -/
theorem integrable_rescaledMarginal_of_posteriorCube_bound {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : AEStronglyMeasurable f volume)
    {C : ℝ} {k : ℕ} (hC : 0 ≤ C)
    (hf_bdd : ∀ z, ‖f z‖ ≤ C * (posteriorCubeMoment pData t z) ^ k) :
    Integrable f (rescaledMarginal pData t) := by
  obtain ⟨M, _, hM⟩ := rescaledDensity_mul_posterior_pow_le pData ht le_rfl 3 k
  have hq_meas : Measurable (fun z ↦ ENNReal.ofReal (rescaledDensity pData t z)) :=
    ENNReal.measurable_ofReal.comp (contDiff_rescaledDensity pData ht).continuous.measurable
  rw [rescaledMarginal_eq_withDensity pData ht,
    integrable_withDensity_iff_integrable_smul₀' hq_meas.aemeasurable
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hdom : Integrable (fun z ↦ (C * M) * convGaussPDF pData (2 * rescaledVariance t) z)
      volume :=
    (integrable_convGaussPDF pData (mul_pos two_pos (rescaledVariance_pos ht))).const_mul (C * M)
  have hsmul_meas : AEStronglyMeasurable
      (fun z ↦ (ENNReal.ofReal (rescaledDensity pData t z)).toReal • f z) volume :=
    ((contDiff_rescaledDensity pData ht).continuous.aestronglyMeasurable.mul hf_meas).congr
      (Filter.Eventually.of_forall fun z ↦ by
        dsimp only
        rw [Pi.mul_apply, ENNReal.toReal_ofReal (rescaledDensity_nonneg pData t z), smul_eq_mul])
  refine hdom.mono' hsmul_meas (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [ENNReal.toReal_ofReal (rescaledDensity_nonneg pData t z), smul_eq_mul, norm_mul,
    Real.norm_of_nonneg (rescaledDensity_nonneg pData t z)]
  have hMz : rescaledDensity pData t z * (posteriorCubeMoment pData t z) ^ k ≤
      M * convGaussPDF pData (2 * rescaledVariance t) z := by
    simpa [posteriorCubeMoment_def] using hM t ⟨le_rfl, le_rfl⟩ z
  calc
    rescaledDensity pData t z * ‖f z‖
      ≤ rescaledDensity pData t z * (C * (posteriorCubeMoment pData t z) ^ k) :=
        mul_le_mul_of_nonneg_left (hf_bdd z) (rescaledDensity_nonneg pData t z)
    _ = C * (rescaledDensity pData t z * (posteriorCubeMoment pData t z) ^ k) := by ring
    _ ≤ C * (M * convGaussPDF pData (2 * rescaledVariance t) z) :=
        mul_le_mul_of_nonneg_left hMz hC
    _ = C * M * convGaussPDF pData (2 * rescaledVariance t) z := by ring

/-- Continuity of `z ↦ Δ s_r(t, z)` for `t > 0`. -/
theorem continuous_vecLaplacian_rescaledScore {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) :
    Continuous (vecLaplacian (rescaledScore pData t)) := by
  have heq : vecLaplacian (rescaledScore pData t) =
      fun z ↦ ∑ i : Fin d,
        vecLaplacian (rescaledScore pData t) z i • EuclideanSpace.single i (1 : ℝ) := by
    ext z k
    simp [Finset.sum_apply, Pi.single_apply]
  have hcomp : ∀ i : Fin d, Continuous (fun z ↦ vecLaplacian (rescaledScore pData t) z i) := by
    intro i
    simp_rw [vecLaplacian_apply, scalarLaplacian_def]
    refine continuous_finset_sum_local Finset.univ fun j _ ↦ ?_
    exact (contDiff_coordDeriv_of_contDiff
      (contDiff_coordDeriv_of_contDiff (contDiff_rescaledScore_coord pData ht i) j) j).continuous
  rw [heq]
  exact continuous_finset_sum_local Finset.univ fun i _ ↦ (hcomp i).smul continuous_const

/-- Continuity of `z ↦ (∇ s_r(t, z)) s_r(t, z)` for `t > 0`. -/
theorem continuous_rescaledScoreJacobian_mul_rescaledScore {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) :
    Continuous (fun z ↦
      (rescaledScoreJacobian pData t z).toEuclideanLin (rescaledScore pData t z)) := by
  have heq : (fun z ↦
        (rescaledScoreJacobian pData t z).toEuclideanLin (rescaledScore pData t z)) =
      fun z ↦ ∑ i : Fin d,
        ((rescaledScoreJacobian pData t z).toEuclideanLin (rescaledScore pData t z)) i •
          EuclideanSpace.single i (1 : ℝ) := by
    ext z k
    simp [Finset.sum_apply, Pi.single_apply]
  have hcomp : ∀ i : Fin d, Continuous (fun z ↦
      ((rescaledScoreJacobian pData t z).toEuclideanLin (rescaledScore pData t z)) i) := by
    intro i
    simp_rw [toEuclideanLin_apply_eq, rescaledScoreJacobian_apply]
    refine continuous_finset_sum_local Finset.univ fun j _ ↦ ?_
    exact (contDiff_coordDeriv_of_contDiff
      (contDiff_rescaledScore_coord pData ht i) j).continuous.mul
      (contDiff_rescaledScore_coord pData ht j).continuous
  rw [heq]
  exact continuous_finset_sum_local Finset.univ fun i _ ↦ (hcomp i).smul continuous_const

/-- Integrability of `‖Δ s_r(t, z)‖^2`, `‖(∇ s_r(t, z)) s_r(t, z)‖^2`, their inner product, and
`‖s'_r(t, z)‖^2` under `rescaledMarginal pData t` for `0 < t`. -/
theorem integrable_rescaledScoreMaterialDeriv_terms {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) :
    Integrable (fun z ↦ ‖vecLaplacian (rescaledScore pData t) z‖ ^ 2)
      (rescaledMarginal pData t) ∧
    Integrable (fun z ↦
      ‖(rescaledScoreJacobian pData t z).toEuclideanLin (rescaledScore pData t z)‖ ^ 2)
      (rescaledMarginal pData t) ∧
    Integrable (fun z ↦
      ⟪vecLaplacian (rescaledScore pData t) z,
        (rescaledScoreJacobian pData t z).toEuclideanLin (rescaledScore pData t z)⟫)
      (rescaledMarginal pData t) ∧
    Integrable (fun z ↦ ‖rescaledScoreMaterialDeriv pData t z‖ ^ 2)
      (rescaledMarginal pData t) := by
  obtain ⟨C, hC0, hC⟩ := pointwise_bounds_posteriorCubeMoment pData ht le_rfl
  have hcont_lap := continuous_vecLaplacian_rescaledScore pData ht
  have hcont_js := continuous_rescaledScoreJacobian_mul_rescaledScore pData ht
  have hlap : Integrable (fun z ↦ ‖vecLaplacian (rescaledScore pData t) z‖ ^ 2)
      (rescaledMarginal pData t) := by
    refine integrable_rescaledMarginal_of_posteriorCube_bound pData ht
      ((hcont_lap.norm.pow 2).aestronglyMeasurable) (k := 6) (sq_nonneg C) fun z ↦ ?_
    obtain ⟨_, _, _, hl, _, _⟩ := hC t ⟨le_rfl, le_rfl⟩ z
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    calc
      ‖vecLaplacian (rescaledScore pData t) z‖ ^ 2
        ≤ (C * (posteriorCubeMoment pData t z) ^ 3) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hl 2
      _ = C ^ 2 * (posteriorCubeMoment pData t z) ^ 6 := by ring
  have hjs : Integrable (fun z ↦
      ‖(rescaledScoreJacobian pData t z).toEuclideanLin (rescaledScore pData t z)‖ ^ 2)
      (rescaledMarginal pData t) := by
    refine integrable_rescaledMarginal_of_posteriorCube_bound pData ht
      ((hcont_js.norm.pow 2).aestronglyMeasurable) (k := 6) (pow_nonneg hC0 4) fun z ↦ ?_
    obtain ⟨hs, hj, _, _, _, _⟩ := hC t ⟨le_rfl, le_rfl⟩ z
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hprod : ‖(rescaledScoreJacobian pData t z).toEuclideanLin (rescaledScore pData t z)‖ ≤
        C ^ 2 * (posteriorCubeMoment pData t z) ^ 3 := by
      calc
        _ ≤ ‖rescaledScoreJacobian pData t z‖ * ‖rescaledScore pData t z‖ :=
          norm_jacobian_mul_score_le pData t z
        _ ≤ (C * (posteriorCubeMoment pData t z) ^ 2) * (C * posteriorCubeMoment pData t z) :=
            mul_le_mul hj hs (norm_nonneg _) (by positivity)
        _ = C ^ 2 * (posteriorCubeMoment pData t z) ^ 3 := by ring
    calc
      ‖(rescaledScoreJacobian pData t z).toEuclideanLin (rescaledScore pData t z)‖ ^ 2
        ≤ (C ^ 2 * (posteriorCubeMoment pData t z) ^ 3) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hprod 2
      _ = C ^ 4 * (posteriorCubeMoment pData t z) ^ 6 := by ring
  have hcross : Integrable (fun z ↦
      ⟪vecLaplacian (rescaledScore pData t) z,
        (rescaledScoreJacobian pData t z).toEuclideanLin (rescaledScore pData t z)⟫)
      (rescaledMarginal pData t) := by
    refine integrable_rescaledMarginal_of_posteriorCube_bound pData ht
      ((hcont_lap.inner hcont_js).aestronglyMeasurable) (k := 6) (pow_nonneg hC0 3) fun z ↦ ?_
    obtain ⟨hs, hj, _, hl, _, _⟩ := hC t ⟨le_rfl, le_rfl⟩ z
    have hprod : ‖(rescaledScoreJacobian pData t z).toEuclideanLin (rescaledScore pData t z)‖ ≤
        C ^ 2 * (posteriorCubeMoment pData t z) ^ 3 := by
      calc
        _ ≤ ‖rescaledScoreJacobian pData t z‖ * ‖rescaledScore pData t z‖ :=
          norm_jacobian_mul_score_le pData t z
        _ ≤ (C * (posteriorCubeMoment pData t z) ^ 2) * (C * posteriorCubeMoment pData t z) :=
            mul_le_mul hj hs (norm_nonneg _) (by positivity)
        _ = C ^ 2 * (posteriorCubeMoment pData t z) ^ 3 := by ring
    calc
      ‖⟪vecLaplacian (rescaledScore pData t) z,
          (rescaledScoreJacobian pData t z).toEuclideanLin (rescaledScore pData t z)⟫‖
        ≤ ‖vecLaplacian (rescaledScore pData t) z‖ *
            ‖(rescaledScoreJacobian pData t z).toEuclideanLin (rescaledScore pData t z)‖ :=
          norm_inner_le_norm _ _
      _ ≤ (C * (posteriorCubeMoment pData t z) ^ 3) *
            (C ^ 2 * (posteriorCubeMoment pData t z) ^ 3) :=
          mul_le_mul hl hprod (norm_nonneg _)
            (mul_nonneg hC0 (pow_nonneg (le_trans zero_le_one
              (one_le_posteriorCubeMoment pData ht z)) 3))
      _ = C ^ 3 * (posteriorCubeMoment pData t z) ^ 6 := by ring
  have hmat : Integrable (fun z ↦ ‖rescaledScoreMaterialDeriv pData t z‖ ^ 2)
      (rescaledMarginal pData t) := by
    have heq : (fun z ↦ ‖rescaledScoreMaterialDeriv pData t z‖ ^ 2) =
        fun z ↦ Real.exp (4 * t) * ‖vecLaplacian (rescaledScore pData t) z‖ ^ 2 +
          Real.exp (4 * t) *
            ‖(rescaledScoreJacobian pData t z).toEuclideanLin (rescaledScore pData t z)‖ ^ 2 +
          2 * Real.exp (4 * t) *
            ⟪vecLaplacian (rescaledScore pData t) z,
              (rescaledScoreJacobian pData t z).toEuclideanLin (rescaledScore pData t z)⟫ :=
      funext fun z ↦ by
        rw [rescaledScoreMaterialDeriv_eq pData ht z, norm_smul,
          Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, ← Real.exp_nat_mul,
          show (2 : ℕ) * (2 * t) = 4 * t by ring, norm_add_sq_real]
        ring
    rw [heq]
    exact ((hlap.const_mul _).add (hjs.const_mul _)).add (hcross.const_mul _)
  exact ⟨hlap, hjs, hcross, hmat⟩

/-- **Lemma A.10** (, `main.tex`, lines 702–723):
`E_{q_t}[‖s'_r(t, z)‖^2] = e^{4t} E_{q_t}[‖Δ s_r‖^2] + e^{4t} E_{q_t}[‖(∇ s_r) s_r‖^2] +
2 e^{4t} E_{q_t}[⟪Δ s_r, (∇ s_r) s_r⟫]`. -/
theorem integral_norm_rescaledScoreMaterialDeriv_sq {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) :
    ∫ z, ‖rescaledScoreMaterialDeriv pData t z‖ ^ 2 ∂rescaledMarginal pData t =
      Real.exp (4 * t) *
          ∫ z, ‖vecLaplacian (rescaledScore pData t) z‖ ^ 2 ∂rescaledMarginal pData t +
        Real.exp (4 * t) *
          ∫ z, ‖(rescaledScoreJacobian pData t z).toEuclideanLin
            (rescaledScore pData t z)‖ ^ 2 ∂rescaledMarginal pData t +
        2 * Real.exp (4 * t) *
          ∫ z, ⟪vecLaplacian (rescaledScore pData t) z,
            (rescaledScoreJacobian pData t z).toEuclideanLin (rescaledScore pData t z)⟫
            ∂rescaledMarginal pData t := by
  obtain ⟨hlap, hjs, hcross, _⟩ := integrable_rescaledScoreMaterialDeriv_terms pData ht
  let f1 : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
    Real.exp (4 * t) * ‖vecLaplacian (rescaledScore pData t) z‖ ^ 2
  let f2 : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
    Real.exp (4 * t) *
      ‖(rescaledScoreJacobian pData t z).toEuclideanLin (rescaledScore pData t z)‖ ^ 2
  let f3 : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
    2 * Real.exp (4 * t) *
      ⟪vecLaplacian (rescaledScore pData t) z,
        (rescaledScoreJacobian pData t z).toEuclideanLin (rescaledScore pData t z)⟫
  have heq : (fun z ↦ ‖rescaledScoreMaterialDeriv pData t z‖ ^ 2) =
      fun z ↦ f1 z + f2 z + f3 z :=
    funext fun z ↦ by
      simp only [f1, f2, f3]
      rw [rescaledScoreMaterialDeriv_eq pData ht z, norm_smul,
        Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, ← Real.exp_nat_mul,
        show (2 : ℕ) * (2 * t) = 4 * t by ring, norm_add_sq_real]
      ring
  have h1 : Integrable f1 (rescaledMarginal pData t) := hlap.const_mul _
  have h2 : Integrable f2 (rescaledMarginal pData t) := hjs.const_mul _
  have h3 : Integrable f3 (rescaledMarginal pData t) := hcross.const_mul _
  have h12 : Integrable (fun z ↦ f1 z + f2 z) (rescaledMarginal pData t) := h1.add h2
  rw [heq, integral_add h12 h3, integral_add h1 h2]
  simp only [f1, f2, f3, integral_const_mul]

end Papers.arxiv_2508_16306
