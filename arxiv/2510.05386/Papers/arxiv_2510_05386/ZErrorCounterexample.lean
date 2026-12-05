module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikil Foss, Andrew Lamperski, "A Neural
   Network Algorithm for KL Divergence Estimation with Quantitative Error Bounds",
   arXiv:2510.05386 (v1), https://arxiv.org/abs/2510.05386. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_05386.Defs
public import Papers.arxiv_2510_05386.NormalizationTracking

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Measure.Tilted
import Papers.arxiv_2510_05386.OptimizationConstants

/-!
# Genuine-Carrier Counterexample to the Printed `lem:zError` Drift Bound

Constructs a concrete 1D probability-measure, neural-network, and step-size witness satisfying all
standing and local hypotheses of Lemma 11 (`\label{lem:zError}`, `mainProof.tex:124-131`) for
which the printed bound $(1-\alpha)^k D_{\mathcal{Z}} + \alpha r L_z G + \sqrt{\alpha}\nu$ holds
with reversed strict inequality (`exists_zError_printed_bound_counterexample`), demonstrating the
necessity of the uncancelled drift term $r L_z G$ in `NormalizationTracking.lean`.

## Main declarations

- `exists_zError_printed_bound_counterexample`: full genuine-carrier witness refuting the printed
  `lem:zError` inequality under `HasBallSupport`, `HasSmoothLogRatio`, positivity, integrability,
  continuity, unit weights, bias bounds, box/interval initialization, $\alpha \in (0, 1)$, and
  $r > 0$.

## Source correspondence

- `mainProof.tex:124-184` (`\label{lem:zError}`), `README.md#formalization-notes` Item 2.
-/

namespace Papers.arxiv_2510_05386

open MeasureTheory Set
open scoped ENNReal FourierTransform

public section

private lemma gaussian1D_fourier_smoothness_ce :
    let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ Real.exp (-Real.pi * ‖x‖ ^ 2)
    Integrable g volume ∧ Continuous g ∧ fourierSmoothnessNormReal 4 g ≤ ENNReal.ofReal 513 := by
  intro g
  have hcexp_eq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ (g x : ℂ)) =
      fun x ↦ Complex.exp (-(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2) := by
    ext x
    rw [show -(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2 = ((-Real.pi * ‖x‖ ^ 2 : ℝ) : ℂ) by
      push_cast; ring, Complex.ofReal_exp]
  have hc : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦
      Complex.exp (-(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2)) volume := by
    simpa using GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (V := EuclideanSpace ℝ (Fin 1)) (b := (Real.pi : ℂ)) (by simpa using Real.pi_pos) 0 0
  have hg_int : Integrable g volume := by
    simpa [show g = fun x ↦ (Complex.exp (-(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2)).re from
      funext fun x ↦ by rw [← congr_fun hcexp_eq x, Complex.ofReal_re]] using
      Complex.reCLM.integrable_comp hc
  refine ⟨hg_int, Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2)), ?_⟩
  rw [fourierSmoothnessNormReal_def, fourierSmoothnessNorm_def]
  refine essSup_le_of_ae_le _ (ae_of_all _ fun ω ↦ ENNReal.ofReal_le_ofReal ?_)
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [show 𝓕 (fun x : EuclideanSpace ℝ (Fin 1) ↦ (g x : ℂ)) ω =
      (Real.exp (-Real.pi * ‖ω‖ ^ 2) : ℂ) by
    rw [hcexp_eq, fourier_gaussian_innerProductSpace (b := (Real.pi : ℂ))
      (by simpa using Real.pi_pos), div_self hpi_ne, Complex.one_cpow, one_mul,
      show -(Real.pi : ℂ) ^ 2 * (‖ω‖ : ℂ) ^ 2 / (Real.pi : ℂ) =
        ((-Real.pi * ‖ω‖ ^ 2 : ℝ) : ℂ) by field_simp [hpi_ne]; push_cast; ring,
      Complex.ofReal_exp], Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  let u : ℝ := Real.pi * ‖ω‖ ^ 2
  have htaylor : 1 + u ^ 2 / 2 ≤ Real.exp u := by
    have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ u by dsimp [u]; positivity) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two,
      Nat.cast_ofNat] at hsum
    linarith [show 0 ≤ u by dsimp [u]; positivity]
  have hpi4 : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_pos, Real.pi_lt_four]
  have hpoly : 1 + (2 * Real.pi * ‖ω‖) ^ 4 ≤ 513 * (1 + u ^ 2 / 2) := by
    rw [show (2 * Real.pi * ‖ω‖) ^ 4 = 32 * Real.pi ^ 2 * (u ^ 2 / 2) by dsimp [u]; ring]
    nlinarith [show 0 ≤ u ^ 2 / 2 by positivity]
  calc Real.exp (-Real.pi * ‖ω‖ ^ 2) * (1 + (2 * Real.pi * ‖ω‖) ^ 4)
      ≤ Real.exp (-u) * (513 * Real.exp u) := by
        rw [show -Real.pi * ‖ω‖ ^ 2 = -u by dsimp [u]; ring]
        exact mul_le_mul_of_nonneg_left
          (hpoly.trans (mul_le_mul_of_nonneg_left htaylor (by norm_num))) (Real.exp_pos _).le
    _ = 513 := by rw [← mul_assoc, mul_comm (Real.exp (-u)), mul_assoc, Real.exp_neg,
        inv_mul_cancel₀ (Real.exp_pos _).ne', mul_one]

private lemma exp_sub_one_le_add_two_mul_sq {x : ℝ} (hx : |x| ≤ 1) :
    Real.exp x - 1 ≤ x + 2 * x ^ 2 := by
  rcases le_or_gt 0 x with hx0 | hx0
  · have hbd := Real.exp_bound' hx0 ((abs_of_nonneg hx0).symm ▸ hx) (n := 2) (by omega)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two,
      Nat.cast_one, Nat.cast_ofNat, div_one] at hbd
    nlinarith [sq_nonneg x]
  · have hpos1 : 0 < 1 - x := by linarith
    have h1 : 1 - x ≤ Real.exp (-x) := by
      simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-x)
    have hinv : Real.exp x ≤ (1 - x)⁻¹ := by
      simpa [Real.exp_neg] using inv_anti₀ hpos1 h1
    have hpoly : (1 - x)⁻¹ ≤ 1 + x + x ^ 2 := by
      rw [inv_le_iff_one_le_mul₀ hpos1]
      have hx3 : 0 ≤ (-x) ^ 3 := pow_nonneg (by linarith) 3
      linarith [show (1 + x + x ^ 2) * (1 - x) = 1 + (-x) ^ 3 by ring]
    nlinarith [sq_nonneg x]

private lemma sq_lt_sq_pos {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (h : a ^ 2 < b ^ 2) : a < b := by
  nlinarith

private lemma zError_counterexample_traj_ae_two_point
    {P Q : Measure (EuclideanSpace ℝ (Fin 1))}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {e₀ : EuclideanSpace ℝ (Fin 1)}
    (hP : P ({0, e₀}ᶜ : Set (EuclideanSpace ℝ (Fin 1))) = 0)
    (hQ : Q ({0, e₀}ᶜ : Set (EuclideanSpace ℝ (Fin 1))) = 0) :
    ∀ᵐ ζ ∂(trajMeasure P Q), ∀ j : ℕ,
      (ζ j).1 ∈ ({0, e₀} : Set (EuclideanSpace ℝ (Fin 1))) ∧
        (ζ j).2 ∈ ({0, e₀} : Set (EuclideanSpace ℝ (Fin 1))) := by
  rw [trajMeasure_def, ae_all_iff]
  intro j
  have hmp : MeasurePreserving (fun ζ : ℕ → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      ζ j) (Measure.infinitePi (fun _ : ℕ ↦ P.prod Q)) (P.prod Q) :=
    { measurable := measurable_pi_apply j
      map_eq := Measure.infinitePi_map_eval (fun _ : ℕ ↦ P.prod Q) j }
  have h1 : ∀ᵐ x ∂P, x ∈ ({0, e₀} : Set (EuclideanSpace ℝ (Fin 1))) := ae_iff.mpr hP
  have h2 : ∀ᵐ y ∂Q, y ∈ ({0, e₀} : Set (EuclideanSpace ℝ (Fin 1))) := ae_iff.mpr hQ
  exact hmp.quasiMeasurePreserving.ae
    ((Measure.quasiMeasurePreserving_fst.ae h1).and (Measure.quasiMeasurePreserving_snd.ae h2))

private lemma zError_counterexample_det_traj
    {CΘ α r : ℝ} (hC1 : 1 ≤ CΘ) (hα0 : 0 < α) (hα1 : α ≤ 1 / 2) (hr0 : 0 < r)
    {k : ℕ} (hstep_sum : (k : ℝ) * α * r * 3 ≤ 1 / 4)
    {w : Fin 1 → EuclideanSpace ℝ (Fin 1)} {b : Fin 1 → ℝ}
    {e₀ : EuclideanSpace ℝ (Fin 1)}
    (hw : w = fun _ ↦ e₀) (hb : b = fun _ ↦ 0) (he₀ : ‖e₀‖ = 1)
    {ζ : ℕ → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)}
    (hζ : ∀ j : ℕ, (ζ j).1 ∈ ({0, e₀} : Set (EuclideanSpace ℝ (Fin 1))) ∧
      (ζ j).2 ∈ ({0, e₀} : Set (EuclideanSpace ℝ (Fin 1)))) :
    ∀ j ≤ k,
      |(algIter CΘ α r w b 0 1 ζ j).1.ofLp 0| ≤ (j : ℝ) * α * r * 3 ∧
        (algIter CΘ α r w b 0 1 ζ j).2 ∈ Icc (Real.exp (-(1 / 4 : ℝ))) (Real.exp (1 / 4)) ∧
        (j < k →
          |(algIter CΘ α r w b 0 1 ζ (j + 1)).1.ofLp 0 -
              (algIter CΘ α r w b 0 1 ζ j).1.ofLp 0| ≤ 3 * α * r ∧
            (algIter CΘ α r w b 0 1 ζ (j + 1)).1.ofLp 0 -
              (algIter CΘ α r w b 0 1 ζ j).1.ofLp 0 =
              α * r * ((randomFeature w b (ζ j).1).ofLp 0 -
                (algIter CΘ α r w b 0 1 ζ j).2⁻¹ *
                  Real.exp (rfNet w b (algIter CΘ α r w b 0 1 ζ j).1 (ζ j).2) *
                  (randomFeature w b (ζ j).2).ofLp 0)) := by
  have hfeat_val : ∀ x ∈ ({0, e₀} : Set (EuclideanSpace ℝ (Fin 1))),
      (randomFeature w b x).ofLp 0 = 0 ∨ (randomFeature w b x).ofLp 0 = 1 := by
    intro x hx
    rcases hx with rfl | rfl
    · left; simp [hw, hb]
    · right
      rw [randomFeature_apply, hw, hb]
      dsimp only
      rw [real_inner_self_eq_norm_sq, he₀, one_pow, add_zero, Real.relu_of_nonneg zero_le_one]
  have hnet_bd : ∀ (θ y : EuclideanSpace ℝ (Fin 1)),
      y ∈ ({0, e₀} : Set (EuclideanSpace ℝ (Fin 1))) →
      |θ.ofLp 0| ≤ 1 / 4 → |rfNet w b θ y| ≤ 1 / 4 := by
    intro θ y hy hθ
    rw [rfNet_def, PiLp.inner_apply, Fin.sum_univ_one]
    rcases hfeat_val y hy with h0 | h1
    · rw [h0, inner_zero_left, abs_zero]; norm_num
    · rw [h1]; simpa using hθ
  have hexp_half_lt_two : Real.exp (1 / 2 : ℝ) < 2 := by
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
      rw [← Real.exp_nat_mul, show (2 : ℕ) * (1 / 2 : ℝ) = 1 by norm_num]
      linarith [Real.exp_one_lt_d9]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hstep_of_state : ∀ {m : ℕ} {θ : EuclideanSpace ℝ (Fin 1)} {z : ℝ}
      {u : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)},
      m < k → |θ.ofLp 0| ≤ (m : ℝ) * α * r * 3 →
      z ∈ Icc (Real.exp (-(1 / 4 : ℝ))) (Real.exp (1 / 4)) →
      u.1 ∈ ({0, e₀} : Set (EuclideanSpace ℝ (Fin 1))) →
      u.2 ∈ ({0, e₀} : Set (EuclideanSpace ℝ (Fin 1))) →
      |(algStepTheta CΘ α r w b θ z u).ofLp 0| ≤ ((m + 1 : ℕ) : ℝ) * α * r * 3 ∧
        |(algStepTheta CΘ α r w b θ z u).ofLp 0 - θ.ofLp 0| ≤ 3 * α * r ∧
        (algStepTheta CΘ α r w b θ z u).ofLp 0 - θ.ofLp 0 =
          α * r * ((randomFeature w b u.1).ofLp 0 -
            z⁻¹ * Real.exp (rfNet w b θ u.2) * (randomFeature w b u.2).ofLp 0) := by
    intro m θ z u hmk hθ hz hu1 hu2
    have hm_le_quarter : |θ.ofLp 0| ≤ 1 / 4 := by
      have hm_le_k : (m : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hmk.le
      have h1 : (m : ℝ) * α * r * 3 ≤ (k : ℝ) * α * r * 3 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hm_le_k hα0.le) hr0.le) (by norm_num)
      linarith
    have hF_bd : |(algGradEst w b θ z u).ofLp 0| ≤ 3 := by
      rw [algGradEst_def, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      have hrf1 : |(randomFeature w b u.1).ofLp 0| ≤ 1 := by
        rcases hfeat_val _ hu1 with h | h <;> rw [h] <;> norm_num
      have hrf2 : |(randomFeature w b u.2).ofLp 0| ≤ 1 := by
        rcases hfeat_val _ hu2 with h | h <;> rw [h] <;> norm_num
      have hnet : |rfNet w b θ u.2| ≤ 1 / 4 := hnet_bd θ u.2 hu2 hm_le_quarter
      have hz_inv : z⁻¹ ≤ Real.exp (1 / 4) := by
        have h1 : z⁻¹ ≤ (Real.exp (-(1 / 4 : ℝ)))⁻¹ := inv_anti₀ (Real.exp_pos _) hz.1
        simpa [Real.exp_neg] using h1
      have hexp : Real.exp (rfNet w b θ u.2) ≤ Real.exp (1 / 4) :=
        Real.exp_le_exp.mpr (abs_le.mp hnet).2
      have hz_pos : 0 < z := lt_of_lt_of_le (Real.exp_pos _) hz.1
      have hprod_le : |z⁻¹ * Real.exp (rfNet w b θ u.2) * (randomFeature w b u.2).ofLp 0| ≤ 2 := by
        rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hz_pos), abs_of_pos (Real.exp_pos _)]
        have h1 : z⁻¹ * Real.exp (rfNet w b θ u.2) ≤ Real.exp (1 / 2) := by
          calc z⁻¹ * Real.exp (rfNet w b θ u.2)
              ≤ Real.exp (1 / 4) * Real.exp (1 / 4) :=
                mul_le_mul hz_inv hexp (Real.exp_pos _).le (Real.exp_pos _).le
            _ = Real.exp (1 / 2) := by rw [← Real.exp_add]; ring_nf
        have h2 : z⁻¹ * Real.exp (rfNet w b θ u.2) * |(randomFeature w b u.2).ofLp 0| ≤
            Real.exp (1 / 2) * 1 :=
          mul_le_mul h1 hrf2 (abs_nonneg _) (Real.exp_pos _).le
        linarith only [h2, hexp_half_lt_two]
      exact (abs_sub _ _).trans ((add_le_add hrf1 hprod_le).trans (by norm_num))
    have hstep_abs : |α * r * (algGradEst w b θ z u).ofLp 0| ≤ 3 * α * r := by
      rw [abs_mul, abs_of_pos (mul_pos hα0 hr0)]
      have h1 := mul_le_mul_of_nonneg_left hF_bd (mul_pos hα0 hr0).le
      linarith only [h1]
    have hraw_bd : |θ.ofLp 0 + α * r * (algGradEst w b θ z u).ofLp 0| ≤
        ((m + 1 : ℕ) : ℝ) * α * r * 3 := by
      refine (abs_add_le _ _).trans ?_
      rw [Nat.cast_succ]
      linarith
    have hcand_le_C : |θ.ofLp 0 + α * r * (algGradEst w b θ z u).ofLp 0| ≤ CΘ := by
      have hm1_le_k : ((m + 1 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hmk
      have h1 : ((m + 1 : ℕ) : ℝ) * α * r * 3 ≤ (k : ℝ) * α * r * 3 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hm1_le_k hα0.le) hr0.le) (by norm_num)
      linarith
    have hbox : (algStepTheta CΘ α r w b θ z u).ofLp 0 =
        θ.ofLp 0 + α * r * (algGradEst w b θ z u).ofLp 0 := by
      simp only [algStepTheta_def, boxProj_apply, Nat.cast_one, div_one,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rcases abs_le.mp hcand_le_C with ⟨hlo, hhi⟩
      rw [min_eq_right hhi, max_eq_right hlo]
    rw [hbox]
    refine ⟨hraw_bd, ?_, ?_⟩
    · simpa [add_sub_cancel_left] using hstep_abs
    · rw [add_sub_cancel_left, algGradEst_def, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  have hinv : ∀ j ≤ k,
      |(algIter CΘ α r w b 0 1 ζ j).1.ofLp 0| ≤ (j : ℝ) * α * r * 3 ∧
        (algIter CΘ α r w b 0 1 ζ j).2 ∈ Icc (Real.exp (-(1 / 4 : ℝ))) (Real.exp (1 / 4)) := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [algIter_zero]
      exact ⟨by simp, ⟨Real.exp_le_one_iff.mpr (by norm_num), Real.one_le_exp (by norm_num)⟩⟩
    | succ j ih =>
      intro hjk
      obtain ⟨ih_θ, ih_z⟩ := ih (Nat.le_of_succ_le hjk)
      have hst := hstep_of_state hjk ih_θ ih_z (hζ j).1 (hζ j).2
      refine ⟨by simpa [algIter_succ] using hst.1, ?_⟩
      simp only [algIter_succ, algStepZ_def]
      have hcomb : (algIter CΘ α r w b 0 1 ζ j).2 +
          α * (Real.exp (rfNet w b (algIter CΘ α r w b 0 1 ζ j).1 (ζ j).2) -
            (algIter CΘ α r w b 0 1 ζ j).2) =
          (1 - α) * (algIter CΘ α r w b 0 1 ζ j).2 +
            α * Real.exp (rfNet w b (algIter CΘ α r w b 0 1 ζ j).1 (ζ j).2) := by ring
      rw [hcomb, mem_Icc]
      have hj_le_quarter : |(algIter CΘ α r w b 0 1 ζ j).1.ofLp 0| ≤ 1 / 4 := by
        have hj_le_k : (j : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (Nat.le_of_succ_le hjk)
        have h1 : (j : ℝ) * α * r * 3 ≤ (k : ℝ) * α * r * 3 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hj_le_k hα0.le) hr0.le) (by norm_num)
        linarith
      have hexp_mem := abs_le.mp (hnet_bd _ _ (hζ j).2 hj_le_quarter)
      have hexp_lo : Real.exp (-(1 / 4 : ℝ)) ≤
          Real.exp (rfNet w b (algIter CΘ α r w b 0 1 ζ j).1 (ζ j).2) :=
        Real.exp_le_exp.mpr hexp_mem.1
      have hexp_hi : Real.exp (rfNet w b (algIter CΘ α r w b 0 1 ζ j).1 (ζ j).2) ≤
          Real.exp (1 / 4) := Real.exp_le_exp.mpr hexp_mem.2
      have h1mα : 0 ≤ 1 - α := by linarith
      exact ⟨by nlinarith [ih_z.1], by nlinarith [ih_z.2]⟩
  intro j hj
  obtain ⟨h1, h2⟩ := hinv j hj
  refine ⟨h1, h2, fun hjk ↦ ?_⟩
  have hst := hstep_of_state hjk h1 h2 (hζ j).1 (hζ j).2
  simpa [algIter_succ] using And.intro hst.2.1 hst.2.2

private lemma zError_counterexample_drift_step
    {P Q : Measure (EuclideanSpace ℝ (Fin 1))}
    {Ω : Set (EuclideanSpace ℝ (Fin 1))} {CΘ α r : ℝ}
    (hsupp : HasBallSupport P Q Ω 1)
    (hC1 : 1 ≤ CΘ) (hα0 : 0 < α) (hα1 : α ≤ 1 / 2) (hr0 : 0 < r)
    {k : ℕ} (hk_pos : 1 ≤ k) (hstep_sum : (k : ℝ) * α * r * 3 ≤ 1 / 4)
    (h1152 : 1152 * α * r ≤ 1)
    {w : Fin 1 → EuclideanSpace ℝ (Fin 1)} {b : Fin 1 → ℝ}
    {e₀ : EuclideanSpace ℝ (Fin 1)}
    (hw : w = fun _ ↦ e₀) (hb : b = fun _ ↦ 0) (he₀ : ‖e₀‖ = 1)
    (hws : ∀ i, w i ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)
    (hbs : ∀ i, |b i| ≤ 1)
    (hP_supp : P ({0, e₀}ᶜ : Set (EuclideanSpace ℝ (Fin 1))) = 0)
    (hQ_supp : Q ({0, e₀}ᶜ : Set (EuclideanSpace ℝ (Fin 1))) = 0)
    (hint_Q : ∀ φ : EuclideanSpace ℝ (Fin 1) → ℝ, Integrable φ Q)
    (hint_Q_eq : ∀ φ : EuclideanSpace ℝ (Fin 1) → ℝ,
      ∫ y, φ y ∂Q = (1 / 2 : ℝ) * φ 0 + (1 / 2 : ℝ) * φ e₀)
    (hP_e₀_lt : (∫ x, (randomFeature w b x).ofLp 0 ∂P) < 1 / 10)
    {i : ℕ} (hik : i < k) :
    α * r / 64 ≤ ∫ ζ, (zStar Q w b (algIter CΘ α r w b 0 1 ζ i).1 -
      zStar Q w b (algIter CΘ α r w b 0 1 ζ (i + 1)).1) ∂(trajMeasure P Q) := by
  have := hsupp.isProbability_left
  have := hsupp.isProbability_right
  let μ := trajMeasure P Q
  have hμ_prob : IsProbabilityMeasure μ := by dsimp [μ]; rw [trajMeasure_def]; infer_instance
  have hθ₀_box : (0 : EuclideanSpace ℝ (Fin 1)) ∈ paramBox 1 CΘ := by
    rw [mem_paramBox_iff]; intro _; simp only [PiLp.zero_apply, abs_zero]; positivity
  have hz₀_int : (1 : ℝ) ∈ zInterval 1 CΘ := by
    rw [zInterval_def, mem_Icc]
    exact ⟨Real.exp_le_one_iff.mpr (by linarith), Real.one_le_exp (by linarith)⟩
  have hrf0 : (randomFeature w b 0).ofLp 0 = 0 := by simp [hw, hb]
  have hrf1 : (randomFeature w b e₀).ofLp 0 = 1 := by
    have hin : inner ℝ e₀ e₀ = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, he₀, one_pow]
    rw [randomFeature_apply, hw, hb]
    dsimp only
    rw [hin, add_zero, Real.relu_of_nonneg zero_le_one]
  have hzStar_eq : ∀ θ : EuclideanSpace ℝ (Fin 1),
      zStar Q w b θ = (1 + Real.exp (θ.ofLp 0)) / 2 := fun θ ↦ by
    rw [zStar_def, hint_Q_eq]
    have h0 : rfNet w b θ 0 = 0 := by
      rw [rfNet_def, PiLp.inner_apply, Fin.sum_univ_one, hrf0]; simp
    have h1 : rfNet w b θ e₀ = θ.ofLp 0 := by
      rw [rfNet_def, PiLp.inner_apply, Fin.sum_univ_one, hrf1]; simp
    rw [h0, h1, Real.exp_zero]; ring
  have hexp_half_lt_two : Real.exp (1 / 2 : ℝ) < 2 := by
    have he2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
      rw [← Real.exp_nat_mul, show (2 : ℕ) * (1 / 2 : ℝ) = 1 by norm_num]
      linarith [Real.exp_one_lt_d9]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have h_ae : ∀ᵐ ζ ∂μ, ∀ j ≤ k,
      |(algIter CΘ α r w b 0 1 ζ j).1.ofLp 0| ≤ (j : ℝ) * α * r * 3 ∧
        (algIter CΘ α r w b 0 1 ζ j).2 ∈ Icc (Real.exp (-(1 / 4 : ℝ))) (Real.exp (1 / 4)) ∧
        (j < k →
          |(algIter CΘ α r w b 0 1 ζ (j + 1)).1.ofLp 0 -
              (algIter CΘ α r w b 0 1 ζ j).1.ofLp 0| ≤ 3 * α * r ∧
            (algIter CΘ α r w b 0 1 ζ (j + 1)).1.ofLp 0 -
              (algIter CΘ α r w b 0 1 ζ j).1.ofLp 0 =
              α * r * ((randomFeature w b (ζ j).1).ofLp 0 -
                (algIter CΘ α r w b 0 1 ζ j).2⁻¹ *
                  Real.exp (rfNet w b (algIter CΘ α r w b 0 1 ζ j).1 (ζ j).2) *
                  (randomFeature w b (ζ j).2).ofLp 0)) := by
    filter_upwards [zError_counterexample_traj_ae_two_point hP_supp hQ_supp] with ζ hζ
    exact zError_counterexample_det_traj hC1 hα0 hα1 hr0 hstep_sum hw hb he₀ hζ
  have hint_diff : Integrable (fun ζ ↦
      zStar Q w b (algIter CΘ α r w b 0 1 ζ (i + 1)).1 -
        zStar Q w b (algIter CΘ α r w b 0 1 ζ i).1) μ := by
    have hmeas : Measurable (fun ζ ↦
        zStar Q w b (algIter CΘ α r w b 0 1 ζ (i + 1)).1 -
          zStar Q w b (algIter CΘ α r w b 0 1 ζ i).1) :=
      ((continuous_zStar hsupp zero_le_one hws hbs).measurable.comp
        (measurable_algIter CΘ α r w b 0 1 (i + 1)).fst).sub
        ((continuous_zStar hsupp zero_le_one hws hbs).measurable.comp
          (measurable_algIter CΘ α r w b 0 1 i).fst)
    refine Integrable.of_bound hmeas.aestronglyMeasurable (diamZ 1 CΘ) ?_
    filter_upwards [ae_traj_mem_closedBall hsupp] with ζ hζ
    have hinv1 := algIter_mem_invariantSet (r := r) le_rfl zero_le_one (by linarith)
      hα0.le (by linarith) hws hbs hθ₀_box hz₀_int hζ (i + 1)
    have hinv0 := algIter_mem_invariantSet (r := r) le_rfl zero_le_one (by linarith)
      hα0.le (by linarith) hws hbs hθ₀_box hz₀_int hζ i
    rw [Real.norm_eq_abs]
    exact zInterval_diam_le
      (zStar_mem_zInterval hsupp le_rfl zero_le_one (by linarith) hws hbs hinv1.1)
      (zStar_mem_zInterval hsupp le_rfl zero_le_one (by linarith) hws hbs hinv0.1)
  let Ψ₁ : (ℕ → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) → ℝ :=
    fun ζ ↦ (α * r / 2) * Real.exp ((algIter CΘ α r w b 0 1 ζ i).1.ofLp 0)
  let Φ₁ : EuclideanSpace ℝ (Fin 1) →
      (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) → ℝ :=
    fun _ u ↦ (randomFeature w b u.1).ofLp 0
  let Ψ₂ : (ℕ → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) → ℝ :=
    fun ζ ↦ (α * r / 2) * Real.exp ((algIter CΘ α r w b 0 1 ζ i).1.ofLp 0) *
      (algIter CΘ α r w b 0 1 ζ i).2⁻¹
  let Φ₂ : EuclideanSpace ℝ (Fin 1) →
      (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) → ℝ :=
    fun θ u ↦ Real.exp (rfNet w b θ u.2) * (randomFeature w b u.2).ofLp 0
  have hΨ₁_meas : Measurable Ψ₁ := measurable_const.mul (Real.measurable_exp.comp
    ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable.comp
      (measurable_algIter CΘ α r w b 0 1 i).fst))
  have hΨ₂_meas : Measurable Ψ₂ := hΨ₁_meas.mul
    (measurable_algIter CΘ α r w b 0 1 i).snd.inv
  have hΦ₁_meas : Measurable (Function.uncurry Φ₁) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable.comp
      ((continuous_randomFeature w b).measurable.comp measurable_snd.fst)
  have hΦ₂_meas : Measurable (Function.uncurry Φ₂) := by
    have hnet : Measurable (fun p : EuclideanSpace ℝ (Fin 1) ×
        (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ↦ rfNet w b p.1 p.2.2) := by
      simp_rw [rfNet_def]
      exact continuous_inner.measurable.comp
        (((continuous_randomFeature w b).measurable.comp measurable_snd.snd).prodMk
          measurable_fst)
    exact (Real.measurable_exp.comp hnet).mul
      ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable.comp
        ((continuous_randomFeature w b).measurable.comp measurable_snd.snd))
  have hB1 : ∀ (ζ : ℕ → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
      (u : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)),
      (∀ m, (ζ m).1 ∈ Metric.closedBall 0 1 ∧ (ζ m).2 ∈ Metric.closedBall 0 1) →
      (u.1 ∈ Metric.closedBall 0 1 ∧ u.2 ∈ Metric.closedBall 0 1) →
      |Ψ₁ ζ * Φ₁ (algIter CΘ α r w b 0 1 ζ i).1 u| ≤ (α * r / 2) * Real.exp CΘ * 2 := by
    intro ζ u hζ hu
    have hinv := algIter_mem_invariantSet (r := r) le_rfl zero_le_one (by linarith)
      hα0.le (by linarith) hws hbs hθ₀_box hz₀_int hζ i
    have hθ0_le : |(algIter CΘ α r w b 0 1 ζ i).1.ofLp 0| ≤ CΘ := by
      simpa using mem_paramBox_iff.mp hinv.1 0
    have hrf_u : |(randomFeature w b u.1).ofLp 0| ≤ 2 := by
      rw [← Real.norm_eq_abs]
      have h_norm : ‖randomFeature w b u.1‖ ≤ 2 := by
        simpa using norm_randomFeature_le zero_le_one hws hbs hu.1
      exact (PiLp.norm_apply_le (randomFeature w b u.1) (0 : Fin 1)).trans h_norm
    rw [abs_mul]
    refine mul_le_mul ?_ hrf_u (abs_nonneg _) (by positivity)
    rw [abs_mul, abs_of_pos (by positivity : 0 < α * r / 2), abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (abs_le.mp hθ0_le).2) (by positivity)
  have hB2 : ∀ (ζ : ℕ → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
      (u : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)),
      (∀ m, (ζ m).1 ∈ Metric.closedBall 0 1 ∧ (ζ m).2 ∈ Metric.closedBall 0 1) →
      (u.1 ∈ Metric.closedBall 0 1 ∧ u.2 ∈ Metric.closedBall 0 1) →
      |Ψ₂ ζ * Φ₂ (algIter CΘ α r w b 0 1 ζ i).1 u| ≤ (α * r / 2) * Real.exp (5 * CΘ) * 2 := by
    intro ζ u hζ hu
    have hinv := algIter_mem_invariantSet (r := r) le_rfl zero_le_one (by linarith)
      hα0.le (by linarith) hws hbs hθ₀_box hz₀_int hζ i
    have hθ0_le : |(algIter CΘ α r w b 0 1 ζ i).1.ofLp 0| ≤ CΘ := by
      simpa using mem_paramBox_iff.mp hinv.1 0
    have hz_mem : (algIter CΘ α r w b 0 1 ζ i).2 ∈
        Icc (Real.exp (-2 * 1 * CΘ)) (Real.exp (2 * 1 * CΘ)) := by
      simpa [zInterval_def] using hinv.2
    have hz_inv : (algIter CΘ α r w b 0 1 ζ i).2⁻¹ ≤ Real.exp (2 * CΘ) := by
      calc (algIter CΘ α r w b 0 1 ζ i).2⁻¹
          ≤ (Real.exp (-2 * 1 * CΘ))⁻¹ := inv_anti₀ (Real.exp_pos _) hz_mem.1
        _ = Real.exp (2 * CΘ) := by rw [← Real.exp_neg]; ring_nf
    have hz_pos : 0 < (algIter CΘ α r w b 0 1 ζ i).2 := lt_of_lt_of_le (Real.exp_pos _) hz_mem.1
    have hnet : |rfNet w b (algIter CΘ α r w b 0 1 ζ i).1 u.2| ≤ 2 * CΘ := by
      simpa using abs_rfNet_le le_rfl zero_le_one (by linarith) hws hbs hu.2 hinv.1
    have hfeat2 : |(randomFeature w b u.2).ofLp 0| ≤ 2 := by
      rw [← Real.norm_eq_abs]
      have h_norm : ‖randomFeature w b u.2‖ ≤ 2 := by
        simpa using norm_randomFeature_le zero_le_one hws hbs hu.2
      exact (PiLp.norm_apply_le (randomFeature w b u.2) (0 : Fin 1)).trans h_norm
    dsimp only [Ψ₂, Φ₂]
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < α * r / 2),
      abs_of_pos (Real.exp_pos _), abs_of_pos (inv_pos.mpr hz_pos),
      abs_of_pos (Real.exp_pos _)]
    have h1 : Real.exp ((algIter CΘ α r w b 0 1 ζ i).1.ofLp 0) *
        (algIter CΘ α r w b 0 1 ζ i).2⁻¹ *
        Real.exp (rfNet w b (algIter CΘ α r w b 0 1 ζ i).1 u.2) ≤ Real.exp (5 * CΘ) := by
      calc _ ≤ Real.exp CΘ * Real.exp (2 * CΘ) * Real.exp (2 * CΘ) :=
          mul_le_mul (mul_le_mul (Real.exp_le_exp.mpr (abs_le.mp hθ0_le).2) hz_inv
            (inv_pos.mpr hz_pos).le (Real.exp_pos _).le)
            (Real.exp_le_exp.mpr (abs_le.mp hnet).2) (Real.exp_pos _).le (by positivity)
        _ = Real.exp (5 * CΘ) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    calc (α * r / 2) * Real.exp ((algIter CΘ α r w b 0 1 ζ i).1.ofLp 0) *
          (algIter CΘ α r w b 0 1 ζ i).2⁻¹ *
          (Real.exp (rfNet w b (algIter CΘ α r w b 0 1 ζ i).1 u.2) *
            |(randomFeature w b u.2).ofLp 0|)
        = (α * r / 2) * (Real.exp ((algIter CΘ α r w b 0 1 ζ i).1.ofLp 0) *
            (algIter CΘ α r w b 0 1 ζ i).2⁻¹ *
            Real.exp (rfNet w b (algIter CΘ α r w b 0 1 ζ i).1 u.2)) *
            |(randomFeature w b u.2).ofLp 0| := by ring
      _ ≤ (α * r / 2) * Real.exp (5 * CΘ) * 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) hfeat2 (abs_nonneg _)
            (by positivity)
  have hM1 : ∫ ζ, Ψ₁ ζ * Φ₁ (algIter CΘ α r w b 0 1 ζ i).1 (ζ i) ∂μ =
      ∫ ζ, Ψ₁ ζ * (∫ u, Φ₁ (algIter CΘ α r w b 0 1 ζ i).1 u ∂(P.prod Q)) ∂μ :=
    integral_traj_past_mul_step hsupp zero_le_one CΘ α r w b 0 1 i hΨ₁_meas
      (fun _ _ h ↦ by simp [Ψ₁, algIter_congr_of_lt CΘ α r w b 0 1 h]) hΦ₁_meas hB1
  have hM2 : ∫ ζ, Ψ₂ ζ * Φ₂ (algIter CΘ α r w b 0 1 ζ i).1 (ζ i) ∂μ =
      ∫ ζ, Ψ₂ ζ * (∫ u, Φ₂ (algIter CΘ α r w b 0 1 ζ i).1 u ∂(P.prod Q)) ∂μ :=
    integral_traj_past_mul_step hsupp zero_le_one CΘ α r w b 0 1 i hΨ₂_meas
      (fun _ _ h ↦ by simp [Ψ₂, algIter_congr_of_lt CΘ α r w b 0 1 h]) hΦ₂_meas hB2
  have hΦ₁_int : ∀ θ, ∫ u, Φ₁ θ u ∂(P.prod Q) = ∫ x, (randomFeature w b x).ofLp 0 ∂P := by
    intro θ
    have hint_u : Integrable (fun u : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        (randomFeature w b u.1).ofLp 0) (P.prod Q) := by
      have hcont : Continuous (fun x ↦ (randomFeature w b x).ofLp 0) :=
        (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp (continuous_randomFeature w b)
      refine Integrable.of_bound (hcont.comp continuous_fst).aestronglyMeasurable 2 ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_mem_closedBall_left hsupp)] with
        u hu
      have h_norm : ‖randomFeature w b u.1‖ ≤ 2 := by
        simpa using norm_randomFeature_le zero_le_one hws hbs hu
      exact (PiLp.norm_apply_le (randomFeature w b u.1) (0 : Fin 1)).trans h_norm
    rw [integral_prod _ hint_u]
    simp only [integral_const, probReal_univ, one_smul]
  have hΦ₂_int : ∀ θ, ∫ u, Φ₂ θ u ∂(P.prod Q) = (1 / 2 : ℝ) * Real.exp (θ.ofLp 0) := by
    intro θ
    have hint_y : Integrable (fun y ↦ Real.exp (rfNet w b θ y) *
        (randomFeature w b y).ofLp 0) Q := hint_Q _
    rw [integral_prod_symm _ (hint_y.comp_snd P)]
    simp only [integral_const, probReal_univ, one_smul]
    rw [hint_Q_eq]
    have hnet1 : rfNet w b θ e₀ = θ.ofLp 0 := by
      rw [rfNet_def, PiLp.inner_apply, Fin.sum_univ_one, hrf1]; simp
    change (1 / 2 : ℝ) * (Real.exp (rfNet w b θ 0) * (randomFeature w b 0).ofLp 0) +
        (1 / 2 : ℝ) * (Real.exp (rfNet w b θ e₀) * (randomFeature w b e₀).ofLp 0) =
      (1 / 2 : ℝ) * Real.exp (θ.ofLp 0)
    rw [hrf0, hrf1, hnet1]
    ring
  have hP_e₀_meas_int : Integrable (fun ζ ↦
      Ψ₁ ζ * Φ₁ (algIter CΘ α r w b 0 1 ζ i).1 (ζ i)) μ := by
    refine Integrable.of_bound ((hΨ₁_meas.mul (hΦ₁_meas.comp
      ((measurable_algIter CΘ α r w b 0 1 i).fst.prodMk
        (measurable_pi_apply i)))).aestronglyMeasurable) ((α * r / 2) * Real.exp CΘ * 2) ?_
    filter_upwards [ae_traj_mem_closedBall hsupp] with ζ hζ
    exact hB1 ζ (ζ i) hζ (hζ i)
  have hP_e₁_meas_int : Integrable (fun ζ ↦
      Ψ₂ ζ * Φ₂ (algIter CΘ α r w b 0 1 ζ i).1 (ζ i)) μ := by
    refine Integrable.of_bound ((hΨ₂_meas.mul (hΦ₂_meas.comp
      ((measurable_algIter CΘ α r w b 0 1 i).fst.prodMk
        (measurable_pi_apply i)))).aestronglyMeasurable) ((α * r / 2) * Real.exp (5 * CΘ) * 2) ?_
    filter_upwards [ae_traj_mem_closedBall hsupp] with ζ hζ
    exact hB2 ζ (ζ i) hζ (hζ i)
  let cP : ℝ := ∫ x, (randomFeature w b x).ofLp 0 ∂P
  have hcond1_int : Integrable (fun ζ ↦ Ψ₁ ζ * cP) μ := by
    refine Integrable.of_bound (hΨ₁_meas.mul_const cP).aestronglyMeasurable
      ((α * r / 2) * Real.exp CΘ * |cP|) ?_
    filter_upwards [ae_traj_mem_closedBall hsupp] with ζ hζ
    have hinv := algIter_mem_invariantSet (r := r) le_rfl zero_le_one (by linarith)
      hα0.le (by linarith) hws hbs hθ₀_box hz₀_int hζ i
    have hθ0_le : |(algIter CΘ α r w b 0 1 ζ i).1.ofLp 0| ≤ CΘ := by
      simpa using mem_paramBox_iff.mp hinv.1 0
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < α * r / 2),
      abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (abs_le.mp hθ0_le).2) (by positivity))
      (abs_nonneg cP)
  have hcond2_int : Integrable (fun ζ ↦ Ψ₂ ζ *
      ((1 / 2 : ℝ) * Real.exp ((algIter CΘ α r w b 0 1 ζ i).1.ofLp 0))) μ := by
    have hm2 : Measurable (fun ζ ↦ Ψ₂ ζ *
        ((1 / 2 : ℝ) * Real.exp ((algIter CΘ α r w b 0 1 ζ i).1.ofLp 0))) :=
      hΨ₂_meas.mul (measurable_const.mul (Real.measurable_exp.comp
        ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable.comp
          (measurable_algIter CΘ α r w b 0 1 i).fst)))
    refine Integrable.of_bound hm2.aestronglyMeasurable
      ((α * r / 2) * Real.exp (4 * CΘ) * (1 / 2)) ?_
    filter_upwards [ae_traj_mem_closedBall hsupp] with ζ hζ
    have hinv := algIter_mem_invariantSet (r := r) le_rfl zero_le_one (by linarith)
      hα0.le (by linarith) hws hbs hθ₀_box hz₀_int hζ i
    have hθ0_le : |(algIter CΘ α r w b 0 1 ζ i).1.ofLp 0| ≤ CΘ := by
      simpa using mem_paramBox_iff.mp hinv.1 0
    have hz_mem : (algIter CΘ α r w b 0 1 ζ i).2 ∈
        Icc (Real.exp (-2 * 1 * CΘ)) (Real.exp (2 * 1 * CΘ)) := by
      simpa [zInterval_def] using hinv.2
    have hz_inv : (algIter CΘ α r w b 0 1 ζ i).2⁻¹ ≤ Real.exp (2 * CΘ) := by
      calc (algIter CΘ α r w b 0 1 ζ i).2⁻¹
          ≤ (Real.exp (-2 * 1 * CΘ))⁻¹ := inv_anti₀ (Real.exp_pos _) hz_mem.1
        _ = Real.exp (2 * CΘ) := by rw [← Real.exp_neg]; ring_nf
    have hz_pos : 0 < (algIter CΘ α r w b 0 1 ζ i).2 := lt_of_lt_of_le (Real.exp_pos _) hz_mem.1
    rw [Real.norm_eq_abs]
    dsimp only [Ψ₂]
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < α * r / 2),
      abs_of_pos (Real.exp_pos _), abs_of_pos (inv_pos.mpr hz_pos),
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hprod : Real.exp ((algIter CΘ α r w b 0 1 ζ i).1.ofLp 0) *
        (algIter CΘ α r w b 0 1 ζ i).2⁻¹ *
        Real.exp ((algIter CΘ α r w b 0 1 ζ i).1.ofLp 0) ≤ Real.exp (4 * CΘ) := by
      calc _ ≤ Real.exp CΘ * Real.exp (2 * CΘ) * Real.exp CΘ :=
          mul_le_mul (mul_le_mul (Real.exp_le_exp.mpr (abs_le.mp hθ0_le).2) hz_inv
            (inv_pos.mpr hz_pos).le (Real.exp_pos _).le)
            (Real.exp_le_exp.mpr (abs_le.mp hθ0_le).2) (Real.exp_pos _).le (by positivity)
        _ = Real.exp (4 * CΘ) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    calc (α * r / 2) * Real.exp ((algIter CΘ α r w b 0 1 ζ i).1.ofLp 0) *
          (algIter CΘ α r w b 0 1 ζ i).2⁻¹ *
          ((1 / 2 : ℝ) * Real.exp ((algIter CΘ α r w b 0 1 ζ i).1.ofLp 0))
        = (α * r / 2) * (Real.exp ((algIter CΘ α r w b 0 1 ζ i).1.ofLp 0) *
            (algIter CΘ α r w b 0 1 ζ i).2⁻¹ *
            Real.exp ((algIter CΘ α r w b 0 1 ζ i).1.ofLp 0)) * (1 / 2) := by ring
      _ ≤ (α * r / 2) * Real.exp (4 * CΘ) * (1 / 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod (by positivity))
            (by norm_num)
  have hpt_diff : ∀ᵐ ζ ∂μ,
      zStar Q w b (algIter CΘ α r w b 0 1 ζ (i + 1)).1 -
        zStar Q w b (algIter CΘ α r w b 0 1 ζ i).1 ≤
        (Ψ₁ ζ * Φ₁ (algIter CΘ α r w b 0 1 ζ i).1 (ζ i) -
          Ψ₂ ζ * Φ₂ (algIter CΘ α r w b 0 1 ζ i).1 (ζ i)) + 18 * α ^ 2 * r ^ 2 := by
    filter_upwards [h_ae] with ζ hζ
    obtain ⟨hu_bd, _, hstep⟩ := hζ i hik.le
    obtain ⟨hδ_abs, hδ_eq⟩ := hstep hik
    let u : ℝ := (algIter CΘ α r w b 0 1 ζ i).1.ofLp 0
    let δθ : ℝ := (algIter CΘ α r w b 0 1 ζ (i + 1)).1.ofLp 0 - u
    have hu_quarter : |u| ≤ 1 / 4 := by
      have hik_r : (i : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hik.le
      have h1 : (i : ℝ) * α * r * 3 ≤ (k : ℝ) * α * r * 3 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hik_r hα0.le) hr0.le) (by norm_num)
      dsimp [u]; linarith
    have hδ_le1 : |δθ| ≤ 1 := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk_pos
      have h1 : 3 * α * r ≤ (k : ℝ) * α * r * 3 := by
        calc 3 * α * r = 1 * (α * r * 3) := by ring
          _ ≤ (k : ℝ) * (α * r * 3) := mul_le_mul_of_nonneg_right hk1 (by positivity)
          _ = (k : ℝ) * α * r * 3 := by ring
      dsimp [δθ, u]; linarith
    have hexp_taylor : Real.exp δθ - 1 ≤ δθ + 2 * δθ ^ 2 := exp_sub_one_le_add_two_mul_sq hδ_le1
    have hexp_u_lt : Real.exp u < 2 := by
      have hq : u ≤ 1 / 2 := (abs_le.mp hu_quarter).2.trans (by norm_num)
      exact (Real.exp_le_exp.mpr hq).trans_lt hexp_half_lt_two
    have hsq_bd : δθ ^ 2 ≤ (3 * α * r) ^ 2 := by
      rw [← sq_abs δθ]
      exact sq_le_sq.mpr (by
        rw [abs_abs, abs_of_pos (by positivity : 0 < 3 * α * r)]
        exact hδ_abs)
    have hz_diff_eq : zStar Q w b (algIter CΘ α r w b 0 1 ζ (i + 1)).1 -
        zStar Q w b (algIter CΘ α r w b 0 1 ζ i).1 =
        (1 / 2 : ℝ) * Real.exp u * (Real.exp δθ - 1) := by
      rw [hzStar_eq, hzStar_eq]
      have hadd : (algIter CΘ α r w b 0 1 ζ (i + 1)).1.ofLp 0 = u + δθ := by dsimp [δθ, u]; ring
      rw [hadd, Real.exp_add]; ring
    have hlin_eq : (1 / 2 : ℝ) * Real.exp u * δθ =
        Ψ₁ ζ * Φ₁ (algIter CΘ α r w b 0 1 ζ i).1 (ζ i) -
          Ψ₂ ζ * Φ₂ (algIter CΘ α r w b 0 1 ζ i).1 (ζ i) := by
      dsimp [δθ, u, Ψ₁, Φ₁, Ψ₂, Φ₂]
      rw [hδ_eq]
      ring
    have hquad_bd : (1 / 2 : ℝ) * Real.exp u * (2 * δθ ^ 2) ≤ 18 * α ^ 2 * r ^ 2 := by
      have h1 : (1 / 2 : ℝ) * Real.exp u ≤ 1 := by linarith
      calc (1 / 2 : ℝ) * Real.exp u * (2 * δθ ^ 2)
          ≤ 1 * (2 * δθ ^ 2) := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ ≤ 1 * (2 * (3 * α * r) ^ 2) := by linarith
        _ = 18 * α ^ 2 * r ^ 2 := by ring
    rw [hz_diff_eq]
    calc (1 / 2 : ℝ) * Real.exp u * (Real.exp δθ - 1)
        ≤ (1 / 2 : ℝ) * Real.exp u * (δθ + 2 * δθ ^ 2) :=
          mul_le_mul_of_nonneg_left hexp_taylor (by positivity)
      _ = (1 / 2 : ℝ) * Real.exp u * δθ + (1 / 2 : ℝ) * Real.exp u * (2 * δθ ^ 2) := by ring
      _ ≤ _ := by linarith
  have hsub_int : Integrable (fun ζ ↦
      Ψ₁ ζ * Φ₁ (algIter CΘ α r w b 0 1 ζ i).1 (ζ i) -
        Ψ₂ ζ * Φ₂ (algIter CΘ α r w b 0 1 ζ i).1 (ζ i)) μ :=
    hP_e₀_meas_int.sub hP_e₁_meas_int
  have hint_rhs : Integrable (fun ζ ↦
      (Ψ₁ ζ * Φ₁ (algIter CΘ α r w b 0 1 ζ i).1 (ζ i) -
        Ψ₂ ζ * Φ₂ (algIter CΘ α r w b 0 1 ζ i).1 (ζ i)) + 18 * α ^ 2 * r ^ 2) μ :=
    hsub_int.add (integrable_const _)
  have hint_int_diff := integral_mono_ae hint_diff hint_rhs hpt_diff
  rw [integral_add (f := fun ζ ↦
      Ψ₁ ζ * Φ₁ (algIter CΘ α r w b 0 1 ζ i).1 (ζ i) -
        Ψ₂ ζ * Φ₂ (algIter CΘ α r w b 0 1 ζ i).1 (ζ i))
      (g := fun _ ↦ 18 * α ^ 2 * r ^ 2) hsub_int (integrable_const _),
    integral_sub (f := fun ζ ↦ Ψ₁ ζ * Φ₁ (algIter CΘ α r w b 0 1 ζ i).1 (ζ i))
      (g := fun ζ ↦ Ψ₂ ζ * Φ₂ (algIter CΘ α r w b 0 1 ζ i).1 (ζ i))
      hP_e₀_meas_int hP_e₁_meas_int,
    hM1, hM2, integral_const, probReal_univ, one_smul] at hint_int_diff
  simp_rw [hΦ₁_int, hΦ₂_int] at hint_int_diff
  change ∫ ζ, (zStar Q w b (algIter CΘ α r w b 0 1 ζ (i + 1)).1 -
      zStar Q w b (algIter CΘ α r w b 0 1 ζ i).1) ∂μ ≤
      (∫ ζ, Ψ₁ ζ * cP ∂μ -
        ∫ ζ, Ψ₂ ζ * ((1 / 2 : ℝ) * Real.exp ((algIter CΘ α r w b 0 1 ζ i).1.ofLp 0)) ∂μ) +
      18 * α ^ 2 * r ^ 2 at hint_int_diff
  rw [← integral_sub hcond1_int hcond2_int] at hint_int_diff
  have hpt_drift : ∀ᵐ ζ ∂μ,
      Ψ₁ ζ * cP - Ψ₂ ζ * ((1 / 2 : ℝ) * Real.exp ((algIter CΘ α r w b 0 1 ζ i).1.ofLp 0)) ≤
        -(α * r / 32) := by
    filter_upwards [h_ae] with ζ hζ
    obtain ⟨hu_bd, hz_bd, _⟩ := hζ i hik.le
    let u : ℝ := (algIter CΘ α r w b 0 1 ζ i).1.ofLp 0
    let z : ℝ := (algIter CΘ α r w b 0 1 ζ i).2
    have hu_quarter : |u| ≤ 1 / 4 := by
      have hik_r : (i : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hik.le
      have h1 : (i : ℝ) * α * r * 3 ≤ (k : ℝ) * α * r * 3 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hik_r hα0.le) hr0.le) (by norm_num)
      dsimp [u]; linarith
    have hexp_quarter_lt2 : Real.exp (1 / 4 : ℝ) < 2 :=
      (Real.exp_le_exp.mpr (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)).trans_lt hexp_half_lt_two
    have hexp_u_gt : 1 / 2 < Real.exp u := by
      have hle : (Real.exp (1 / 4 : ℝ))⁻¹ ≤ Real.exp u := by
        rw [← Real.exp_neg]
        exact Real.exp_le_exp.mpr (abs_le.mp hu_quarter).1
      have hinv : 1 / 2 < (Real.exp (1 / 4 : ℝ))⁻¹ := by
        rw [one_div]
        exact (inv_lt_inv₀ zero_lt_two (Real.exp_pos _)).mpr hexp_quarter_lt2
      linarith
    have hratio_gt : 1 / 4 < (2 * z)⁻¹ * Real.exp u := by
      have hz_pos : 0 < z := lt_of_lt_of_le (Real.exp_pos _) hz_bd.1
      have hexp_neg_q : Real.exp (-(1 / 4 : ℝ)) ≤ Real.exp u :=
        Real.exp_le_exp.mpr (abs_le.mp hu_quarter).1
      have h2z_pos : 0 < 2 * z := by positivity
      have h1 : (2 * Real.exp (1 / 4 : ℝ))⁻¹ ≤ (2 * z)⁻¹ :=
        inv_anti₀ h2z_pos (mul_le_mul_of_nonneg_left hz_bd.2 zero_le_two)
      have h2 : (2 * Real.exp (1 / 2 : ℝ))⁻¹ ≤ (2 * z)⁻¹ * Real.exp u := by
        calc (2 * Real.exp (1 / 2 : ℝ))⁻¹
            = (2 * Real.exp (1 / 4 : ℝ))⁻¹ * Real.exp (-(1 / 4 : ℝ)) := by
              rw [Real.exp_neg, ← mul_inv, mul_assoc, ← Real.exp_add]
              norm_num
          _ ≤ (2 * z)⁻¹ * Real.exp u :=
              mul_le_mul h1 hexp_neg_q (Real.exp_pos _).le (by positivity)
      have h3 : (1 / 4 : ℝ) < (2 * Real.exp (1 / 2 : ℝ))⁻¹ := by
        rw [show (1 / 4 : ℝ) = (2 * 2)⁻¹ by norm_num, inv_lt_inv₀ (by positivity) (by positivity)]
        exact mul_lt_mul_of_pos_left hexp_half_lt_two zero_lt_two
      linarith only [h2, h3]
    have hfac_eq : Ψ₁ ζ * cP - Ψ₂ ζ * ((1 / 2 : ℝ) * Real.exp u) =
        ((α * r / 2) * Real.exp u) * (cP - (2 * z)⁻¹ * Real.exp u) := by
      dsimp [Ψ₁, Ψ₂, u, z]; ring
    have hbrack : cP - (2 * z)⁻¹ * Real.exp u < -(1 / 8 : ℝ) := by
      change cP < 1 / 10 at hP_e₀_lt
      linarith only [hratio_gt, hP_e₀_lt]
    have hprod_neg : ((α * r / 2) * Real.exp u) * (cP - (2 * z)⁻¹ * Real.exp u) ≤
        (α * r / 4) * (-(1 / 8 : ℝ)) := by
      have har_pos : 0 < α * r := mul_pos hα0 hr0
      calc ((α * r / 2) * Real.exp u) * (cP - (2 * z)⁻¹ * Real.exp u)
          ≤ ((α * r / 2) * Real.exp u) * (-(1 / 8 : ℝ)) :=
            mul_le_mul_of_nonneg_left hbrack.le (by positivity)
        _ ≤ (α * r / 4) * (-(1 / 8 : ℝ)) := by nlinarith only [har_pos, hexp_u_gt]
    rw [hfac_eq]
    linarith only [hprod_neg]
  have hint_drift_le : ∫ ζ, (Ψ₁ ζ * cP -
      Ψ₂ ζ * ((1 / 2 : ℝ) * Real.exp ((algIter CΘ α r w b 0 1 ζ i).1.ofLp 0))) ∂μ ≤
      -(α * r / 32) := by
    calc ∫ ζ, _ ∂μ ≤ ∫ _ζ, -(α * r / 32) ∂μ :=
        integral_mono_ae (hcond1_int.sub hcond2_int) (integrable_const _) hpt_drift
      _ = -(α * r / 32) := by simp
  have hquad_small : 18 * α ^ 2 * r ^ 2 ≤ α * r / 64 := by
    have h1 : 18 * (α * r) ≤ 1 / 64 := by linarith only [h1152]
    calc 18 * α ^ 2 * r ^ 2 = (α * r) * (18 * (α * r)) := by ring
      _ ≤ (α * r) * (1 / 64) := mul_le_mul_of_nonneg_left h1 (mul_pos hα0 hr0).le
      _ = α * r / 64 := by ring
  have hint_neg_le : ∫ ζ, (zStar Q w b (algIter CΘ α r w b 0 1 ζ (i + 1)).1 -
      zStar Q w b (algIter CΘ α r w b 0 1 ζ i).1) ∂μ ≤ -(α * r / 64) := by
    linarith only [hint_int_diff, hint_drift_le, hquad_small]
  have hneg_eq : ∫ ζ, (zStar Q w b (algIter CΘ α r w b 0 1 ζ i).1 -
      zStar Q w b (algIter CΘ α r w b 0 1 ζ (i + 1)).1) ∂μ =
      -(∫ ζ, (zStar Q w b (algIter CΘ α r w b 0 1 ζ (i + 1)).1 -
        zStar Q w b (algIter CΘ α r w b 0 1 ζ i).1) ∂μ) := by
    rw [← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun ζ ↦ by ring)
  linarith only [hint_neg_le, hneg_eq]

private lemma zError_counterexample_step_noise_zero
    {P Q : Measure (EuclideanSpace ℝ (Fin 1))}
    {Ω : Set (EuclideanSpace ℝ (Fin 1))} {CΘ α r : ℝ}
    (hsupp : HasBallSupport P Q Ω 1)
    (hC0 : 0 ≤ CΘ) (hdiam_nn : 0 ≤ diamZ 1 CΘ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {w : Fin 1 → EuclideanSpace ℝ (Fin 1)} {b : Fin 1 → ℝ}
    (hws : ∀ i, w i ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)
    (hbs : ∀ i, |b i| ≤ 1)
    (hθ₀ : (0 : EuclideanSpace ℝ (Fin 1)) ∈ paramBox 1 CΘ)
    (hz₀ : (1 : ℝ) ∈ zInterval 1 CΘ) (i : ℕ) :
    ∫ ζ, (Real.exp (rfNet w b (algIter CΘ α r w b 0 1 ζ i).1 (ζ i).2) -
      zStar Q w b (algIter CΘ α r w b 0 1 ζ i).1) ∂(trajMeasure P Q) = 0 := by
  have := hsupp.isProbability_left
  have := hsupp.isProbability_right
  let Φn : EuclideanSpace ℝ (Fin 1) →
      (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) → ℝ :=
    fun θ u ↦ Real.exp (rfNet w b θ u.2) - zStar Q w b θ
  have hΦn_meas : Measurable (Function.uncurry Φn) := by
    have hnet : Measurable (fun p : EuclideanSpace ℝ (Fin 1) ×
        (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ↦ rfNet w b p.1 p.2.2) := by
      simp_rw [rfNet_def]
      exact continuous_inner.measurable.comp
        (((continuous_randomFeature w b).measurable.comp measurable_snd.snd).prodMk
          measurable_fst)
    exact (Real.measurable_exp.comp hnet).sub
      ((continuous_zStar hsupp zero_le_one hws hbs).measurable.comp measurable_fst)
  have hstep := integral_traj_past_mul_step hsupp zero_le_one CΘ α r w b 0 1 i
    (Ψ := fun _ ↦ (1 : ℝ)) measurable_const (fun _ _ _ ↦ rfl) hΦn_meas
    (B := 2 * diamZ 1 CΘ) (fun ζ u hζ hu ↦ by
      have hinvi := algIter_mem_invariantSet (r := r) le_rfl zero_le_one hC0
        hα0 hα1 hws hbs hθ₀ hz₀ hζ i
      have hd := zInterval_diam_le
        (exp_rfNet_mem_zInterval le_rfl zero_le_one hC0 hws hbs hu.2 hinvi.1)
        (zStar_mem_zInterval hsupp le_rfl zero_le_one hC0 hws hbs hinvi.1)
      dsimp only [Φn]
      rw [one_mul]
      exact hd.trans (by linarith only [hdiam_nn]))
  have hzero : ∀ θ, ∫ u, Φn θ u ∂(P.prod Q) = 0 := by
    intro θ
    have hint_exp : Integrable (fun u : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        Real.exp (rfNet w b θ u.2)) (P.prod Q) :=
      (integrable_exp_rfNet hsupp zero_le_one hws hbs θ).comp_snd P
    dsimp only [Φn]
    rw [integral_sub hint_exp (integrable_const _), integral_prod_symm _ hint_exp]
    dsimp only
    simp only [integral_const, probReal_univ, one_smul]
    rw [← zStar_def, sub_self]
  have hstep' : ∫ ζ, (1 : ℝ) * Φn (algIter CΘ α r w b 0 1 ζ i).1 (ζ i) ∂(trajMeasure P Q) =
      0 := by
    rw [hstep]
    simp [hzero]
  simpa only [Φn, one_mul] using hstep'

/-- Errata (`mainProof.tex` lines 124–131, `\label{lem:zError}`): genuine-carrier counterexample
satisfying all standing and local hypotheses of Lemma 11 (`as:support`, `as:smooth`, $m \ge 1$,
$R > 0$, $\rho > 0$, $C_\Theta$ from `\eqref{eq:constraints}`, $w_i \in \mathbb{S}^{n-1}$,
$|b_i| \le R$, $\theta_0 \in \Theta$, $z_0 \in \mathcal{Z}$, $\alpha \in (0, 1)$, $r > 0$) for which
the printed inequality $\mathbb{E}[|z_k - z^\star(\theta_k)|] \le (1-\alpha)^k D_{\mathcal{Z}} +
\alpha r L_z G + \sqrt{\alpha}\nu$ fails strictly. -/
theorem exists_zError_printed_bound_counterexample :
    ∃ (P Q : Measure (EuclideanSpace ℝ (Fin 1))) (Ω : Set (EuclideanSpace ℝ (Fin 1)))
      (R ξ : ℝ) (g : EuclideanSpace ℝ (Fin 1) → ℝ) (ρ CΘ α r : ℝ) (m k : ℕ)
      (w : Fin m → EuclideanSpace ℝ (Fin 1)) (b : Fin m → ℝ)
      (θ₀ : EuclideanSpace ℝ (Fin m)) (z₀ : ℝ),
      1 ≤ m ∧ 0 < R ∧ 0 < ρ ∧ 0 ≤ CΘ ∧ CΘ = paramBoundConst 1 R ρ ∧
      0 < α ∧ α < 1 ∧ 0 < r ∧
      HasBallSupport P Q Ω R ∧ HasSmoothLogRatio P Q Ω ξ g ρ ∧
      (∀ᵐ y ∂Q, 0 < (P.rnDeriv Q y).toReal) ∧ Integrable g volume ∧ Continuous g ∧
      (∀ i, w i ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) ∧
      (∀ i, |b i| ≤ R) ∧
      θ₀ ∈ paramBox m CΘ ∧ z₀ ∈ zInterval R CΘ ∧
      (1 - α) ^ k * diamZ R CΘ +
        α * r * lipZ m R CΘ * gradBoundG m R CΘ +
        Real.sqrt α * varBoundNu R CΘ <
        ∫ ζ, |(algIter CΘ α r w b θ₀ z₀ ζ k).2 -
              zStar Q w b (algIter CΘ α r w b θ₀ z₀ ζ k).1| ∂(trajMeasure P Q) := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, EuclideanSpace.single, PiLp.norm_single]
  let B : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
  have h0B : (0 : EuclideanSpace ℝ (Fin 1)) ∈ B := Metric.mem_closedBall_self zero_le_one
  have he₀B : e₀ ∈ B := by
    dsimp [B]; rw [mem_closedBall_zero_iff]; linarith
  let Q : Measure (EuclideanSpace ℝ (Fin 1)) :=
    ENNReal.ofReal (1 / 2) • Measure.dirac 0 + ENNReal.ofReal (1 / 2) • Measure.dirac e₀
  have hQ_prob : IsProbabilityMeasure Q := ⟨by
    simp only [Q, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num⟩
  have hQ_supp : Q ({0, e₀}ᶜ : Set (EuclideanSpace ℝ (Fin 1))) = 0 := by simp [Q]
  have hint_Q : ∀ φ : EuclideanSpace ℝ (Fin 1) → ℝ, Integrable φ Q := fun φ ↦
    ((integrable_dirac (by simp)).smul_measure (by simp)).add_measure
      ((integrable_dirac (by simp)).smul_measure (by simp))
  have hint_Q_eq : ∀ φ : EuclideanSpace ℝ (Fin 1) → ℝ,
      ∫ y, φ y ∂Q = (1 / 2 : ℝ) * φ 0 + (1 / 2 : ℝ) * φ e₀ := fun φ ↦ by
    rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure (by simp))
        ((integrable_dirac (by simp)).smul_measure (by simp)),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      ENNReal.toReal_ofReal (by norm_num)]
    simp only [smul_eq_mul]
  let g₁ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ Real.exp (-Real.pi * ‖x‖ ^ 2)
  obtain ⟨hg₁_int, hg₁_cont, hg₁_sm⟩ := gaussian1D_fourier_smoothness_ce
  let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ 5 * g₁ x
  have hg_int : Integrable g volume := hg₁_int.const_mul 5
  have hg_cont : Continuous g := continuous_const.mul hg₁_cont
  have hsmooth_bd : fourierSmoothnessNormReal 4 g ≤ ENNReal.ofReal 2565 := by
    rw [fourierSmoothnessNormReal_def, fourierSmoothnessNorm_def] at hg₁_sm ⊢
    have hbdd : Filter.IsBoundedUnder (fun x1 x2 ↦ x1 ≤ x2) (ae volume)
        (fun ω : EuclideanSpace ℝ (Fin 1) ↦
          ENNReal.ofReal (‖𝓕 (fun x ↦ (g₁ x : ℂ)) ω‖ * (1 + (2 * Real.pi * ‖ω‖) ^ 4))) :=
      Filter.isBoundedUnder_of ⟨⊤, fun _ ↦ le_top⟩
    refine essSup_le_of_ae_le _ ?_
    filter_upwards [ae_le_essSup hbdd] with ω hω
    have hle₁ : ‖𝓕 (fun x ↦ (g₁ x : ℂ)) ω‖ * (1 + (2 * Real.pi * ‖ω‖) ^ 4) ≤ 513 :=
      (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp (le_trans hω hg₁_sm)
    have hF_eq : 𝓕 (fun x ↦ (g x : ℂ)) ω = (5 : ℂ) * 𝓕 (fun x ↦ (g₁ x : ℂ)) ω := by
      simp only [Real.fourier_eq, g, Complex.ofReal_mul, Complex.ofReal_ofNat]
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp only [Circle.smul_def, smul_eq_mul]
      ring
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hF_eq, norm_mul, Complex.norm_ofNat]
    nlinarith
  have hg_bd : ∀ x, 0 < g x ∧ g x ≤ 5 := fun x ↦
    ⟨mul_pos (by norm_num) (Real.exp_pos _), by
      have : g₁ x ≤ 1 := Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) (sq_nonneg _))
      dsimp [g]; linarith⟩
  have hexp_g_int : Integrable (fun x ↦ Real.exp (g x)) Q := hint_Q _
  let Z : ℝ := ∫ x, Real.exp (g x) ∂Q
  have hZ_eq : Z = (1 / 2 : ℝ) * Real.exp (g 0) + (1 / 2 : ℝ) * Real.exp (g e₀) :=
    hint_Q_eq (fun x ↦ Real.exp (g x))
  have hZ_pos : 0 < Z := by rw [hZ_eq]; positivity
  let P : Measure (EuclideanSpace ℝ (Fin 1)) := Q.tilted g
  have hP_prob : IsProbabilityMeasure P := isProbabilityMeasure_tilted hexp_g_int
  have hPQ_ac : P ≪ Q := tilted_absolutelyContinuous Q g
  have hP_supp : P ({0, e₀}ᶜ : Set (EuclideanSpace ℝ (Fin 1))) = 0 := hPQ_ac hQ_supp
  have hrn_ae : P.rnDeriv Q =ᵐ[Q] fun x ↦ ENNReal.ofReal (Real.exp (g x) / Z) :=
    rnDeriv_tilted_left_self hg_cont.measurable.aemeasurable
  let Ω : Set (EuclideanSpace ℝ (Fin 1)) :=
    {x ∈ ({0, e₀} : Set (EuclideanSpace ℝ (Fin 1))) | (P.rnDeriv Q x).toReal = Real.exp (g x) / Z}
  have hQ_compl : Q Ωᶜ = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_) (measure_union_null hQ_supp (ae_iff.mp hrn_ae))
    simp only [Ω, mem_compl_iff, mem_ofPred_eq, not_and] at hx
    by_cases hx2 : x ∈ ({0, e₀} : Set (EuclideanSpace ℝ (Fin 1)))
    · exact Or.inr fun heq ↦ hx hx2
        (by rw [heq, ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hZ_pos.le)])
    · exact Or.inl hx2
  have hΩ_sub_B : Ω ⊆ B := by
    rintro x ⟨rfl | rfl, _⟩
    · exact h0B
    · exact he₀B
  have hΩ_meas : MeasurableSet Ω :=
    (Set.Finite.measurableSet (by simp)).inter
      (measurableSet_eq_fun (Measure.measurable_rnDeriv P Q).ennreal_toReal
        ((Real.continuous_exp.comp hg_cont).measurable.div_const Z))
  have hsupp : HasBallSupport P Q Ω 1 :=
    { isProbability_left := hP_prob, isProbability_right := hQ_prob,
      subset_closedBall := hΩ_sub_B, measurableSet_domain := hΩ_meas,
      support_left := hPQ_ac hQ_compl, support_right := hQ_compl }
  have hllr_int : Integrable (MeasureTheory.llr P Q) P := by
    rw [integrable_tilted_iff hexp_g_int]
    refine (Integrable.of_bound
      ((Real.continuous_exp.comp hg_cont).mul (hg_cont.sub continuous_const)).aestronglyMeasurable
      (Real.exp 5 * (5 + |Real.log Z|)) (ae_of_all _ fun x ↦ ?_)).congr (by
        filter_upwards [log_rnDeriv_tilted_left_self hexp_g_int] with x hx
        change Real.exp (g x) * (g x - Real.log (∫ y, Real.exp (g y) ∂Q)) =
          Real.exp (g x) * Real.log ((Q.tilted g).rnDeriv Q x).toReal; rw [hx])
    change ‖Real.exp (g x) * (g x - Real.log Z)‖ ≤ Real.exp 5 * (5 + |Real.log Z|)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hgx : |g x| ≤ 5 := by rw [abs_of_pos (hg_bd x).1]; exact (hg_bd x).2
    exact mul_le_mul (Real.exp_le_exp.mpr (hg_bd x).2)
      ((abs_sub _ _).trans (add_le_add hgx le_rfl)) (abs_nonneg _) (Real.exp_pos _).le
  have hsmooth : HasSmoothLogRatio P Q Ω (Real.log Z) g 2565 :=
    { ac := hPQ_ac, integrable_llr := hllr_int, smooth_bound := hsmooth_bd,
      extends_logRatio := fun x hx ↦ by
        rw [hx.2, Real.log_div (Real.exp_pos _).ne' hZ_pos.ne', Real.log_exp]; ring }
  have hpos : ∀ᵐ y ∂Q, 0 < (P.rnDeriv Q y).toReal := by
    filter_upwards [ae_iff.mpr hQ_compl] with y hy
    rw [hy.2]; exact div_pos (Real.exp_pos _) hZ_pos
  let w : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ e₀
  let b : Fin 1 → ℝ := fun _ ↦ 0
  have hw : ∀ i, w i ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 := fun _ ↦ by
    rw [mem_sphere_zero_iff_norm]; exact he₀_norm
  have hb : ∀ i, |b i| ≤ 1 := fun _ ↦ by simp [b]
  let CΘ : ℝ := paramBoundConst 1 1 2565
  have hsph1 : sphereArea 1 = 2 := by
    rw [sphereArea_eq le_rfl, Nat.cast_one, Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow]
    field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']
  have hCΘ_eq : CΘ = 13 * (2 / Real.pi) * 2565 := by
    dsimp [CΘ]; rw [paramBoundConst_def, hsph1]
    field_simp [Real.pi_pos.ne']
    norm_num
  have hCΘ_ge1 : 1 ≤ CΘ := by
    have hpi : 2 / (4 : ℝ) < 2 / Real.pi :=
      div_lt_div_of_pos_left zero_lt_two Real.pi_pos Real.pi_lt_four
    rw [hCΘ_eq]; linarith
  have hCΘ_lt : CΘ < 33345 := by
    have hpi : 2 / Real.pi < 1 := (div_lt_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
    rw [hCΘ_eq]; linarith
  let Teff : ℝ := 2 * CΘ + 100
  have hTeff_pos : 0 < Teff := by linarith
  have hTeff_lt : Teff < 66800 := by dsimp [Teff]; linarith
  let r : ℝ := (24 * Teff)⁻¹
  have hr0 : 0 < r := inv_pos.mpr (by positivity)
  let L₁ : ℝ := lipZ 1 1 CΘ * gradBoundG 1 1 CΘ
  let Bbig : ℝ := max (2 * Teff) (max (1152 * Teff * r)
    (max (512 * Teff * L₁) (Teff * (varBoundNu 1 CΘ) ^ 2 / (r / 512) ^ 2)))
  obtain ⟨k, hk_big⟩ := exists_nat_gt Bbig
  have hk_pos : 1 ≤ k := by
    have h1 : 2 * Teff < (k : ℝ) := lt_of_le_of_lt (le_max_left _ _) hk_big
    by_contra hk0
    have hk_eq0 : k = 0 := by omega
    subst hk_eq0; simp at h1; linarith
  have hk_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  let α : ℝ := Teff / (k : ℝ)
  have hα0 : 0 < α := div_pos hTeff_pos hk_r
  have hα_le_half : α ≤ 1 / 2 := by
    have h1 : 2 * Teff < (k : ℝ) := lt_of_le_of_lt (le_max_left _ _) hk_big
    dsimp [α]; rw [div_le_iff₀ hk_r]; linarith
  have hα1 : α < 1 := by linarith
  have hstep_sum : (k : ℝ) * α * r * 3 ≤ 1 / 4 := by
    have hka : (k : ℝ) * α = Teff := mul_div_cancel₀ Teff hk_r.ne'
    rw [hka]; dsimp [r]
    field_simp [hTeff_pos.ne']
    norm_num
  have h1152_prod : 1152 * α * r ≤ 1 := by
    have h1152_lt : 1152 * Teff * r < (k : ℝ) :=
      lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hk_big
    rw [← div_lt_one hk_r] at h1152_lt
    calc 1152 * α * r = 1152 * Teff * r / (k : ℝ) := by dsimp [α]; ring
      _ ≤ 1 := h1152_lt.le
  have hrf0 : (randomFeature w b 0).ofLp 0 = 0 := by simp [w, b]
  have hrf1 : (randomFeature w b e₀).ofLp 0 = 1 := by
    have hin : inner ℝ e₀ e₀ = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, he₀_norm, one_pow]
    rw [randomFeature_apply]
    dsimp only [w, b]
    rw [hin, add_zero, Real.relu_of_nonneg zero_le_one]
  have he2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
  have hP_e₀_lt : (∫ x, (randomFeature w b x).ofLp 0 ∂P) < 1 / 10 := by
    rw [MeasureTheory.integral_tilted, hint_Q_eq]
    simp only [smul_eq_mul, hrf0, mul_zero, hrf1, mul_one, zero_add]
    have hg0 : g 0 = 5 := by simp [g, g₁]
    have hge₀ : g e₀ = 5 * Real.exp (-Real.pi) := by simp [g, g₁, he₀_norm]
    have hexp_pi : 8 < Real.exp Real.pi := by
      have he3 : (8 : ℝ) < Real.exp 3 := by
        calc (8 : ℝ) = 2 ^ 3 := by norm_num
          _ < Real.exp 1 ^ 3 := pow_lt_pow_left₀ he2 zero_le_two (by norm_num)
          _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
      exact he3.trans (Real.exp_lt_exp.mpr Real.pi_gt_three)
    have hinv_pi : 8 * (Real.exp Real.pi)⁻¹ < 1 := by
      calc 8 * (Real.exp Real.pi)⁻¹
          < Real.exp Real.pi * (Real.exp Real.pi)⁻¹ :=
            mul_lt_mul_of_pos_right hexp_pi (inv_pos.mpr (Real.exp_pos _))
        _ = 1 := mul_inv_cancel₀ (Real.exp_pos _).ne'
    have hge₀_lt : g e₀ < 1 := by rw [hge₀, Real.exp_neg]; linarith
    have hexp_ge₀_lt : Real.exp (g e₀) < 3 :=
      (Real.exp_lt_exp.mpr hge₀_lt).trans (by linarith [Real.exp_one_lt_d9])
    have hexp_5_gt : 32 < Real.exp 5 := by
      calc (32 : ℝ) = 2 ^ 5 := by norm_num
        _ < Real.exp 1 ^ 5 := pow_lt_pow_left₀ he2 zero_le_two (by norm_num)
        _ = Real.exp 5 := by rw [← Real.exp_nat_mul]; norm_num
    change (1 / 2 : ℝ) * (Real.exp (g e₀) / Z) < 1 / 10
    rw [hZ_eq, hg0]
    have hden_pos : 0 < (1 / 2 : ℝ) * Real.exp 5 + (1 / 2 : ℝ) * Real.exp (g e₀) := by positivity
    rw [mul_div_assoc', div_lt_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 10)]
    nlinarith [Real.exp_pos (g e₀)]
  let μ := trajMeasure P Q
  have hμ_prob : IsProbabilityMeasure μ := by dsimp [μ]; rw [trajMeasure_def]; infer_instance
  have hθ₀_box : (0 : EuclideanSpace ℝ (Fin 1)) ∈ paramBox 1 CΘ := by
    rw [mem_paramBox_iff]; intro _; simp only [PiLp.zero_apply, abs_zero]; positivity
  have hz₀_int : (1 : ℝ) ∈ zInterval 1 CΘ := by
    rw [zInterval_def, mem_Icc]
    exact ⟨Real.exp_le_one_iff.mpr (by linarith), Real.one_le_exp (by linarith)⟩
  have hdiam_nn : 0 ≤ diamZ 1 CΘ := by rw [diamZ_def]; positivity
  have hdrift_step : ∀ i < k,
      α * r / 64 ≤ ∫ ζ, (zStar Q w b (algIter CΘ α r w b 0 1 ζ i).1 -
        zStar Q w b (algIter CΘ α r w b 0 1 ζ (i + 1)).1) ∂μ := fun i hik ↦
    zError_counterexample_drift_step hsupp hCΘ_ge1 hα0 hα_le_half hr0 hk_pos hstep_sum h1152_prod
      rfl rfl he₀_norm hw hb hP_supp hQ_supp hint_Q hint_Q_eq hP_e₀_lt hik
  have hstep_noise_zero : ∀ i : ℕ,
      ∫ ζ, (Real.exp (rfNet w b (algIter CΘ α r w b 0 1 ζ i).1 (ζ i).2) -
        zStar Q w b (algIter CΘ α r w b 0 1 ζ i).1) ∂μ = 0 := fun i ↦
    zError_counterexample_step_noise_zero hsupp (by linarith) hdiam_nn hα0.le hα1.le hw hb
      hθ₀_box hz₀_int i
  have hz0_eq : zStar Q w b 0 = 1 := by
    rw [zStar_def, hint_Q_eq]
    have h0 : rfNet w b (0 : EuclideanSpace ℝ (Fin 1)) 0 = 0 := by simp [rfNet_eq_sum]
    have h1 : rfNet w b (0 : EuclideanSpace ℝ (Fin 1)) e₀ = 0 := by simp [rfNet_eq_sum]
    rw [h0, h1, Real.exp_zero]; norm_num
  have hzk_int : ∀ m : ℕ, Integrable (fun ζ ↦ (algIter CΘ α r w b 0 1 ζ m).2 -
      zStar Q w b (algIter CΘ α r w b 0 1 ζ m).1) μ := by
    intro m
    have hmeas : Measurable (fun ζ ↦ (algIter CΘ α r w b 0 1 ζ m).2 -
        zStar Q w b (algIter CΘ α r w b 0 1 ζ m).1) :=
      (measurable_algIter CΘ α r w b 0 1 m).snd.sub
        ((continuous_zStar hsupp zero_le_one hw hb).measurable.comp
          (measurable_algIter CΘ α r w b 0 1 m).fst)
    refine Integrable.of_bound hmeas.aestronglyMeasurable (diamZ 1 CΘ) ?_
    filter_upwards [ae_traj_mem_closedBall hsupp] with ζ hζ
    have hinv := algIter_mem_invariantSet (r := r) le_rfl zero_le_one (by linarith)
      hα0.le hα1.le hw hb hθ₀_box hz₀_int hζ m
    rw [Real.norm_eq_abs]
    exact zInterval_diam_le hinv.2
      (zStar_mem_zInterval hsupp le_rfl zero_le_one (by linarith) hw hb hinv.1)
  have hstep_noise_int : ∀ m : ℕ, Integrable (fun ζ ↦
      Real.exp (rfNet w b (algIter CΘ α r w b 0 1 ζ m).1 (ζ m).2) -
        zStar Q w b (algIter CΘ α r w b 0 1 ζ m).1) μ := by
    intro m
    have hmeas : Measurable (fun ζ ↦
        Real.exp (rfNet w b (algIter CΘ α r w b 0 1 ζ m).1 (ζ m).2) -
          zStar Q w b (algIter CΘ α r w b 0 1 ζ m).1) := by
      refine (Real.measurable_exp.comp ?_).sub
        ((continuous_zStar hsupp zero_le_one hw hb).measurable.comp
          (measurable_algIter CΘ α r w b 0 1 m).fst)
      simp_rw [rfNet_def]
      exact continuous_inner.measurable.comp
        (((continuous_randomFeature w b).measurable.comp
          (measurable_pi_apply m).snd).prodMk (measurable_algIter CΘ α r w b 0 1 m).fst)
    refine Integrable.of_bound hmeas.aestronglyMeasurable (diamZ 1 CΘ) ?_
    filter_upwards [ae_traj_mem_closedBall hsupp] with ζ hζ
    have hinv := algIter_mem_invariantSet (r := r) le_rfl zero_le_one (by linarith)
      hα0.le hα1.le hw hb hθ₀_box hz₀_int hζ m
    rw [Real.norm_eq_abs]
    exact zInterval_diam_le
      (exp_rfNet_mem_zInterval le_rfl zero_le_one (by linarith) hw hb (hζ m).2 hinv.1)
      (zStar_mem_zInterval hsupp le_rfl zero_le_one (by linarith) hw hb hinv.1)
  have hdrift_int : ∀ m : ℕ, Integrable (fun ζ ↦
      zStar Q w b (algIter CΘ α r w b 0 1 ζ m).1 -
        zStar Q w b (algIter CΘ α r w b 0 1 ζ (m + 1)).1) μ := by
    intro m
    have hmeas : Measurable (fun ζ ↦
        zStar Q w b (algIter CΘ α r w b 0 1 ζ m).1 -
          zStar Q w b (algIter CΘ α r w b 0 1 ζ (m + 1)).1) :=
      ((continuous_zStar hsupp zero_le_one hw hb).measurable.comp
        (measurable_algIter CΘ α r w b 0 1 m).fst).sub
        ((continuous_zStar hsupp zero_le_one hw hb).measurable.comp
          (measurable_algIter CΘ α r w b 0 1 (m + 1)).fst)
    refine Integrable.of_bound hmeas.aestronglyMeasurable (diamZ 1 CΘ) ?_
    filter_upwards [ae_traj_mem_closedBall hsupp] with ζ hζ
    have hinv0 := algIter_mem_invariantSet (r := r) le_rfl zero_le_one (by linarith)
      hα0.le hα1.le hw hb hθ₀_box hz₀_int hζ m
    have hinv1 := algIter_mem_invariantSet (r := r) le_rfl zero_le_one (by linarith)
      hα0.le hα1.le hw hb hθ₀_box hz₀_int hζ (m + 1)
    rw [Real.norm_eq_abs]
    exact zInterval_diam_le
      (zStar_mem_zInterval hsupp le_rfl zero_le_one (by linarith) hw hb hinv0.1)
      (zStar_mem_zInterval hsupp le_rfl zero_le_one (by linarith) hw hb hinv1.1)
  have hzerr_lb : ∀ m ≤ k, (1 - (1 - α) ^ m) * r / 64 ≤
      ∫ ζ, ((algIter CΘ α r w b 0 1 ζ m).2 -
        zStar Q w b (algIter CΘ α r w b 0 1 ζ m).1) ∂μ := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [pow_zero, sub_self, zero_mul, zero_div, algIter_zero, hz0_eq, integral_zero]
      exact le_rfl
    | succ m ih =>
      intro hmk
      have hmk_lt : m < k := hmk
      have h1 := ih hmk_lt.le
      have hfun : (fun ζ ↦ (algIter CΘ α r w b 0 1 ζ (m + 1)).2 -
            zStar Q w b (algIter CΘ α r w b 0 1 ζ (m + 1)).1) =
          fun ζ ↦ (1 - α) * ((algIter CΘ α r w b 0 1 ζ m).2 -
              zStar Q w b (algIter CΘ α r w b 0 1 ζ m).1) +
            α * (Real.exp (rfNet w b (algIter CΘ α r w b 0 1 ζ m).1 (ζ m).2) -
              zStar Q w b (algIter CΘ α r w b 0 1 ζ m).1) +
            (zStar Q w b (algIter CΘ α r w b 0 1 ζ m).1 -
              zStar Q w b (algIter CΘ α r w b 0 1 ζ (m + 1)).1) := by
        ext ζ; simp only [algIter_succ, algStepZ_def]; ring
      have hint1 : Integrable (fun ζ ↦ (1 - α) * ((algIter CΘ α r w b 0 1 ζ m).2 -
            zStar Q w b (algIter CΘ α r w b 0 1 ζ m).1)) μ := (hzk_int m).const_mul (1 - α)
      have hint2 : Integrable (fun ζ ↦ α *
            (Real.exp (rfNet w b (algIter CΘ α r w b 0 1 ζ m).1 (ζ m).2) -
              zStar Q w b (algIter CΘ α r w b 0 1 ζ m).1)) μ :=
        (hstep_noise_int m).const_mul α
      have hint12 : Integrable (fun ζ ↦ (1 - α) * ((algIter CΘ α r w b 0 1 ζ m).2 -
              zStar Q w b (algIter CΘ α r w b 0 1 ζ m).1) +
            α * (Real.exp (rfNet w b (algIter CΘ α r w b 0 1 ζ m).1 (ζ m).2) -
              zStar Q w b (algIter CΘ α r w b 0 1 ζ m).1)) μ :=
        hint1.add hint2
      have heq_int : ∫ ζ, ((algIter CΘ α r w b 0 1 ζ (m + 1)).2 -
            zStar Q w b (algIter CΘ α r w b 0 1 ζ (m + 1)).1) ∂μ =
          (1 - α) * ∫ ζ, ((algIter CΘ α r w b 0 1 ζ m).2 -
              zStar Q w b (algIter CΘ α r w b 0 1 ζ m).1) ∂μ +
            ∫ ζ, (zStar Q w b (algIter CΘ α r w b 0 1 ζ m).1 -
              zStar Q w b (algIter CΘ α r w b 0 1 ζ (m + 1)).1) ∂μ := by
        rw [hfun,
          integral_add (f := fun ζ ↦ (1 - α) * ((algIter CΘ α r w b 0 1 ζ m).2 -
              zStar Q w b (algIter CΘ α r w b 0 1 ζ m).1) +
            α * (Real.exp (rfNet w b (algIter CΘ α r w b 0 1 ζ m).1 (ζ m).2) -
              zStar Q w b (algIter CΘ α r w b 0 1 ζ m).1))
            (g := fun ζ ↦ zStar Q w b (algIter CΘ α r w b 0 1 ζ m).1 -
              zStar Q w b (algIter CΘ α r w b 0 1 ζ (m + 1)).1) hint12 (hdrift_int m),
          integral_add (f := fun ζ ↦ (1 - α) * ((algIter CΘ α r w b 0 1 ζ m).2 -
              zStar Q w b (algIter CΘ α r w b 0 1 ζ m).1))
            (g := fun ζ ↦ α * (Real.exp (rfNet w b (algIter CΘ α r w b 0 1 ζ m).1 (ζ m).2) -
              zStar Q w b (algIter CΘ α r w b 0 1 ζ m).1)) hint1 hint2,
          integral_const_mul, integral_const_mul, hstep_noise_zero m, mul_zero, add_zero]
      have hrec : (1 - α) * ((1 - (1 - α) ^ m) * r / 64) + α * r / 64 ≤
          (1 - α) * ∫ ζ, ((algIter CΘ α r w b 0 1 ζ m).2 -
              zStar Q w b (algIter CΘ α r w b 0 1 ζ m).1) ∂μ +
            ∫ ζ, (zStar Q w b (algIter CΘ α r w b 0 1 ζ m).1 -
              zStar Q w b (algIter CΘ α r w b 0 1 ζ (m + 1)).1) ∂μ :=
        add_le_add (mul_le_mul_of_nonneg_left h1 (by linarith)) (hdrift_step m hmk_lt)
      have hpow_alg : (1 - (1 - α) ^ (m + 1)) * r / 64 =
          (1 - α) * ((1 - (1 - α) ^ m) * r / 64) + α * r / 64 := by
        rw [pow_succ']; ring
      exact hpow_alg.le.trans (hrec.trans_eq heq_int.symm)
  have hexp_pow_le : (1 - α) ^ k ≤ Real.exp (-Teff) := by
    have h1 := Real.add_one_le_exp (-α)
    calc (1 - α) ^ k ≤ (Real.exp (-α)) ^ k :=
        pow_le_pow_left₀ (by linarith) (by linarith) k
      _ = Real.exp ((k : ℕ) * (-α)) := (Real.exp_nat_mul (-α) k).symm
      _ = Real.exp (-Teff) := by
        congr 1; dsimp [α]; field_simp [hk_r.ne']
  have h2pow_100 : (2 : ℝ) ^ 100 < Real.exp 100 := by
    calc (2 : ℝ) ^ 100 < (Real.exp 1) ^ 100 := pow_lt_pow_left₀ he2 zero_le_two (by norm_num)
      _ = Real.exp 100 := by rw [← Real.exp_nat_mul]; norm_num
  have hexp_neg100_lt : Real.exp (-100) < r / 512 := by
    have h512_lt : 512 * (24 * Teff) < (2 : ℝ) ^ 100 := by
      have h1 : 512 * (24 * Teff) < (2 : ℝ) ^ 30 := by
        have h230 : (2 : ℝ) ^ 30 = 1073741824 := by norm_num
        linarith
      have h2 : (2 : ℝ) ^ 30 ≤ (2 : ℝ) ^ 100 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      linarith
    have hinv1 : Real.exp (-100) < ((2 : ℝ) ^ 100)⁻¹ := by
      rw [Real.exp_neg, inv_lt_inv₀ (Real.exp_pos _) (by positivity)]
      exact h2pow_100
    have hinv2 : ((2 : ℝ) ^ 100)⁻¹ < r / 512 := by
      dsimp [r]
      rw [div_eq_mul_inv, ← mul_inv, mul_comm, inv_lt_inv₀ (by positivity) (by positivity)]
      exact h512_lt
    exact hinv1.trans hinv2
  have hpow_lt_half : (1 - α) ^ k < 1 / 2 := by
    have hexp_100 : Real.exp (-Teff) ≤ Real.exp (-100) :=
      Real.exp_le_exp.mpr (by dsimp [Teff]; linarith)
    have hr_lt_half : r / 512 < 1 / 2 := by
      have hden : 1 < 24 * Teff := by linarith
      have hr1 : r < 1 := by dsimp [r]; exact inv_lt_one_of_one_lt₀ hden
      linarith
    linarith [hexp_pow_le, hexp_100, hexp_neg100_lt, hr_lt_half]
  have hrhs_gt : r / 128 < ∫ ζ, |(algIter CΘ α r w b 0 1 ζ k).2 -
      zStar Q w b (algIter CΘ α r w b 0 1 ζ k).1| ∂μ := by
    have h128 : r / 128 < (1 - (1 - α) ^ k) * r / 64 := by nlinarith [hr0, hpow_lt_half]
    have habs_int := (le_abs_self _).trans (abs_integral_le_integral_abs
      (f := fun ζ ↦ (algIter CΘ α r w b 0 1 ζ k).2 -
        zStar Q w b (algIter CΘ α r w b 0 1 ζ k).1) (μ := μ))
    exact h128.trans_le ((hzerr_lb k le_rfl).trans habs_int)
  have hterm1_lt : (1 - α) ^ k * diamZ 1 CΘ < r / 512 := by
    have hdiam_le : diamZ 1 CΘ ≤ Real.exp (2 * CΘ) := by
      rw [diamZ_def]
      have hpos_e : 0 < Real.exp (-2 * 1 * CΘ) := Real.exp_pos _
      linarith [show Real.exp (2 * 1 * CΘ) = Real.exp (2 * CΘ) by ring_nf]
    calc (1 - α) ^ k * diamZ 1 CΘ
        ≤ Real.exp (-Teff) * Real.exp (2 * CΘ) :=
          mul_le_mul hexp_pow_le hdiam_le hdiam_nn (Real.exp_pos _).le
      _ = Real.exp (-100) := by
          rw [← Real.exp_add]; congr 1; dsimp [Teff]; ring
      _ < r / 512 := hexp_neg100_lt
  have hterm2_lt : α * r * lipZ 1 1 CΘ * gradBoundG 1 1 CΘ < r / 512 := by
    have h512_lt : 512 * Teff * L₁ < (k : ℝ) :=
      lt_of_le_of_lt ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hk_big
    have hfrac : Teff * L₁ / (k : ℝ) < 1 / 512 := by
      rw [div_lt_iff₀ hk_r]; linarith
    have heq : α * r * lipZ 1 1 CΘ * gradBoundG 1 1 CΘ = (Teff * L₁ / (k : ℝ)) * r := by
      dsimp [α, L₁]; ring
    rw [heq, show r / 512 = (1 / 512) * r by ring]
    exact mul_lt_mul_of_pos_right hfrac hr0
  have hterm3_lt : Real.sqrt α * varBoundNu 1 CΘ < r / 512 := by
    have hnu_lt : Teff * (varBoundNu 1 CΘ) ^ 2 / (r / 512) ^ 2 < (k : ℝ) :=
      lt_of_le_of_lt ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hk_big
    have h1 : Teff * (varBoundNu 1 CΘ) ^ 2 < (k : ℝ) * (r / 512) ^ 2 :=
      (div_lt_iff₀ (by positivity : 0 < (r / 512) ^ 2)).mp hnu_lt
    have hsq : (Real.sqrt α * varBoundNu 1 CΘ) ^ 2 < (r / 512) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hα0.le]
      dsimp [α]
      rw [div_mul_eq_mul_div, div_lt_iff₀ hk_r]
      exact h1.trans_eq (mul_comm _ _)
    have hnu_nn : 0 ≤ Real.sqrt α * varBoundNu 1 CΘ := by
      rw [varBoundNu_def]; positivity
    exact sq_lt_sq_pos hnu_nn (by positivity) hsq
  refine ⟨P, Q, Ω, 1, Real.log Z, g, 2565, CΘ, α, r, 1, k, w, b, 0, 1,
    le_rfl, zero_lt_one, by norm_num, by linarith, rfl, hα0, hα1, hr0, hsupp, hsmooth, hpos,
    hg_int, hg_cont, hw, hb, hθ₀_box, hz₀_int, ?_⟩
  dsimp only [μ] at hrhs_gt
  linarith only [hr0, hrhs_gt, hterm1_lt, hterm2_lt, hterm3_lt]

end

end Papers.arxiv_2510_05386
