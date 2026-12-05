module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ye Feng, Jianfeng Lu, "Solution Theory of
   Hamilton-Jacobi-Bellman Equations in Spectral Barron Spaces", arXiv:2503.18656,
   https://arxiv.org/abs/2503.18656. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_18656.SpectralBarron
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Spectral Barron Algebra, Differential Operators, Resolvent, and Matrix Norms

This module formalizes Propositions 3.3 and 3.4, the vector/matrix spectral Barron conventions
(Section 2, Notation 2), and Lemmas 3.5 and 3.6 (`lmm:constant_c_R1`, `lmm:constant_c_R2`) of
Ye Feng and Jianfeng Lu,
*Solution Theory of Hamilton-Jacobi-Bellman Equations in Spectral Barron Spaces*
(`arXiv:2503.18656`).

## Main declarations

* `Papers.arxiv_2503_18656.BarronSpace.mul`, `norm_mul_le`, `eval_mul`,
  `partialDerivCLM`, `norm_partialDerivCLM_le`: Proposition 3.3 (`prop:barron_alg`).
* `Papers.arxiv_2503_18656.BarronSpace.resolventCLM`, `resolventOneCLM`, `resolventTwoCLM`,
  `norm_resolventCLM_le`, `norm_resolventOneCLM_le`, `norm_resolventTwoCLM_le`:
  Proposition 3.4 (`prop:bdd_gamma_delta`).
* `Papers.arxiv_2503_18656.vecNorm`, `matNorm`, `vecEval`, `matEval`, `matVecMul`:
  Section 2, Notation 2.
* `Papers.arxiv_2503_18656.quadFormBarron`, `lmm_constant_c_R1`: Lemma 3.5.
* `Papers.arxiv_2503_18656.policyUpdateBarron`, `lmm_constant_c_R2`: Lemma 3.6.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_18656

open MeasureTheory Filter Topology Real Complex
open scoped ENNReal NNReal RealInnerProductSpace BigOperators

namespace BarronSpace

variable {d : ℕ} {s : ℝ}

/-! ### Algebra and Differentiation Properties (Proposition 3.3) -/

/-- Auxiliary measure-preserving shear `(η, ξ) ↦ (η - ξ, ξ)` on `ℝᵈ × ℝᵈ`. -/
private def shearEquiv (d : ℕ) : Euc d × Euc d ≃ᵐ Euc d × Euc d where
  toFun p := (p.1 - p.2, p.2)
  invFun p := (p.1 + p.2, p.2)
  left_inv := fun ⟨_, _⟩ ↦ by simp
  right_inv := fun ⟨_, _⟩ ↦ by simp
  measurable_toFun := (measurable_fst.sub measurable_snd).prodMk measurable_snd
  measurable_invFun := (measurable_fst.add measurable_snd).prodMk measurable_snd

private theorem measurePreserving_shearEquiv (d : ℕ) :
    MeasurePreserving (shearEquiv d)
      ((volume : Measure (Euc d)).prod volume) (volume.prod volume) := by
  refine ⟨(shearEquiv d).measurable, ?_⟩
  refine Measure.ext fun A hA ↦ ?_
  rw [Measure.map_apply (shearEquiv d).measurable hA,
    Measure.prod_apply_symm ((shearEquiv d).measurable hA), Measure.prod_apply_symm hA]
  refine lintegral_congr fun y ↦ ?_
  have hslice : (fun x ↦ (x, y)) ⁻¹' (shearEquiv d ⁻¹' A) =
      (fun x ↦ x - y) ⁻¹' ((fun x ↦ (x, y)) ⁻¹' A) := rfl
  rw [hslice]
  exact (measurePreserving_sub_right (volume : Measure (Euc d)) y).measure_preimage
    (hA.preimage (measurable_id.prodMk measurable_const)).nullMeasurableSet

/-- Subtraction `(η, ξ) ↦ η - ξ` is quasi-measure-preserving from `volume × volume` to `volume`. -/
private theorem quasiMeasurePreserving_sub (d : ℕ) :
    QuasiMeasurePreserving (fun p : Euc d × Euc d ↦ p.1 - p.2)
      ((volume : Measure (Euc d)).prod volume) volume := by
  have hsubm : Measurable (fun p : Euc d × Euc d ↦ p.1 - p.2) := measurable_fst.sub measurable_snd
  refine ⟨hsubm.aemeasurable, Measure.AbsolutelyContinuous.mk fun A hA hvol ↦ ?_⟩
  rw [Measure.map_apply hsubm hA, Measure.prod_apply (hsubm hA)]
  have hzero : (fun x : Euc d ↦ (volume : Measure (Euc d))
      (Prod.mk x ⁻¹' ((fun p : Euc d × Euc d ↦ p.1 - p.2) ⁻¹' A))) = fun _ ↦ 0 := by
    ext x
    have hpre : Prod.mk x ⁻¹' ((fun p : Euc d × Euc d ↦ p.1 - p.2) ⁻¹' A) =
        (fun y : Euc d ↦ x - y) ⁻¹' A := rfl
    rw [hpre, (Measure.measurePreserving_sub_left (volume : Measure (Euc d)) x).measure_preimage
      hA.nullMeasurableSet, hvol]
  rw [hzero, lintegral_zero]

/-- Auxiliary `L¹` integrability of the product weight kernel for convolution. -/
private theorem integrable_weight_conv_dom (u v : BarronSpace d s) :
    Integrable (fun p : Euc d × Euc d ↦
      (‖v.hat (p.1 - p.2)‖ * barronWeight s (p.1 - p.2)) * (‖u.hat p.2‖ * barronWeight s p.2))
      (volume.prod volume) := by
  have hprod : Integrable (fun p : Euc d × Euc d ↦
      (‖v.hat p.1‖ * barronWeight s p.1) * (‖u.hat p.2‖ * barronWeight s p.2))
      (volume.prod volume) := by
    have hv := integrable_norm_hat_mul_weight v
    have hu := integrable_norm_hat_mul_weight u
    simp only [← barronWeight_def] at hv hu
    exact hv.mul_prod hu
  exact ((measurePreserving_shearEquiv d).integrable_comp_emb
    (shearEquiv d).measurableEmbedding).mpr hprod

/-- Auxiliary integrable bound for the convolution of Fourier transforms. -/
private theorem integrable_hat_conv_prod (hs : 0 ≤ s) (u v : BarronSpace d s) :
    Integrable (fun p : Euc d × Euc d ↦
      ((barronWeight s p.1 : ℝ) : ℂ) * (u.hat p.2 * v.hat (p.1 - p.2)))
      (volume.prod volume) := by
  have hdom := integrable_weight_conv_dom u v
  have hmeas : AEStronglyMeasurable
      (fun p : Euc d × Euc d ↦ ((barronWeight s p.1 : ℝ) : ℂ) * (u.hat p.2 * v.hat (p.1 - p.2)))
      (volume.prod volume) := by
    have h1 : AEStronglyMeasurable (fun p : Euc d × Euc d ↦ ((barronWeight s p.1 : ℝ) : ℂ))
        (volume.prod volume) :=
      ((Complex.continuous_ofReal.comp
        (continuous_barronWeight s)).comp continuous_fst).aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun p : Euc d × Euc d ↦ u.hat p.2) (volume.prod volume) :=
      (aestronglyMeasurable_hat u).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    have h3 : AEStronglyMeasurable (fun p : Euc d × Euc d ↦ v.hat (p.1 - p.2))
        (volume.prod volume) := by
      have hv1 : AEStronglyMeasurable (fun p : Euc d × Euc d ↦ v.hat p.1) (volume.prod volume) :=
        (aestronglyMeasurable_hat v).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
      exact hv1.comp_quasiMeasurePreserving
        (measurePreserving_shearEquiv d).quasiMeasurePreserving
    exact h1.mul (h2.mul h3)
  refine hdom.mono' hmeas (.of_forall fun p ↦ ?_)
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (barronWeight_nonneg s p.1)]
  have hw : barronWeight s p.1 ≤ barronWeight s p.2 * barronWeight s (p.1 - p.2) := by
    simpa [add_sub_cancel] using barronWeight_add_le_mul hs p.2 (p.1 - p.2)
  calc barronWeight s p.1 * (‖u.hat p.2‖ * ‖v.hat (p.1 - p.2)‖)
      ≤ (barronWeight s p.2 * barronWeight s (p.1 - p.2)) * (‖u.hat p.2‖ * ‖v.hat (p.1 - p.2)‖) :=
        mul_le_mul_of_nonneg_right hw (by positivity)
    _ = (‖v.hat (p.1 - p.2)‖ * barronWeight s (p.1 - p.2)) *
          (‖u.hat p.2‖ * barronWeight s p.2) := by ring

private theorem integrable_hat_conv (hs : 0 ≤ s) (u v : BarronSpace d s) :
    Integrable (fun η : Euc d ↦
      ((barronWeight s η : ℝ) : ℂ) * ∫ ξ : Euc d, u.hat ξ * v.hat (η - ξ)) := by
  have hint := (integrable_hat_conv_prod hs u v).integral_prod_left
  refine hint.congr (.of_forall fun η ↦ ?_)
  dsimp only
  rw [integral_const_mul]

private theorem hermitian_hat_conv (u v : BarronSpace d s) :
    ∀ᵐ η ∂(volume : Measure (Euc d)),
      (∫ ξ : Euc d, u.hat ξ * v.hat (-η - ξ)) =
        starRingEnd ℂ (∫ ξ : Euc d, u.hat ξ * v.hat (η - ξ)) := by
  have hu := u.hat_neg_ae
  have hv_prod : ∀ᵐ p : Euc d × Euc d ∂(volume.prod volume),
      v.hat (-(p.1 - p.2)) = starRingEnd ℂ (v.hat (p.1 - p.2)) :=
    (quasiMeasurePreserving_sub d).ae v.hat_neg_ae
  have hv_curry := Measure.ae_ae_of_ae_prod hv_prod
  filter_upwards [hv_curry] with η hη
  rw [← integral_conj,
    ← integral_neg_eq_self (fun ξ : Euc d ↦ u.hat ξ * v.hat (-η - ξ)) volume]
  refine integral_congr_ae ?_
  filter_upwards [hu, hη] with ξ hξu hξv
  rw [map_mul, hξu, ← hξv]
  congr 2
  abel

/-- **Proposition 3.3 (1)** (`prop:barron_alg`): pointwise product on `𝓑ˢ(ℝᵈ)` (`s ≥ 0`), defined
by convolution of Fourier transforms. -/
def mul (hs : 0 ≤ s) (u v : BarronSpace d s) : BarronSpace d s :=
  ofHat (s := s)
    (fun η : Euc d ↦ ∫ ξ : Euc d, u.hat ξ * v.hat (η - ξ))
    (integrable_hat_conv hs u v)
    (hermitian_hat_conv u v)

/-- Fourier transform of `u.mul hs v` is the convolution `u.hat * v.hat` a.e. -/
theorem hat_mul_ae (hs : 0 ≤ s) (u v : BarronSpace d s) :
    (u.mul hs v).hat =ᵐ[volume] fun η : Euc d ↦ ∫ ξ : Euc d, u.hat ξ * v.hat (η - ξ) :=
  hat_ofHat_ae _ (integrable_hat_conv hs u v) (hermitian_hat_conv u v)

/-- **Proposition 3.3 (1)** (`prop:barron_alg`): Banach-algebra norm bound
`‖f g‖_{𝓑ˢ(ℝᵈ)} ≤ ‖f‖_{𝓑ˢ(ℝᵈ)} ‖g‖_{𝓑ˢ(ℝᵈ)}` for `s ≥ 0`. -/
theorem norm_mul_le (hs : 0 ≤ s) (u v : BarronSpace d s) :
    ‖u.mul hs v‖ ≤ ‖u‖ * ‖v‖ := by
  rw [mul, norm_ofHat]
  have hdom := integrable_weight_conv_dom u v
  have hdom_slice := hdom.prod_right_ae
  calc ∫ η : Euc d, ‖∫ ξ : Euc d, u.hat ξ * v.hat (η - ξ)‖ * (1 + ‖η‖) ^ s
      ≤ ∫ η : Euc d, ∫ ξ : Euc d,
          (‖v.hat (η - ξ)‖ * barronWeight s (η - ξ)) * (‖u.hat ξ‖ * barronWeight s ξ) := by
        refine integral_mono_ae ?_ hdom.integral_prod_left ?_
        · have h := (integrable_hat_conv hs u v).norm
          refine h.congr (.of_forall fun η ↦ ?_)
          dsimp only
          rw [norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (barronWeight_nonneg s η), mul_comm, barronWeight_def]
        · filter_upwards [hdom_slice] with η hη
          calc ‖∫ ξ : Euc d, u.hat ξ * v.hat (η - ξ)‖ * (1 + ‖η‖) ^ s
              ≤ (∫ ξ : Euc d, ‖u.hat ξ * v.hat (η - ξ)‖) * barronWeight s η := by
                rw [barronWeight_def]
                exact mul_le_mul_of_nonneg_right (norm_integral_le_integral_norm _)
                  (Real.rpow_nonneg (by positivity) s)
            _ = ∫ ξ : Euc d, ‖u.hat ξ * v.hat (η - ξ)‖ * barronWeight s η :=
                (integral_mul_const _ _).symm
            _ ≤ ∫ ξ : Euc d, (‖v.hat (η - ξ)‖ * barronWeight s (η - ξ)) *
                  (‖u.hat ξ‖ * barronWeight s ξ) := by
                refine integral_mono_of_nonneg
                  (.of_forall fun _ ↦ mul_nonneg (norm_nonneg _) (barronWeight_nonneg s η)) hη
                  (.of_forall fun ξ ↦ ?_)
                dsimp only
                rw [norm_mul]
                have hw : barronWeight s η ≤ barronWeight s ξ * barronWeight s (η - ξ) := by
                  simpa [add_sub_cancel] using barronWeight_add_le_mul hs ξ (η - ξ)
                calc ‖u.hat ξ‖ * ‖v.hat (η - ξ)‖ * barronWeight s η
                    ≤ ‖u.hat ξ‖ * ‖v.hat (η - ξ)‖ *
                        (barronWeight s ξ * barronWeight s (η - ξ)) :=
                      mul_le_mul_of_nonneg_left hw (by positivity)
                  _ = (‖v.hat (η - ξ)‖ * barronWeight s (η - ξ)) *
                        (‖u.hat ξ‖ * barronWeight s ξ) := by ring
    _ = ∫ ξ : Euc d, ∫ η : Euc d,
          (‖v.hat (η - ξ)‖ * barronWeight s (η - ξ)) * (‖u.hat ξ‖ * barronWeight s ξ) :=
        integral_integral_swap hdom
    _ = ∫ ξ : Euc d, ‖v‖ * (‖u.hat ξ‖ * barronWeight s ξ) := by
        refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
        dsimp only
        rw [integral_mul_const,
          integral_sub_right_eq_self (μ := (volume : Measure (Euc d)))
            (fun η : Euc d ↦ ‖v.hat η‖ * barronWeight s η) ξ]
        congr 1
        rw [norm_eq_integral]
        simp only [barronWeight_def]
    _ = ‖u‖ * ‖v‖ := by
        rw [integral_const_mul]
        simp only [barronWeight_def, ← norm_eq_integral]
        ring

/-- Pointwise evaluation of `u.mul hs v` is the pointwise product `u.eval x * v.eval x`. -/
theorem eval_mul (hs : 0 ≤ s) (u v : BarronSpace d s) (x : Euc d) :
    (u.mul hs v).eval x = u.eval x * v.eval x := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, ofReal_eval hs, ofReal_eval hs, ofReal_eval hs]
  have hint_prod : Integrable (fun p : Euc d × Euc d ↦
      Complex.exp (Complex.I * (⟪x, p.1⟫ : ℂ)) * (u.hat p.2 * v.hat (p.1 - p.2)))
      (volume.prod volume) := by
    have hdom := integrable_weight_conv_dom u v
    have hmeas : AEStronglyMeasurable (fun p : Euc d × Euc d ↦
        Complex.exp (Complex.I * (⟪x, p.1⟫ : ℂ)) * (u.hat p.2 * v.hat (p.1 - p.2)))
        (volume.prod volume) := by
      have h1 : AEStronglyMeasurable (fun p : Euc d × Euc d ↦
          Complex.exp (Complex.I * (⟪x, p.1⟫ : ℂ))) (volume.prod volume) :=
        (Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp ((continuous_const.inner continuous_id).comp
            continuous_fst)))).aestronglyMeasurable
      have h2 := (integrable_hat_conv_prod hs u v).aestronglyMeasurable
      have hinv : AEStronglyMeasurable (fun p : Euc d × Euc d ↦
          ((barronWeight (-s) p.1 : ℝ) : ℂ)) (volume.prod volume) :=
        ((Complex.continuous_ofReal.comp (continuous_barronWeight (-s))).comp
          continuous_fst).aestronglyMeasurable
      refine (h1.mul (hinv.mul h2)).congr (.of_forall fun p ↦ ?_)
      change Complex.exp (Complex.I * (⟪x, p.1⟫ : ℂ)) *
          (((barronWeight (-s) p.1 : ℝ) : ℂ) *
            (((barronWeight s p.1 : ℝ) : ℂ) * (u.hat p.2 * v.hat (p.1 - p.2)))) = _
      congr 1
      rw [← mul_assoc, ← Complex.ofReal_mul, mul_comm (barronWeight (-s) p.1),
        barronWeight_mul_neg_exp, Complex.ofReal_one, one_mul]
    refine hdom.mono' hmeas (.of_forall fun p ↦ ?_)
    rw [norm_mul, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
    have h1 := one_le_barronWeight hs p.2
    have h2 := one_le_barronWeight hs (p.1 - p.2)
    calc ‖u.hat p.2‖ * ‖v.hat (p.1 - p.2)‖
        = (‖v.hat (p.1 - p.2)‖ * 1) * (‖u.hat p.2‖ * 1) := by ring
      _ ≤ (‖v.hat (p.1 - p.2)‖ * barronWeight s (p.1 - p.2)) *
            (‖u.hat p.2‖ * barronWeight s p.2) := by gcongr
  calc ∫ η : Euc d, Complex.exp (Complex.I * (⟪x, η⟫ : ℂ)) * (u.mul hs v).hat η
      = ∫ η : Euc d, Complex.exp (Complex.I * (⟪x, η⟫ : ℂ)) *
          ∫ ξ : Euc d, u.hat ξ * v.hat (η - ξ) := by
        refine integral_congr_ae ?_
        filter_upwards [hat_mul_ae hs u v] with η hη
        rw [hη]
    _ = ∫ η : Euc d, ∫ ξ : Euc d,
          Complex.exp (Complex.I * (⟪x, η⟫ : ℂ)) * (u.hat ξ * v.hat (η - ξ)) := by
        refine integral_congr_ae (.of_forall fun η ↦ ?_)
        dsimp only
        rw [integral_const_mul]
    _ = ∫ ξ : Euc d, ∫ η : Euc d,
          Complex.exp (Complex.I * (⟪x, η⟫ : ℂ)) * (u.hat ξ * v.hat (η - ξ)) :=
        integral_integral_swap hint_prod
    _ = ∫ ξ : Euc d, (Complex.exp (Complex.I * (⟪x, ξ⟫ : ℂ)) * u.hat ξ) *
          ∫ ζ : Euc d, Complex.exp (Complex.I * (⟪x, ζ⟫ : ℂ)) * v.hat ζ := by
        refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
        dsimp only
        have hshift := integral_sub_right_eq_self (μ := (volume : Measure (Euc d)))
          (fun ζ : Euc d ↦ Complex.exp (Complex.I * (⟪x, ζ + ξ⟫ : ℂ)) * (u.hat ξ * v.hat ζ)) ξ
        have hstep : (∫ η : Euc d,
            Complex.exp (Complex.I * (⟪x, η⟫ : ℂ)) * (u.hat ξ * v.hat (η - ξ))) =
            ∫ ζ : Euc d,
              Complex.exp (Complex.I * (⟪x, ζ + ξ⟫ : ℂ)) * (u.hat ξ * v.hat ζ) := by
          simpa [sub_add_cancel] using hshift
        rw [hstep, ← integral_const_mul]
        refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
        dsimp only
        rw [inner_add_right, Complex.ofReal_add, mul_add, Complex.exp_add]
        ring
    _ = (∫ ξ : Euc d, Complex.exp (Complex.I * (⟪x, ξ⟫ : ℂ)) * u.hat ξ) *
          (∫ ζ : Euc d, Complex.exp (Complex.I * (⟪x, ζ⟫ : ℂ)) * v.hat ζ) :=
        integral_mul_const _ _

/-- Linearity of `mul` in its second argument. -/
theorem mul_add_right (hs : 0 ≤ s) (u v w : BarronSpace d s) :
    u.mul hs (v + w) = u.mul hs v + u.mul hs w := by
  apply ext_hat
  have hv := (integrable_hat_conv_prod hs u v).prod_right_ae
  have hw := (integrable_hat_conv_prod hs u w).prod_right_ae
  have hvw_prod : ∀ᵐ p : Euc d × Euc d ∂(volume.prod volume),
      (v + w).hat (p.1 - p.2) = v.hat (p.1 - p.2) + w.hat (p.1 - p.2) :=
    (quasiMeasurePreserving_sub d).ae (hat_add_ae v w)
  filter_upwards [hat_mul_ae hs u (v + w), hat_add_ae (u.mul hs v) (u.mul hs w),
    hat_mul_ae hs u v, hat_mul_ae hs u w, hv, hw, Measure.ae_ae_of_ae_prod hvw_prod] with
      η h1 h2 h3 h4 hvi hwi hvw
  rw [h1, h2, h3, h4]
  have hintv : Integrable (fun ξ : Euc d ↦ u.hat ξ * v.hat (η - ξ)) := by
    have hsc := hvi.const_mul (((barronWeight (-s) η : ℝ) : ℂ))
    refine hsc.congr (.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_comm (barronWeight (-s) η),
      barronWeight_mul_neg_exp, Complex.ofReal_one, one_mul]
  have hintw : Integrable (fun ξ : Euc d ↦ u.hat ξ * w.hat (η - ξ)) := by
    have hsc := hwi.const_mul (((barronWeight (-s) η : ℝ) : ℂ))
    refine hsc.congr (.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_comm (barronWeight (-s) η),
      barronWeight_mul_neg_exp, Complex.ofReal_one, one_mul]
  rw [← integral_add hintv hintw]
  refine integral_congr_ae ?_
  filter_upwards [hvw] with ξ hξ
  rw [hξ, mul_add]

/-- Scalar linearity of `mul` in its second argument. -/
theorem mul_smul_right (hs : 0 ≤ s) (u : BarronSpace d s) (c : ℝ) (v : BarronSpace d s) :
    u.mul hs (c • v) = c • u.mul hs v := by
  apply ext_hat
  have hcv_prod : ∀ᵐ p : Euc d × Euc d ∂(volume.prod volume),
      (c • v).hat (p.1 - p.2) = (c : ℂ) * v.hat (p.1 - p.2) :=
    (quasiMeasurePreserving_sub d).ae (hat_smul_ae c v)
  filter_upwards [hat_mul_ae hs u (c • v), hat_smul_ae c (u.mul hs v), hat_mul_ae hs u v,
    Measure.ae_ae_of_ae_prod hcv_prod] with η h1 h2 h3 hcv
  rw [h1, h2, h3, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hcv] with ξ hξ
  rw [hξ]; ring

/-- Bounded linear left-multiplication operator `v ↦ u * v` on `𝓑ˢ(ℝᵈ)` (`s ≥ 0`). -/
def mulLeftCLM (hs : 0 ≤ s) (u : BarronSpace d s) : BarronSpace d s →L[ℝ] BarronSpace d s :=
  LinearMap.mkContinuous
    { toFun := u.mul hs
      map_add' := mul_add_right hs u
      map_smul' := mul_smul_right hs u }
    ‖u‖
    (fun v ↦ norm_mul_le hs u v)

@[simp]
theorem mulLeftCLM_apply (hs : 0 ≤ s) (u v : BarronSpace d s) :
    mulLeftCLM hs u v = u.mul hs v := by
  unfold mulLeftCLM; rfl

/-- Compatibility of `mul` with `embedCLM`. -/
theorem embedCLM_mul {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (h : s₁ ≤ s₂) (u v : BarronSpace d s₂) :
    embedCLM h (u.mul (hs₁.trans h) v) = (embedCLM h u).mul hs₁ (embedCLM h v) := by
  apply ext_hat
  have hv_prod : ∀ᵐ p : Euc d × Euc d ∂(volume.prod volume),
      (embedCLM h v).hat (p.1 - p.2) = v.hat (p.1 - p.2) :=
    (quasiMeasurePreserving_sub d).ae (hat_embedCLM_ae h v)
  filter_upwards [hat_embedCLM_ae h (u.mul (hs₁.trans h) v), hat_mul_ae (hs₁.trans h) u v,
    hat_mul_ae hs₁ (embedCLM h u) (embedCLM h v), Measure.ae_ae_of_ae_prod hv_prod] with
      η h1 h2 h3 hv
  rw [h1, h2, h3]
  refine integral_congr_ae ?_
  filter_upwards [hat_embedCLM_ae h u, hv] with ξ hξu hξv
  rw [hξu, hξv]

/-- Auxiliary integrability for `partialDerivCLM`. -/
private theorem integrable_partialDeriv_hat (i : Fin d) (u : BarronSpace d (s + 1)) :
    Integrable (fun ξ : Euc d ↦
      ((barronWeight s ξ : ℝ) : ℂ) * (Complex.I * (ξ.ofLp i : ℂ) * u.hat ξ)) := by
  have hcont : Continuous (fun ξ : Euc d ↦
      ((barronWeight s ξ : ℝ) : ℂ) * (Complex.I * (ξ.ofLp i : ℂ))) :=
    (Complex.continuous_ofReal.comp (continuous_barronWeight s)).mul
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i)))
  have hmeas : AEStronglyMeasurable (fun ξ : Euc d ↦
      ((barronWeight s ξ : ℝ) : ℂ) * (Complex.I * (ξ.ofLp i : ℂ) * u.hat ξ)) volume :=
    (hcont.aestronglyMeasurable.mul (aestronglyMeasurable_hat u)).congr
      (.of_forall fun ξ ↦ by
        change (((barronWeight s ξ : ℝ) : ℂ) * (Complex.I * (ξ.ofLp i : ℂ))) * u.hat ξ = _
        ring)
  refine (integrable_norm_hat_mul_weight u).mono' hmeas (.of_forall fun ξ ↦ ?_)
  have hcoord : |ξ.ofLp i| ≤ ‖ξ‖ := PiLp.norm_apply_le ξ i
  have hle : |ξ.ofLp i| ≤ 1 + ‖ξ‖ := by linarith
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (barronWeight_nonneg s ξ), Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs]
  have hw : (1 + ‖ξ‖) ^ (s + 1) = (1 + ‖ξ‖) ^ s * (1 + ‖ξ‖) := by
    rw [Real.rpow_add (by positivity), Real.rpow_one]
  rw [hw, barronWeight_def]
  have hw0 : 0 ≤ (1 + ‖ξ‖) ^ s := Real.rpow_nonneg (by positivity) s
  calc (1 + ‖ξ‖) ^ s * (|ξ.ofLp i| * ‖u.hat ξ‖)
      = ‖u.hat ξ‖ * ((1 + ‖ξ‖) ^ s * |ξ.ofLp i|) := by ring
    _ ≤ ‖u.hat ξ‖ * ((1 + ‖ξ‖) ^ s * (1 + ‖ξ‖)) := by gcongr

private theorem hermitian_partialDeriv_hat (i : Fin d) (u : BarronSpace d (s + 1)) :
    ∀ᵐ ξ ∂(volume : Measure (Euc d)),
      Complex.I * (((-ξ).ofLp i : ℝ) : ℂ) * u.hat (-ξ) =
        starRingEnd ℂ (Complex.I * (ξ.ofLp i : ℂ) * u.hat ξ) := by
  filter_upwards [u.hat_neg_ae] with ξ hξ
  simp only [PiLp.neg_apply, Complex.ofReal_neg, map_mul, Complex.conj_I,
    Complex.conj_ofReal, hξ]
  ring

/-- **Proposition 3.3 (2)** (`prop:barron_alg`): spectral partial derivative
`∂ᵢ : 𝓑^{s+1}(ℝᵈ) →L[ℝ] 𝓑ˢ(ℝᵈ)` multiplying `f̂(ξ)` by `i ξᵢ`, with operator norm `≤ 1`. -/
def partialDerivCLM (i : Fin d) : BarronSpace d (s + 1) →L[ℝ] BarronSpace d s :=
  LinearMap.mkContinuous
    { toFun := fun u ↦
        ofHat (s := s) (fun ξ : Euc d ↦ Complex.I * (ξ.ofLp i : ℂ) * u.hat ξ)
          (integrable_partialDeriv_hat i u) (hermitian_partialDeriv_hat i u)
      map_add' := fun u v ↦ by
        apply ext_hat
        filter_upwards [hat_ofHat_ae _ (integrable_partialDeriv_hat i (u + v))
            (hermitian_partialDeriv_hat i (u + v)),
          hat_ofHat_ae _ (integrable_partialDeriv_hat i u) (hermitian_partialDeriv_hat i u),
          hat_ofHat_ae _ (integrable_partialDeriv_hat i v) (hermitian_partialDeriv_hat i v),
          hat_add_ae (ofHat (s := s) _ (integrable_partialDeriv_hat i u)
            (hermitian_partialDeriv_hat i u))
            (ofHat (s := s) _ (integrable_partialDeriv_hat i v)
              (hermitian_partialDeriv_hat i v)),
          hat_add_ae u v] with ξ h1 h2 h3 h4 h5
        rw [h1, h4, h2, h3, h5, mul_add]
      map_smul' := fun c u ↦ by
        apply ext_hat
        filter_upwards [hat_ofHat_ae _ (integrable_partialDeriv_hat i (c • u))
            (hermitian_partialDeriv_hat i (c • u)),
          hat_ofHat_ae _ (integrable_partialDeriv_hat i u) (hermitian_partialDeriv_hat i u),
          hat_smul_ae c (ofHat (s := s) _ (integrable_partialDeriv_hat i u)
            (hermitian_partialDeriv_hat i u)),
          hat_smul_ae c u] with ξ h1 h2 h3 h4
        change (ofHat (s := s) _ _ _).hat ξ = (c • ofHat (s := s) _ _ _).hat ξ
        rw [h1, h3, h2, h4]; ring }
    1
    (fun u ↦ by
      change ‖ofHat (s := s) (fun ξ : Euc d ↦ Complex.I * (ξ.ofLp i : ℂ) * u.hat ξ)
        (integrable_partialDeriv_hat i u) (hermitian_partialDeriv_hat i u)‖ ≤ 1 * ‖u‖
      rw [one_mul, norm_ofHat, norm_eq_integral]
      refine integral_mono_of_nonneg (.of_forall fun _ ↦ by positivity)
        (integrable_norm_hat_mul_weight u) (.of_forall fun ξ ↦ ?_)
      dsimp only
      have hcoord : |ξ.ofLp i| ≤ 1 + ‖ξ‖ := le_trans (PiLp.norm_apply_le ξ i) (by linarith)
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        Real.rpow_add (by positivity), Real.rpow_one]
      have hw0 : 0 ≤ (1 + ‖ξ‖) ^ s := Real.rpow_nonneg (by positivity) s
      calc |ξ.ofLp i| * ‖u.hat ξ‖ * (1 + ‖ξ‖) ^ s
          = ‖u.hat ξ‖ * ((1 + ‖ξ‖) ^ s * |ξ.ofLp i|) := by ring
        _ ≤ ‖u.hat ξ‖ * ((1 + ‖ξ‖) ^ s * (1 + ‖ξ‖)) := by gcongr)

/-- Fourier transform of `partialDerivCLM i u` is `i ξᵢ u.hat ξ` a.e. -/
theorem hat_partialDerivCLM_ae (i : Fin d) (u : BarronSpace d (s + 1)) :
    (partialDerivCLM (s := s) i u).hat =ᵐ[volume]
      fun ξ : Euc d ↦ Complex.I * (ξ.ofLp i : ℂ) * u.hat ξ :=
  hat_ofHat_ae _ (integrable_partialDeriv_hat i u) (hermitian_partialDeriv_hat i u)

/-- **Proposition 3.3 (2)** (`prop:barron_alg`): `‖∂ᵢ f‖_{𝓑ˢ(ℝᵈ)} ≤ ‖f‖_{𝓑^{s+1}(ℝᵈ)}`. -/
theorem norm_partialDerivCLM_le (i : Fin d) (u : BarronSpace d (s + 1)) :
    ‖partialDerivCLM (s := s) i u‖ ≤ ‖u‖ := by
  have hop : ‖partialDerivCLM (d := d) (s := s) i‖ ≤ 1 := by
    unfold partialDerivCLM
    exact LinearMap.mkContinuous_norm_le _ zero_le_one _
  calc ‖partialDerivCLM (s := s) i u‖
      ≤ ‖partialDerivCLM (d := d) (s := s) i‖ * ‖u‖ := ContinuousLinearMap.le_opNorm _ u
    _ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right hop (norm_nonneg u)
    _ = ‖u‖ := one_mul _

/-- Compatibility of `partialDerivCLM` with `embedCLM`. -/
theorem embedCLM_partialDerivCLM {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (i : Fin d)
    (u : BarronSpace d (s₂ + 1)) :
    embedCLM h (partialDerivCLM (s := s₂) i u) =
      partialDerivCLM (s := s₁) i (embedCLM (by linarith) u) := by
  apply ext_hat
  filter_upwards [hat_embedCLM_ae h (partialDerivCLM (s := s₂) i u),
    hat_partialDerivCLM_ae i u,
    hat_partialDerivCLM_ae i (embedCLM (by linarith : s₁ + 1 ≤ s₂ + 1) u),
    hat_embedCLM_ae (by linarith : s₁ + 1 ≤ s₂ + 1) u] with ξ h1 h2 h3 h4
  rw [h1, h2, h3, h4]

/-! ### Screened Poisson Resolvent `(γI - Δ)⁻¹` (Proposition 3.4) -/

private theorem integrable_resolvent_hat (γ : ℝ) (hγ : 0 < γ) (s t C : ℝ)
    (hbound : ∀ ξ : Euc d, (γ + ‖ξ‖ ^ 2)⁻¹ * barronWeight t ξ ≤ C * barronWeight s ξ)
    (u : BarronSpace d s) :
    Integrable (fun ξ : Euc d ↦
      ((barronWeight t ξ : ℝ) : ℂ) * ((((γ + ‖ξ‖ ^ 2)⁻¹ : ℝ) : ℂ) * u.hat ξ)) := by
  have hcont : Continuous (fun ξ : Euc d ↦
      ((barronWeight t ξ : ℝ) : ℂ) * (((γ + ‖ξ‖ ^ 2)⁻¹ : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.comp (continuous_barronWeight t)).mul
      (Complex.continuous_ofReal.comp
        ((continuous_const.add (continuous_norm.pow 2)).inv₀
          fun ξ ↦ ne_of_gt (by positivity : 0 < γ + ‖ξ‖ ^ 2)))
  have hmeas : AEStronglyMeasurable (fun ξ : Euc d ↦
      ((barronWeight t ξ : ℝ) : ℂ) * ((((γ + ‖ξ‖ ^ 2)⁻¹ : ℝ) : ℂ) * u.hat ξ)) volume :=
    (hcont.aestronglyMeasurable.mul (aestronglyMeasurable_hat u)).congr
      (.of_forall fun ξ ↦ by
        change (((barronWeight t ξ : ℝ) : ℂ) * (((γ + ‖ξ‖ ^ 2)⁻¹ : ℝ) : ℂ)) * u.hat ξ = _
        ring)
  refine ((integrable_norm_hat_mul_weight u).const_mul C).mono' hmeas (.of_forall fun ξ ↦ ?_)
  have hden : 0 < γ + ‖ξ‖ ^ 2 := by positivity
  rw [norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (barronWeight_nonneg t ξ), Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr hden.le)]
  calc barronWeight t ξ * ((γ + ‖ξ‖ ^ 2)⁻¹ * ‖u.hat ξ‖)
      = ((γ + ‖ξ‖ ^ 2)⁻¹ * barronWeight t ξ) * ‖u.hat ξ‖ := by ring
    _ ≤ (C * barronWeight s ξ) * ‖u.hat ξ‖ :=
        mul_le_mul_of_nonneg_right (hbound ξ) (norm_nonneg _)
    _ = C * (‖u.hat ξ‖ * (1 + ‖ξ‖) ^ s) := by rw [barronWeight_def]; ring

private theorem hermitian_resolvent_hat (γ : ℝ) (u : BarronSpace d s) :
    ∀ᵐ ξ ∂(volume : Measure (Euc d)),
      (((γ + ‖-ξ‖ ^ 2)⁻¹ : ℝ) : ℂ) * u.hat (-ξ) =
        starRingEnd ℂ ((((γ + ‖ξ‖ ^ 2)⁻¹ : ℝ) : ℂ) * u.hat ξ) := by
  filter_upwards [u.hat_neg_ae] with ξ hξ
  simp only [norm_neg, map_mul, Complex.conj_ofReal, hξ]

/-- Auxiliary resolvent Fourier multiplier `f̂(ξ) ↦ (γ + ‖ξ‖²)⁻¹ f̂(ξ)` mapping `𝓑ˢ →L[ℝ] 𝓑ᵗ`
with constant `C`. -/
private def resolventAux (γ : ℝ) (hγ : 0 < γ) (s t C : ℝ)
    (hbound : ∀ ξ : Euc d, (γ + ‖ξ‖ ^ 2)⁻¹ * barronWeight t ξ ≤ C * barronWeight s ξ) :
    BarronSpace d s →L[ℝ] BarronSpace d t :=
  LinearMap.mkContinuous
    { toFun := fun u ↦
        ofHat (s := t) (fun ξ : Euc d ↦ (((γ + ‖ξ‖ ^ 2)⁻¹ : ℝ) : ℂ) * u.hat ξ)
          (integrable_resolvent_hat γ hγ s t C hbound u)
          (hermitian_resolvent_hat γ u)
      map_add' := fun u v ↦ by
        apply ext_hat
        filter_upwards [hat_ofHat_ae _ (integrable_resolvent_hat γ hγ s t C hbound (u + v))
            (hermitian_resolvent_hat γ (u + v)),
          hat_ofHat_ae _ (integrable_resolvent_hat γ hγ s t C hbound u)
            (hermitian_resolvent_hat γ u),
          hat_ofHat_ae _ (integrable_resolvent_hat γ hγ s t C hbound v)
            (hermitian_resolvent_hat γ v),
          hat_add_ae (ofHat (s := t) _ (integrable_resolvent_hat γ hγ s t C hbound u)
            (hermitian_resolvent_hat γ u))
            (ofHat (s := t) _ (integrable_resolvent_hat γ hγ s t C hbound v)
              (hermitian_resolvent_hat γ v)),
          hat_add_ae u v] with ξ h1 h2 h3 h4 h5
        rw [h1, h4, h2, h3, h5, mul_add]
      map_smul' := fun c u ↦ by
        apply ext_hat
        filter_upwards [hat_ofHat_ae _ (integrable_resolvent_hat γ hγ s t C hbound (c • u))
            (hermitian_resolvent_hat γ (c • u)),
          hat_ofHat_ae _ (integrable_resolvent_hat γ hγ s t C hbound u)
            (hermitian_resolvent_hat γ u),
          hat_smul_ae c (ofHat (s := t) _ (integrable_resolvent_hat γ hγ s t C hbound u)
            (hermitian_resolvent_hat γ u)),
          hat_smul_ae c u] with ξ h1 h2 h3 h4
        change (ofHat (s := t) _ _ _).hat ξ = (c • ofHat (s := t) _ _ _).hat ξ
        rw [h1, h3, h2, h4]; ring }
    C
    (fun u ↦ by
      change ‖ofHat (s := t) (fun ξ : Euc d ↦ (((γ + ‖ξ‖ ^ 2)⁻¹ : ℝ) : ℂ) * u.hat ξ)
        (integrable_resolvent_hat γ hγ s t C hbound u) (hermitian_resolvent_hat γ u)‖ ≤ C * ‖u‖
      rw [norm_ofHat, norm_eq_integral, ← integral_const_mul]
      refine integral_mono_of_nonneg (.of_forall fun _ ↦ by positivity)
        ((integrable_norm_hat_mul_weight u).const_mul C) (.of_forall fun ξ ↦ ?_)
      dsimp only
      have hden : 0 < γ + ‖ξ‖ ^ 2 := by positivity
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hden.le)]
      calc (γ + ‖ξ‖ ^ 2)⁻¹ * ‖u.hat ξ‖ * (1 + ‖ξ‖) ^ t
          = ((γ + ‖ξ‖ ^ 2)⁻¹ * barronWeight t ξ) * ‖u.hat ξ‖ := by rw [barronWeight_def]; ring
        _ ≤ (C * barronWeight s ξ) * ‖u.hat ξ‖ :=
            mul_le_mul_of_nonneg_right (hbound ξ) (norm_nonneg _)
        _ = C * (‖u.hat ξ‖ * (1 + ‖ξ‖) ^ s) := by rw [barronWeight_def]; ring)

private theorem hat_resolventAux_ae (γ : ℝ) (hγ : 0 < γ) (s t C : ℝ)
    (hbound : ∀ ξ : Euc d, (γ + ‖ξ‖ ^ 2)⁻¹ * barronWeight t ξ ≤ C * barronWeight s ξ)
    (u : BarronSpace d s) :
    (resolventAux γ hγ s t C hbound u).hat =ᵐ[volume]
      fun ξ : Euc d ↦ (((γ + ‖ξ‖ ^ 2)⁻¹ : ℝ) : ℂ) * u.hat ξ :=
  hat_ofHat_ae _ (integrable_resolvent_hat γ hγ s t C hbound u) (hermitian_resolvent_hat γ u)

private theorem norm_resolventAux_le (γ : ℝ) (hγ : 0 < γ) (s t C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ ξ : Euc d, (γ + ‖ξ‖ ^ 2)⁻¹ * barronWeight t ξ ≤ C * barronWeight s ξ)
    (u : BarronSpace d s) :
    ‖resolventAux γ hγ s t C hbound u‖ ≤ C * ‖u‖ := by
  have hop : ‖resolventAux (d := d) γ hγ s t C hbound‖ ≤ C := by
    unfold resolventAux
    exact LinearMap.mkContinuous_norm_le _ hC _
  exact (ContinuousLinearMap.le_opNorm _ u).trans
    (mul_le_mul_of_nonneg_right hop (norm_nonneg u))

/-- **Proposition 3.4 (1)** (`prop:bdd_gamma_delta`): `(γI - Δ)⁻¹ : 𝓑ˢ(ℝᵈ) →L[ℝ] 𝓑ˢ(ℝᵈ)`
with norm `≤ γ⁻¹`. -/
def resolventCLM (γ : ℝ) (hγ : 0 < γ) : BarronSpace d s →L[ℝ] BarronSpace d s :=
  resolventAux γ hγ s s γ⁻¹ fun ξ ↦
    mul_le_mul_of_nonneg_right (inv_add_norm_sq_le hγ ξ) (barronWeight_nonneg s ξ)

/-- **Proposition 3.4 (2)** (`prop:bdd_gamma_delta`): `(γI - Δ)⁻¹ : 𝓑ˢ(ℝᵈ) →L[ℝ] 𝓑^{s+1}(ℝᵈ)`
with norm `≤ (2 (√(1 + γ) - 1))⁻¹`. -/
def resolventOneCLM (γ : ℝ) (hγ : 0 < γ) : BarronSpace d s →L[ℝ] BarronSpace d (s + 1) :=
  resolventAux γ hγ s (s + 1) (2 * (Real.sqrt (1 + γ) - 1))⁻¹ fun ξ ↦ by
    rw [barronWeight_def, Real.rpow_add (by positivity), Real.rpow_one]
    have h := one_add_norm_div_add_norm_sq_le hγ ξ
    rw [div_eq_inv_mul] at h
    calc (γ + ‖ξ‖ ^ 2)⁻¹ * ((1 + ‖ξ‖) ^ s * (1 + ‖ξ‖))
        = ((γ + ‖ξ‖ ^ 2)⁻¹ * (1 + ‖ξ‖)) * barronWeight s ξ := by rw [barronWeight_def]; ring
      _ ≤ (2 * (Real.sqrt (1 + γ) - 1))⁻¹ * barronWeight s ξ :=
          mul_le_mul_of_nonneg_right h (barronWeight_nonneg s ξ)

/-- **Proposition 3.4 (3)** (`prop:bdd_gamma_delta`): `(γI - Δ)⁻¹ : 𝓑ˢ(ℝᵈ) →L[ℝ] 𝓑^{s+2}(ℝᵈ)`
with norm `≤ 1 + γ⁻¹`. -/
def resolventTwoCLM (γ : ℝ) (hγ : 0 < γ) : BarronSpace d s →L[ℝ] BarronSpace d (s + 2) :=
  resolventAux γ hγ s (s + 2) (1 + γ⁻¹) fun ξ ↦ by
    rw [barronWeight_def, Real.rpow_add (by positivity), Real.rpow_two]
    have h := one_add_norm_sq_div_add_norm_sq_le hγ ξ
    rw [div_eq_inv_mul] at h
    calc (γ + ‖ξ‖ ^ 2)⁻¹ * ((1 + ‖ξ‖) ^ s * (1 + ‖ξ‖) ^ 2)
        = ((γ + ‖ξ‖ ^ 2)⁻¹ * (1 + ‖ξ‖) ^ 2) * barronWeight s ξ := by rw [barronWeight_def]; ring
      _ ≤ (1 + γ⁻¹) * barronWeight s ξ :=
          mul_le_mul_of_nonneg_right h (barronWeight_nonneg s ξ)

theorem hat_resolventCLM_ae (γ : ℝ) (hγ : 0 < γ) (u : BarronSpace d s) :
    (resolventCLM (s := s) γ hγ u).hat =ᵐ[volume]
      fun ξ : Euc d ↦ (((γ + ‖ξ‖ ^ 2)⁻¹ : ℝ) : ℂ) * u.hat ξ :=
  hat_resolventAux_ae _ _ _ _ _ _ u

theorem hat_resolventOneCLM_ae (γ : ℝ) (hγ : 0 < γ) (u : BarronSpace d s) :
    (resolventOneCLM (s := s) γ hγ u).hat =ᵐ[volume]
      fun ξ : Euc d ↦ (((γ + ‖ξ‖ ^ 2)⁻¹ : ℝ) : ℂ) * u.hat ξ :=
  hat_resolventAux_ae _ _ _ _ _ _ u

theorem hat_resolventTwoCLM_ae (γ : ℝ) (hγ : 0 < γ) (u : BarronSpace d s) :
    (resolventTwoCLM (s := s) γ hγ u).hat =ᵐ[volume]
      fun ξ : Euc d ↦ (((γ + ‖ξ‖ ^ 2)⁻¹ : ℝ) : ℂ) * u.hat ξ :=
  hat_resolventAux_ae _ _ _ _ _ _ u

/-- **Proposition 3.4 (1)** (`prop:bdd_gamma_delta`): `‖(γI - Δ)⁻¹ f‖_{𝓑ˢ} ≤ γ⁻¹ ‖f‖_{𝓑ˢ}`. -/
theorem norm_resolventCLM_le (γ : ℝ) (hγ : 0 < γ) (u : BarronSpace d s) :
    ‖resolventCLM (s := s) γ hγ u‖ ≤ γ⁻¹ * ‖u‖ :=
  norm_resolventAux_le _ _ _ _ _ (inv_nonneg.mpr hγ.le) _ u

/-- **Proposition 3.4 (2)** (`prop:bdd_gamma_delta`):
`‖(γI - Δ)⁻¹ f‖_{𝓑^{s+1}} ≤ (2(√(1+γ)-1))⁻¹ ‖f‖_{𝓑ˢ}`. -/
theorem norm_resolventOneCLM_le (γ : ℝ) (hγ : 0 < γ) (u : BarronSpace d s) :
    ‖resolventOneCLM (s := s) γ hγ u‖ ≤ (2 * (Real.sqrt (1 + γ) - 1))⁻¹ * ‖u‖ :=
  norm_resolventAux_le _ _ _ _ _ (inv_nonneg.mpr (two_mul_sqrt_one_add_sub_one_pos hγ).le) _ u

/-- **Proposition 3.4 (3)** (`prop:bdd_gamma_delta`):
`‖(γI - Δ)⁻¹ f‖_{𝓑^{s+2}} ≤ (1 + γ⁻¹) ‖f‖_{𝓑ˢ}`. -/
theorem norm_resolventTwoCLM_le (γ : ℝ) (hγ : 0 < γ) (u : BarronSpace d s) :
    ‖resolventTwoCLM (s := s) γ hγ u‖ ≤ (1 + γ⁻¹) * ‖u‖ :=
  norm_resolventAux_le _ _ _ _ _ (by positivity) _ u

/-- Compatibility of `resolventTwoCLM` and `resolventOneCLM` under `embedCLM`. -/
theorem embedCLM_resolventTwoCLM (γ : ℝ) (hγ : 0 < γ) (u : BarronSpace d s) :
    embedCLM (by linarith : s + 1 ≤ s + 2) (resolventTwoCLM (s := s) γ hγ u) =
      resolventOneCLM (s := s) γ hγ u := by
  apply ext_hat
  exact (hat_embedCLM_ae _ _).trans ((hat_resolventTwoCLM_ae γ hγ u).trans
    (hat_resolventOneCLM_ae γ hγ u).symm)

/-- Compatibility of `resolventOneCLM` and `resolventCLM` under `embedCLM`. -/
theorem embedCLM_resolventOneCLM (γ : ℝ) (hγ : 0 < γ) (u : BarronSpace d s) :
    embedCLM (by linarith : s ≤ s + 1) (resolventOneCLM (s := s) γ hγ u) =
      resolventCLM (s := s) γ hγ u := by
  apply ext_hat
  exact (hat_embedCLM_ae _ _).trans ((hat_resolventOneCLM_ae γ hγ u).trans
    (hat_resolventCLM_ae γ hγ u).symm)

/-- Compatibility of `resolventOneCLM` across orders `s₁ ≤ s₂`. -/
theorem embedCLM_resolventOneCLM_order {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (γ : ℝ) (hγ : 0 < γ)
    (u : BarronSpace d s₂) :
    embedCLM (by linarith : s₁ + 1 ≤ s₂ + 1) (resolventOneCLM (s := s₂) γ hγ u) =
      resolventOneCLM (s := s₁) γ hγ (embedCLM h u) := by
  apply ext_hat
  filter_upwards [hat_embedCLM_ae (by linarith : s₁ + 1 ≤ s₂ + 1) _,
    hat_resolventOneCLM_ae γ hγ u,
    hat_resolventOneCLM_ae γ hγ (embedCLM h u),
    hat_embedCLM_ae h u] with ξ h1 h2 h3 h4
  rw [h1, h2, h3, h4]

end BarronSpace

/-! ### Vector-Valued and Matrix-Valued Spectral Barron Norms (Section 2, Notation 2) -/

/-- Spectral Barron norm of a vector-valued function `f : ℝᵈ → ℝᵐ` (Section 2, Notation 2):
`‖f‖_{𝓑ˢ} := ∑_{i=1}^m ‖fᵢ‖_{𝓑ˢ}`. -/
def vecNorm {d m : ℕ} {s : ℝ} (f : Fin m → BarronSpace d s) : ℝ :=
  ∑ i : Fin m, ‖f i‖

theorem vecNorm_def {d m : ℕ} {s : ℝ} (f : Fin m → BarronSpace d s) :
    vecNorm f = ∑ i : Fin m, ‖f i‖ := by
  unfold vecNorm; rfl

theorem vecNorm_nonneg {d m : ℕ} {s : ℝ} (f : Fin m → BarronSpace d s) :
    0 ≤ vecNorm f :=
  Finset.sum_nonneg fun i _ ↦ norm_nonneg (f i)

@[simp]
theorem vecNorm_zero {d m : ℕ} {s : ℝ} :
    vecNorm (fun _ : Fin m ↦ (0 : BarronSpace d s)) = 0 := by
  simp [vecNorm]

/-- Triangle inequality for `vecNorm`. -/
theorem vecNorm_add_le {d m : ℕ} {s : ℝ} (f g : Fin m → BarronSpace d s) :
    vecNorm (fun i ↦ f i + g i) ≤ vecNorm f + vecNorm g := by
  simp only [vecNorm_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ norm_add_le (f i) (g i)

/-- Spectral Barron norm of a matrix-valued function `g : ℝᵈ → ℝ^{m × n}` (Section 2, Notation 2):
`‖g‖_{𝓑ˢ} := ∑_{i=1}^m ∑_{j=1}^n ‖g_{ij}‖_{𝓑ˢ}`. -/
def matNorm {d m n : ℕ} {s : ℝ} (g : Fin m → Fin n → BarronSpace d s) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, ‖g i j‖

theorem matNorm_def {d m n : ℕ} {s : ℝ} (g : Fin m → Fin n → BarronSpace d s) :
    matNorm g = ∑ i : Fin m, ∑ j : Fin n, ‖g i j‖ := by
  unfold matNorm; rfl

theorem matNorm_nonneg {d m n : ℕ} {s : ℝ} (g : Fin m → Fin n → BarronSpace d s) :
    0 ≤ matNorm g :=
  Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ norm_nonneg (g i j)

/-- Pointwise evaluation of a vector-valued spectral Barron function as a map `ℝᵈ → ℝᵐ`. -/
def vecEval {d m : ℕ} {s : ℝ} (f : Fin m → BarronSpace d s) (x : Euc d) : Euc m :=
  WithLp.toLp 2 fun i ↦ (f i).eval x

/-- Pointwise evaluation of a matrix-valued spectral Barron function as a map `ℝᵈ → Matrix`. -/
def matEval {d m n : ℕ} {s : ℝ} (g : Fin m → Fin n → BarronSpace d s) (x : Euc d) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ (g i j).eval x

@[simp]
theorem vecEval_ofLp {d m : ℕ} {s : ℝ} (f : Fin m → BarronSpace d s) (x : Euc d) (i : Fin m) :
    (vecEval f x).ofLp i = (f i).eval x := by
  unfold vecEval; rfl

@[simp]
theorem matEval_apply {d m n : ℕ} {s : ℝ} (g : Fin m → Fin n → BarronSpace d s)
    (x : Euc d) (i : Fin m) (j : Fin n) :
    matEval g x i j = (g i j).eval x := by
  unfold matEval; rfl

/-- Order embedding for vector-valued spectral Barron functions. -/
def vecEmbed {d m : ℕ} {s s' : ℝ} (h : s ≤ s') (f : Fin m → BarronSpace d s') :
    Fin m → BarronSpace d s :=
  fun i ↦ BarronSpace.embedCLM h (f i)

@[simp]
theorem vecEmbed_apply {d m : ℕ} {s s' : ℝ} (h : s ≤ s') (f : Fin m → BarronSpace d s')
    (i : Fin m) : vecEmbed h f i = BarronSpace.embedCLM h (f i) := by
  unfold vecEmbed; rfl

/-- Order embedding for matrix-valued spectral Barron functions. -/
def matEmbed {d m n : ℕ} {s s' : ℝ} (h : s ≤ s') (g : Fin m → Fin n → BarronSpace d s') :
    Fin m → Fin n → BarronSpace d s :=
  fun i j ↦ BarronSpace.embedCLM h (g i j)

@[simp]
theorem matEmbed_apply {d m n : ℕ} {s s' : ℝ} (h : s ≤ s')
    (g : Fin m → Fin n → BarronSpace d s') (i : Fin m) (j : Fin n) :
    matEmbed h g i j = BarronSpace.embedCLM h (g i j) := by
  unfold matEmbed; rfl

theorem vecNorm_vecEmbed_le {d m : ℕ} {s s' : ℝ} (h : s ≤ s') (f : Fin m → BarronSpace d s') :
    vecNorm (vecEmbed h f) ≤ vecNorm f :=
  Finset.sum_le_sum fun i _ ↦ BarronSpace.norm_embedCLM_le h (f i)

theorem matNorm_matEmbed_le {d m n : ℕ} {s s' : ℝ} (h : s ≤ s')
    (g : Fin m → Fin n → BarronSpace d s') :
    matNorm (matEmbed h g) ≤ matNorm g :=
  Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ BarronSpace.norm_embedCLM_le h (g i j)

theorem vecEval_vecEmbed {d m : ℕ} {s s' : ℝ} (hs' : 0 ≤ s') (h : s ≤ s')
    (f : Fin m → BarronSpace d s') (x : Euc d) :
    vecEval (vecEmbed h f) x = vecEval f x := by
  ext i
  exact BarronSpace.eval_embedCLM hs' h (f i) x

theorem matEval_matEmbed {d m n : ℕ} {s s' : ℝ} (hs' : 0 ≤ s') (h : s ≤ s')
    (g : Fin m → Fin n → BarronSpace d s') (x : Euc d) :
    matEval (matEmbed h g) x = matEval g x := by
  ext i j
  exact BarronSpace.eval_embedCLM hs' h (g i j) x

/-- Matrix-vector product `g u` in spectral Barron space `𝓑ˢ(ℝᵈ)` (`s ≥ 0`). -/
def matVecMul {d m n : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (g : Fin m → Fin n → BarronSpace d s) (u : Fin n → BarronSpace d s) :
    Fin m → BarronSpace d s :=
  fun i ↦ ∑ j : Fin n, (g i j).mul hs (u j)

/-- Submultiplicativity `‖g u‖_{𝓑ˢ} ≤ ‖g‖_{𝓑ˢ} ‖u‖_{𝓑ˢ}` for `s ≥ 0`. -/
theorem vecNorm_matVecMul_le {d m n : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (g : Fin m → Fin n → BarronSpace d s) (u : Fin n → BarronSpace d s) :
    vecNorm (matVecMul hs g u) ≤ matNorm g * vecNorm u := by
  calc vecNorm (matVecMul hs g u)
      = ∑ i : Fin m, ‖∑ j : Fin n, (g i j).mul hs (u j)‖ := rfl
    _ ≤ ∑ i : Fin m, ∑ j : Fin n, ‖(g i j).mul hs (u j)‖ :=
        Finset.sum_le_sum fun i _ ↦ norm_sum_le _ _
    _ ≤ ∑ i : Fin m, ∑ j : Fin n, ‖g i j‖ * ‖u j‖ :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ BarronSpace.norm_mul_le hs _ _
    _ ≤ ∑ i : Fin m, ∑ j : Fin n, ‖g i j‖ * vecNorm u :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun k _ ↦ norm_nonneg (u k)) (Finset.mem_univ j))
            (norm_nonneg _)
    _ = matNorm g * vecNorm u := by
        simp only [← Finset.sum_mul, matNorm]

/-- Evaluation of a finite sum in `BarronSpace d s` (`s ≥ 0`). -/
theorem eval_sum {d : ℕ} {s : ℝ} (hs : 0 ≤ s) {ι : Type*} (S : Finset ι)
    (F : ι → BarronSpace d s) (x : Euc d) :
    (∑ j ∈ S, F j).eval x = ∑ j ∈ S, (F j).eval x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
      rw [Finset.sum_insert ha, BarronSpace.eval_add hs, ih, Finset.sum_insert ha]

/-- Pointwise evaluation of `matVecMul hs g u` equals matrix-vector multiplication. -/
theorem vecEval_matVecMul {d m n : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (g : Fin m → Fin n → BarronSpace d s) (u : Fin n → BarronSpace d s) (x : Euc d) (i : Fin m) :
    (vecEval (matVecMul hs g u) x).ofLp i =
      ∑ j : Fin n, matEval g x i j * (vecEval u x).ofLp j := by
  simp only [vecEval_ofLp, matEval_apply, matVecMul, eval_sum hs]
  exact Finset.sum_congr rfl fun j _ ↦ BarronSpace.eval_mul hs (g i j) (u j) x

/-- Pointwise bound on Euclidean norm `‖vecEval f x‖ ≤ vecNorm f` for `s ≥ 0`. -/
theorem norm_vecEval_le_vecNorm {d m : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (f : Fin m → BarronSpace d s) (x : Euc d) :
    ‖vecEval f x‖ ≤ vecNorm f := by
  rw [EuclideanSpace.norm_eq]
  have h1 : ∑ i : Fin m, ‖(vecEval f x).ofLp i‖ ^ 2 ≤
      (∑ i : Fin m, ‖(vecEval f x).ofLp i‖) ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ norm_nonneg _
  have h2 : Real.sqrt (∑ i : Fin m, ‖(vecEval f x).ofLp i‖ ^ 2) ≤
      ∑ i : Fin m, ‖(vecEval f x).ofLp i‖ := by
    calc Real.sqrt (∑ i : Fin m, ‖(vecEval f x).ofLp i‖ ^ 2)
        ≤ Real.sqrt ((∑ i : Fin m, ‖(vecEval f x).ofLp i‖) ^ 2) := Real.sqrt_le_sqrt h1
      _ = ∑ i : Fin m, ‖(vecEval f x).ofLp i‖ :=
          Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  calc Real.sqrt (∑ i : Fin m, ‖(vecEval f x).ofLp i‖ ^ 2)
      ≤ ∑ i : Fin m, ‖(vecEval f x).ofLp i‖ := h2
    _ = ∑ i : Fin m, |(f i).eval x| := by simp [Real.norm_eq_abs]
    _ ≤ vecNorm f :=
        Finset.sum_le_sum fun i _ ↦ BarronSpace.prop_barron_embed_linfty hs (f i) x

/-! ### Lemmas 3.5 and 3.6 (`lmm:constant_c_R1`, `lmm:constant_c_R2`) -/

/-- Quadratic control cost `⟨u, u⟩_R(x) = ∑_{i,j} R_{ij} u_i(x) u_j(x)` in `𝓑ˢ(ℝᵈ)`. -/
def quadFormBarron {d m : ℕ} {s : ℝ} (hs : 0 ≤ s) (R : Matrix (Fin m) (Fin m) ℝ)
    (u : Fin m → BarronSpace d s) : BarronSpace d s :=
  ∑ i : Fin m, ∑ j : Fin m, R i j • (u i).mul hs (u j)

/-- Pointwise evaluation of `quadFormBarron`. -/
theorem eval_quadFormBarron {d m : ℕ} {s : ℝ} (hs : 0 ≤ s) (R : Matrix (Fin m) (Fin m) ℝ)
    (u : Fin m → BarronSpace d s) (x : Euc d) :
    (quadFormBarron hs R u).eval x =
      ∑ i : Fin m, ∑ j : Fin m, R i j * ((u i).eval x * (u j).eval x) := by
  simp only [quadFormBarron, eval_sum hs, BarronSpace.eval_smul hs, BarronSpace.eval_mul hs]

/-- Pointwise quadratic form `‖u‖_R² = uᵀ R u` for `u ∈ ℝᵐ`. -/
def quadNormSq {m : ℕ} (R : Matrix (Fin m) (Fin m) ℝ) (v : Euc m) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m, v.ofLp i * (R i j * v.ofLp j)

theorem eval_quadFormBarron_eq_quadNormSq {d m : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (R : Matrix (Fin m) (Fin m) ℝ) (u : Fin m → BarronSpace d s) (x : Euc d) :
    (quadFormBarron hs R u).eval x = quadNormSq R (vecEval u x) := by
  rw [eval_quadFormBarron, quadNormSq]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [vecEval_ofLp]; ring

theorem quadNormSq_nonneg {m : ℕ} {R : Matrix (Fin m) (Fin m) ℝ} (hR : R.PosDef) (v : Euc m) :
    0 ≤ quadNormSq R v := by
  have h := hR.posSemidef.dotProduct_mulVec_nonneg v.ofLp
  simp only [star_trivial, Matrix.mulVec, dotProduct, Finset.mul_sum] at h
  simpa only [quadNormSq] using h

/-- Explicit positive constant `C_{R,1} = max(1, sup_{i,j} |R_{ij}|)` (equals `max_{i,j} R_{ij}`
for positive definite `R` when `m ≥ 1`). -/
def constCR1 {m : ℕ} (R : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  if h : 0 < m then
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp h)) fun i ↦
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp h)) fun j ↦ |R i j|
  else 1

theorem constCR1_pos {m : ℕ} {R : Matrix (Fin m) (Fin m) ℝ} (hR : R.PosDef) :
    0 < constCR1 R := by
  unfold constCR1
  split_ifs with h
  · let i : Fin m := ⟨0, h⟩
    have hdiag : 0 < R i i := hR.diag_pos
    have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨i, Finset.mem_univ i⟩
    have hle1 : |R i i| ≤ Finset.univ.sup' hne fun j ↦ |R i j| :=
      Finset.le_sup' (f := fun j ↦ |R i j|) (Finset.mem_univ i)
    have hle2 : (Finset.univ.sup' hne fun j ↦ |R i j|) ≤
        Finset.univ.sup' hne fun k ↦ Finset.univ.sup' hne fun j ↦ |R k j| :=
      Finset.le_sup' (f := fun k ↦ Finset.univ.sup' hne fun j ↦ |R k j|) (Finset.mem_univ i)
    have habs : 0 < |R i i| := abs_pos.mpr hdiag.ne'
    linarith
  · exact zero_lt_one

/-- **Lemma 3.5** (`lmm:constant_c_R1`): for any `s ≥ 0` and positive definite `R`,
`‖⟨u, u⟩_R‖_{𝓑ˢ} ≤ C_{R,1} ‖u‖_{𝓑ˢ}²` with `C_{R,1} = constCR1 R > 0`. -/
theorem norm_quadFormBarron_le {d m : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (R : Matrix (Fin m) (Fin m) ℝ) (u : Fin m → BarronSpace d s) :
    ‖quadFormBarron hs R u‖ ≤ constCR1 R * (vecNorm u) ^ 2 := by
  by_cases hm : 0 < m
  · have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm)
    have hbound : ∀ i j : Fin m, |R i j| ≤ constCR1 R := fun i j ↦ by
      unfold constCR1
      simp only [hm, ↓reduceDIte]
      have h1 : |R i j| ≤ Finset.univ.sup' hne fun k ↦ |R i k| :=
        Finset.le_sup' (f := fun k ↦ |R i k|) (Finset.mem_univ j)
      have h2 : (Finset.univ.sup' hne fun k ↦ |R i k|) ≤
          Finset.univ.sup' hne fun r ↦ Finset.univ.sup' hne fun k ↦ |R r k| :=
        Finset.le_sup' (f := fun r ↦ Finset.univ.sup' hne fun k ↦ |R r k|) (Finset.mem_univ i)
      exact h1.trans h2
    calc ‖quadFormBarron hs R u‖
        ≤ ∑ i : Fin m, ‖∑ j : Fin m, R i j • (u i).mul hs (u j)‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin m, ∑ j : Fin m, ‖R i j • (u i).mul hs (u j)‖ :=
          Finset.sum_le_sum fun i _ ↦ norm_sum_le _ _
      _ = ∑ i : Fin m, ∑ j : Fin m, |R i j| * ‖(u i).mul hs (u j)‖ := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ i : Fin m, ∑ j : Fin m, constCR1 R * (‖u i‖ * ‖u j‖) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            mul_le_mul (hbound i j) (BarronSpace.norm_mul_le hs (u i) (u j))
              (norm_nonneg _) (le_trans (abs_nonneg (R i j)) (hbound i j))
      _ = constCR1 R * ((∑ i : Fin m, ‖u i‖) * (∑ j : Fin m, ‖u j‖)) := by
          simp only [← Finset.mul_sum, Finset.sum_mul]
      _ = constCR1 R * (vecNorm u) ^ 2 := by rw [vecNorm_def, sq]
  · have : m = 0 := Nat.eq_zero_of_not_pos hm
    subst this
    simp [quadFormBarron, vecNorm]

/-- **Lemma 3.5** (`lmm:constant_c_R1`), existential form. -/
theorem lmm_constant_c_R1 {d m : ℕ} {s : ℝ} (hs : 0 ≤ s)
    {R : Matrix (Fin m) (Fin m) ℝ} (hR : R.PosDef) :
    ∃ C_R1 : ℝ, 0 < C_R1 ∧
      ∀ u : Fin m → BarronSpace d s, ‖quadFormBarron hs R u‖ ≤ C_R1 * (vecNorm u) ^ 2 :=
  ⟨constCR1 R, constCR1_pos hR, norm_quadFormBarron_le hs R⟩

/-- Policy improvement update `u = -(1/2) R⁻¹ gᵀ ∇V` in spectral Barron space `𝓑ˢ(ℝᵈ)`
(Algorithm 1 / Lemma 3.6). -/
def policyUpdateBarron {d m : ℕ} {s : ℝ} (hs : 0 ≤ s) (R : Matrix (Fin m) (Fin m) ℝ)
    (g : Fin d → Fin m → BarronSpace d s) (V : BarronSpace d (s + 1)) :
    Fin m → BarronSpace d s :=
  fun i ↦ (-(1 / 2 : ℝ)) • ∑ j : Fin m, R⁻¹ i j •
    ∑ k : Fin d, (g k j).mul hs (BarronSpace.partialDerivCLM k V)

@[simp]
theorem policyUpdateBarron_apply {d m : ℕ} {s : ℝ} (hs : 0 ≤ s) (R : Matrix (Fin m) (Fin m) ℝ)
    (g : Fin d → Fin m → BarronSpace d s) (V : BarronSpace d (s + 1)) (i : Fin m) :
    policyUpdateBarron hs R g V i =
      (-(1 / 2 : ℝ)) • ∑ j : Fin m, R⁻¹ i j •
        ∑ k : Fin d, (g k j).mul hs (BarronSpace.partialDerivCLM k V) := by
  unfold policyUpdateBarron; rfl

/-- Explicit positive constant `C_{R,2} = (1/2) ∑ᵢ maxⱼ |(R⁻¹)_{ij}|` (Lemma 3.6). -/
def constCR2 {m : ℕ} (R : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  if h : 0 < m then
    (1 / 2 : ℝ) * ∑ i : Fin m,
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp h)) fun j ↦
        |R⁻¹ i j|
  else 1

theorem constCR2_pos {m : ℕ} {R : Matrix (Fin m) (Fin m) ℝ} (hR : R.PosDef) :
    0 < constCR2 R := by
  unfold constCR2
  split_ifs with h
  · let i₀ : Fin m := ⟨0, h⟩
    have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
    have hinv_pd : R⁻¹.PosDef := hR.inv
    have hterm_nonneg : ∀ i : Fin m, 0 ≤ Finset.univ.sup' hne fun j ↦ |R⁻¹ i j| := fun i ↦
      le_trans (abs_nonneg _) (Finset.le_sup' (f := fun j ↦ |R⁻¹ i j|) (Finset.mem_univ i₀))
    have hdiag : 0 < R⁻¹ i₀ i₀ := hinv_pd.diag_pos
    have hi₀_pos : 0 < Finset.univ.sup' hne fun j ↦ |R⁻¹ i₀ j| :=
      lt_of_lt_of_le (abs_pos.mpr hdiag.ne')
        (Finset.le_sup' (f := fun j ↦ |R⁻¹ i₀ j|) (Finset.mem_univ i₀))
    have hsum_pos : 0 < ∑ i : Fin m, Finset.univ.sup' hne fun j ↦ |R⁻¹ i j| :=
      Finset.sum_pos' (fun i _ ↦ hterm_nonneg i) ⟨i₀, Finset.mem_univ i₀, hi₀_pos⟩
    linarith
  · exact zero_lt_one

/-- **Lemma 3.6** (`lmm:constant_c_R2`): for `s ≥ 0`, `g ∈ 𝓑ˢ`, `V ∈ 𝓑^{s+1}`,
`‖-(1/2) R⁻¹ gᵀ ∇V‖_{𝓑ˢ} ≤ C_{R,2} ‖g‖_{𝓑ˢ} ‖V‖_{𝓑^{s+1}}`. -/
theorem norm_policyUpdateBarron_le {d m : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (R : Matrix (Fin m) (Fin m) ℝ)
    (g : Fin d → Fin m → BarronSpace d s) (V : BarronSpace d (s + 1)) :
    vecNorm (policyUpdateBarron hs R g V) ≤ constCR2 R * matNorm g * ‖V‖ := by
  by_cases hm : 0 < m
  · let i₀ : Fin m := ⟨0, hm⟩
    have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
    have hrow : ∀ i : Fin m,
        ‖policyUpdateBarron hs R g V i‖ ≤
          ((1 / 2 : ℝ) * Finset.univ.sup' hne fun j ↦ |R⁻¹ i j|) *
            matNorm g * ‖V‖ := fun i ↦ by
      set M_i := Finset.univ.sup' hne fun j ↦ |R⁻¹ i j|
      have hM_nonneg : 0 ≤ M_i :=
        le_trans (abs_nonneg _) (Finset.le_sup' (f := fun j ↦ |R⁻¹ i j|) (Finset.mem_univ i₀))
      have hinner : ∀ j : Fin m,
          ‖∑ k : Fin d, (g k j).mul hs (BarronSpace.partialDerivCLM k V)‖ ≤
            (∑ k : Fin d, ‖g k j‖) * ‖V‖ := fun j ↦ by
        calc ‖∑ k : Fin d, (g k j).mul hs (BarronSpace.partialDerivCLM k V)‖
            ≤ ∑ k : Fin d, ‖(g k j).mul hs (BarronSpace.partialDerivCLM k V)‖ := norm_sum_le _ _
          _ ≤ ∑ k : Fin d, ‖g k j‖ * ‖BarronSpace.partialDerivCLM k V‖ :=
              Finset.sum_le_sum fun k _ ↦ BarronSpace.norm_mul_le hs _ _
          _ ≤ ∑ k : Fin d, ‖g k j‖ * ‖V‖ :=
              Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
                (BarronSpace.norm_partialDerivCLM_le k V) (norm_nonneg _)
          _ = (∑ k : Fin d, ‖g k j‖) * ‖V‖ := (Finset.sum_mul _ _ _).symm
      calc ‖policyUpdateBarron hs R g V i‖
          = (1 / 2 : ℝ) * ‖∑ j : Fin m, R⁻¹ i j •
              ∑ k : Fin d, (g k j).mul hs (BarronSpace.partialDerivCLM k V)‖ := by
              simp only [policyUpdateBarron, norm_smul, Real.norm_eq_abs, abs_neg]
              norm_num
        _ ≤ (1 / 2 : ℝ) * ∑ j : Fin m, ‖R⁻¹ i j •
              ∑ k : Fin d, (g k j).mul hs (BarronSpace.partialDerivCLM k V)‖ :=
              mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num)
        _ = (1 / 2 : ℝ) * ∑ j : Fin m, |R⁻¹ i j| *
              ‖∑ k : Fin d, (g k j).mul hs (BarronSpace.partialDerivCLM k V)‖ := by
              congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [norm_smul, Real.norm_eq_abs]
        _ ≤ (1 / 2 : ℝ) * ∑ j : Fin m, M_i * ((∑ k : Fin d, ‖g k j‖) * ‖V‖) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by norm_num)
              exact mul_le_mul (Finset.le_sup' (f := fun j ↦ |R⁻¹ i j|) (Finset.mem_univ j))
                (hinner j) (norm_nonneg _) hM_nonneg
        _ = ((1 / 2 : ℝ) * M_i) * (∑ j : Fin m, ∑ k : Fin d, ‖g k j‖) * ‖V‖ := by
              simp only [← Finset.mul_sum, ← Finset.sum_mul]; ring
        _ = ((1 / 2 : ℝ) * M_i) * matNorm g * ‖V‖ := by
              rw [Finset.sum_comm, ← matNorm_def]
    calc vecNorm (policyUpdateBarron hs R g V)
        ≤ ∑ i : Fin m,
            ((1 / 2 : ℝ) * Finset.univ.sup' hne fun j ↦ |R⁻¹ i j|) *
              matNorm g * ‖V‖ := Finset.sum_le_sum fun i _ ↦ hrow i
      _ = constCR2 R * matNorm g * ‖V‖ := by
          unfold constCR2
          simp only [hm, ↓reduceDIte]
          simp only [← Finset.sum_mul, ← Finset.mul_sum]
  · have : m = 0 := Nat.eq_zero_of_not_pos hm
    subst this
    simp [vecNorm, matNorm]

/-- **Lemma 3.6** (`lmm:constant_c_R2`), existential form. -/
theorem lmm_constant_c_R2 {d m : ℕ} {s : ℝ} (hs : 0 ≤ s)
    {R : Matrix (Fin m) (Fin m) ℝ} (hR : R.PosDef) :
    ∃ C_R2 : ℝ, 0 < C_R2 ∧
      ∀ (g : Fin d → Fin m → BarronSpace d s) (V : BarronSpace d (s + 1)),
        vecNorm (policyUpdateBarron hs R g V) ≤ C_R2 * matNorm g * ‖V‖ :=
  ⟨constCR2 R, constCR2_pos hR, norm_policyUpdateBarron_le hs R⟩

end Papers.arxiv_2503_18656

end
end
