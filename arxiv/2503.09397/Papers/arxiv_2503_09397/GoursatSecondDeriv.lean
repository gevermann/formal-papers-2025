module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Simonov, "Smoothness of solutions to
   the initial-boundary value problem for the telegraph equation on the half-line with a locally
   summable potential", arXiv:2503.09397, https://arxiv.org/abs/2503.09397. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_09397.GoursatRegularity

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Second-Order Regularity of Goursat Kernels

Second-order characteristic and physical partial derivatives of the regular Goursat kernel
$\tilde v(\xi, \eta)$ and $\tilde w(x, t) = \tilde v(t - x, t + x)$ for a locally summable
potential $q \in L_{1,\mathrm{loc}}([0,\infty); \mathbb{M}^n_{\mathbb{C}})$:
* Characteristic second partial derivatives `vtXiXi` and `vtEtaEta` with exact left-action
  matrix multiplication order $q(\tau) \cdot (\cdots)$.
* Continuous double-integral remainder `wHatOp`, joint continuity `continuousOn_wHatOp` on
  `spacetimeTri T`, and uniform pointwise bound `norm_wHatOp_le`.
* Physical second derivatives `wtTT` and `wtXX`, exact expanded representations `wtTT_eq` and
  `wtXX_eq` under local integrability of the three quadratic convolution integrands.
* Exact characteristic Fubini--FTC identities `vtXi_sub_zero_left_eq_integral_vtXiXi` and
  `vtEta_sub_diag_eq_integral_vtEtaEta`, plus reusable affine-shear and Fubini helpers for
  physical-coordinate second derivatives in `ConvolutionLemma.lean`.

## Main declarations

* Second-order kernels: `vtXiXi`, `vtEtaEta`, `wHatOp`, `wtTT`, `wtXX`,
  `wtTT_sub_wtXX_add_comp_wOp`, `wtX_zero_left`.
* Continuity and bounds: `continuousOn_wHatOp`, `norm_wHatOp_le`, `norm_wHatOp_le_sSup`,
  `norm_wHatOp_le_potentialBound`.
* Expanded formulas: `wtTT_eq`, `wtXX_eq`.
* Characteristic Fubini--FTC: `vtXi_sub_zero_left_eq_integral_vtXiXi`,
  `vtEta_sub_diag_eq_integral_vtEtaEta`, `fubini_diag_step`.

## Source correspondence

* `main.tex` (`arXiv:2503.09397`): Section 3, equations
  `\eqref{v-xi-xi}`--`\eqref{v-eta-eta}` and `\eqref{w-tt}` (lines 338--443), correcting the
  non-commuting matrix order in lines 399--400 and the integration limits `t` to `x` in lines
  417--418.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2503_09397

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped BigOperators ENNReal Interval Topology

/-! ### 1. Second-Order Characteristic and Physical Kernels -/

/-- Second characteristic partial derivative $\tilde v_{\xi\xi}(\xi, \eta)$ with $q(\tau)$ on
the left. -/
def vtXiXi {n : ℕ} (q : ℝ → Mat n) (ξ η : ℝ) : OpMat n :=
  (1 / 4 : ℂ) •
      ((qCLM q ((η - ξ) / 2)).comp (vOp q ξ η) + (qCLM q (ξ / 2)).comp (vOp q 0 ξ)) +
    (1 / 8 : ℂ) •
      ((∫ τ in (0 : ℝ)..((η - ξ) / 2), (qCLM q τ).comp (qCLM q (ξ / 2 + τ) - qCLM q (ξ / 2))) +
        ∫ τ in (0 : ℝ)..(ξ / 2), (qCLM q τ).comp (qCLM q (ξ / 2 - τ) - qCLM q (ξ / 2))) +
    (1 / 4 : ℂ) •
      ((∫ τ in (0 : ℝ)..((η - ξ) / 2), (qCLM q τ).comp
          ((∫ σ in (0 : ℝ)..τ, (qCLM q σ).comp (vOp q ξ (ξ + 2 * σ))) -
            (∫ σ in (0 : ℝ)..(ξ / 2), (qCLM q σ).comp (vOp q (ξ - 2 * σ) ξ)) +
            ∫ σ in τ..(τ + ξ / 2), (qCLM q σ).comp (vOp q (ξ + 2 * τ - 2 * σ) (ξ + 2 * τ)))) +
        ∫ τ in (0 : ℝ)..(ξ / 2), (qCLM q τ).comp
          ((∫ σ in (0 : ℝ)..(ξ / 2 - τ), (qCLM q σ).comp (vOp q (ξ - 2 * τ - 2 * σ) (ξ - 2 * τ))) -
            (∫ σ in (0 : ℝ)..τ, (qCLM q σ).comp (vOp q (ξ - 2 * τ) (ξ - 2 * τ + 2 * σ))) -
            ∫ σ in τ..(ξ / 2), (qCLM q σ).comp (vOp q (ξ - 2 * σ) ξ)))

theorem vtXiXi_def {n : ℕ} (q : ℝ → Mat n) (ξ η : ℝ) :
    vtXiXi q ξ η =
      (1 / 4 : ℂ) •
          ((qCLM q ((η - ξ) / 2)).comp (vOp q ξ η) + (qCLM q (ξ / 2)).comp (vOp q 0 ξ)) +
        (1 / 8 : ℂ) •
          ((∫ τ in (0 : ℝ)..((η - ξ) / 2), (qCLM q τ).comp (qCLM q (ξ / 2 + τ) - qCLM q (ξ / 2))) +
            ∫ τ in (0 : ℝ)..(ξ / 2), (qCLM q τ).comp (qCLM q (ξ / 2 - τ) - qCLM q (ξ / 2))) +
        (1 / 4 : ℂ) •
          ((∫ τ in (0 : ℝ)..((η - ξ) / 2), (qCLM q τ).comp
              ((∫ σ in (0 : ℝ)..τ, (qCLM q σ).comp (vOp q ξ (ξ + 2 * σ))) -
                (∫ σ in (0 : ℝ)..(ξ / 2), (qCLM q σ).comp (vOp q (ξ - 2 * σ) ξ)) +
                ∫ σ in τ..(τ + ξ / 2), (qCLM q σ).comp (vOp q (ξ + 2 * τ - 2 * σ) (ξ + 2 * τ)))) +
            ∫ τ in (0 : ℝ)..(ξ / 2), (qCLM q τ).comp
              ((∫ σ in (0 : ℝ)..(ξ / 2 - τ),
                  (qCLM q σ).comp (vOp q (ξ - 2 * τ - 2 * σ) (ξ - 2 * τ))) -
                (∫ σ in (0 : ℝ)..τ, (qCLM q σ).comp (vOp q (ξ - 2 * τ) (ξ - 2 * τ + 2 * σ))) -
                ∫ σ in τ..(ξ / 2), (qCLM q σ).comp (vOp q (ξ - 2 * σ) ξ))) := rfl

/-- Second characteristic partial derivative $\tilde v_{\eta\eta}(\xi, \eta)$ with $q(\tau)$ on
the left. -/
def vtEtaEta {n : ℕ} (q : ℝ → Mat n) (ξ η : ℝ) : OpMat n :=
  (1 / 4 : ℂ) • ((qCLM q ((η - ξ) / 2)).comp (vOp q ξ η) - (qCLM q (η / 2)).comp (vOp q 0 η)) +
    (1 / 8 : ℂ) •
      (∫ τ in ((η - ξ) / 2)..(η / 2), (qCLM q τ).comp (qCLM q (η / 2) - qCLM q (η / 2 - τ))) +
    (1 / 4 : ℂ) • ∫ τ in ((η - ξ) / 2)..(η / 2), (qCLM q τ).comp
      ((∫ σ in (0 : ℝ)..τ, (qCLM q σ).comp (vOp q (η - 2 * τ) (η - 2 * τ + 2 * σ))) -
        (∫ σ in (0 : ℝ)..(η / 2 - τ), (qCLM q σ).comp (vOp q (η - 2 * τ - 2 * σ) (η - 2 * τ))) +
        ∫ σ in τ..(η / 2), (qCLM q σ).comp (vOp q (η - 2 * σ) η))

theorem vtEtaEta_def {n : ℕ} (q : ℝ → Mat n) (ξ η : ℝ) :
    vtEtaEta q ξ η =
      (1 / 4 : ℂ) • ((qCLM q ((η - ξ) / 2)).comp (vOp q ξ η) - (qCLM q (η / 2)).comp (vOp q 0 η)) +
        (1 / 8 : ℂ) •
          (∫ τ in ((η - ξ) / 2)..(η / 2), (qCLM q τ).comp (qCLM q (η / 2) - qCLM q (η / 2 - τ))) +
        (1 / 4 : ℂ) • ∫ τ in ((η - ξ) / 2)..(η / 2), (qCLM q τ).comp
          ((∫ σ in (0 : ℝ)..τ, (qCLM q σ).comp (vOp q (η - 2 * τ) (η - 2 * τ + 2 * σ))) -
            (∫ σ in (0 : ℝ)..(η / 2 - τ), (qCLM q σ).comp (vOp q (η - 2 * τ - 2 * σ) (η - 2 * τ))) +
            ∫ σ in τ..(η / 2), (qCLM q σ).comp (vOp q (η - 2 * σ) η)) := rfl

/-- Continuous double-integral remainder $\widehat w(x, t)$ appearing in $\tilde w_{tt}(x, t)$. -/
def wHatOp {n : ℕ} (q : ℝ → Mat n) (x t : ℝ) : OpMat n :=
  (1 / 4 : ℂ) •
    ((∫ τ in (0 : ℝ)..x, (qCLM q τ).comp
        ((∫ σ in (0 : ℝ)..τ, (qCLM q σ).comp (vOp q (t - x) (t - x + 2 * σ))) -
          (∫ σ in (0 : ℝ)..((t - x) / 2), (qCLM q σ).comp (vOp q (t - x - 2 * σ) (t - x))) +
          ∫ σ in τ..(τ + (t - x) / 2),
            (qCLM q σ).comp (vOp q (t - x + 2 * τ - 2 * σ) (t - x + 2 * τ)))) +
      (∫ τ in (0 : ℝ)..((t - x) / 2), (qCLM q τ).comp
        ((∫ σ in (0 : ℝ)..((t - x) / 2 - τ),
            (qCLM q σ).comp (vOp q (t - x - 2 * τ - 2 * σ) (t - x - 2 * τ))) -
          (∫ σ in (0 : ℝ)..τ, (qCLM q σ).comp (vOp q (t - x - 2 * τ) (t - x - 2 * τ + 2 * σ))) -
          ∫ σ in τ..((t - x) / 2), (qCLM q σ).comp (vOp q (t - x - 2 * σ) (t - x)))) +
      ∫ τ in x..((t + x) / 2), (qCLM q τ).comp
        ((∫ σ in (0 : ℝ)..τ, (qCLM q σ).comp (vOp q (t + x - 2 * τ) (t + x - 2 * τ + 2 * σ))) -
          (∫ σ in (0 : ℝ)..((t + x) / 2 - τ),
            (qCLM q σ).comp (vOp q (t + x - 2 * τ - 2 * σ) (t + x - 2 * τ))) +
          ∫ σ in τ..((t + x) / 2), (qCLM q σ).comp (vOp q (t + x - 2 * σ) (t + x))))

theorem wHatOp_def {n : ℕ} (q : ℝ → Mat n) (x t : ℝ) :
    wHatOp q x t =
      (1 / 4 : ℂ) •
        ((∫ τ in (0 : ℝ)..x, (qCLM q τ).comp
            ((∫ σ in (0 : ℝ)..τ, (qCLM q σ).comp (vOp q (t - x) (t - x + 2 * σ))) -
              (∫ σ in (0 : ℝ)..((t - x) / 2), (qCLM q σ).comp (vOp q (t - x - 2 * σ) (t - x))) +
              ∫ σ in τ..(τ + (t - x) / 2),
                (qCLM q σ).comp (vOp q (t - x + 2 * τ - 2 * σ) (t - x + 2 * τ)))) +
          (∫ τ in (0 : ℝ)..((t - x) / 2), (qCLM q τ).comp
            ((∫ σ in (0 : ℝ)..((t - x) / 2 - τ),
                (qCLM q σ).comp (vOp q (t - x - 2 * τ - 2 * σ) (t - x - 2 * τ))) -
              (∫ σ in (0 : ℝ)..τ,
                (qCLM q σ).comp (vOp q (t - x - 2 * τ) (t - x - 2 * τ + 2 * σ))) -
              ∫ σ in τ..((t - x) / 2), (qCLM q σ).comp (vOp q (t - x - 2 * σ) (t - x)))) +
          ∫ τ in x..((t + x) / 2), (qCLM q τ).comp
            ((∫ σ in (0 : ℝ)..τ,
                (qCLM q σ).comp (vOp q (t + x - 2 * τ) (t + x - 2 * τ + 2 * σ))) -
              (∫ σ in (0 : ℝ)..((t + x) / 2 - τ),
                (qCLM q σ).comp (vOp q (t + x - 2 * τ - 2 * σ) (t + x - 2 * τ))) +
              ∫ σ in τ..((t + x) / 2), (qCLM q σ).comp (vOp q (t + x - 2 * σ) (t + x)))) := rfl

/-- Physical-coordinate second time derivative
$\tilde w_{tt}(x, t) = \tilde v_{\xi\xi}(t-x, t+x) + \tilde v_{\eta\eta}(t-x, t+x) +
2 v_{\xi\eta}(t-x, t+x)$. -/
def wtTT {n : ℕ} (q : ℝ → Mat n) (x t : ℝ) : OpMat n :=
  vtXiXi q (t - x) (t + x) + vtEtaEta q (t - x) (t + x) + (2 : ℂ) • vXiEta q (t - x) (t + x)

theorem wtTT_def {n : ℕ} (q : ℝ → Mat n) (x t : ℝ) :
    wtTT q x t =
      vtXiXi q (t - x) (t + x) + vtEtaEta q (t - x) (t + x) +
        (2 : ℂ) • vXiEta q (t - x) (t + x) := rfl

/-- Physical-coordinate second spatial derivative
$\tilde w_{xx}(x, t) = \tilde w_{tt}(x, t) + q(x) w(x, t)$. -/
def wtXX {n : ℕ} (q : ℝ → Mat n) (x t : ℝ) : OpMat n :=
  wtTT q x t + (qCLM q x).comp (wOp q x t)

theorem wtXX_def {n : ℕ} (q : ℝ → Mat n) (x t : ℝ) :
    wtXX q x t = wtTT q x t + (qCLM q x).comp (wOp q x t) := rfl

/-- Pointwise identity $\tilde w_{tt}(x, t) - \tilde w_{xx}(x, t) + q(x) w(x, t) = 0$. -/
theorem wtTT_sub_wtXX_add_comp_wOp {n : ℕ} (q : ℝ → Mat n) (x t : ℝ) :
    wtTT q x t - wtXX q x t + (qCLM q x).comp (wOp q x t) = 0 := by
  rw [wtXX_def]; abel

/-- Boundary value at $x = 0$: $\tilde w_x(0, t) = -2 \tilde v_\xi(t, t)$. -/
theorem wtX_zero_left {n : ℕ} (q : ℝ → Mat n) (t : ℝ) :
    wtX q 0 t = -(2 : ℂ) • vtXi q t t := by
  have h := eq_neg_of_add_eq_zero_right (vtXi_diag_add_vtEta_diag q t)
  rw [wtX_def, sub_zero, add_zero, h]; module

/-! ### 2. Continuity and Uniform Pointwise Bound for $\widehat w$ -/

private lemma charTri_eq_empty_of_neg {R : ℝ} (hR : R < 0) : charTri R = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun _ ⟨h1, h2, h3⟩ ↦ by linarith

private lemma continuousOn_charIntegral {n : ℕ} {qOp : ℝ → OpMat n} {u : ℝ × ℝ → OpMat n} {R : ℝ}
    (hqOp : IntegrableOn qOp (Ioc 0 (R / 2)) volume) (hu : ContinuousOn u (charTri R))
    (a b : ℝ × ℝ → ℝ) (ha : Continuous a) (hb : Continuous b)
    (hab : ∀ p ∈ charTri R, 0 ≤ a p ∧ a p ≤ b p ∧ b p ≤ R / 2)
    (γ₁ γ₂ : ℝ × ℝ → ℝ → ℝ) (hγ₁ : Continuous (Function.uncurry γ₁))
    (hγ₂ : Continuous (Function.uncurry γ₂))
    (hγ_mem : ∀ p ∈ charTri R, ∀ τ ∈ Icc (a p) (b p), (γ₁ p τ, γ₂ p τ) ∈ charTri R) :
    ContinuousOn (fun p : ℝ × ℝ ↦
      ∫ τ in a p..b p, (qOp τ).comp (u (γ₁ p τ, γ₂ p τ))) (charTri R) := by
  obtain ⟨M, hM⟩ := (isCompact_charTri R).exists_bound_of_continuousOn hu
  intro p₀ hp₀; rw [ContinuousWithinAt]
  let g : ℝ × ℝ → ℝ → OpMat n := fun p τ ↦ (qOp τ).comp (u (γ₁ p τ, γ₂ p τ))
  let F : ℝ × ℝ → ℝ → OpMat n := fun p ↦ (Ioc (a p) (b p)).indicator (g p)
  have heq : ∀ p ∈ charTri R, ∫ τ in a p..b p, g p τ = ∫ τ in Ioc 0 (R / 2), F p τ := by
    intro p hp; rcases hab p hp with ⟨ha0, hab', hbR⟩
    rw [intervalIntegral.integral_of_le hab', ← MeasureTheory.integral_indicator measurableSet_Ioc,
      ← MeasureTheory.integral_indicator measurableSet_Ioc]
    congr 1; funext τ; by_cases hτ : τ ∈ Ioc (a p) (b p)
    · have hτR : τ ∈ Ioc 0 (R / 2) := ⟨ha0.trans_lt hτ.1, hτ.2.trans hbR⟩
      simp only [F, indicator_of_mem hτ, indicator_of_mem hτR]
    · by_cases hτR : τ ∈ Ioc 0 (R / 2)
      · simp only [F, indicator_of_notMem hτ, indicator_of_mem hτR]
      · simp only [F, indicator_of_notMem hτ, indicator_of_notMem hτR]
  have hF_meas : ∀ᶠ p in 𝓝[charTri R] p₀,
      AEStronglyMeasurable (F p) (volume.restrict (Ioc 0 (R / 2))) := by
    filter_upwards [self_mem_nhdsWithin] with p hp
    rcases hab p hp with ⟨ha0, _, hbR⟩
    have hγ_c : ContinuousOn (fun τ ↦ (γ₁ p τ, γ₂ p τ)) (Icc (a p) (b p)) :=
      ((hγ₁.comp (continuous_const.prodMk continuous_id)).prodMk
        (hγ₂.comp (continuous_const.prodMk continuous_id))).continuousOn
    have hv_c := (hu.comp hγ_c fun τ hτ ↦ hγ_mem p hp τ hτ).mono Ioc_subset_Icc_self
    change AEStronglyMeasurable ((Ioc (a p) (b p)).indicator (g p))
      (volume.restrict (Ioc 0 (R / 2)))
    rw [aestronglyMeasurable_indicator_iff measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr (Ioc_subset_Ioc ha0 hbR)]
    exact continuous_comp_opMat_left.comp_aestronglyMeasurable
      ((hqOp.mono_set (Ioc_subset_Ioc ha0 hbR)).aestronglyMeasurable.prodMk
        (hv_c.aestronglyMeasurable measurableSet_Ioc))
  have hbound : ∀ᶠ p in 𝓝[charTri R] p₀, ∀ᵐ τ ∂volume.restrict (Ioc 0 (R / 2)),
      ‖F p τ‖ ≤ ‖qOp τ‖ * max M 0 := by
    filter_upwards [self_mem_nhdsWithin] with p hp
    refine Filter.Eventually.of_forall fun τ ↦ ?_
    by_cases hτ : τ ∈ Ioc (a p) (b p)
    · rw [show F p τ = g p τ from indicator_of_mem hτ _]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
        ((hM _ (hγ_mem p hp τ (Ioc_subset_Icc_self hτ))).trans (le_max_left M 0)) (norm_nonneg _))
    · rw [show F p τ = 0 from indicator_of_notMem hτ _, norm_zero]
      exact mul_nonneg (norm_nonneg _) (le_max_right M 0)
  have hne : ∀ c : ℝ, ∀ᵐ τ ∂volume.restrict (Ioc 0 (R / 2)), τ ≠ c :=
    fun c ↦ ae_restrict_of_ae (ae_iff.mpr (by simp))
  have hlim : ∀ᵐ τ ∂volume.restrict (Ioc 0 (R / 2)),
      Tendsto (fun p ↦ F p τ) (𝓝[charTri R] p₀) (𝓝 (F p₀ τ)) := by
    filter_upwards [hne (a p₀), hne (b p₀)] with τ hne_a hne_b
    by_cases hτ : τ ∈ Ioc (a p₀) (b p₀)
    · have ha' : ∀ᶠ p in 𝓝[charTri R] p₀, a p < τ :=
        nhdsWithin_le_nhds ((isOpen_lt ha continuous_const).mem_nhds hτ.1)
      have hb' : ∀ᶠ p in 𝓝[charTri R] p₀, τ < b p :=
        nhdsWithin_le_nhds ((isOpen_lt continuous_const hb).mem_nhds (lt_of_le_of_ne hτ.2 hne_b))
      have hγ_t : Tendsto (fun p ↦ (γ₁ p τ, γ₂ p τ)) (𝓝[charTri R] p₀)
          (𝓝[charTri R] (γ₁ p₀ τ, γ₂ p₀ τ)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          ((((hγ₁.comp (continuous_id.prodMk continuous_const)).prodMk
            (hγ₂.comp (continuous_id.prodMk continuous_const))).tendsto p₀).mono_left
            nhdsWithin_le_nhds)
          (by filter_upwards [self_mem_nhdsWithin, ha', hb'] with p hp hpa hpb
              exact hγ_mem p hp τ ⟨hpa.le, hpb.le⟩)
      have hc_t := (continuous_comp_opMat_left.tendsto (qOp τ, u (γ₁ p₀ τ, γ₂ p₀ τ))).comp
        (tendsto_const_nhds.prodMk_nhds
          ((hu _ (hγ_mem p₀ hp₀ τ (Ioc_subset_Icc_self hτ))).tendsto.comp hγ_t))
      rw [show F p₀ τ = g p₀ τ from indicator_of_mem hτ _]
      refine hc_t.congr' ?_
      filter_upwards [ha', hb'] with p hpa hpb
      exact (indicator_of_mem (⟨hpa, hpb.le⟩ : τ ∈ Ioc (a p) (b p)) (g p)).symm
    · rw [show F p₀ τ = 0 from indicator_of_notMem hτ _]
      refine tendsto_const_nhds.congr' ?_
      rcases lt_or_gt_of_ne hne_a with hlt | h1
      · filter_upwards [nhdsWithin_le_nhds (s := charTri R)
            ((isOpen_lt continuous_const ha).mem_nhds hlt)] with p hp
        exact (indicator_of_notMem (fun h : τ ∈ Ioc (a p) (b p) ↦ not_lt.mpr hp.le h.1)
          (g p)).symm
      · have hgt : b p₀ < τ :=
          (lt_or_gt_of_ne hne_b).resolve_left fun h2 ↦ hτ ⟨h1, h2.le⟩
        filter_upwards [nhdsWithin_le_nhds (s := charTri R)
            ((isOpen_lt hb continuous_const).mem_nhds hgt)] with p hp
        exact (indicator_of_notMem (fun h : τ ∈ Ioc (a p) (b p) ↦ not_lt.mpr h.2 hp) (g p)).symm
  have htend := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun τ ↦ ‖qOp τ‖ * max M 0) hF_meas hbound (hqOp.norm.mul_const (max M 0)) hlim
  rw [heq p₀ hp₀]
  exact htend.congr' (by filter_upwards [self_mem_nhdsWithin] with p hp; exact (heq p hp).symm)

/-- Sum $\tilde v_\xi(\xi, \eta) + \tilde v_\eta(\xi, \eta)$ of first characteristic derivatives. -/
abbrev vtSumChar {n : ℕ} (q : ℝ → Mat n) (ξ η : ℝ) : OpMat n :=
  vtXi q ξ η + vtEta q ξ η

private def wHatCharOp {n : ℕ} (q : ℝ → Mat n) (ξ η : ℝ) : OpMat n :=
  (-(1 / 2 : ℂ)) •
      (∫ τ in (0 : ℝ)..((η - ξ) / 2), (qCLM q τ).comp (vtSumChar q ξ (ξ + 2 * τ))) +
    (1 / 2 : ℂ) • (∫ τ in (0 : ℝ)..(ξ / 2), (qCLM q τ).comp (vtSumChar q (ξ - 2 * τ) ξ)) +
    (-(1 / 2 : ℂ)) •
      (∫ τ in ((η - ξ) / 2)..(η / 2), (qCLM q τ).comp (vtSumChar q (η - 2 * τ) η))

private lemma comp_vtSumChar_diag_xi {n : ℕ} (q : ℝ → Mat n) (τ ξ : ℝ) :
    (-(1 / 2 : ℂ)) • (qCLM q τ).comp (vtSumChar q ξ (ξ + 2 * τ)) =
      (1 / 4 : ℂ) • (qCLM q τ).comp
        ((∫ σ in (0 : ℝ)..τ, (qCLM q σ).comp (vOp q ξ (ξ + 2 * σ))) -
          (∫ σ in (0 : ℝ)..(ξ / 2), (qCLM q σ).comp (vOp q (ξ - 2 * σ) ξ)) +
          ∫ σ in τ..(τ + ξ / 2),
            (qCLM q σ).comp (vOp q (ξ + 2 * τ - 2 * σ) (ξ + 2 * τ))) := by
  have h := vtXi_add_vtEta_diag_xi q τ ξ; change vtSumChar q ξ (ξ + 2 * τ) = _ at h
  rw [h]; simp only [ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_sub,
    ContinuousLinearMap.comp_smul]; module

private lemma comp_vtSumChar_diag_eta {n : ℕ} (q : ℝ → Mat n) (τ η : ℝ) :
    (1 / 2 : ℂ) • (qCLM q τ).comp (vtSumChar q (η - 2 * τ) η) =
      (1 / 4 : ℂ) • (qCLM q τ).comp
        ((∫ σ in (0 : ℝ)..(η / 2 - τ),
            (qCLM q σ).comp (vOp q (η - 2 * τ - 2 * σ) (η - 2 * τ))) -
          (∫ σ in (0 : ℝ)..τ,
            (qCLM q σ).comp (vOp q (η - 2 * τ) (η - 2 * τ + 2 * σ))) -
          ∫ σ in τ..(η / 2), (qCLM q σ).comp (vOp q (η - 2 * σ) η)) := by
  have h := vtXi_add_vtEta_diag_xi q τ (η - 2 * τ)
  rw [show η - 2 * τ + 2 * τ = η by ring, show (η - 2 * τ) / 2 = η / 2 - τ by ring,
    show τ + (η / 2 - τ) = η / 2 by ring] at h
  change vtSumChar q (η - 2 * τ) η = _ at h
  rw [h, ContinuousLinearMap.comp_smul, smul_smul]; norm_num

private lemma comp_vtSumChar_diag_eta_neg {n : ℕ} (q : ℝ → Mat n) (τ η : ℝ) :
    (-(1 / 2 : ℂ)) • (qCLM q τ).comp (vtSumChar q (η - 2 * τ) η) =
      (1 / 4 : ℂ) • (qCLM q τ).comp
        ((∫ σ in (0 : ℝ)..τ,
            (qCLM q σ).comp (vOp q (η - 2 * τ) (η - 2 * τ + 2 * σ))) -
          (∫ σ in (0 : ℝ)..(η / 2 - τ),
            (qCLM q σ).comp (vOp q (η - 2 * τ - 2 * σ) (η - 2 * τ))) +
          ∫ σ in τ..(η / 2), (qCLM q σ).comp (vOp q (η - 2 * σ) η)) := by
  have hneg := congrArg Neg.neg (comp_vtSumChar_diag_eta q τ η)
  rw [show (-(1 / 2 : ℂ)) • (qCLM q τ).comp (vtSumChar q (η - 2 * τ) η) =
      -((1 / 2 : ℂ) • (qCLM q τ).comp (vtSumChar q (η - 2 * τ) η)) by module, hneg]
  simp only [ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_sub]; module

private lemma wHatOp_eq_wHatCharOp {n : ℕ} (q : ℝ → Mat n) (x t : ℝ) :
    wHatOp q x t = wHatCharOp q (t - x) (t + x) := by
  have hsmul : ∀ (a b : ℝ) (c₁ c₂ : ℂ) (F₁ F₂ : ℝ → OpMat n),
      (∀ τ, c₁ • F₁ τ = c₂ • F₂ τ) → c₁ • ∫ τ in a..b, F₁ τ = c₂ • ∫ τ in a..b, F₂ τ :=
    fun a b c₁ c₂ F₁ F₂ h ↦ by
      rw [← intervalIntegral.integral_smul, ← intervalIntegral.integral_smul]
      exact intervalIntegral.integral_congr fun τ _ ↦ h τ
  rw [wHatCharOp, show ((t + x) - (t - x)) / 2 = x by ring, wHatOp_def, smul_add, smul_add,
    hsmul _ _ _ _ _ _ fun τ ↦ comp_vtSumChar_diag_xi q τ (t - x),
    hsmul _ _ _ _ _ _ fun τ ↦ comp_vtSumChar_diag_eta q τ (t - x),
    hsmul _ _ _ _ _ _ fun τ ↦ comp_vtSumChar_diag_eta_neg q τ (t + x)]

/-- Joint continuity of the double-integral remainder $\widehat w$ on `spacetimeTri T`. -/
theorem continuousOn_wHatOp {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q) (T : ℝ) :
    ContinuousOn (Function.uncurry (wHatOp q)) (spacetimeTri T) := by
  rcases lt_or_ge T 0 with hT | hT
  · rw [show spacetimeTri T = ∅ from charTri_eq_empty_of_neg hT]; exact continuousOn_empty _
  · have hqOp : IntegrableOn (qCLM q) (Ioc 0 ((2 * T) / 2)) volume := by
      rw [show (2 * T) / 2 = T by ring]; exact (hq T hT).mono_set Ioc_subset_Icc_self
    have hu : ContinuousOn (Function.uncurry (vtSumChar q)) (charTri (2 * T)) :=
      (continuousOn_vtXi hq (2 * T)).add (continuousOn_vtEta hq (2 * T))
    have hc1 := continuousOn_charIntegral hqOp hu (fun _ ↦ 0) (fun p ↦ (p.2 - p.1) / 2)
      (by fun_prop) (by fun_prop)
      (fun _ hp ↦ ⟨le_rfl, by linarith [hp.2.1], by linarith [hp.1, hp.2.2]⟩)
      (fun p _ ↦ p.1) (fun p τ ↦ p.1 + 2 * τ) (by fun_prop) (by fun_prop)
      fun _ hp _ hτ ↦ ⟨hp.1, by linarith [hτ.1], by linarith [hτ.2, hp.2.2]⟩
    have hc2 := continuousOn_charIntegral hqOp hu (fun _ ↦ 0) (fun p ↦ p.1 / 2)
      (by fun_prop) (by fun_prop)
      (fun _ hp ↦ ⟨le_rfl, by linarith [hp.1], by linarith [hp.2.1, hp.2.2]⟩)
      (fun p τ ↦ p.1 - 2 * τ) (fun p _ ↦ p.1) (by fun_prop) (by fun_prop)
      fun _ hp _ hτ ↦ ⟨by linarith [hτ.2], by linarith [hτ.1], hp.2.1.trans hp.2.2⟩
    have hc3 := continuousOn_charIntegral hqOp hu (fun p ↦ (p.2 - p.1) / 2) (fun p ↦ p.2 / 2)
      (by fun_prop) (by fun_prop)
      (fun _ hp ↦ ⟨by linarith [hp.2.1], by linarith [hp.1], by linarith [hp.2.2]⟩)
      (fun p τ ↦ p.2 - 2 * τ) (fun p _ ↦ p.2) (by fun_prop) (by fun_prop)
      fun _ hp _ hτ ↦ ⟨by linarith [hτ.2], by linarith [hτ.1, hp.2.1], hp.2.2⟩
    have hchar : ContinuousOn (Function.uncurry (wHatCharOp q)) (charTri (2 * T)) :=
      (((hc1.const_smul (-(1 / 2 : ℂ))).add (hc2.const_smul (1 / 2 : ℂ))).add
        (hc3.const_smul (-(1 / 2 : ℂ)))).congr fun _ _ ↦ rfl
    exact (hchar.comp (by fun_prop) (spacetimeTri_mapsTo_charTri T)).congr fun p _ ↦
      wHatOp_eq_wHatCharOp q p.1 p.2

private lemma norm_outer_wHat_piece_le {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {T a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbT : b ≤ T) {F : ℝ → OpMat n} {M : ℝ}
    (hF_cont : ContinuousOn F (Icc a b)) (hF_bound : ∀ τ ∈ Icc a b, ‖F τ‖ ≤ M) (hM : 0 ≤ M) :
    ‖∫ τ in a..b, (qCLM q τ).comp (F τ)‖ ≤ (∫ s in (0 : ℝ)..T, ‖qCLM q s‖) * M := by
  have hq_int : IntegrableOn (qCLM q) (Ioc a b) volume :=
    (hq.integrableOn_Icc ha hab).mono_set Ioc_subset_Icc_self
  have hmeas := continuous_comp_opMat_left.comp_aestronglyMeasurable
    (hq_int.aestronglyMeasurable.prodMk
      ((hF_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc))
  have hint_comp : IntervalIntegrable (fun τ ↦ ‖(qCLM q τ).comp (F τ)‖) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    refine (hq_int.norm.mul_const M).mono' hmeas.norm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    rw [norm_norm]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left (hF_bound τ (Ioc_subset_Icc_self hτ)) (norm_nonneg _))
  have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
    (f := fun τ ↦ (qCLM q τ).comp (F τ)) hab
  have h2 : ∫ τ in a..b, ‖(qCLM q τ).comp (F τ)‖ ≤ ∫ τ in a..b, ‖qCLM q τ‖ * M :=
    intervalIntegral.integral_mono_on hab hint_comp
      (((hq.intervalIntegrable ha (ha.trans hab)).norm).mul_const M) fun τ hτ ↦
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (hF_bound τ hτ) (norm_nonneg _))
  have h3 : ∫ τ in a..b, ‖qCLM q τ‖ ≤ ∫ s in (0 : ℝ)..T, ‖qCLM q s‖ := by
    rw [intervalIntegral.integral_of_le hab,
      intervalIntegral.integral_of_le (ha.trans (hab.trans hbT))]
    exact setIntegral_mono_set
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (ha.trans (hab.trans hbT))).mp
        (hq.intervalIntegrable le_rfl (ha.trans (hab.trans hbT))).norm)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall (Ioc_subset_Ioc ha hbT))
  rw [intervalIntegral.integral_mul_const] at h2
  exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right h3 hM))

private lemma norm_integral_qCLM_comp_vOp_le {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {T a b B : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbT : b ≤ T)
    (hB : ∀ y s, (y, s) ∈ spacetimeTri T → ‖wOp q y s‖ ≤ B)
    {γ₁ γ₂ : ℝ → ℝ} (hγ₁ : ContinuousOn γ₁ (Icc a b)) (hγ₂ : ContinuousOn γ₂ (Icc a b))
    (hmem : ∀ σ ∈ Icc a b, ((γ₂ σ - γ₁ σ) / 2, (γ₂ σ + γ₁ σ) / 2) ∈ spacetimeTri T) :
    ‖∫ σ in a..b, (qCLM q σ).comp (vOp q (γ₁ σ) (γ₂ σ))‖ ≤
      (∫ s in (0 : ℝ)..T, ‖qCLM q s‖) * B := by
  have hw_eq : ∀ σ, vOp q (γ₁ σ) (γ₂ σ) = wOp q ((γ₂ σ - γ₁ σ) / 2) ((γ₂ σ + γ₁ σ) / 2) :=
    fun σ ↦ by
      rw [wOp_def, show (γ₂ σ + γ₁ σ) / 2 - (γ₂ σ - γ₁ σ) / 2 = γ₁ σ by ring,
        show (γ₂ σ + γ₁ σ) / 2 + (γ₂ σ - γ₁ σ) / 2 = γ₂ σ by ring]
  have hcont_v : ContinuousOn (fun σ ↦ vOp q (γ₁ σ) (γ₂ σ)) (Icc a b) :=
    ((continuousOn_wOp hq T).comp
      (((hγ₂.sub hγ₁).div_const 2).prodMk ((hγ₂.add hγ₁).div_const 2)) hmem).congr
      fun σ _ ↦ hw_eq σ
  have hB_nn := (norm_nonneg (wOp q 0 0)).trans (hB 0 0 ⟨le_rfl, le_rfl, ha.trans (hab.trans hbT)⟩)
  exact norm_outer_wHat_piece_le hq ha hab hbT hcont_v
    (fun σ hσ ↦ (hw_eq σ).symm ▸ hB _ _ (hmem σ hσ)) hB_nn

private lemma norm_half_signed_sum3_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {c₁ c₂ c₃ : ℂ} {A B C : E} {M : ℝ} (hc₁ : ‖c₁‖ = 1 / 2) (hc₂ : ‖c₂‖ = 1 / 2)
    (hc₃ : ‖c₃‖ = 1 / 2) (hA : ‖A‖ ≤ M) (hB : ‖B‖ ≤ M) (hC : ‖C‖ ≤ M) :
    ‖c₁ • A + c₂ • B + c₃ • C‖ ≤ (3 / 2 : ℝ) * M := by
  calc ‖c₁ • A + c₂ • B + c₃ • C‖
      ≤ ‖c₁‖ * ‖A‖ + ‖c₂‖ * ‖B‖ + ‖c₃‖ * ‖C‖ :=
        (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (by rw [norm_smul, norm_smul])) (by rw [norm_smul]))
    _ ≤ (1 / 2 : ℝ) * M + (1 / 2 : ℝ) * M + (1 / 2 : ℝ) * M := by rw [hc₁, hc₂, hc₃]; gcongr
    _ = (3 / 2 : ℝ) * M := by ring

private lemma norm_vtSumChar_le {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {T ξ η B : ℝ} (hξη : ((η - ξ) / 2, (η + ξ) / 2) ∈ spacetimeTri T)
    (hB : ∀ y s, (y, s) ∈ spacetimeTri T → ‖wOp q y s‖ ≤ B) :
    ‖vtSumChar q ξ η‖ ≤ (3 / 2 : ℝ) * ((∫ s in (0 : ℝ)..T, ‖qCLM q s‖) * B) := by
  rcases hξη with ⟨h1, h2, h3⟩; dsimp only at h1 h2 h3
  have hI1 := norm_integral_qCLM_comp_vOp_le hq (a := 0) (b := (η - ξ) / 2)
    (γ₁ := fun _ ↦ ξ) (γ₂ := fun τ ↦ ξ + 2 * τ) le_rfl (by linarith) (by linarith) hB
    (by fun_prop) (by fun_prop)
    fun _ hσ ↦ ⟨by dsimp; linarith [hσ.1], by dsimp; linarith [hσ.1], by dsimp; linarith [hσ.2]⟩
  have hI2 := norm_integral_qCLM_comp_vOp_le hq (a := 0) (b := ξ / 2)
    (γ₁ := fun τ ↦ ξ - 2 * τ) (γ₂ := fun _ ↦ ξ) le_rfl (by linarith) (by linarith) hB
    (by fun_prop) (by fun_prop)
    fun _ hσ ↦ ⟨by dsimp; linarith [hσ.1], by dsimp; linarith [hσ.2], by dsimp; linarith [hσ.1]⟩
  have hI3 := norm_integral_qCLM_comp_vOp_le hq (a := (η - ξ) / 2) (b := η / 2)
    (γ₁ := fun τ ↦ η - 2 * τ) (γ₂ := fun _ ↦ η) (by linarith) (by linarith) (by linarith) hB
    (by fun_prop) (by fun_prop)
    fun _ hσ ↦ ⟨by dsimp; linarith [hσ.1], by dsimp; linarith [hσ.2], by dsimp; linarith [hσ.1]⟩
  rw [vtSumChar, vtXi_def, vtEta_def]
  exact norm_half_signed_sum3_le (by norm_num) (by norm_num) (by norm_num) hI1 hI2 hI3

/-- Uniform pointwise bound on $\widehat w(x, t)$ on `spacetimeTri T` in terms of
$\int_0^T \|q(s)\|\,ds$ and any uniform bound $B$ on $\|w\|$ over `spacetimeTri T`. -/
theorem norm_wHatOp_le {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {T x t B : ℝ} (hxt : (x, t) ∈ spacetimeTri T)
    (hB : ∀ y s, (y, s) ∈ spacetimeTri T → ‖wOp q y s‖ ≤ B) :
    ‖wHatOp q x t‖ ≤ (9 / 4 : ℝ) * (∫ s in (0 : ℝ)..T, ‖qCLM q s‖) ^ 2 * B := by
  rcases hxt with ⟨hx, hxt', htT⟩; dsimp only at hx hxt' htT
  have hT : 0 ≤ T := hx.trans (hxt'.trans htT)
  have hB_nn := (norm_nonneg (wOp q 0 0)).trans (hB 0 0 ⟨le_rfl, le_rfl, hT⟩)
  let I : ℝ := ∫ s in (0 : ℝ)..T, ‖qCLM q s‖
  let M : ℝ := (3 / 2 : ℝ) * (I * B)
  have hI_nn : 0 ≤ I := intervalIntegral.integral_nonneg hT fun _ _ ↦ norm_nonneg _
  have hM_nn : 0 ≤ M := by positivity
  have hvtCont : ∀ {a b : ℝ} {γ₁ γ₂ : ℝ → ℝ}, ContinuousOn (fun τ ↦ (γ₁ τ, γ₂ τ)) (Icc a b) →
      (∀ τ ∈ Icc a b, (γ₁ τ, γ₂ τ) ∈ charTri (2 * T)) →
      ContinuousOn (fun τ ↦ vtSumChar q (γ₁ τ) (γ₂ τ)) (Icc a b) := fun hc hm ↦
    (((continuousOn_vtXi hq (2 * T)).comp hc hm).add
      ((continuousOn_vtEta hq (2 * T)).comp hc hm)).congr fun _ _ ↦ rfl
  have h1 := norm_outer_wHat_piece_le hq (T := T) (a := 0) (b := x)
    (F := fun τ ↦ vtSumChar q (t - x) (t - x + 2 * τ)) le_rfl hx (hxt'.trans htT)
    (hvtCont (by fun_prop) fun _ hτ ↦ ⟨by linarith, by linarith [hτ.1], by linarith [hτ.2, htT]⟩)
    (fun τ hτ ↦ norm_vtSumChar_le hq (T := T) (ξ := t - x) (η := t - x + 2 * τ)
      ⟨by linarith [hτ.1], by linarith, by linarith [hτ.2, htT]⟩ hB) hM_nn
  have h2 := norm_outer_wHat_piece_le hq (T := T) (a := 0) (b := (t - x) / 2)
    (F := fun τ ↦ vtSumChar q (t - x - 2 * τ) (t - x)) le_rfl (by linarith) (by linarith)
    (hvtCont (by fun_prop) fun _ hτ ↦ ⟨by linarith [hτ.2], by linarith [hτ.1], by linarith⟩)
    (fun τ hτ ↦ norm_vtSumChar_le hq (T := T) (ξ := t - x - 2 * τ) (η := t - x)
      ⟨by linarith [hτ.1], by linarith [hτ.2], by linarith [hτ.1, htT]⟩ hB) hM_nn
  have h3 := norm_outer_wHat_piece_le hq (T := T) (a := x) (b := (t + x) / 2)
    (F := fun τ ↦ vtSumChar q (t + x - 2 * τ) (t + x)) hx (by linarith) (by linarith)
    (hvtCont (by fun_prop) fun _ hτ ↦ ⟨by linarith [hτ.2], by linarith [hτ.1], by linarith⟩)
    (fun τ hτ ↦ norm_vtSumChar_le hq (T := T) (ξ := t + x - 2 * τ) (η := t + x)
      ⟨by linarith [hτ.1], by linarith [hτ.2], by linarith [hτ.1, htT]⟩ hB) hM_nn
  rw [wHatOp_eq_wHatCharOp, wHatCharOp, show ((t + x) - (t - x)) / 2 = x by ring]
  calc ‖_‖ ≤ (3 / 2 : ℝ) * (I * M) :=
        norm_half_signed_sum3_le (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    _ = (9 / 4 : ℝ) * I ^ 2 * B := by simp only [M]; ring

/-- Uniform pointwise bound on $\widehat w(x, t)$ using
$b_4 = \sup_{\mathrm{spacetimeTri}\ T} \|w\|$. -/
theorem norm_wHatOp_le_sSup {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {T x t : ℝ} (hxt : (x, t) ∈ spacetimeTri T) :
    ‖wHatOp q x t‖ ≤
      (9 / 4 : ℝ) * (∫ s in (0 : ℝ)..T, ‖qCLM q s‖) ^ 2 *
        sSup ((fun p : ℝ × ℝ ↦ ‖wOp q p.1 p.2‖) '' spacetimeTri T) := by
  have hbdd : BddAbove ((fun p : ℝ × ℝ ↦ ‖wOp q p.1 p.2‖) '' spacetimeTri T) :=
    ((isCompact_spacetimeTri T).image_of_continuousOn
      ((continuousOn_wOp hq T).norm)).bddAbove
  exact norm_wHatOp_le hq hxt fun y s hys ↦ le_csSup hbdd ⟨(y, s), hys, rfl⟩

/-- Uniform pointwise bound on $\widehat w(x, t)$ expressed via `potentialBound q (2 * T)`. -/
theorem norm_wHatOp_le_potentialBound {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {T x t B : ℝ} (hxt : (x, t) ∈ spacetimeTri T)
    (hB : ∀ y s, (y, s) ∈ spacetimeTri T → ‖wOp q y s‖ ≤ B) :
    ‖wHatOp q x t‖ ≤ 9 * potentialBound q (2 * T) ^ 2 * B := by
  have hp : ∫ s in (0 : ℝ)..T, ‖qCLM q s‖ = 2 * potentialBound q (2 * T) := by
    rw [potentialBound_def, show (2 * T) / 2 = T by ring]; ring
  calc ‖wHatOp q x t‖
      ≤ (9 / 4 : ℝ) * (∫ s in (0 : ℝ)..T, ‖qCLM q s‖) ^ 2 * B := norm_wHatOp_le hq hxt hB
    _ = 9 * potentialBound q (2 * T) ^ 2 * B := by rw [hp]; ring

/-! ### 3. Expanded Formulas for $\tilde w_{tt}$ and $\tilde w_{xx}$ -/

private lemma integral_comp_right_const {n : ℕ} {f : ℝ → OpMat n} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) (A : OpMat n) :
    (∫ τ in a..b, (f τ).comp A) = (∫ τ in a..b, f τ).comp A := by
  let L : OpMat n →L[ℂ] OpMat n :=
    (ContinuousLinearMap.compL ℂ (Vec n) (Vec n) (Vec n)).flip A
  exact L.intervalIntegral_comp_comm hf

private lemma intervalIntegrable_clm_comp {n : ℕ} (L : OpMat n →L[ℂ] OpMat n)
    {f : ℝ → OpMat n} {a b : ℝ} (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun x ↦ L (f x)) volume a b :=
  ⟨L.integrable_comp hf.1, L.integrable_comp hf.2⟩

private lemma intervalIntegrable_qCLM_comp_const {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (A : OpMat n) :
    IntervalIntegrable (fun τ ↦ (qCLM q τ).comp A) volume a b :=
  intervalIntegrable_clm_comp ((ContinuousLinearMap.compL ℂ (Vec n) (Vec n) (Vec n)).flip A)
    (hq.intervalIntegrable ha hb)

private lemma integral_qCLM_comp_sub_const {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {g : ℝ → OpMat n} (A : OpMat n)
    (hg : IntervalIntegrable (fun τ ↦ (qCLM q τ).comp (g τ)) volume a b) :
    ∫ τ in a..b, (qCLM q τ).comp (g τ - A) =
      (∫ τ in a..b, (qCLM q τ).comp (g τ)) - (∫ τ in a..b, qCLM q τ).comp A := by
  simp_rw [ContinuousLinearMap.comp_sub]
  rw [intervalIntegral.integral_sub hg (intervalIntegrable_qCLM_comp_const hq ha hb A),
    integral_comp_right_const (hq.intervalIntegrable ha hb)]

private lemma integral_qCLM_comp_const_sub {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (A : OpMat n) {g : ℝ → OpMat n}
    (hg : IntervalIntegrable (fun τ ↦ (qCLM q τ).comp (g τ)) volume a b) :
    ∫ τ in a..b, (qCLM q τ).comp (A - g τ) =
      (∫ τ in a..b, qCLM q τ).comp A - ∫ τ in a..b, (qCLM q τ).comp (g τ) := by
  simp_rw [ContinuousLinearMap.comp_sub]
  rw [intervalIntegral.integral_sub (intervalIntegrable_qCLM_comp_const hq ha hb A) hg,
    integral_comp_right_const (hq.intervalIntegrable ha hb)]

/-- Exact expanded formula for $\tilde w_{tt}(x, t)$ matching `\eqref{w-tt}` with corrected
non-commuting matrix order and integration limits `(0..x)` and `(x..(t+x)/2)` whenever the three
quadratic convolution integrands are locally integrable at `(x, t)`. -/
theorem wtTT_eq {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {x t : ℝ} (hx : 0 ≤ x) (hxt : x ≤ t)
    (hint1 : IntervalIntegrable (fun τ ↦ (qCLM q τ).comp (qCLM q ((t - x) / 2 + τ))) volume 0 x)
    (hint2 : IntervalIntegrable (fun τ ↦ (qCLM q τ).comp (qCLM q ((t - x) / 2 - τ)))
      volume 0 ((t - x) / 2))
    (hint3 : IntervalIntegrable (fun τ ↦ (qCLM q τ).comp (qCLM q ((t + x) / 2 - τ)))
      volume x ((t + x) / 2)) :
    wtTT q x t =
      (1 / 4 : ℂ) • (qCLM q ((t - x) / 2)).comp (wOp q ((t - x) / 2) ((t - x) / 2)) -
      (1 / 4 : ℂ) • (qCLM q ((t + x) / 2)).comp (wOp q ((t + x) / 2) ((t + x) / 2)) +
      (1 / 8 : ℂ) •
        ((∫ τ in x..((t + x) / 2), qCLM q τ).comp (qCLM q ((t + x) / 2)) -
          (∫ τ in (0 : ℝ)..x, qCLM q τ).comp (qCLM q ((t - x) / 2)) -
          (∫ τ in (0 : ℝ)..((t - x) / 2), qCLM q τ).comp (qCLM q ((t - x) / 2)) +
          (∫ τ in (0 : ℝ)..x, (qCLM q τ).comp (qCLM q ((t - x) / 2 + τ))) +
          (∫ τ in (0 : ℝ)..((t - x) / 2), (qCLM q τ).comp (qCLM q ((t - x) / 2 - τ))) -
          (∫ τ in x..((t + x) / 2), (qCLM q τ).comp (qCLM q ((t + x) / 2 - τ)))) +
      wHatOp q x t := by
  have hx' : ((t + x) - (t - x)) / 2 = x := by ring
  have hw_xi : vOp q 0 (t - x) = wOp q ((t - x) / 2) ((t - x) / 2) := by
    rw [wOp_def, sub_self, show (t - x) / 2 + (t - x) / 2 = t - x by ring]
  have hw_eta : vOp q 0 (t + x) = wOp q ((t + x) / 2) ((t + x) / 2) := by
    rw [wOp_def, sub_self, show (t + x) / 2 + (t + x) / 2 = t + x by ring]
  have hw_xt : vOp q (t - x) (t + x) = wOp q x t := rfl
  have hi1 := integral_qCLM_comp_sub_const hq le_rfl hx (qCLM q ((t - x) / 2)) hint1
  have hi2 := integral_qCLM_comp_sub_const hq le_rfl (show 0 ≤ (t - x) / 2 by linarith)
    (qCLM q ((t - x) / 2)) hint2
  have hi3 := integral_qCLM_comp_const_sub hq hx (show 0 ≤ (t + x) / 2 by linarith)
    (qCLM q ((t + x) / 2)) hint3
  rw [wtTT_def, vtXiXi_def, vtEtaEta_def, vXiEta_def, hx', hw_xi, hw_eta, hw_xt, hi1, hi2, hi3,
    wHatOp_def]
  have hcomb : ∀ W A B C D E F : OpMat n,
      ((1 / 4 : ℂ) • (W + A) + C + E) + ((1 / 4 : ℂ) • (W - B) + D + F) +
        (2 : ℂ) • (-(1 / 4 : ℂ)) • W =
      (1 / 4 : ℂ) • A - (1 / 4 : ℂ) • B + (C + D) + (E + F) := fun _ _ _ _ _ _ _ ↦ by module
  rw [hcomb]; simp only [smul_add, smul_sub]; norm_num; abel

/-- Exact expanded formula for $\tilde w_{xx}(x, t)$ matching `\eqref{w-tt}` plus
$q(x) w(x, t)$. -/
theorem wtXX_eq {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {x t : ℝ} (hx : 0 ≤ x) (hxt : x ≤ t)
    (hint1 : IntervalIntegrable (fun τ ↦ (qCLM q τ).comp (qCLM q ((t - x) / 2 + τ))) volume 0 x)
    (hint2 : IntervalIntegrable (fun τ ↦ (qCLM q τ).comp (qCLM q ((t - x) / 2 - τ)))
      volume 0 ((t - x) / 2))
    (hint3 : IntervalIntegrable (fun τ ↦ (qCLM q τ).comp (qCLM q ((t + x) / 2 - τ)))
      volume x ((t + x) / 2)) :
    wtXX q x t =
      (1 / 4 : ℂ) • (qCLM q ((t - x) / 2)).comp (wOp q ((t - x) / 2) ((t - x) / 2)) -
      (1 / 4 : ℂ) • (qCLM q ((t + x) / 2)).comp (wOp q ((t + x) / 2) ((t + x) / 2)) +
      (1 / 8 : ℂ) •
        ((∫ τ in x..((t + x) / 2), qCLM q τ).comp (qCLM q ((t + x) / 2)) -
          (∫ τ in (0 : ℝ)..x, qCLM q τ).comp (qCLM q ((t - x) / 2)) -
          (∫ τ in (0 : ℝ)..((t - x) / 2), qCLM q τ).comp (qCLM q ((t - x) / 2)) +
          (∫ τ in (0 : ℝ)..x, (qCLM q τ).comp (qCLM q ((t - x) / 2 + τ))) +
          (∫ τ in (0 : ℝ)..((t - x) / 2), (qCLM q τ).comp (qCLM q ((t - x) / 2 - τ))) -
          (∫ τ in x..((t + x) / 2), (qCLM q τ).comp (qCLM q ((t + x) / 2 - τ)))) +
      wHatOp q x t + (qCLM q x).comp (wOp q x t) := by
  rw [wtXX_def, wtTT_eq hq hx hxt hint1 hint2 hint3]

/-! ### 4. Affine-Shear Integrability and Fubini--FTC Identities -/

private lemma integrable_opMat_prod {n : ℕ} {f g : ℝ → OpMat n}
    (hf : Integrable f volume) (hg : Integrable g volume) :
    Integrable (fun p : ℝ × ℝ ↦ (f p.1).comp (g p.2)) volume := by
  rw [Measure.volume_eq_prod]
  exact (hf.norm.mul_prod hg.norm).mono'
    (continuous_comp_opMat_left.comp_aestronglyMeasurable
      (hf.aestronglyMeasurable.comp_fst.prodMk hg.aestronglyMeasurable.comp_snd))
    (Eventually.of_forall fun p ↦ ContinuousLinearMap.opNorm_comp_le (f p.1) (g p.2))

private lemma measurePreserving_smul_haar (a : ℝ) (ha : a ≠ 0) :
    MeasurePreserving (a • · : ℝ → ℝ) volume (ENNReal.ofReal |a|⁻¹ • (volume : Measure ℝ)) :=
  ⟨measurable_const_smul _, by rw [Measure.map_addHaar_smul volume ha]; simp⟩

private lemma integrable_comp_affine_shear {F : Type*} [NormedAddCommGroup F]
    {f : ℝ × ℝ → F} (hf : Integrable f volume) {a : ℝ} (b c : ℝ) (ha : a ≠ 0) :
    Integrable (fun p : ℝ × ℝ ↦ f (p.2, a * p.1 + b * p.2 + c)) volume := by
  have hf' : Integrable f (volume.prod volume) := by rwa [← Measure.volume_eq_prod]
  rcases eq_or_ne b 0 with rfl | hb
  · have h1 : Integrable (fun p : ℝ × ℝ ↦ f (p.1, p.2 + c))
        ((volume : Measure ℝ).prod (ENNReal.ofReal |a|⁻¹ • (volume : Measure ℝ))) := by
      rw [Measure.prod_smul_right]
      exact (((MeasurePreserving.id (volume : Measure ℝ)).prod
        (measurePreserving_add_right volume c)).integrable_comp_of_integrable hf').smul_measure
        ENNReal.ofReal_ne_top
    have h2 := ((MeasurePreserving.id (volume : Measure ℝ)).prod
      (measurePreserving_smul_haar a ha)).integrable_comp_of_integrable h1
    have hfin := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
      (ν := (volume : Measure ℝ))).integrable_comp_of_integrable h2
    rw [Measure.volume_eq_prod]
    exact hfin.congr (Eventually.of_forall fun p ↦ by
      dsimp [Function.comp_apply, Prod.map, Prod.swap]; rw [zero_mul, add_zero])
  · have hmp1 := (measurePreserving_smul_haar a ha).prod (measurePreserving_smul_haar b hb)
    have hmp2 : MeasurePreserving (fun p : ℝ × ℝ ↦ (p.2, p.2 + p.1))
        (volume.prod volume) (volume.prod volume) :=
      (measurePreserving_prod_add (volume : Measure ℝ) volume).comp
        (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)))
    have hmp3 : MeasurePreserving (fun p : ℝ × ℝ ↦ (b⁻¹ * p.1, p.2 + c)) (volume.prod volume)
        ((ENNReal.ofReal |b⁻¹|⁻¹ • (volume : Measure ℝ)).prod volume) :=
      (measurePreserving_smul_haar b⁻¹ (inv_ne_zero hb)).prod
        (measurePreserving_add_right volume c)
    have hf_s3 : Integrable f ((ENNReal.ofReal |b⁻¹|⁻¹ • (volume : Measure ℝ)).prod volume) := by
      rw [Measure.prod_smul_left]; exact hf'.smul_measure ENNReal.ofReal_ne_top
    have hf1 := hmp2.integrable_comp_of_integrable (hmp3.integrable_comp_of_integrable hf_s3)
    have hf1_s : Integrable (fun p : ℝ × ℝ ↦ f (b⁻¹ * p.2, p.2 + p.1 + c))
        ((ENNReal.ofReal |a|⁻¹ • (volume : Measure ℝ)).prod
          (ENNReal.ofReal |b|⁻¹ • (volume : Measure ℝ))) := by
      rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]
      exact hf1.smul_measure (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    have hfin := hmp1.integrable_comp_of_integrable hf1_s
    rw [Measure.volume_eq_prod]
    exact hfin.congr (Eventually.of_forall fun p ↦ by
      dsimp [Function.comp_apply, Prod.map]; congr 2 <;> [field_simp; ring])

lemma integrableOn_qCLM_affine_shear {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {R a b c : ℝ} (hR : 0 ≤ R) (ha : a ≠ 0)
    {D : Set (ℝ × ℝ)} (hD_meas : MeasurableSet D)
    (hD : ∀ p ∈ D, p.2 ∈ Icc 0 R ∧ a * p.1 + b * p.2 + c ∈ Icc 0 R) :
    IntegrableOn (fun p : ℝ × ℝ ↦ (qCLM q p.2).comp (qCLM q (a * p.1 + b * p.2 + c)))
      D volume := by
  let qCut : ℝ → OpMat n := (Icc 0 R).indicator (qCLM q)
  have hqCut : Integrable qCut volume := (integrable_indicator_iff measurableSet_Icc).mpr (hq R hR)
  refine ((integrable_comp_affine_shear (integrable_opMat_prod hqCut hqCut) b c ha).integrableOn
    (s := D)).congr_fun (fun p hp ↦ ?_) hD_meas
  rcases hD p hp with ⟨hp1, hp2⟩
  dsimp only [qCut]; rw [indicator_of_mem hp1, indicator_of_mem hp2]

private lemma integrableOn_qCLM_comp_continuous {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {R : ℝ} (hR : 0 ≤ R)
    {D K : Set (ℝ × ℝ)} (hD_meas : MeasurableSet D) (hK_comp : IsCompact K) (hDK : D ⊆ K)
    (hD_snd : ∀ p ∈ D, p.2 ∈ Icc 0 R) {H : ℝ × ℝ → OpMat n} (hH : ContinuousOn H K) :
    IntegrableOn (fun p : ℝ × ℝ ↦ (qCLM q p.2).comp (H p)) D volume := by
  have hqCut : Integrable ((Icc 0 R).indicator (qCLM q)) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr (hq R hR)
  obtain ⟨r, hr⟩ := (hK_comp.image continuous_fst).isBounded.subset_closedBall 0
  have hbox : Integrable (fun p : ℝ × ℝ ↦
      (Icc (-r) r).indicator (fun _ ↦ (1 : ℝ)) p.1 • (Icc 0 R).indicator (qCLM q) p.2)
      (volume.prod volume) :=
    ((integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (hs := by simp))).smul_prod hqCut
  rw [← Measure.volume_eq_prod] at hbox
  have hqD : IntegrableOn (fun p : ℝ × ℝ ↦ qCLM q p.2) D volume :=
    ((hbox.integrableOn (s := K ∩ (univ ×ˢ Icc 0 R))).congr_fun (fun p hp ↦ by
      have hb := hr ⟨p, hp.1, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at hb
      have hb' : p.1 ∈ Icc (-r) r := hb
      simp only [indicator_of_mem hb', one_smul, indicator_of_mem (hp.2.2 : p.2 ∈ Icc 0 R)])
      (hK_comp.measurableSet.inter (MeasurableSet.univ.prod measurableSet_Icc))).mono_set
      fun p hp ↦ ⟨hDK hp, trivial, hD_snd p hp⟩
  obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hH
  refine (hqD.norm.mul_const (max M 0)).mono'
    (continuous_comp_opMat_left.comp_aestronglyMeasurable
      (hqD.aestronglyMeasurable.prodMk ((hH.mono hDK).aestronglyMeasurable hD_meas))) ?_
  filter_upwards [ae_restrict_mem hD_meas] with p hp
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_left ((hM p (hDK hp)).trans (le_max_left M 0)) (norm_nonneg _))

lemma fubini_intervalIntegral_region {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b u v : ℝ} (hab : a ≤ b) (huv : u ≤ v) {c d e f : ℝ → ℝ}
    (hc_le : ∀ x ∈ Ioo a b, c x ≤ d x) (he_le : ∀ τ ∈ Ioo u v, e τ ≤ f τ)
    {D : Set (ℝ × ℝ)} (hD_meas : MeasurableSet D) (hD_sub : D ⊆ Ioo a b ×ˢ Ioo u v)
    (hslice_x : ∀ x ∈ Ioo a b, ∀ τ, (x, τ) ∈ D ↔ τ ∈ Ioo (c x) (d x))
    (hslice_τ : ∀ τ ∈ Ioo u v, ∀ x, (x, τ) ∈ D ↔ x ∈ Ioo (e τ) (f τ))
    {F : ℝ × ℝ → E} (hF : IntegrableOn F D volume) :
    IntervalIntegrable (fun x ↦ ∫ τ in (c x)..(d x), F (x, τ)) volume a b ∧
      IntervalIntegrable (fun τ ↦ ∫ x in (e τ)..(f τ), F (x, τ)) volume u v ∧
      (∫ x in a..b, ∫ τ in (c x)..(d x), F (x, τ)) =
        ∫ τ in u..v, ∫ x in (e τ)..(f τ), F (x, τ) := by
  have hFi : Integrable (D.indicator F) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]; exact (integrable_indicator_iff hD_meas).mpr hF
  have hx_eq : ∀ x ∈ Ioo a b, ∫ τ in (c x)..(d x), F (x, τ) = ∫ τ, D.indicator F (x, τ) := by
    intro x hx
    have hfun : (fun τ ↦ D.indicator F (x, τ)) = (Ioo (c x) (d x)).indicator (fun τ ↦ F (x, τ)) :=
      funext fun τ ↦ by
        by_cases hτ : τ ∈ Ioo (c x) (d x)
        · rw [indicator_of_mem ((hslice_x x hx τ).mpr hτ), indicator_of_mem hτ]
        · rw [indicator_of_notMem (fun h ↦ hτ ((hslice_x x hx τ).mp h)), indicator_of_notMem hτ]
    rw [hfun, MeasureTheory.integral_indicator measurableSet_Ioo,
      setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (hc_le x hx)]
  have hτ_eq : ∀ τ ∈ Ioo u v, ∫ x in (e τ)..(f τ), F (x, τ) = ∫ x, D.indicator F (x, τ) := by
    intro τ hτ
    have hfun : (fun x ↦ D.indicator F (x, τ)) = (Ioo (e τ) (f τ)).indicator (fun x ↦ F (x, τ)) :=
      funext fun x ↦ by
        by_cases hx : x ∈ Ioo (e τ) (f τ)
        · rw [indicator_of_mem ((hslice_τ τ hτ x).mpr hx), indicator_of_mem hx]
        · rw [indicator_of_notMem (fun h ↦ hx ((hslice_τ τ hτ x).mp h)), indicator_of_notMem hx]
    rw [hfun, MeasureTheory.integral_indicator measurableSet_Ioo,
      setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (he_le τ hτ)]
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
      ((hFi.integral_prod_left.integrableOn.congr_fun (fun x hx ↦ (hx_eq x hx).symm)
        measurableSet_Ioo).congr_set_ae Ioo_ae_eq_Ioc.symm),
    (intervalIntegrable_iff_integrableOn_Ioc_of_le huv).mpr
      ((hFi.integral_prod_right.integrableOn.congr_fun (fun τ hτ ↦ (hτ_eq τ hτ).symm)
        measurableSet_Ioo).congr_set_ae Ioo_ae_eq_Ioc.symm), ?_⟩
  have hL : ∫ x in a..b, ∫ τ in (c x)..(d x), F (x, τ) =
      ∫ p, D.indicator F p ∂(volume.prod volume) := by
    have hind : (Ioo a b).indicator (fun x ↦ ∫ τ, D.indicator F (x, τ)) =
        fun x ↦ ∫ τ, D.indicator F (x, τ) := funext fun x ↦ by
      by_cases hx : x ∈ Ioo a b
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx, integral_eq_zero_of_ae (Eventually.of_forall fun τ ↦
          indicator_of_notMem (fun h ↦ hx (hD_sub h).1) _)]
    rw [intervalIntegral.integral_of_le hab, ← setIntegral_congr_set Ioo_ae_eq_Ioc,
      setIntegral_congr_fun measurableSet_Ioo hx_eq,
      ← MeasureTheory.integral_indicator measurableSet_Ioo, hind,
      ← MeasureTheory.integral_prod _ hFi]
  have hR : ∫ τ in u..v, ∫ x in (e τ)..(f τ), F (x, τ) =
      ∫ p, D.indicator F p ∂(volume.prod volume) := by
    have hind : (Ioo u v).indicator (fun τ ↦ ∫ x, D.indicator F (x, τ)) =
        fun τ ↦ ∫ x, D.indicator F (x, τ) := funext fun τ ↦ by
      by_cases hτ : τ ∈ Ioo u v
      · rw [indicator_of_mem hτ]
      · rw [indicator_of_notMem hτ, integral_eq_zero_of_ae (Eventually.of_forall fun x ↦
          indicator_of_notMem (fun h ↦ hτ (hD_sub h).2) _)]
    rw [intervalIntegral.integral_of_le huv, ← setIntegral_congr_set Ioo_ae_eq_Ioc,
      setIntegral_congr_fun measurableSet_Ioo hτ_eq,
      ← MeasureTheory.integral_indicator measurableSet_Ioo, hind,
      ← MeasureTheory.integral_prod_symm _ hFi]
  exact hL.trans hR.symm

lemma measurableSet_Ioo_region {a b : ℝ} {c d : ℝ → ℝ} (hc : Continuous c)
    (hd : Continuous d) :
    MeasurableSet {p : ℝ × ℝ | a < p.1 ∧ p.1 < b ∧ c p.1 < p.2 ∧ p.2 < d p.1} := by
  have heq : {p : ℝ × ℝ | a < p.1 ∧ p.1 < b ∧ c p.1 < p.2 ∧ p.2 < d p.1} =
      ({p : ℝ × ℝ | a < p.1} ∩ {p : ℝ × ℝ | p.1 < b}) ∩
      ({p : ℝ × ℝ | c p.1 < p.2} ∩ {p : ℝ × ℝ | p.2 < d p.1}) := by ext p; simp [and_assoc]
  rw [heq]
  exact ((measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_lt measurable_fst measurable_const)).inter
    ((measurableSet_lt (hc.measurable.comp measurable_fst) measurable_snd).inter
      (measurableSet_lt measurable_snd (hd.measurable.comp measurable_fst)))

private lemma intervalIntegrable_qCLM_affine {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {a b α c : ℝ} (hα : α ≠ 0)
    (ha : 0 ≤ α * a + c) (hb : 0 ≤ α * b + c) :
    IntervalIntegrable (fun x ↦ qCLM q (α * x + c)) volume a b := by
  have h1 := ((hq.intervalIntegrable ha hb).comp_add_right c).comp_mul_left (c := α)
  have he1 : (α * a + c - c) / α = a := by field_simp; ring
  have he2 : (α * b + c - c) / α = b := by field_simp; ring
  rwa [he1, he2] at h1

private lemma intervalIntegrable_qCLM_affine_comp_cont {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {a b α c : ℝ} (hab : a ≤ b) (hα : α ≠ 0)
    (hnonneg : ∀ x ∈ Icc a b, 0 ≤ α * x + c) {u : ℝ → OpMat n} (hu : ContinuousOn u (Icc a b)) :
    IntervalIntegrable (fun x ↦ (qCLM q (α * x + c)).comp (u x)) volume a b := by
  have hq_on := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
    (intervalIntegrable_qCLM_affine hq hα (hnonneg a (left_mem_Icc.mpr hab))
      (hnonneg b (right_mem_Icc.mpr hab)))
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  refine (hq_on.norm.mul_const (max M 0)).mono'
    (continuous_comp_opMat_left.comp_aestronglyMeasurable
      (hq_on.aestronglyMeasurable.prodMk
        ((hu.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_left ((hM x (Ioc_subset_Icc_self hx)).trans (le_max_left M 0))
      (norm_nonneg _))

private lemma intervalIntegral_qCLM_comp_pull {n : ℕ} {f : ℝ → OpMat n} {a b : ℝ}
    (A : OpMat n) (hf : IntervalIntegrable f volume a b) :
    ∫ x in a..b, A.comp (f x) = A.comp (∫ x in a..b, f x) :=
  ((ContinuousLinearMap.compL ℂ (Vec n) (Vec n) (Vec n)) A).intervalIntegral_comp_comm hf

lemma intervalIntegrable_smul_opMat {n : ℕ} (c : ℂ) {f : ℝ → OpMat n} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun x ↦ c • f x) volume a b :=
  intervalIntegrable_clm_comp (c • ContinuousLinearMap.id ℂ (OpMat n)) hf

lemma continuousOn_vOp_pair {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {R a b : ℝ} {γ₁ γ₂ : ℝ → ℝ} (hγ₁ : ContinuousOn γ₁ (Icc a b)) (hγ₂ : ContinuousOn γ₂ (Icc a b))
    (hmem : ∀ τ ∈ Icc a b, (γ₁ τ, γ₂ τ) ∈ charTri R) :
    ContinuousOn (fun τ ↦ vOp q (γ₁ τ) (γ₂ τ)) (Icc a b) :=
  ((continuousOn_vOp hq R).comp (hγ₁.prodMk hγ₂) hmem).congr fun _ _ ↦ rfl

lemma intervalIntegrable_quarter_qCLM_vOp {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {R a b α c : ℝ} (hab : a ≤ b) (hα : α ≠ 0)
    (hnonneg : ∀ x ∈ Icc a b, 0 ≤ α * x + c) {γ₁ γ₂ : ℝ → ℝ}
    (hγ₁ : ContinuousOn γ₁ (Icc a b)) (hγ₂ : ContinuousOn γ₂ (Icc a b))
    (hmem : ∀ x ∈ Icc a b, (γ₁ x, γ₂ x) ∈ charTri R) :
    IntervalIntegrable (fun x ↦ (1 / 4 : ℂ) • (qCLM q (α * x + c)).comp (vOp q (γ₁ x) (γ₂ x)))
      volume a b :=
  intervalIntegrable_smul_opMat (1 / 4 : ℂ)
    (intervalIntegrable_qCLM_affine_comp_cont hq hab hα hnonneg
      (continuousOn_vOp_pair hq hγ₁ hγ₂ hmem))

private lemma continuousOn_vtSumChar_diag_xi {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {τ a b : ℝ} (hτ : 0 ≤ τ) (ha : 0 ≤ a) :
    ContinuousOn (fun x ↦ vtSumChar q x (x + 2 * τ)) (Icc a b) := by
  have hγ : ContinuousOn (fun x : ℝ ↦ (x, x + 2 * τ)) (Icc a b) :=
    continuousOn_id.prodMk (continuousOn_id.add continuousOn_const)
  have hm : MapsTo (fun x : ℝ ↦ (x, x + 2 * τ)) (Icc a b) (charTri (b + 2 * τ)) :=
    fun _ hx ↦ ⟨ha.trans hx.1, by linarith, by linarith [hx.2]⟩
  exact (((continuousOn_vtXi hq (b + 2 * τ)).comp hγ hm).add
    ((continuousOn_vtEta hq (b + 2 * τ)).comp hγ hm)).congr fun _ _ ↦ rfl

private lemma intervalIntegrable_vXi_add_vEta_diag_xi {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {τ a b : ℝ} (hτ : 0 ≤ τ) (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun x ↦ vXi q x (x + 2 * τ) + vEta q x (x + 2 * τ)) volume a b := by
  have hq1 := intervalIntegrable_qCLM_affine hq (a := a) (b := b) (α := 1 / 2) (c := 0)
    (by norm_num) (by linarith) (by linarith)
  have hq2 := intervalIntegrable_qCLM_affine hq (a := a) (b := b) (α := 1 / 2) (c := τ)
    (by norm_num) (by linarith) (by linarith)
  have hq_ab : IntervalIntegrable
      (fun x ↦ (1 / 4 : ℂ) • (qCLM q (x / 2) - qCLM q (x / 2 + τ))) volume a b :=
    (intervalIntegrable_smul_opMat (1 / 4 : ℂ) (hq1.sub hq2)).congr fun x _ ↦ by
      rw [show (1 / 2 : ℝ) * x + 0 = x / 2 by ring, show (1 / 2 : ℝ) * x + τ = x / 2 + τ by ring]
  have hvt := continuousOn_vtSumChar_diag_xi hq hτ ha (b := b)
  refine (hq_ab.add (hvt.intervalIntegrable_of_Icc hab)).congr fun x _ ↦ ?_
  dsimp only [vtSumChar, Pi.add_apply]
  rw [vXi_def, vEta_def, show (x + 2 * τ) / 2 = x / 2 + τ by ring]; module

lemma inner_diag_xi_integral {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {τ a b : ℝ} (hτ : 0 ≤ τ) (ha : 0 ≤ a) (hab : a ≤ b) :
    (1 / 8 : ℂ) • (∫ x in a..b, (qCLM q τ).comp (qCLM q (x / 2 + τ) - qCLM q (x / 2))) +
      (1 / 4 : ℂ) • (∫ x in a..b, (qCLM q τ).comp (-(2 : ℂ) • vtSumChar q x (x + 2 * τ))) =
      (-(1 / 2 : ℂ)) • (qCLM q τ).comp (vOp q b (b + 2 * τ) - vOp q a (a + 2 * τ)) := by
  let L := (ContinuousLinearMap.compL ℂ (Vec n) (Vec n) (Vec n)) (qCLM q τ)
  have hq1 := intervalIntegrable_qCLM_affine hq (a := a) (b := b) (α := 1 / 2) (c := τ)
    (by norm_num) (by linarith) (by linarith)
  have hq2 := intervalIntegrable_qCLM_affine hq (a := a) (b := b) (α := 1 / 2) (c := 0)
    (by norm_num) (by linarith) (by linarith)
  have hiq : IntervalIntegrable
      (fun x ↦ (qCLM q τ).comp (qCLM q (x / 2 + τ) - qCLM q (x / 2))) volume a b :=
    (intervalIntegrable_clm_comp L (hq1.sub hq2)).congr fun x _ ↦ by
      rw [show (1 / 2 : ℝ) * x + τ = x / 2 + τ by ring, show (1 / 2 : ℝ) * x + 0 = x / 2 by ring]
      rfl
  have hvt : ContinuousOn (fun x ↦ -(2 : ℂ) • vtSumChar q x (x + 2 * τ)) (Icc a b) :=
    (continuousOn_vtSumChar_diag_xi hq hτ ha (b := b)).const_smul (-(2 : ℂ))
  have hivt : IntervalIntegrable
      (fun x ↦ (qCLM q τ).comp (-(2 : ℂ) • vtSumChar q x (x + 2 * τ))) volume a b :=
    intervalIntegrable_clm_comp L (hvt.intervalIntegrable_of_Icc hab)
  have h_ab := intervalIntegrable_vXi_add_vEta_diag_xi hq hτ ha hab
  have hsub : ∫ x in a..b, (vXi q x (x + 2 * τ) + vEta q x (x + 2 * τ)) =
      vOp q b (b + 2 * τ) - vOp q a (a + 2 * τ) := by
    rw [← intervalIntegral.integral_interval_sub_left
        (intervalIntegrable_vXi_add_vEta_diag_xi hq hτ le_rfl (ha.trans hab))
        (intervalIntegrable_vXi_add_vEta_diag_xi hq hτ le_rfl ha),
      ← vOp_diag_xi_sub_zero hq hτ (ha.trans hab), ← vOp_diag_xi_sub_zero hq hτ ha]; abel
  rw [← intervalIntegral.integral_smul, ← intervalIntegral.integral_smul,
    ← intervalIntegral.integral_add (intervalIntegrable_smul_opMat (1 / 8 : ℂ) hiq)
      (intervalIntegrable_smul_opMat (1 / 4 : ℂ) hivt),
    ← hsub, ← intervalIntegral_qCLM_comp_pull (qCLM q τ) h_ab, ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  simp only [vtSumChar, vXi_def, vEta_def, show (x + 2 * τ) / 2 = x / 2 + τ by ring,
    ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_smul]
  module

lemma inner_diag_eta_integral {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {τ a b : ℝ} (hτ : 0 ≤ τ) (ha : 2 * τ ≤ a) (hab : a ≤ b) :
    (1 / 8 : ℂ) • (∫ y in a..b, (qCLM q τ).comp (qCLM q (y / 2) - qCLM q (y / 2 - τ))) +
      (1 / 4 : ℂ) • (∫ y in a..b, (qCLM q τ).comp (-(2 : ℂ) • vtSumChar q (y - 2 * τ) y)) =
      (-(1 / 2 : ℂ)) • (qCLM q τ).comp (vOp q (b - 2 * τ) b - vOp q (a - 2 * τ) a) := by
  have h1 := inner_diag_xi_integral hq hτ (a := a - 2 * τ) (b := b - 2 * τ)
    (by linarith) (by linarith)
  have hs1 := intervalIntegral.integral_comp_sub_right
    (fun x ↦ (qCLM q τ).comp (qCLM q (x / 2 + τ) - qCLM q (x / 2))) (a := a) (b := b) (2 * τ)
  have hs2 := intervalIntegral.integral_comp_sub_right
    (fun x ↦ (qCLM q τ).comp (-(2 : ℂ) • vtSumChar q x (x + 2 * τ))) (a := a) (b := b) (2 * τ)
  have hc1 : ∫ y in a..b, (qCLM q τ).comp (qCLM q ((y - 2 * τ) / 2 + τ) -
      qCLM q ((y - 2 * τ) / 2)) =
      ∫ y in a..b, (qCLM q τ).comp (qCLM q (y / 2) - qCLM q (y / 2 - τ)) :=
    intervalIntegral.integral_congr fun y _ ↦ by
      rw [show (y - 2 * τ) / 2 + τ = y / 2 by ring, show (y - 2 * τ) / 2 = y / 2 - τ by ring]
  have hc2 : ∫ y in a..b,
      (qCLM q τ).comp (-(2 : ℂ) • vtSumChar q (y - 2 * τ) (y - 2 * τ + 2 * τ)) =
      ∫ y in a..b, (qCLM q τ).comp (-(2 : ℂ) • vtSumChar q (y - 2 * τ) y) :=
    intervalIntegral.integral_congr fun y _ ↦ by rw [sub_add_cancel]
  rwa [← hs1, ← hs2, hc1, hc2, sub_add_cancel, sub_add_cancel] at h1

lemma inner_diag_eta_integral_pos {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {τ a b : ℝ} (hτ : 0 ≤ τ) (ha : 2 * τ ≤ a) (hab : a ≤ b) :
    (1 / 8 : ℂ) • (∫ y in a..b, (qCLM q τ).comp (qCLM q (y / 2 - τ) - qCLM q (y / 2))) +
      (1 / 4 : ℂ) • (∫ y in a..b, (qCLM q τ).comp ((2 : ℂ) • vtSumChar q (y - 2 * τ) y)) =
      (1 / 2 : ℂ) • (qCLM q τ).comp (vOp q (b - 2 * τ) b - vOp q (a - 2 * τ) a) := by
  have hneg := congrArg Neg.neg (inner_diag_eta_integral hq hτ ha hab)
  have h1 : (∫ y in a..b, (qCLM q τ).comp (qCLM q (y / 2 - τ) - qCLM q (y / 2))) =
      -(∫ y in a..b, (qCLM q τ).comp (qCLM q (y / 2) - qCLM q (y / 2 - τ))) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun y _ ↦ by rw [← ContinuousLinearMap.comp_neg, neg_sub]
  have h2 : (∫ y in a..b, (qCLM q τ).comp ((2 : ℂ) • vtSumChar q (y - 2 * τ) y)) =
      -(∫ y in a..b, (qCLM q τ).comp (-(2 : ℂ) • vtSumChar q (y - 2 * τ) y)) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun y _ ↦ by
      rw [← ContinuousLinearMap.comp_neg]; congr 1; module
  rw [h1, h2, smul_neg, smul_neg, ← neg_add, hneg]; module

lemma integrable_qCLM_comp_vOp_piecewise {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    {u : ℝ → OpMat n} (hu : ContinuousOn u (Icc a b)) :
    IntervalIntegrable (fun τ ↦ (qCLM q τ).comp (u τ)) volume a b := by
  have hfn : (fun τ ↦ (qCLM q τ).comp (u τ)) = fun τ ↦ (qCLM q ((1 : ℝ) * τ + 0)).comp (u τ) := by
    funext τ; simp only [one_mul, add_zero]
  rw [hfn]
  exact intervalIntegrable_qCLM_affine_comp_cont hq hab one_ne_zero
    (fun τ hτ ↦ by simpa only [one_mul, add_zero] using ha.trans hτ.1) hu

/-- General Fubini step swapping an outer integral over `x ∈ [a, b]` and an inner integral over
`τ ∈ [c x, d x]` for characteristic second-derivative integrands. -/
theorem fubini_diag_step {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {R a b u v a₁ b₁ c₁ a₂ b₂ c₂ : ℝ} (hR : 0 ≤ R) (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0)
    (hab : a ≤ b) (huv : u ≤ v)
    {c d e f : ℝ → ℝ} (hc : Continuous c) (hd : Continuous d)
    (hc_u : ∀ x ∈ Ioo a b, u ≤ c x) (hd_v : ∀ x ∈ Ioo a b, d x ≤ v)
    (hc_le : ∀ x ∈ Ioo a b, c x ≤ d x) (he_le : ∀ τ ∈ Ioo u v, e τ ≤ f τ)
    (hslice_τ : ∀ τ ∈ Ioo u v, ∀ x, (a < x ∧ x < b ∧ c x < τ ∧ τ < d x) ↔ (e τ < x ∧ x < f τ))
    {q₁ q₂ γ₁ γ₂ : ℝ × ℝ → ℝ}
    (hq₁_eq : ∀ p, q₁ p = a₁ * p.1 + b₁ * p.2 + c₁)
    (hq₂_eq : ∀ p, q₂ p = a₂ * p.1 + b₂ * p.2 + c₂)
    (hγ₁ : Continuous γ₁) (hγ₂ : Continuous γ₂)
    (hK_mem : ∀ p ∈ Icc a b ×ˢ Icc u v, c p.1 ≤ p.2 → p.2 ≤ d p.1 →
      p.2 ∈ Icc 0 R ∧ q₁ p ∈ Icc 0 R ∧ q₂ p ∈ Icc 0 R ∧ (γ₁ p, γ₂ p) ∈ charTri R)
    (cH : ℂ) :
    IntervalIntegrable (fun x ↦ ∫ τ in (c x)..(d x),
      (qCLM q τ).comp (qCLM q (q₁ (x, τ)) - qCLM q (q₂ (x, τ)))) volume a b ∧
    IntervalIntegrable (fun x ↦ ∫ τ in (c x)..(d x),
      (qCLM q τ).comp (cH • vtSumChar q (γ₁ (x, τ)) (γ₂ (x, τ)))) volume a b ∧
    ((1 / 8 : ℂ) • (∫ x in a..b, ∫ τ in (c x)..(d x),
        (qCLM q τ).comp (qCLM q (q₁ (x, τ)) - qCLM q (q₂ (x, τ)))) +
      (1 / 4 : ℂ) • (∫ x in a..b, ∫ τ in (c x)..(d x),
        (qCLM q τ).comp (cH • vtSumChar q (γ₁ (x, τ)) (γ₂ (x, τ))))) =
    ∫ τ in u..v,
      ((1 / 8 : ℂ) • (∫ x in (e τ)..(f τ),
          (qCLM q τ).comp (qCLM q (q₁ (x, τ)) - qCLM q (q₂ (x, τ)))) +
        (1 / 4 : ℂ) • (∫ x in (e τ)..(f τ),
          (qCLM q τ).comp (cH • vtSumChar q (γ₁ (x, τ)) (γ₂ (x, τ))))) := by
  let D : Set (ℝ × ℝ) := {p : ℝ × ℝ | a < p.1 ∧ p.1 < b ∧ c p.1 < p.2 ∧ p.2 < d p.1}
  let K : Set (ℝ × ℝ) := {p : ℝ × ℝ | p ∈ Icc a b ×ˢ Icc u v ∧ c p.1 ≤ p.2 ∧ p.2 ≤ d p.1}
  have hD_meas : MeasurableSet D := measurableSet_Ioo_region hc hd
  have hD_sub : D ⊆ Ioo a b ×ˢ Ioo u v := fun p hp ↦
    ⟨⟨hp.1, hp.2.1⟩, ⟨(hc_u p.1 ⟨hp.1, hp.2.1⟩).trans_lt hp.2.2.1,
      hp.2.2.2.trans_le (hd_v p.1 ⟨hp.1, hp.2.1⟩)⟩⟩
  have hDK : D ⊆ K := fun p hp ↦
    ⟨⟨Ioo_subset_Icc_self (hD_sub hp).1, Ioo_subset_Icc_self (hD_sub hp).2⟩,
      hp.2.2.1.le, hp.2.2.2.le⟩
  have hK_comp : IsCompact K := (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
    ((isClosed_Icc.prod isClosed_Icc).inter
      ((isClosed_le (hc.comp continuous_fst) continuous_snd).inter
        (isClosed_le continuous_snd (hd.comp continuous_fst)))) fun _ hp ↦ hp.1
  have hslice_x : ∀ x ∈ Ioo a b, ∀ τ, (x, τ) ∈ D ↔ τ ∈ Ioo (c x) (d x) := fun _ hx _ ↦
    ⟨fun h ↦ ⟨h.2.2.1, h.2.2.2⟩, fun h ↦ ⟨hx.1, hx.2, h.1, h.2⟩⟩
  let Q : ℝ × ℝ → OpMat n := fun p ↦ (qCLM q p.2).comp (qCLM q (q₁ p) - qCLM q (q₂ p))
  let H : ℝ × ℝ → OpMat n := fun p ↦ (qCLM q p.2).comp (cH • vtSumChar q (γ₁ p) (γ₂ p))
  have hQ_int : IntegrableOn Q D volume := by
    have hi1 := integrableOn_qCLM_affine_shear hq hR (a := a₁) (b := b₁) (c := c₁) ha₁ hD_meas
      fun p hp ↦ by
        rcases hDK hp with ⟨hp0, h1, h2⟩
        exact ⟨(hK_mem p hp0 h1 h2).1, hq₁_eq p ▸ (hK_mem p hp0 h1 h2).2.1⟩
    have hi2 := integrableOn_qCLM_affine_shear hq hR (a := a₂) (b := b₂) (c := c₂) ha₂ hD_meas
      fun p hp ↦ by
        rcases hDK hp with ⟨hp0, h1, h2⟩
        exact ⟨(hK_mem p hp0 h1 h2).1, hq₂_eq p ▸ (hK_mem p hp0 h1 h2).2.2.1⟩
    rw [show Q = (fun p ↦ (qCLM q p.2).comp (qCLM q (a₁ * p.1 + b₁ * p.2 + c₁))) -
        (fun p ↦ (qCLM q p.2).comp (qCLM q (a₂ * p.1 + b₂ * p.2 + c₂))) from funext fun p ↦ by
      simp only [Q, Pi.sub_apply, ContinuousLinearMap.comp_sub, hq₁_eq p, hq₂_eq p] ]
    exact hi1.sub hi2
  have hH_int : IntegrableOn H D volume :=
    integrableOn_qCLM_comp_continuous (K := K) hq hR hD_meas hK_comp hDK
      (fun p hp ↦ by rcases hDK hp with ⟨hp0, h1, h2⟩; exact (hK_mem p hp0 h1 h2).1)
      ((((continuousOn_vtXi hq R).add (continuousOn_vtEta hq R)).comp
        (hγ₁.continuousOn.prodMk hγ₂.continuousOn)
        fun p (hp : p ∈ K) ↦ (hK_mem p hp.1 hp.2.1 hp.2.2).2.2.2).const_smul cH)
  obtain ⟨hQx, hQτ, hQfub⟩ := fubini_intervalIntegral_region hab huv hc_le he_le hD_meas hD_sub
    hslice_x hslice_τ hQ_int
  obtain ⟨hHx, hHτ, hHfub⟩ := fubini_intervalIntegral_region hab huv hc_le he_le hD_meas hD_sub
    hslice_x hslice_τ hH_int
  refine ⟨hQx, hHx, ?_⟩
  rw [hQfub, hHfub, ← intervalIntegral.integral_smul, ← intervalIntegral.integral_smul,
    ← intervalIntegral.integral_add (intervalIntegrable_smul_opMat (1 / 8 : ℂ) hQτ)
      (intervalIntegrable_smul_opMat (1 / 4 : ℂ) hHτ)]

lemma eval_diagXi_add {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {τ β a b : ℝ} (hτ : 0 ≤ τ) (ha : 0 ≤ a + β) (hab : a ≤ b) :
    (1 / 8 : ℂ) • (∫ x in a..b,
        (qCLM q τ).comp (qCLM q ((x + β) / 2 + τ) - qCLM q ((x + β) / 2))) +
      (1 / 4 : ℂ) • (∫ x in a..b,
        (qCLM q τ).comp (-(2 : ℂ) • vtSumChar q (x + β) (x + β + 2 * τ))) =
      (-(1 / 2 : ℂ)) • (qCLM q τ).comp
        (vOp q (b + β) (b + β + 2 * τ) - vOp q (a + β) (a + β + 2 * τ)) := by
  have h := inner_diag_xi_integral hq hτ ha (show a + β ≤ b + β by linarith)
  have h1 := intervalIntegral.integral_comp_add_right
    (fun y ↦ (qCLM q τ).comp (qCLM q (y / 2 + τ) - qCLM q (y / 2))) β (a := a) (b := b)
  have h2 := intervalIntegral.integral_comp_add_right
    (fun y ↦ (qCLM q τ).comp (-(2 : ℂ) • vtSumChar q y (y + 2 * τ))) β (a := a) (b := b)
  rwa [← h1, ← h2] at h

lemma eval_diagXi_sub {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {τ β a b : ℝ} (hτ : 0 ≤ τ) (hb : 0 ≤ β - b) (hab : a ≤ b) :
    (1 / 8 : ℂ) • (∫ x in a..b,
        (qCLM q τ).comp (qCLM q ((β - x) / 2 + τ) - qCLM q ((β - x) / 2))) +
      (1 / 4 : ℂ) • (∫ x in a..b,
        (qCLM q τ).comp (-(2 : ℂ) • vtSumChar q (β - x) (β - x + 2 * τ))) =
      (-(1 / 2 : ℂ)) • (qCLM q τ).comp
        (vOp q (β - a) (β - a + 2 * τ) - vOp q (β - b) (β - b + 2 * τ)) := by
  have h := inner_diag_xi_integral hq hτ hb (show β - b ≤ β - a by linarith)
  have h1 := intervalIntegral.integral_comp_sub_left
    (fun y ↦ (qCLM q τ).comp (qCLM q (y / 2 + τ) - qCLM q (y / 2))) β (a := a) (b := b)
  have h2 := intervalIntegral.integral_comp_sub_left
    (fun y ↦ (qCLM q τ).comp (-(2 : ℂ) • vtSumChar q y (y + 2 * τ))) β (a := a) (b := b)
  rwa [← h1, ← h2] at h

lemma eval_diagEta_add {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {τ β a b : ℝ} (hτ : 0 ≤ τ) (ha : 2 * τ ≤ a + β) (hab : a ≤ b) :
    (1 / 8 : ℂ) • (∫ x in a..b,
        (qCLM q τ).comp (qCLM q ((x + β) / 2) - qCLM q ((x + β) / 2 - τ))) +
      (1 / 4 : ℂ) • (∫ x in a..b,
        (qCLM q τ).comp (-(2 : ℂ) • vtSumChar q (x + β - 2 * τ) (x + β))) =
      (-(1 / 2 : ℂ)) • (qCLM q τ).comp
        (vOp q (b + β - 2 * τ) (b + β) - vOp q (a + β - 2 * τ) (a + β)) := by
  have h := inner_diag_eta_integral hq hτ ha (show a + β ≤ b + β by linarith)
  have h1 := intervalIntegral.integral_comp_add_right
    (fun y ↦ (qCLM q τ).comp (qCLM q (y / 2) - qCLM q (y / 2 - τ))) β (a := a) (b := b)
  have h2 := intervalIntegral.integral_comp_add_right
    (fun y ↦ (qCLM q τ).comp (-(2 : ℂ) • vtSumChar q (y - 2 * τ) y)) β (a := a) (b := b)
  rwa [← h1, ← h2] at h

lemma eval_diagEta_sub_neg {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {τ β a b : ℝ} (hτ : 0 ≤ τ) (hb : 2 * τ ≤ β - b) (hab : a ≤ b) :
    (1 / 8 : ℂ) • (∫ x in a..b,
        (qCLM q τ).comp (qCLM q ((β - x) / 2 - τ) - qCLM q ((β - x) / 2))) +
      (1 / 4 : ℂ) • (∫ x in a..b,
        (qCLM q τ).comp ((2 : ℂ) • vtSumChar q (β - x - 2 * τ) (β - x))) =
      (1 / 2 : ℂ) • (qCLM q τ).comp
        (vOp q (β - a - 2 * τ) (β - a) - vOp q (β - b - 2 * τ) (β - b)) := by
  have h := inner_diag_eta_integral_pos hq hτ hb (show β - b ≤ β - a by linarith)
  have h1 := intervalIntegral.integral_comp_sub_left
    (fun y ↦ (qCLM q τ).comp (qCLM q (y / 2 - τ) - qCLM q (y / 2))) β (a := a) (b := b)
  have h2 := intervalIntegral.integral_comp_sub_left
    (fun y ↦ (qCLM q τ).comp ((2 : ℂ) • vtSumChar q (y - 2 * τ) y)) β (a := a) (b := b)
  rwa [← h1, ← h2] at h

lemma eval_diagEta_add_neg {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {τ β a b : ℝ} (hτ : 0 ≤ τ) (ha : 2 * τ ≤ a + β) (hab : a ≤ b) :
    (1 / 8 : ℂ) • (∫ x in a..b,
        (qCLM q τ).comp (qCLM q ((x + β) / 2 - τ) - qCLM q ((x + β) / 2))) +
      (1 / 4 : ℂ) • (∫ x in a..b,
        (qCLM q τ).comp ((2 : ℂ) • vtSumChar q (x + β - 2 * τ) (x + β))) =
      (1 / 2 : ℂ) • (qCLM q τ).comp
        (vOp q (b + β - 2 * τ) (b + β) - vOp q (a + β - 2 * τ) (a + β)) := by
  have h := inner_diag_eta_integral_pos hq hτ ha (show a + β ≤ b + β by linarith)
  have h1 := intervalIntegral.integral_comp_add_right
    (fun y ↦ (qCLM q τ).comp (qCLM q (y / 2 - τ) - qCLM q (y / 2))) β (a := a) (b := b)
  have h2 := intervalIntegral.integral_comp_add_right
    (fun y ↦ (qCLM q τ).comp ((2 : ℂ) • vtSumChar q (y - 2 * τ) y)) β (a := a) (b := b)
  rwa [← h1, ← h2] at h

lemma bdry_integral_vOp_zero_add {n : ℕ} {q : ℝ → Mat n} (a b c : ℝ) :
    ∫ x in a..b, (1 / 4 : ℂ) • (qCLM q ((x + c) / 2)).comp (vOp q 0 (x + c)) =
      (1 / 2 : ℂ) • ∫ τ in ((a + c) / 2)..((b + c) / 2), (qCLM q τ).comp (vOp q 0 (2 * τ)) := by
  rw [intervalIntegral.integral_smul]
  have hs := intervalIntegral.integral_comp_div_add
    (f := fun τ ↦ (qCLM q τ).comp (vOp q 0 (2 * τ))) (a := a) (b := b) two_ne_zero (c / 2)
  have hc : ∫ x in a..b, (qCLM q (x / 2 + c / 2)).comp (vOp q 0 (2 * (x / 2 + c / 2))) =
      ∫ x in a..b, (qCLM q ((x + c) / 2)).comp (vOp q 0 (x + c)) :=
    intervalIntegral.integral_congr fun x _ ↦ by
      rw [show x / 2 + c / 2 = (x + c) / 2 by ring, show 2 * ((x + c) / 2) = x + c by ring]
  rw [← hc, hs, show a / 2 + c / 2 = (a + c) / 2 by ring,
    show b / 2 + c / 2 = (b + c) / 2 by ring, ← algebraMap_smul ℂ (2 : ℝ), smul_smul]; norm_num

lemma bdry_integral_vOp_zero_sub {n : ℕ} {q : ℝ → Mat n} (a b c : ℝ) :
    ∫ x in a..b, (1 / 4 : ℂ) • (qCLM q ((c - x) / 2)).comp (vOp q 0 (c - x)) =
      (1 / 2 : ℂ) • ∫ τ in ((c - b) / 2)..((c - a) / 2), (qCLM q τ).comp (vOp q 0 (2 * τ)) := by
  rw [intervalIntegral.integral_smul]
  have hs := intervalIntegral.integral_comp_sub_div
    (f := fun τ ↦ (qCLM q τ).comp (vOp q 0 (2 * τ))) (a := a) (b := b) two_ne_zero (c / 2)
  have hc : ∫ x in a..b, (qCLM q (c / 2 - x / 2)).comp (vOp q 0 (2 * (c / 2 - x / 2))) =
      ∫ x in a..b, (qCLM q ((c - x) / 2)).comp (vOp q 0 (c - x)) :=
    intervalIntegral.integral_congr fun x _ ↦ by
      rw [show c / 2 - x / 2 = (c - x) / 2 by ring, show 2 * ((c - x) / 2) = c - x by ring]
  rw [← hc, hs, show c / 2 - b / 2 = (c - b) / 2 by ring,
    show c / 2 - a / 2 = (c - a) / 2 by ring, ← algebraMap_smul ℂ (2 : ℝ), smul_smul]; norm_num

lemma integral_qCLM_comp_split {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {a m b : ℝ} (ha : 0 ≤ a) (ham : a ≤ m) (hmb : m ≤ b)
    (u u₁ u₂ : ℝ → OpMat n) (hu : ContinuousOn u (Icc a b))
    (h₁ : ∀ τ ∈ Icc a m, u τ = u₁ τ) (h₂ : ∀ τ ∈ Icc m b, u τ = u₂ τ) :
    ∫ τ in a..b, (qCLM q τ).comp (u τ) =
      (∫ τ in a..m, (qCLM q τ).comp (u₁ τ)) + ∫ τ in m..b, (qCLM q τ).comp (u₂ τ) := by
  have hi₁ := integrable_qCLM_comp_vOp_piecewise hq ha ham (hu.mono (Icc_subset_Icc_right hmb))
  have hi₂ := integrable_qCLM_comp_vOp_piecewise hq (ha.trans ham) hmb
    (hu.mono (Icc_subset_Icc_left ham))
  rw [← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂]
  congr 1
  · exact intervalIntegral.integral_congr fun τ hτ ↦ by rw [uIcc_of_le ham] at hτ; rw [h₁ τ hτ]
  · exact intervalIntegral.integral_congr fun τ hτ ↦ by rw [uIcc_of_le hmb] at hτ; rw [h₂ τ hτ]

lemma eval_fubini_vOp_diff {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) {F : ℝ → OpMat n} (cS : ℂ) (g₁ g₂ : ℝ → OpMat n)
    (hg₁ : ContinuousOn g₁ (Icc u v)) (hg₂ : ContinuousOn g₂ (Icc u v))
    (hcongr : ∀ τ ∈ Icc u v, F τ = cS • (qCLM q τ).comp (g₁ τ - g₂ τ)) :
    ∫ τ in u..v, F τ =
      cS • (∫ τ in u..v, (qCLM q τ).comp (g₁ τ)) -
        cS • (∫ τ in u..v, (qCLM q τ).comp (g₂ τ)) := by
  have hi₁ := integrable_qCLM_comp_vOp_piecewise hq hu huv hg₁
  have hi₂ := integrable_qCLM_comp_vOp_piecewise hq hu huv hg₂
  trans ∫ τ in u..v, cS • (qCLM q τ).comp (g₁ τ - g₂ τ)
  · exact intervalIntegral.integral_congr fun τ hτ ↦ by
      rw [uIcc_of_le huv] at hτ; exact hcongr τ hτ
  · simp_rw [ContinuousLinearMap.comp_sub]
    rw [intervalIntegral.integral_smul, intervalIntegral.integral_sub hi₁ hi₂, smul_sub]

private lemma integral_quarter_comp_congr {n : ℕ} (a b : ℝ) (F₁ F₂ : ℝ → OpMat n)
    (h : ∀ τ, (1 / 4 : ℂ) • F₁ τ = (1 / 4 : ℂ) • F₂ τ) :
    (1 / 4 : ℂ) • ∫ τ in a..b, F₁ τ = (1 / 4 : ℂ) • ∫ τ in a..b, F₂ τ := by
  rw [← intervalIntegral.integral_smul, ← intervalIntegral.integral_smul]
  exact intervalIntegral.integral_congr fun τ _ ↦ h τ

lemma vtXiXi_split {n : ℕ} (q : ℝ → Mat n) (ξ₁ η : ℝ) :
    vtXiXi q ξ₁ η =
      (1 / 4 : ℂ) • (qCLM q ((η - ξ₁) / 2)).comp (vOp q ξ₁ η) +
      (1 / 4 : ℂ) • (qCLM q (ξ₁ / 2)).comp (vOp q 0 ξ₁) +
      (1 / 8 : ℂ) • (∫ τ in (0 : ℝ)..((η - ξ₁) / 2),
        (qCLM q τ).comp (qCLM q (ξ₁ / 2 + τ) - qCLM q (ξ₁ / 2))) +
      (1 / 4 : ℂ) • (∫ τ in (0 : ℝ)..((η - ξ₁) / 2),
        (qCLM q τ).comp (-(2 : ℂ) • vtSumChar q ξ₁ (ξ₁ + 2 * τ))) +
      (1 / 8 : ℂ) • (∫ τ in (0 : ℝ)..(ξ₁ / 2),
        (qCLM q τ).comp (qCLM q (ξ₁ / 2 - τ) - qCLM q (ξ₁ / 2))) +
      (1 / 4 : ℂ) • (∫ τ in (0 : ℝ)..(ξ₁ / 2),
        (qCLM q τ).comp ((2 : ℂ) • vtSumChar q (ξ₁ - 2 * τ) ξ₁)) := by
  have hc1 : (1 / 4 : ℂ) •
      (∫ τ in (0 : ℝ)..((η - ξ₁) / 2),
        (qCLM q τ).comp (-(2 : ℂ) • vtSumChar q ξ₁ (ξ₁ + 2 * τ))) =
      (1 / 4 : ℂ) •
      (∫ τ in (0 : ℝ)..((η - ξ₁) / 2),
        (qCLM q τ).comp
          ((∫ σ in (0 : ℝ)..τ, (qCLM q σ).comp (vOp q ξ₁ (ξ₁ + 2 * σ))) -
            (∫ σ in (0 : ℝ)..(ξ₁ / 2), (qCLM q σ).comp (vOp q (ξ₁ - 2 * σ) ξ₁)) +
            ∫ σ in τ..(τ + ξ₁ / 2),
              (qCLM q σ).comp (vOp q (ξ₁ + 2 * τ - 2 * σ) (ξ₁ + 2 * τ)))) :=
    integral_quarter_comp_congr _ _ _ _ fun τ ↦ by
      rw [ContinuousLinearMap.comp_smul, smul_smul,
        show (1 / 4 : ℂ) * -(2 : ℂ) = -(1 / 2 : ℂ) by norm_num]
      exact comp_vtSumChar_diag_xi q τ ξ₁
  have hc2 : (1 / 4 : ℂ) •
      (∫ τ in (0 : ℝ)..(ξ₁ / 2),
        (qCLM q τ).comp ((2 : ℂ) • vtSumChar q (ξ₁ - 2 * τ) ξ₁)) =
      (1 / 4 : ℂ) •
      (∫ τ in (0 : ℝ)..(ξ₁ / 2),
        (qCLM q τ).comp
          ((∫ σ in (0 : ℝ)..(ξ₁ / 2 - τ),
              (qCLM q σ).comp (vOp q (ξ₁ - 2 * τ - 2 * σ) (ξ₁ - 2 * τ))) -
            (∫ σ in (0 : ℝ)..τ,
              (qCLM q σ).comp (vOp q (ξ₁ - 2 * τ) (ξ₁ - 2 * τ + 2 * σ))) -
            ∫ σ in τ..(ξ₁ / 2), (qCLM q σ).comp (vOp q (ξ₁ - 2 * σ) ξ₁))) :=
    integral_quarter_comp_congr _ _ _ _ fun τ ↦ by
      rw [ContinuousLinearMap.comp_smul, smul_smul,
        show (1 / 4 : ℂ) * (2 : ℂ) = (1 / 2 : ℂ) by norm_num]
      exact comp_vtSumChar_diag_eta q τ ξ₁
  rw [vtXiXi_def, smul_add, smul_add, smul_add, ← hc1, ← hc2]; abel

lemma vtEtaEta_split {n : ℕ} (q : ℝ → Mat n) (ξ η₁ : ℝ) :
    vtEtaEta q ξ η₁ =
      (1 / 4 : ℂ) • (qCLM q ((η₁ - ξ) / 2)).comp (vOp q ξ η₁) -
      (1 / 4 : ℂ) • (qCLM q (η₁ / 2)).comp (vOp q 0 η₁) +
      (1 / 8 : ℂ) • (∫ τ in ((η₁ - ξ) / 2)..(η₁ / 2),
        (qCLM q τ).comp (qCLM q (η₁ / 2) - qCLM q (η₁ / 2 - τ))) +
      (1 / 4 : ℂ) • (∫ τ in ((η₁ - ξ) / 2)..(η₁ / 2),
        (qCLM q τ).comp (-(2 : ℂ) • vtSumChar q (η₁ - 2 * τ) η₁)) := by
  have hc : (1 / 4 : ℂ) •
      (∫ τ in ((η₁ - ξ) / 2)..(η₁ / 2),
        (qCLM q τ).comp (-(2 : ℂ) • vtSumChar q (η₁ - 2 * τ) η₁)) =
      (1 / 4 : ℂ) •
      (∫ τ in ((η₁ - ξ) / 2)..(η₁ / 2),
        (qCLM q τ).comp
          ((∫ σ in (0 : ℝ)..τ,
              (qCLM q σ).comp (vOp q (η₁ - 2 * τ) (η₁ - 2 * τ + 2 * σ))) -
            (∫ σ in (0 : ℝ)..(η₁ / 2 - τ),
              (qCLM q σ).comp (vOp q (η₁ - 2 * τ - 2 * σ) (η₁ - 2 * τ))) +
            ∫ σ in τ..(η₁ / 2), (qCLM q σ).comp (vOp q (η₁ - 2 * σ) η₁))) :=
    integral_quarter_comp_congr _ _ _ _ fun τ ↦ by
      rw [ContinuousLinearMap.comp_smul, smul_smul,
        show (1 / 4 : ℂ) * -(2 : ℂ) = -(1 / 2 : ℂ) by norm_num]
      exact comp_vtSumChar_diag_eta_neg q τ η₁
  rw [vtEtaEta_def, smul_sub, ← hc]

/-- Exact Fubini--FTC identity
$\tilde v_\xi(\xi, \eta) - \tilde v_\xi(0, \eta) =
\int_0^\xi \tilde v_{\xi\xi}(\xi_1, \eta)\,d\xi_1$ for $0 \le \xi \le \eta$. -/
theorem vtXi_sub_zero_left_eq_integral_vtXiXi {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {ξ η : ℝ} (hξ : 0 ≤ ξ) (hξη : ξ ≤ η) :
    vtXi q ξ η - vtXi q 0 η = ∫ ξ₁ in (0 : ℝ)..ξ, vtXiXi q ξ₁ η := by
  have hη : 0 ≤ η := hξ.trans hξη
  have hb1_int : IntervalIntegrable
      (fun ξ₁ ↦ (1 / 4 : ℂ) • (qCLM q ((η - ξ₁) / 2)).comp (vOp q ξ₁ η)) volume 0 ξ :=
    (intervalIntegrable_quarter_qCLM_vOp hq (R := 2 * η) hξ (α := -(1 / 2)) (c := η / 2)
      (by norm_num) (fun _ hx ↦ by linarith [hx.2]) (continuousOn_id' _) continuousOn_const
      fun _ hx ↦ ⟨hx.1, hx.2.trans hξη, by linarith⟩).congr fun ξ₁ _ ↦ by
        rw [show -(1 / 2 : ℝ) * ξ₁ + η / 2 = (η - ξ₁) / 2 by ring]
  have hb2_int : IntervalIntegrable
      (fun ξ₁ ↦ (1 / 4 : ℂ) • (qCLM q (ξ₁ / 2)).comp (vOp q 0 ξ₁)) volume 0 ξ :=
    (intervalIntegrable_quarter_qCLM_vOp hq (R := 2 * η) hξ (α := 1 / 2) (c := 0)
      (by norm_num) (fun _ hx ↦ by linarith [hx.1]) continuousOn_const (continuousOn_id' _)
      fun _ hx ↦ ⟨le_rfl, hx.1, by linarith [hx.2]⟩).congr fun ξ₁ _ ↦ by
        rw [show (1 / 2 : ℝ) * ξ₁ + 0 = ξ₁ / 2 by ring]
  obtain ⟨hQ₁x, hH₁x, hfub1⟩ := fubini_diag_step hq (R := 2 * η) (a := 0) (b := ξ)
    (u := 0) (v := η / 2) (a₁ := 1 / 2) (b₁ := 1) (c₁ := 0) (a₂ := 1 / 2) (b₂ := 0) (c₂ := 0)
    (by positivity) (by norm_num) (by norm_num) hξ (by linarith)
    (c := fun _ ↦ 0) (d := fun x ↦ (η - x) / 2) (e := fun _ ↦ 0) (f := fun τ ↦ min ξ (η - 2 * τ))
    continuous_const (by fun_prop) (fun _ _ ↦ le_rfl) (fun _ hx ↦ by linarith [hx.1])
    (fun _ hx ↦ by linarith [hx.2]) (fun _ hτ ↦ le_min hξ (by linarith [hτ.2]))
    (fun τ hτ x ↦ by
      simp only [lt_min_iff]
      exact ⟨fun ⟨h1, h2, _, h4⟩ ↦ ⟨h1, h2, by linarith⟩,
        fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, hτ.1, by linarith⟩⟩)
    (q₁ := fun p ↦ p.1 / 2 + p.2) (q₂ := fun p ↦ p.1 / 2) (fun _ ↦ by ring) (fun _ ↦ by ring)
    (γ₁ := fun p ↦ p.1) (γ₂ := fun p ↦ p.1 + 2 * p.2) continuous_fst (by fun_prop)
    (fun p hp h1 h2 ↦ ⟨⟨hp.2.1, by linarith [hp.2.2]⟩,
      ⟨by linarith [hp.1.1, hp.2.1], by linarith [hp.1.2, hp.2.2]⟩,
      ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
      ⟨hp.1.1, by linarith [hp.2.1], by linarith [hp.1.2, hp.2.2]⟩⟩) (-(2 : ℂ))
  obtain ⟨hQ₂x, hH₂x, hfub2⟩ := fubini_diag_step hq (R := 2 * η) (a := 0) (b := ξ)
    (u := 0) (v := ξ / 2) (a₁ := 1 / 2) (b₁ := -1) (c₁ := 0) (a₂ := 1 / 2) (b₂ := 0) (c₂ := 0)
    (by positivity) (by norm_num) (by norm_num) hξ (by linarith)
    (c := fun _ ↦ 0) (d := fun x ↦ x / 2) (e := fun τ ↦ 2 * τ) (f := fun _ ↦ ξ)
    continuous_const (by fun_prop) (fun _ _ ↦ le_rfl) (fun _ hx ↦ by linarith [hx.2])
    (fun _ hx ↦ by linarith [hx.1]) (fun _ hτ ↦ by linarith [hτ.2])
    (fun τ hτ x ↦ ⟨fun ⟨_, h2, _, h4⟩ ↦ ⟨by linarith, h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linarith [hτ.1], h2, hτ.1, by linarith⟩⟩)
    (q₁ := fun p ↦ p.1 / 2 - p.2) (q₂ := fun p ↦ p.1 / 2) (fun _ ↦ by ring) (fun _ ↦ by ring)
    (γ₁ := fun p ↦ p.1 - 2 * p.2) (γ₂ := fun p ↦ p.1) (by fun_prop) continuous_fst
    (fun p hp h1 h2 ↦ ⟨⟨hp.2.1, by linarith [hp.2.2]⟩,
      ⟨by linarith, by linarith [hp.1.2, hp.2.1]⟩,
      ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
      ⟨by linarith, by linarith [hp.2.1], by linarith [hp.1.2]⟩⟩) (2 : ℂ)
  let B₁ := ∫ ξ₁ in (0 : ℝ)..ξ, (1 / 4 : ℂ) • (qCLM q ((η - ξ₁) / 2)).comp (vOp q ξ₁ η)
  let B₂ := ∫ ξ₁ in (0 : ℝ)..ξ, (1 / 4 : ℂ) • (qCLM q (ξ₁ / 2)).comp (vOp q 0 ξ₁)
  let J₁ := (1 / 8 : ℂ) • (∫ ξ₁ in (0 : ℝ)..ξ, ∫ τ in (0 : ℝ)..((η - ξ₁) / 2),
      (qCLM q τ).comp (qCLM q (ξ₁ / 2 + τ) - qCLM q (ξ₁ / 2))) +
    (1 / 4 : ℂ) • (∫ ξ₁ in (0 : ℝ)..ξ, ∫ τ in (0 : ℝ)..((η - ξ₁) / 2),
      (qCLM q τ).comp (-(2 : ℂ) • vtSumChar q ξ₁ (ξ₁ + 2 * τ)))
  let J₂ := (1 / 8 : ℂ) • (∫ ξ₁ in (0 : ℝ)..ξ, ∫ τ in (0 : ℝ)..(ξ₁ / 2),
      (qCLM q τ).comp (qCLM q (ξ₁ / 2 - τ) - qCLM q (ξ₁ / 2))) +
    (1 / 4 : ℂ) • (∫ ξ₁ in (0 : ℝ)..ξ, ∫ τ in (0 : ℝ)..(ξ₁ / 2),
      (qCLM q τ).comp ((2 : ℂ) • vtSumChar q (ξ₁ - 2 * τ) ξ₁))
  have hQ₁s := intervalIntegrable_smul_opMat (1 / 8 : ℂ) hQ₁x
  have hH₁s := intervalIntegrable_smul_opMat (1 / 4 : ℂ) hH₁x
  have hQ₂s := intervalIntegrable_smul_opMat (1 / 8 : ℂ) hQ₂x
  have hH₂s := intervalIntegrable_smul_opMat (1 / 4 : ℂ) hH₂x
  have hsplit : ∫ ξ₁ in (0 : ℝ)..ξ, vtXiXi q ξ₁ η = B₁ + B₂ + J₁ + J₂ := by
    simp_rw [vtXiXi_split]
    rw [intervalIntegral.integral_add ((((hb1_int.add hb2_int).add hQ₁s).add hH₁s).add hQ₂s) hH₂s,
      intervalIntegral.integral_add (((hb1_int.add hb2_int).add hQ₁s).add hH₁s) hQ₂s,
      intervalIntegral.integral_add ((hb1_int.add hb2_int).add hQ₁s) hH₁s,
      intervalIntegral.integral_add (hb1_int.add hb2_int) hQ₁s,
      intervalIntegral.integral_add hb1_int hb2_int]
    dsimp only [B₁, B₂, J₁, J₂]
    rw [← intervalIntegral.integral_smul (1 / 8 : ℂ) _,
      ← intervalIntegral.integral_smul (1 / 4 : ℂ) _,
      ← intervalIntegral.integral_smul (1 / 8 : ℂ) _,
      ← intervalIntegral.integral_smul (1 / 4 : ℂ) _]
    abel
  have hb1_eval : B₁ =
      (1 / 2 : ℂ) • ∫ τ in ((η - ξ) / 2)..(η / 2), (qCLM q τ).comp (vOp q (η - 2 * τ) η) := by
    dsimp only [B₁]; rw [intervalIntegral.integral_smul]
    have hsub := intervalIntegral.integral_comp_sub_div
      (f := fun τ ↦ (qCLM q τ).comp (vOp q (η - 2 * τ) η)) (a := (0 : ℝ)) (b := ξ) two_ne_zero
      (η / 2)
    have hcongr : ∫ ξ₁ in (0 : ℝ)..ξ,
        (qCLM q (η / 2 - ξ₁ / 2)).comp (vOp q (η - 2 * (η / 2 - ξ₁ / 2)) η) =
        ∫ ξ₁ in (0 : ℝ)..ξ, (qCLM q ((η - ξ₁) / 2)).comp (vOp q ξ₁ η) :=
      intervalIntegral.integral_congr fun ξ₁ _ ↦ by
        rw [show η / 2 - ξ₁ / 2 = (η - ξ₁) / 2 by ring, show η - 2 * ((η - ξ₁) / 2) = ξ₁ by ring]
    rw [← hcongr, hsub, show η / 2 - ξ / 2 = (η - ξ) / 2 by ring,
      show η / 2 - (0 : ℝ) / 2 = η / 2 by ring, ← algebraMap_smul ℂ (2 : ℝ), smul_smul]; norm_num
  have hb2_eval : B₂ = (1 / 2 : ℂ) • ∫ τ in (0 : ℝ)..(ξ / 2), (qCLM q τ).comp (vOp q 0 (2 * τ)) :=
    by simpa only [add_zero, zero_add, zero_div] using bdry_integral_vOp_zero_add (q := q) 0 ξ 0
  have h1_eval : J₁ =
      (-(1 / 2 : ℂ)) • (∫ τ in (0 : ℝ)..((η - ξ) / 2), (qCLM q τ).comp (vOp q ξ (ξ + 2 * τ))) -
      (1 / 2 : ℂ) • (∫ τ in ((η - ξ) / 2)..(η / 2), (qCLM q τ).comp (vOp q (η - 2 * τ) η)) +
      (1 / 2 : ℂ) • (∫ τ in (0 : ℝ)..(η / 2), (qCLM q τ).comp (vOp q 0 (2 * τ))) := by
    dsimp only [J₁]; rw [hfub1]
    have hc1 : ContinuousOn
        (fun τ ↦ vOp q (min ξ (η - 2 * τ)) (min ξ (η - 2 * τ) + 2 * τ)) (Icc 0 (η / 2)) :=
      continuousOn_vOp_pair hq (R := 2 * η) (by fun_prop) (by fun_prop) fun τ hτ ↦
        ⟨le_min hξ (by linarith [hτ.2]), by dsimp; linarith [hτ.1],
          by dsimp; linarith [min_le_right ξ (η - 2 * τ)]⟩
    have hc2 : ContinuousOn (fun τ ↦ vOp q 0 (2 * τ)) (Icc 0 (η / 2)) :=
      continuousOn_vOp_pair hq (R := 2 * η) continuousOn_const (by fun_prop) fun _ hτ ↦
        ⟨le_rfl, by dsimp; linarith [hτ.1], by dsimp; linarith [hτ.2]⟩
    rw [eval_fubini_vOp_diff hq le_rfl (by linarith) (-(1 / 2 : ℂ)) _ _ hc1 hc2
      fun τ hτ ↦ by simpa only [zero_add] using
        inner_diag_xi_integral hq hτ.1 le_rfl (le_min hξ (by linarith [hτ.2]))]
    rw [integral_qCLM_comp_split hq le_rfl (by linarith : 0 ≤ (η - ξ) / 2)
      (by linarith : (η - ξ) / 2 ≤ η / 2) _ _ _ hc1
      (fun τ hτ ↦ by rw [min_eq_left (by linarith [hτ.2])])
      (fun τ hτ ↦ by rw [min_eq_right (by linarith [hτ.1]), sub_add_cancel])]; module
  have h2_eval : J₂ =
      (1 / 2 : ℂ) • (∫ τ in (0 : ℝ)..(ξ / 2), (qCLM q τ).comp (vOp q (ξ - 2 * τ) ξ)) -
      (1 / 2 : ℂ) • (∫ τ in (0 : ℝ)..(ξ / 2), (qCLM q τ).comp (vOp q 0 (2 * τ))) := by
    dsimp only [J₂]; rw [hfub2]
    have hc1 : ContinuousOn (fun τ ↦ vOp q (ξ - 2 * τ) ξ) (Icc 0 (ξ / 2)) :=
      continuousOn_vOp_pair hq (R := 2 * η) (by fun_prop) continuousOn_const fun _ hτ ↦
        ⟨by dsimp; linarith [hτ.2], by dsimp; linarith [hτ.1], by dsimp; linarith⟩
    have hc2 : ContinuousOn (fun τ ↦ vOp q 0 (2 * τ)) (Icc 0 (ξ / 2)) :=
      continuousOn_vOp_pair hq (R := 2 * η) continuousOn_const (by fun_prop) fun _ hτ ↦
        ⟨le_rfl, by dsimp; linarith [hτ.1], by dsimp; linarith [hτ.2, hξη]⟩
    exact eval_fubini_vOp_diff hq le_rfl (by linarith) (1 / 2 : ℂ) _ _ hc1 hc2
      fun τ hτ ↦ by simpa only [sub_self] using
        inner_diag_eta_integral_pos hq hτ.1 le_rfl (by linarith [hτ.2])
  rw [hsplit, hb1_eval, hb2_eval, h1_eval, h2_eval, vtXi_def, vtXi_zero_left]; module

/-- Exact Fubini--FTC identity
$\tilde v_\eta(\xi, \eta) - \tilde v_\eta(\xi, \xi) =
\int_\xi^\eta \tilde v_{\eta\eta}(\xi, \eta_1)\,d\eta_1$ for $0 \le \xi \le \eta$. -/
theorem vtEta_sub_diag_eq_integral_vtEtaEta {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {ξ η : ℝ} (hξ : 0 ≤ ξ) (hξη : ξ ≤ η) :
    vtEta q ξ η - vtEta q ξ ξ = ∫ η₁ in ξ..η, vtEtaEta q ξ η₁ := by
  have hη : 0 ≤ η := hξ.trans hξη
  have hb1_int : IntervalIntegrable
      (fun η₁ ↦ (1 / 4 : ℂ) • (qCLM q ((η₁ - ξ) / 2)).comp (vOp q ξ η₁)) volume ξ η :=
    (intervalIntegrable_quarter_qCLM_vOp hq (R := 2 * η) hξη (α := 1 / 2) (c := -(ξ / 2))
      (by norm_num) (fun _ hy ↦ by linarith [hy.1]) continuousOn_const (continuousOn_id' _)
      fun _ hy ↦ ⟨hξ, hy.1, by dsimp; linarith [hy.2]⟩).congr fun η₁ _ ↦ by
        rw [show (1 / 2 : ℝ) * η₁ + -(ξ / 2) = (η₁ - ξ) / 2 by ring]
  have hb2_int : IntervalIntegrable
      (fun η₁ ↦ (1 / 4 : ℂ) • (qCLM q (η₁ / 2)).comp (vOp q 0 η₁)) volume ξ η :=
    (intervalIntegrable_quarter_qCLM_vOp hq (R := 2 * η) hξη (α := 1 / 2) (c := 0)
      (by norm_num) (fun _ hy ↦ by linarith [hξ, hy.1]) continuousOn_const (continuousOn_id' _)
      fun _ hy ↦ ⟨le_rfl, hξ.trans hy.1, by dsimp; linarith [hy.2]⟩).congr fun η₁ _ ↦ by
        rw [show (1 / 2 : ℝ) * η₁ + 0 = η₁ / 2 by ring]
  obtain ⟨hQx, hHx, hfub⟩ := fubini_diag_step hq (R := 2 * η) (a := ξ) (b := η)
    (u := 0) (v := η / 2) (a₁ := 1 / 2) (b₁ := 0) (c₁ := 0) (a₂ := 1 / 2) (b₂ := -1) (c₂ := 0)
    (by positivity) (by norm_num) (by norm_num) hξη (by linarith)
    (c := fun y ↦ (y - ξ) / 2) (d := fun y ↦ y / 2)
    (e := fun τ ↦ max ξ (2 * τ)) (f := fun τ ↦ min η (ξ + 2 * τ))
    (by fun_prop) (by fun_prop) (fun _ hy ↦ by linarith [hy.1]) (fun _ hy ↦ by linarith [hy.2])
    (fun _ hy ↦ by linarith [hy.1])
    (fun _ hτ ↦ by simp only [le_min_iff, max_le_iff]; exact ⟨⟨hξη, by linarith [hτ.2]⟩,
      ⟨by linarith [hτ.1], by linarith⟩⟩)
    (fun _ _ _ ↦ by
      simp only [max_lt_iff, lt_min_iff]
      exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨h1, by linarith⟩, ⟨h2, by linarith⟩⟩,
        fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨h1, h3, by linarith, by linarith⟩⟩)
    (q₁ := fun p ↦ p.1 / 2) (q₂ := fun p ↦ p.1 / 2 - p.2) (fun _ ↦ by ring) (fun _ ↦ by ring)
    (γ₁ := fun p ↦ p.1 - 2 * p.2) (γ₂ := fun p ↦ p.1) (by fun_prop) continuous_fst
    (fun p hp h1 h2 ↦ ⟨⟨hp.2.1, by linarith [hp.2.2]⟩,
      ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
      ⟨by linarith, by linarith [hp.1.2, hp.2.1]⟩,
      ⟨by linarith, by linarith [hp.2.1], by linarith [hp.1.2]⟩⟩) (-(2 : ℂ))
  let B₁ := ∫ η₁ in ξ..η, (1 / 4 : ℂ) • (qCLM q ((η₁ - ξ) / 2)).comp (vOp q ξ η₁)
  let B₂ := ∫ η₁ in ξ..η, (1 / 4 : ℂ) • (qCLM q (η₁ / 2)).comp (vOp q 0 η₁)
  let J := (1 / 8 : ℂ) • (∫ η₁ in ξ..η, ∫ τ in ((η₁ - ξ) / 2)..(η₁ / 2),
      (qCLM q τ).comp (qCLM q (η₁ / 2) - qCLM q (η₁ / 2 - τ))) +
    (1 / 4 : ℂ) • (∫ η₁ in ξ..η, ∫ τ in ((η₁ - ξ) / 2)..(η₁ / 2),
      (qCLM q τ).comp (-(2 : ℂ) • vtSumChar q (η₁ - 2 * τ) η₁))
  have hQs := intervalIntegrable_smul_opMat (1 / 8 : ℂ) hQx
  have hHs := intervalIntegrable_smul_opMat (1 / 4 : ℂ) hHx
  have hsplit : ∫ η₁ in ξ..η, vtEtaEta q ξ η₁ = B₁ - B₂ + J := by
    simp_rw [vtEtaEta_split]
    rw [intervalIntegral.integral_add ((hb1_int.sub hb2_int).add hQs) hHs,
      intervalIntegral.integral_add (hb1_int.sub hb2_int) hQs,
      intervalIntegral.integral_sub hb1_int hb2_int]
    dsimp only [B₁, B₂, J]
    rw [← intervalIntegral.integral_smul (1 / 8 : ℂ) _,
      ← intervalIntegral.integral_smul (1 / 4 : ℂ) _]
    abel
  have hb1_eval : B₁ =
      (1 / 2 : ℂ) • ∫ τ in (0 : ℝ)..((η - ξ) / 2), (qCLM q τ).comp (vOp q ξ (ξ + 2 * τ)) := by
    dsimp only [B₁]; rw [intervalIntegral.integral_smul]
    have hsub := intervalIntegral.integral_comp_div_sub
      (f := fun τ ↦ (qCLM q τ).comp (vOp q ξ (ξ + 2 * τ))) (a := ξ) (b := η) two_ne_zero (ξ / 2)
    have hcongr : ∫ η₁ in ξ..η,
        (qCLM q (η₁ / 2 - ξ / 2)).comp (vOp q ξ (ξ + 2 * (η₁ / 2 - ξ / 2))) =
        ∫ η₁ in ξ..η, (qCLM q ((η₁ - ξ) / 2)).comp (vOp q ξ η₁) :=
      intervalIntegral.integral_congr fun η₁ _ ↦ by
        rw [show η₁ / 2 - ξ / 2 = (η₁ - ξ) / 2 by ring, show ξ + 2 * ((η₁ - ξ) / 2) = η₁ by ring]
    rw [← hcongr, hsub, sub_self, show η / 2 - ξ / 2 = (η - ξ) / 2 by ring,
      ← algebraMap_smul ℂ (2 : ℝ), smul_smul]; norm_num
  have hb2_eval : B₂ =
      (1 / 2 : ℂ) • ∫ τ in (ξ / 2)..(η / 2), (qCLM q τ).comp (vOp q 0 (2 * τ)) := by
    simpa only [add_zero] using bdry_integral_vOp_zero_add (q := q) ξ η 0
  have h_eval : J =
      (-(1 / 2 : ℂ)) • (∫ τ in ((η - ξ) / 2)..(η / 2), (qCLM q τ).comp (vOp q (η - 2 * τ) η)) +
      (1 / 2 : ℂ) • (∫ τ in (0 : ℝ)..(ξ / 2), (qCLM q τ).comp (vOp q (ξ - 2 * τ) ξ)) -
      (1 / 2 : ℂ) • (∫ τ in (0 : ℝ)..((η - ξ) / 2), (qCLM q τ).comp (vOp q ξ (ξ + 2 * τ))) +
      (1 / 2 : ℂ) • (∫ τ in (ξ / 2)..(η / 2), (qCLM q τ).comp (vOp q 0 (2 * τ))) := by
    dsimp only [J]; rw [hfub]
    have hc_top : ContinuousOn
        (fun τ ↦ vOp q (min η (ξ + 2 * τ) - 2 * τ) (min η (ξ + 2 * τ))) (Icc 0 (η / 2)) :=
      continuousOn_vOp_pair hq (R := 2 * η) (by fun_prop) (by fun_prop) fun τ hτ ↦ by
        have hmin1 : 2 * τ ≤ min η (ξ + 2 * τ) := le_min (by linarith [hτ.2]) (by linarith)
        have hmin2 : min η (ξ + 2 * τ) ≤ η := min_le_left η (ξ + 2 * τ)
        exact ⟨by dsimp; linarith, by dsimp; linarith [hτ.1], by dsimp; linarith⟩
    have hc_bot : ContinuousOn
        (fun τ ↦ vOp q (max ξ (2 * τ) - 2 * τ) (max ξ (2 * τ))) (Icc 0 (η / 2)) :=
      continuousOn_vOp_pair hq (R := 2 * η) (by fun_prop) (by fun_prop) fun τ hτ ↦ by
        have hmax1 : 2 * τ ≤ max ξ (2 * τ) := le_max_right ξ (2 * τ)
        have hmax2 : max ξ (2 * τ) ≤ η := max_le hξη (by linarith [hτ.2])
        exact ⟨by dsimp; linarith, by dsimp; linarith [hτ.1], by dsimp; linarith⟩
    rw [eval_fubini_vOp_diff hq le_rfl (by linarith) (-(1 / 2 : ℂ)) _ _ hc_top hc_bot
      fun τ hτ ↦ inner_diag_eta_integral hq hτ.1 (le_max_right _ _)
        (by simp only [le_min_iff, max_le_iff]
            exact ⟨⟨hξη, by linarith [hτ.2]⟩, ⟨by linarith [hτ.1], by linarith⟩⟩)]
    rw [integral_qCLM_comp_split hq le_rfl (by linarith : 0 ≤ (η - ξ) / 2)
        (by linarith : (η - ξ) / 2 ≤ η / 2) _ _ _ hc_top
        (fun τ hτ ↦ by rw [min_eq_right (by linarith [hτ.2]), add_sub_cancel_right])
        (fun τ hτ ↦ by rw [min_eq_left (by linarith [hτ.1])]),
      integral_qCLM_comp_split hq le_rfl (by linarith : 0 ≤ ξ / 2)
        (by linarith : ξ / 2 ≤ η / 2) _ _ _ hc_bot
        (fun τ hτ ↦ by rw [max_eq_left (by linarith [hτ.2])])
        (fun τ hτ ↦ by rw [max_eq_right (by linarith [hτ.1]), sub_self])]; module
  rw [hsplit, hb1_eval, hb2_eval, h_eval, vtEta_def, vtEta_def]
  simp only [sub_self, zero_div]; module

end Papers.arxiv_2503_09397
