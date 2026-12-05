module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
A. Felipe, M. Jaenada, P. Miranda, L. Pardo, "Robust tests for log-logistic models based on
minimum density power divergence estimators", arXiv:2503.14447 (v1),
https://arxiv.org/abs/2503.14447. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2503_14447.LogLogisticIntegrals

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Positive Definiteness, Fisher Reduction, and Continuity of Log-Logistic DPD Matrices

This module establishes symmetry, strict positive definiteness, the $\tau = 0$ classical Fisher
information reduction, and parameter-space continuity of the log-logistic score-moment vector
$\xi_\tau(\alpha, \beta)$ and the information/covariance matrices $J_\tau(\alpha, \beta)$,
$K_\tau(\alpha, \beta)$, and $\Sigma_\tau(\alpha, \beta) = J_\tau(\alpha, \beta)^{-1}
K_\tau(\alpha, \beta) J_\tau(\alpha, \beta)^{-1}$ from Sections 2 and 3 of
`TestWaldLL.tex`.

## Main declarations

- **Symmetry & positive definiteness**: `isSymm_JMat`, `isSymm_KMat`, `isSymm_sigmaMat`,
  `posDef_JMat`, `posDef_KMat`, `posDef_sigmaMat`, `J11_pos`, `J22_pos`, `K11_pos`, `K22_pos`.
- **Classical $\tau = 0$ Fisher information reduction**: `J11_zero`, `J12_zero`, `J22_zero`,
  `KMat_zero`, `sigmaMat_zero`.
- **Parameter-space continuity**: `continuousOn_xiAlpha`, `continuousOn_xiBeta`,
  `continuousOn_xiVec`, `continuousOn_JMat`, `continuousOn_J11`, `continuousOn_J12`,
  `continuousOn_J22`, `continuousOn_KMat`, `continuousOn_K11`, `continuousOn_K12`,
  `continuousOn_K22`, `continuousOn_sigmaMat`.

## Source correspondence

* `TestWaldLL.tex` (`arXiv:2503.14447v1`, Section `\label{sec:2}`,
  eqs. `\label{J}`, lines 214–328; Section 3, eq.
  `\label{W1.6}`, lines 362–373): invertibility and positive definiteness of $J_\tau, K_\tau,
  \Sigma_\tau$, reduction to Fisher information at $\tau = 0$, and continuity in $(\alpha, \beta)$.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_14447

open MeasureTheory Set
open scoped Topology Matrix

private lemma mem_Ioi_of_pos {x : ℝ} (hx : 0 < x) (m : ℕ) : x ≠ -(m : ℝ) := by
  linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma digamma_two_eq : Real.digamma (2 : ℝ) = Real.digamma 1 + 1 := by
  have h := Real.digamma_apply_add_one (x := (1 : ℝ)) (mem_Ioi_of_pos one_pos)
  norm_num at h ⊢; linarith

private lemma digamma_three_eq : Real.digamma (3 : ℝ) = Real.digamma 1 + 3 / 2 := by
  have h := Real.digamma_apply_add_one (x := (2 : ℝ)) (mem_Ioi_of_pos two_pos)
  norm_num at h; linarith [digamma_two_eq]

private lemma integral_comb3 {s : Set ℝ} {f1 f2 f3 : ℝ → ℝ}
    (h1 : MeasureTheory.IntegrableOn f1 s) (h2 : MeasureTheory.IntegrableOn f2 s)
    (h3 : MeasureTheory.IntegrableOn f3 s) (c1 c2 c3 : ℝ) :
    MeasureTheory.IntegrableOn (fun t ↦ c1 * f1 t + c2 * f2 t + c3 * f3 t) s ∧
      (∫ t in s, c1 * f1 t + c2 * f2 t + c3 * f3 t) =
        c1 * (∫ t in s, f1 t) + c2 * (∫ t in s, f2 t) + c3 * (∫ t in s, f3 t) := by
  have i1 : MeasureTheory.IntegrableOn (fun t ↦ c1 * f1 t) s := h1.const_mul c1
  have i2 : MeasureTheory.IntegrableOn (fun t ↦ c2 * f2 t) s := h2.const_mul c2
  have i3 : MeasureTheory.IntegrableOn (fun t ↦ c3 * f3 t) s := h3.const_mul c3
  have i12 : MeasureTheory.IntegrableOn (fun t ↦ c1 * f1 t + c2 * f2 t) s := i1.add i2
  exact ⟨i12.add i3, by rw [integral_add i12 i3, integral_add i1 i2,
    integral_const_mul, integral_const_mul, integral_const_mul]⟩

/-! ### Symmetry, positive definiteness, and `τ = 0` Fisher information reduction -/

/-- `JMat τ α β` is symmetric for all `τ, α, β : ℝ`. -/
theorem isSymm_JMat (τ α β : ℝ) : (JMat τ α β).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `KMat τ α β` is symmetric for all `τ, α, β : ℝ`. -/
theorem isSymm_KMat (τ α β : ℝ) : (KMat τ α β).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `sigmaMat τ α β` is symmetric for all `τ, α, β : ℝ`. -/
theorem isSymm_sigmaMat (τ α β : ℝ) : (sigmaMat τ α β).IsSymm := by
  rw [sigmaMat_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    (isSymm_JMat τ α β).inv.eq, (isSymm_KMat τ α β).eq, mul_assoc]

private lemma eq_zero_of_continuousOn_Ioi_nonneg_integral_le_zero {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Ioi 0)) (hg_nn : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ g x)
    (hg_int : MeasureTheory.IntegrableOn g (Set.Ioi 0))
    (hle : (∫ x in Set.Ioi (0 : ℝ), g x) ≤ 0) :
    ∀ x ∈ Set.Ioi (0 : ℝ), g x = 0 := by
  have hnn_ae : 0 ≤ᵐ[volume.restrict (Set.Ioi 0)] g :=
    (ae_restrict_mem measurableSet_Ioi).mono hg_nn
  have h0 : (∫ x in Set.Ioi (0 : ℝ), g x) = 0 :=
    le_antisymm hle (setIntegral_nonneg measurableSet_Ioi hg_nn)
  intro x₀ hx₀; by_contra hne
  have hpos : 0 < g x₀ := lt_of_le_of_ne (hg_nn x₀ hx₀) (Ne.symm hne)
  have hnhds : Set.Ioi (0 : ℝ) ∈ 𝓝 x₀ := isOpen_Ioi.mem_nhds hx₀
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem hnhds ((hg_cont.continuousAt hnhds).eventually (Ioi_mem_nhds hpos)))
  have hsub : Metric.ball x₀ δ ⊆ Function.support g ∩ Set.Ioi 0 := fun y hy ↦
    ⟨Function.mem_support.mpr (hball hy).2.ne', (hball hy).1⟩
  have hint_pos : 0 < ∫ x in Set.Ioi (0 : ℝ), g x :=
    (setIntegral_pos_iff_support_of_nonneg_ae hnn_ae hg_int).mpr
      (lt_of_lt_of_le (Metric.measure_ball_pos volume x₀ hδ) (measure_mono hsub))
  linarith

private lemma eq_zero_of_linear_comb_logPdfDeriv {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {v : Fin 2 → ℝ}
    (h : ∀ x ∈ Set.Ioi (0 : ℝ), v 0 * logPdfDerivAlpha α β x + v 1 * logPdfDerivBeta α β x = 0) :
    v = 0 := by
  have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := by norm_num
  have h34 : (3 / 4 : ℝ) ∈ Set.Ioo 0 1 := by norm_num
  have h1 := h (llQuantile α β (1 / 2)) (llQuantile_mem_Ioi hα hhalf)
  rw [logPdfDerivAlpha_llQuantile hα hβ hhalf, logPdfDerivBeta_llQuantile hα hβ hhalf] at h1
  norm_num at h1; have hv1 : v 1 = 0 := h1.resolve_right hβ.ne'
  have h2 := h (llQuantile α β (3 / 4)) (llQuantile_mem_Ioi hα h34)
  rw [logPdfDerivAlpha_llQuantile hα hβ h34, hv1, zero_mul, add_zero] at h2
  norm_num at h2
  have hv0 : v 0 = 0 := by
    rcases h2 with h2 | h2 | h2; exacts [h2, (hβ.ne' h2).elim, (hα.ne' h2).elim]
  ext i; fin_cases i <;> assumption

private lemma continuousOn_logPdfDerivAlpha {α β : ℝ} (hα : 0 < α) :
    ContinuousOn (logPdfDerivAlpha α β) (Set.Ioi 0) := by
  rw [show logPdfDerivAlpha α β = fun x ↦ β * (x ^ β - α ^ β) / (α * (x ^ β + α ^ β)) from
    funext (logPdfDerivAlpha_def α β)]
  have hr : ContinuousOn (fun x : ℝ ↦ x ^ β) (Set.Ioi 0) :=
    ContinuousOn.rpow_const continuousOn_id fun _ hx ↦ Or.inl (Set.mem_Ioi.mp hx).ne'
  exact (continuousOn_const.mul (hr.sub continuousOn_const)).div
    (continuousOn_const.mul (hr.add continuousOn_const))
    fun _ (hx : 0 < _) ↦ (mul_pos hα
      (add_pos (Real.rpow_pos_of_pos hx β) (Real.rpow_pos_of_pos hα β))).ne'

private lemma continuousOn_logPdfDerivBeta {α β : ℝ} (hα : 0 < α) :
    ContinuousOn (logPdfDerivBeta α β) (Set.Ioi 0) := by
  rw [show logPdfDerivBeta α β = fun x ↦ Real.log (x / α) * (α ^ β - x ^ β) / (α ^ β + x ^ β) +
    1 / β from funext (logPdfDerivBeta_def α β)]
  have hr : ContinuousOn (fun x : ℝ ↦ x ^ β) (Set.Ioi 0) :=
    ContinuousOn.rpow_const continuousOn_id fun _ hx ↦ Or.inl (Set.mem_Ioi.mp hx).ne'
  exact (((ContinuousOn.log (continuousOn_id.div_const α) fun _ hx ↦ (div_pos hx hα).ne').mul
    (continuousOn_const.sub hr)).div (continuousOn_const.add hr)
    fun _ (hx : 0 < _) ↦ (add_pos (Real.rpow_pos_of_pos hα β) (Real.rpow_pos_of_pos hx β)).ne').add
    continuousOn_const

private lemma continuousOn_logLogisticPDFReal {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ContinuousOn (TauCeti.Probability.logLogisticPDFReal α β) (Set.Ioi 0) := by
  have hr (p : ℝ) : ContinuousOn (fun x : ℝ ↦ x ^ p) (Set.Ioi 0) :=
    ContinuousOn.rpow_const continuousOn_id fun _ hx ↦ Or.inl (Set.mem_Ioi.mp hx).ne'
  exact ((continuousOn_const.mul (hr (β - 1))).div ((hr β |>.add continuousOn_const).pow 2)
    fun _ (hx : 0 < _) ↦ (sq_pos_of_pos
      (add_pos (Real.rpow_pos_of_pos hx β) (Real.rpow_pos_of_pos hα β))).ne').congr
    fun _ hx ↦ logLogisticPDFReal_eq_paper hα hβ hx

private lemma dotProduct_mulVec_JMat {α β τ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hτ : 0 ≤ τ)
    (hmom : dpdMomentCondition β τ) (v : Fin 2 → ℝ) :
    MeasureTheory.IntegrableOn
        (fun x ↦ (v 0 * logPdfDerivAlpha α β x + v 1 * logPdfDerivBeta α β x) ^ 2 *
          (TauCeti.Probability.logLogisticPDFReal α β x) ^ (1 + τ)) (Set.Ioi 0) ∧
      star v ⬝ᵥ (JMat τ α β *ᵥ v) = ∫ x in Set.Ioi (0 : ℝ),
        (v 0 * logPdfDerivAlpha α β x + v 1 * logPdfDerivBeta α β x) ^ 2 *
          (TauCeti.Probability.logLogisticPDFReal α β x) ^ (1 + τ) := by
  obtain ⟨hint_raw, hval⟩ := integral_comb3
    (integrableOn_sq_logPdfDerivAlpha_mul_rpow hα hβ hτ hmom)
    (integrableOn_logPdfDerivAlpha_mul_logPdfDerivBeta_mul_rpow hα hβ hτ hmom)
    (integrableOn_sq_logPdfDerivBeta_mul_rpow hα hβ hτ hmom) (v 0 ^ 2) (2 * v 0 * v 1) (v 1 ^ 2)
  refine ⟨MeasureTheory.IntegrableOn.congr_fun (by exact hint_raw) (fun x _ ↦ by ring)
    measurableSet_Ioi, ?_⟩
  have hquad : star v ⬝ᵥ (JMat τ α β *ᵥ v) =
      v 0 ^ 2 * J11 τ α β + 2 * v 0 * v 1 * J12 τ α β + v 1 ^ 2 * J22 τ α β := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, JMat_def]; ring
  rw [hquad, J11_eq_integral hα hβ hτ hmom, J12_eq_integral hα hβ hτ hmom,
    J22_eq_integral hα hβ hτ hmom, ← hval]
  exact setIntegral_congr_fun measurableSet_Ioi (fun x _ ↦ by ring)

/-- `JMat τ α β` is positive definite for `0 < α`, `0 < β`, `0 ≤ τ`, `dpdMomentCondition β τ`. -/
theorem posDef_JMat {α β τ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hτ : 0 ≤ τ)
    (hmom : dpdMomentCondition β τ) : (JMat τ α β).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_JMat τ α β)) fun v hv ↦ ?_
  obtain ⟨hint, hquad⟩ := dotProduct_mulVec_JMat hα hβ hτ hmom v
  let g : ℝ → ℝ := fun x ↦ (v 0 * logPdfDerivAlpha α β x + v 1 * logPdfDerivBeta α β x) ^ 2 *
    (TauCeti.Probability.logLogisticPDFReal α β x) ^ (1 + τ)
  have hg_nn : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ g x := fun x hx ↦
    mul_nonneg (sq_nonneg _)
      (Real.rpow_nonneg (TauCeti.Probability.logLogisticPDFReal_pos hα hβ hx).le _)
  rw [hquad]
  refine lt_of_le_of_ne (setIntegral_nonneg measurableSet_Ioi hg_nn) fun heq ↦ hv ?_
  have hg_cont : ContinuousOn g (Set.Ioi 0) :=
    (((continuousOn_const.mul (continuousOn_logPdfDerivAlpha hα)).add
      (continuousOn_const.mul (continuousOn_logPdfDerivBeta hα))).pow 2).mul
      ((continuousOn_logLogisticPDFReal hα hβ).rpow_const fun x hx ↦
        Or.inl (TauCeti.Probability.logLogisticPDFReal_pos hα hβ hx).ne')
  have hg_zero := eq_zero_of_continuousOn_Ioi_nonneg_integral_le_zero hg_cont hg_nn hint
    (le_of_eq heq.symm)
  exact eq_zero_of_linear_comb_logPdfDeriv hα hβ fun x hx ↦ sq_eq_zero_iff.mp
    ((mul_eq_zero.mp (hg_zero x hx)).resolve_right
      (Real.rpow_pos_of_pos (TauCeti.Probability.logLogisticPDFReal_pos hα hβ hx) _).ne')

private lemma tendsto_linear_comb_llQuantile_one_sub {α β τ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hτ : 0 < τ) (v : Fin 2 → ℝ) :
    Filter.Tendsto (fun u : ℝ ↦
        (v 0 * logPdfDerivAlpha α β (llQuantile α β (1 - u)) +
          v 1 * logPdfDerivBeta α β (llQuantile α β (1 - u))) *
          (TauCeti.Probability.logLogisticPDFReal α β (llQuantile α β (1 - u))) ^ τ)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hr : 0 < τ * (1 + β⁻¹) := mul_pos hτ (by positivity)
  have hu_pow : Filter.Tendsto (fun u : ℝ ↦ u ^ (τ * (1 + β⁻¹))) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    (by simpa [Real.zero_rpow hr.ne'] using
      (Real.continuousAt_rpow_const (0 : ℝ) (τ * (1 + β⁻¹)) (Or.inr hr.le)).tendsto :
      Filter.Tendsto (fun u : ℝ ↦ u ^ (τ * (1 + β⁻¹))) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds
  have h1u_pow : Filter.Tendsto (fun u : ℝ ↦ (1 - u) ^ (τ * (1 - β⁻¹))) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa using ((continuousAt_const.sub continuousAt_id).rpow_const (Or.inl (by norm_num)) :
      ContinuousAt (fun u : ℝ ↦ (1 - u) ^ (τ * (1 - β⁻¹))) 0).continuousWithinAt.tendsto
  have h1u_log : Filter.Tendsto (fun u : ℝ ↦ Real.log (1 - u)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using ((continuousAt_const.sub continuousAt_id).log (by norm_num) :
      ContinuousAt (fun u : ℝ ↦ Real.log (1 - u)) 0).continuousWithinAt.tendsto
  have h1u_lin : Filter.Tendsto (fun u : ℝ ↦ 1 - u) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa using (show ContinuousAt (fun u : ℝ ↦ 1 - u) 0 by fun_prop).continuousWithinAt.tendsto
  have hterm1 : Filter.Tendsto (fun u : ℝ ↦ (v 0 * (β / α * (2 * (1 - u) - 1)) + v 1 * β⁻¹) *
        ((β / α) ^ τ * (1 - u) ^ (τ * (1 - β⁻¹)) * u ^ (τ * (1 + β⁻¹))))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using ((tendsto_const_nhds.mul ((tendsto_const_nhds.mul h1u_lin).sub
      tendsto_const_nhds)).const_mul (v 0) |>.add tendsto_const_nhds).mul
      ((tendsto_const_nhds.mul h1u_pow).mul hu_pow)
  have hfac : Filter.Tendsto
      (fun u : ℝ ↦ v 1 * β⁻¹ * (1 - 2 * (1 - u)) * ((β / α) ^ τ * (1 - u) ^ (τ * (1 - β⁻¹))))
      (𝓝[>] (0 : ℝ)) (𝓝 (v 1 * β⁻¹ * (1 - 2 * 1) * ((β / α) ^ τ * 1))) :=
    (tendsto_const_nhds.mul (tendsto_const_nhds.sub (tendsto_const_nhds.mul h1u_lin))).mul
      (tendsto_const_nhds.mul h1u_pow)
  have hcomb := (hterm1.add (by simpa using hfac.mul (h1u_log.mul hu_pow))).sub
    (by simpa using hfac.mul (tendsto_log_mul_rpow_nhdsGT_zero hr))
  rw [add_zero, sub_zero] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [inter_mem_nhdsWithin (Set.Ioi 0) (Iio_mem_nhds one_pos)] with u hu
  have hu0 : 0 < u := hu.1; have h1u0 : 0 < 1 - u := sub_pos.mpr hu.2
  have h1u_mem : 1 - u ∈ Set.Ioo (0 : ℝ) 1 := ⟨h1u0, by linarith⟩
  rw [logPdfDerivAlpha_llQuantile hα hβ h1u_mem, logPdfDerivBeta_llQuantile hα hβ h1u_mem,
    logLogisticPDFReal_llQuantile hα hβ h1u_mem, show 1 - (1 - u) = u by ring,
    Real.mul_rpow (mul_nonneg (div_pos hβ hα).le (Real.rpow_nonneg h1u0.le _))
      (Real.rpow_nonneg hu0.le _),
    Real.mul_rpow (div_pos hβ hα).le (Real.rpow_nonneg h1u0.le _),
    ← Real.rpow_mul h1u0.le, ← Real.rpow_mul hu0.le,
    Real.log_div h1u0.ne' hu0.ne', mul_comm (1 - β⁻¹) τ, mul_comm (1 + β⁻¹) τ]
  ring

private lemma dotProduct_mulVec_KMat {α β τ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hτ : 0 ≤ τ)
    (hmom : dpdMomentCondition β (2 * τ)) (v : Fin 2 → ℝ) :
    let c : ℝ := v 0 * xiAlpha τ α β + v 1 * xiBeta τ α β
    MeasureTheory.IntegrableOn
        (fun x ↦ ((v 0 * logPdfDerivAlpha α β x + v 1 * logPdfDerivBeta α β x) *
            (TauCeti.Probability.logLogisticPDFReal α β x) ^ τ - c) ^ 2 *
          TauCeti.Probability.logLogisticPDFReal α β x) (Set.Ioi 0) ∧
      star v ⬝ᵥ (KMat τ α β *ᵥ v) = ∫ x in Set.Ioi (0 : ℝ),
        ((v 0 * logPdfDerivAlpha α β x + v 1 * logPdfDerivBeta α β x) *
            (TauCeti.Probability.logLogisticPDFReal α β x) ^ τ - c) ^ 2 *
          TauCeti.Probability.logLogisticPDFReal α β x := by
  intro c
  have hmom1 := dpdMomentCondition_of_le hβ hτ (by linarith) hmom
  obtain ⟨hintJ2, hquadJ2⟩ := dotProduct_mulVec_JMat hα hβ (by linarith : 0 ≤ 2 * τ) hmom v
  have hint_a := integrableOn_logPdfDerivAlpha_mul_rpow hα hβ hτ hmom1
  have hint_b := integrableOn_logPdfDerivBeta_mul_rpow hα hβ hτ hmom1
  have hint_f : MeasureTheory.IntegrableOn (TauCeti.Probability.logLogisticPDFReal α β)
      (Set.Ioi 0) := by
    simpa using
      integrableOn_logLogisticPDFReal_rpow_one_add hα hβ le_rfl (dpdMomentCondition_zero β)
  have hpow_rw : ∀ x ∈ Set.Ioi (0 : ℝ),
      (TauCeti.Probability.logLogisticPDFReal α β x) ^ (1 + τ) =
          (TauCeti.Probability.logLogisticPDFReal α β x) ^ τ *
            TauCeti.Probability.logLogisticPDFReal α β x ∧
        (TauCeti.Probability.logLogisticPDFReal α β x) ^ (1 + 2 * τ) =
          ((TauCeti.Probability.logLogisticPDFReal α β x) ^ τ) ^ 2 *
            TauCeti.Probability.logLogisticPDFReal α β x := fun x hx ↦ by
    have hfx := TauCeti.Probability.logLogisticPDFReal_pos hα hβ hx
    exact ⟨by rw [Real.rpow_add hfx, Real.rpow_one, mul_comm], by
      rw [Real.rpow_add hfx, Real.rpow_one, show (2 * τ : ℝ) = τ * (2 : ℕ) by ring,
        Real.rpow_mul_natCast hfx.le, mul_comm]⟩
  have hlin_int : MeasureTheory.IntegrableOn (fun x ↦
      (v 0 * logPdfDerivAlpha α β x + v 1 * logPdfDerivBeta α β x) *
        (TauCeti.Probability.logLogisticPDFReal α β x) ^ (1 + τ)) (Set.Ioi 0) :=
    MeasureTheory.IntegrableOn.congr_fun
      (by exact (hint_a.const_mul (v 0)).add (hint_b.const_mul (v 1)))
      (fun x _ ↦ by rw [Pi.add_apply]; ring) measurableSet_Ioi
  obtain ⟨hint_raw, hcomb_val⟩ := integral_comb3 hintJ2 hlin_int hint_f 1 (-(2 * c)) (c ^ 2)
  refine ⟨MeasureTheory.IntegrableOn.congr_fun (by exact hint_raw) (fun x hx ↦ by
    obtain ⟨h1, h2⟩ := hpow_rw x hx; rw [h1, h2]; ring) measurableSet_Ioi, ?_⟩
  have hK : star v ⬝ᵥ (KMat τ α β *ᵥ v) = star v ⬝ᵥ (JMat (2 * τ) α β *ᵥ v) - c ^ 2 := by
    simp [c, dotProduct, Matrix.mulVec, Fin.sum_univ_two, KMat_def, JMat_def]; ring
  have hc_int : (∫ x in Set.Ioi (0 : ℝ),
      (v 0 * logPdfDerivAlpha α β x + v 1 * logPdfDerivBeta α β x) *
        (TauCeti.Probability.logLogisticPDFReal α β x) ^ (1 + τ)) = c := by
    dsimp only [c]
    rw [← integral_logPdfDerivAlpha_mul_rpow hα hβ hτ hmom1,
      ← integral_logPdfDerivBeta_mul_rpow hα hβ hτ hmom1, ← integral_const_mul,
      ← integral_const_mul, ← integral_add (hint_a.const_mul (v 0)) (hint_b.const_mul (v 1))]
    exact setIntegral_congr_fun measurableSet_Ioi (fun x _ ↦ by ring)
  have hf_int : (∫ x in Set.Ioi (0 : ℝ), TauCeti.Probability.logLogisticPDFReal α β x) = 1 := by
    simpa [llBetaP_zero hβ.ne', llBetaQ_zero hβ.ne', beta_one_one] using
      integral_logLogisticPDFReal_rpow_one_add hα hβ le_rfl (dpdMomentCondition_zero β)
  have hcongr :
      (∫ x in Set.Ioi (0 : ℝ), ((v 0 * logPdfDerivAlpha α β x + v 1 * logPdfDerivBeta α β x) *
          (TauCeti.Probability.logLogisticPDFReal α β x) ^ τ - c) ^ 2 *
        TauCeti.Probability.logLogisticPDFReal α β x) =
      ∫ x in Set.Ioi (0 : ℝ),
        1 * ((v 0 * logPdfDerivAlpha α β x + v 1 * logPdfDerivBeta α β x) ^ 2 *
            (TauCeti.Probability.logLogisticPDFReal α β x) ^ (1 + 2 * τ)) +
          -(2 * c) * ((v 0 * logPdfDerivAlpha α β x + v 1 * logPdfDerivBeta α β x) *
            (TauCeti.Probability.logLogisticPDFReal α β x) ^ (1 + τ)) +
          c ^ 2 * TauCeti.Probability.logLogisticPDFReal α β x :=
    setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
      obtain ⟨h1, h2⟩ := hpow_rw x hx; rw [h1, h2]; ring
  rw [hK, hquadJ2, hcongr, hcomb_val, hc_int, hf_int]; ring

/-- `KMat τ α β` is positive definite for `0 < α`, `0 < β`, `0 ≤ τ`,
`dpdMomentCondition β (2 * τ)`. -/
theorem posDef_KMat {α β τ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hτ : 0 ≤ τ)
    (hmom : dpdMomentCondition β (2 * τ)) : (KMat τ α β).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_KMat τ α β)) fun v hv ↦ ?_
  obtain ⟨hint, hquad⟩ := dotProduct_mulVec_KMat hα hβ hτ hmom v
  let c : ℝ := v 0 * xiAlpha τ α β + v 1 * xiBeta τ α β
  let g : ℝ → ℝ := fun x ↦ ((v 0 * logPdfDerivAlpha α β x + v 1 * logPdfDerivBeta α β x) *
    (TauCeti.Probability.logLogisticPDFReal α β x) ^ τ - c) ^ 2 *
    TauCeti.Probability.logLogisticPDFReal α β x
  have hg_nn : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ g x := fun x hx ↦
    mul_nonneg (sq_nonneg _) (TauCeti.Probability.logLogisticPDFReal_pos hα hβ hx).le
  rw [hquad]
  refine lt_of_le_of_ne (setIntegral_nonneg measurableSet_Ioi hg_nn) fun heq ↦ hv ?_
  have hg_cont : ContinuousOn g (Set.Ioi 0) :=
    ((((continuousOn_const.mul (continuousOn_logPdfDerivAlpha hα)).add
      (continuousOn_const.mul (continuousOn_logPdfDerivBeta hα))).mul
      ((continuousOn_logLogisticPDFReal hα hβ).rpow_const fun x hx ↦
        Or.inl (TauCeti.Probability.logLogisticPDFReal_pos hα hβ hx).ne')).sub
      continuousOn_const).pow 2 |>.mul (continuousOn_logLogisticPDFReal hα hβ)
  have hg_zero := eq_zero_of_continuousOn_Ioi_nonneg_integral_le_zero hg_cont hg_nn hint
    (le_of_eq heq.symm)
  have hconst : ∀ x ∈ Set.Ioi (0 : ℝ),
      (v 0 * logPdfDerivAlpha α β x + v 1 * logPdfDerivBeta α β x) *
        (TauCeti.Probability.logLogisticPDFReal α β x) ^ τ = c := fun x hx ↦
    sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp (hg_zero x hx)).resolve_right
      (TauCeti.Probability.logLogisticPDFReal_pos hα hβ hx).ne'))
  have hc0 : c = 0 := by
    rcases hτ.eq_or_lt with rfl | hτpos
    · simp [c]
    · refine tendsto_nhds_unique tendsto_const_nhds
        ((tendsto_linear_comb_llQuantile_one_sub hα hβ hτpos v).congr' ?_)
      filter_upwards [inter_mem_nhdsWithin (Set.Ioi 0) (Iio_mem_nhds one_pos)] with u hu
      have hu0 : 0 < u := hu.1; have hu1 : u < 1 := hu.2
      exact hconst _ (llQuantile_mem_Ioi hα ⟨sub_pos.mpr hu1, by linarith⟩)
  exact eq_zero_of_linear_comb_logPdfDeriv hα hβ fun x hx ↦
    (mul_eq_zero.mp (by rw [← hc0]; exact hconst x hx)).resolve_right
      (Real.rpow_pos_of_pos (TauCeti.Probability.logLogisticPDFReal_pos hα hβ hx) _).ne'

/-- `sigmaMat τ α β` is positive definite for `0 < α`, `0 < β`, `0 ≤ τ`,
`dpdMomentCondition β (2 * τ)`. -/
theorem posDef_sigmaMat {α β τ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hτ : 0 ≤ τ)
    (hmom : dpdMomentCondition β (2 * τ)) : (sigmaMat τ α β).PosDef := by
  have hJ := posDef_JMat hα hβ hτ (dpdMomentCondition_of_le hβ hτ (by linarith) hmom)
  have hK := posDef_KMat hα hβ hτ hmom
  have hJinv := hJ.inv
  have hres := hK.conjTranspose_mul_mul_same (B := (JMat τ α β)⁻¹) hJinv.mulVec_injective
  rwa [hJinv.isHermitian.eq, ← sigmaMat_def] at hres

/-- Positivity of `J11 τ α β`. -/
theorem J11_pos {α β τ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hτ : 0 ≤ τ) (hmom : dpdMomentCondition β τ) :
    0 < J11 τ α β := by simpa using (posDef_JMat hα hβ hτ hmom).diag_pos (i := 0)

/-- Positivity of `J22 τ α β`. -/
theorem J22_pos {α β τ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hτ : 0 ≤ τ) (hmom : dpdMomentCondition β τ) :
    0 < J22 τ α β := by simpa using (posDef_JMat hα hβ hτ hmom).diag_pos (i := 1)

/-- Positivity of `K11 τ α β`. -/
theorem K11_pos {α β τ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hτ : 0 ≤ τ)
    (hmom : dpdMomentCondition β (2 * τ)) : 0 < K11 τ α β := by
  simpa using (posDef_KMat hα hβ hτ hmom).diag_pos (i := 0)

/-- Positivity of `K22 τ α β`. -/
theorem K22_pos {α β τ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hτ : 0 ≤ τ)
    (hmom : dpdMomentCondition β (2 * τ)) : 0 < K22 τ α β := by
  simpa using (posDef_KMat hα hβ hτ hmom).diag_pos (i := 1)

/-- At `τ = 0`, `J11 0 α β = β ^ 2 / (3 * α ^ 2)` for `0 < α` and `0 < β`. -/
theorem J11_zero {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) : J11 0 α β = β ^ 2 / (3 * α ^ 2) := by
  rw [J11_def, llBetaP_zero hβ.ne', llBetaQ_zero hβ.ne']; norm_num
  have hαne : α ≠ 0 := hα.ne'; have hβne : β ≠ 0 := hβ.ne'; field_simp; ring

/-- At `τ = 0`, `J12 0 α β = 0` for `0 < α` and `0 < β`. -/
theorem J12_zero {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) : J12 0 α β = 0 := by
  have hαne : α ≠ 0 := hα.ne'
  rw [J12_def, B1_def, B2_def, B3_def, B4_def, B5_def, B6_def,
    llBetaP_zero hβ.ne', llBetaQ_zero hβ.ne', Real.rpow_zero]
  norm_num; rw [digamma_two_eq]; ring

/-- At `τ = 0`, `J22 0 α β = (3 + Real.pi ^ 2) / (9 * β ^ 2)` for `0 < β`. -/
theorem J22_zero (α : ℝ) {β : ℝ} (hβ : 0 < β) :
    J22 0 α β = (3 + Real.pi ^ 2) / (9 * β ^ 2) := by
  have htri2 : Real.polygamma 1 (2 : ℝ) = Real.polygamma 1 1 - 1 := by
    have h := Real.polygamma_add_one_of_pos (le_refl 1) zero_lt_one; norm_num at h ⊢; linarith
  have htri3 : Real.polygamma 1 (3 : ℝ) = Real.polygamma 1 1 - 5 / 4 := by
    have h := Real.polygamma_add_one_of_pos (le_refl 1) (by norm_num : (0 : ℝ) < 2)
    norm_num at h; linarith
  have hβpow : β ^ ((0 : ℝ) - 2) = (β ^ 2)⁻¹ := by
    rw [zero_sub, Real.rpow_neg hβ.le, ← Real.rpow_natCast β 2]; norm_num
  rw [J22_def, N1_def, N2_def, N3_def, N4_def, N5_def, N6_def,
    llBetaP_zero hβ.ne', llBetaQ_zero hβ.ne', Real.rpow_zero, hβpow]
  norm_num; rw [digamma_two_eq, digamma_three_eq, htri2, htri3, Real.polygamma_one_one]
  have hβne : β ≠ 0 := hβ.ne'; field_simp; ring

/-- At `τ = 0`, `KMat 0 α β = JMat 0 α β`. -/
theorem KMat_zero (α β : ℝ) : KMat 0 α β = JMat 0 α β := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [K11_def, K12_def, K22_def]

/-- At `τ = 0`, `sigmaMat 0 α β = (JMat 0 α β)⁻¹` for `0 < α` and `0 < β`. -/
theorem sigmaMat_zero {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    sigmaMat 0 α β = (JMat 0 α β)⁻¹ := by
  let _ := (posDef_JMat hα hβ le_rfl (dpdMomentCondition_zero β)).isUnit.invertible
  rw [sigmaMat_def, KMat_zero, Matrix.inv_mul_of_invertible, one_mul]

/-! ### Continuity in `(α, β)` -/

private lemma continuousAt_llBetaP {τ α β : ℝ} (hβ : 0 < β) :
    ContinuousAt (fun p : ℝ × ℝ ↦ llBetaP p.2 τ) (α, β) := by
  simpa [llBetaP_def] using show ContinuousAt (fun p : ℝ × ℝ ↦ (p.2 * τ + τ + p.2) / p.2)
    (α, β) by fun_prop (disch := exact hβ.ne')

private lemma continuousAt_llBetaQ {τ α β : ℝ} (hβ : 0 < β) :
    ContinuousAt (fun p : ℝ × ℝ ↦ llBetaQ p.2 τ) (α, β) := by
  simpa [llBetaQ_def] using show ContinuousAt (fun p : ℝ × ℝ ↦ (p.2 * τ - τ + p.2) / p.2)
    (α, β) by fun_prop (disch := exact hβ.ne')

private lemma continuousAt_beta_ll {τ α β : ℝ} (hβ : 0 < β) (hτ : 0 ≤ τ)
    (hmom : dpdMomentCondition β τ) (dp dq : ℝ) (hdp : 0 ≤ dp) (hdq : 0 ≤ dq) :
    ContinuousAt (fun p : ℝ × ℝ ↦ ProbabilityTheory.beta (llBetaP p.2 τ + dp) (llBetaQ p.2 τ + dq))
      (α, β) := by
  have hp : 0 < llBetaP β τ + dp := by linarith [llBetaP_pos hβ hτ]
  have hq : 0 < llBetaQ β τ + dq := by linarith [llBetaQ_pos hβ hmom]
  have hΓ : ∀ {f : ℝ × ℝ → ℝ}, ContinuousAt f (α, β) → 0 < f (α, β) →
      ContinuousAt (fun p ↦ Real.Gamma (f p)) (α, β) := fun hf hpos ↦ by
    simpa only [Function.comp_def] using
      ((Real.differentiableAt_Gamma (mem_Ioi_of_pos hpos)).continuousAt).comp hf
  have hP0 := continuousAt_llBetaP (τ := τ) (α := α) hβ
  have hQ0 := continuousAt_llBetaQ (τ := τ) (α := α) hβ
  have hGP := hΓ (f := fun p ↦ llBetaP p.2 τ + dp) (by fun_prop) hp
  have hGQ := hΓ (f := fun p ↦ llBetaQ p.2 τ + dq) (by fun_prop) hq
  have hGPQ := hΓ (f := fun p ↦ (llBetaP p.2 τ + dp) + (llBetaQ p.2 τ + dq))
    (by fun_prop) (add_pos hp hq)
  simpa [ProbabilityTheory.beta] using show ContinuousAt
    (fun p : ℝ × ℝ ↦ Real.Gamma (llBetaP p.2 τ + dp) * Real.Gamma (llBetaQ p.2 τ + dq) /
      Real.Gamma ((llBetaP p.2 τ + dp) + (llBetaQ p.2 τ + dq))) (α, β) by
    fun_prop (disch := exact (Real.Gamma_pos_of_pos (add_pos hp hq)).ne')

private lemma continuousAt_digamma_ll {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : ContinuousAt f p) (hfp : 0 < f p) : ContinuousAt (fun q ↦ Real.digamma (f q)) p := by
  have hcont : ContinuousOn Real.digamma (Set.Ioi 0) := by
    simpa [funext Real.polygamma_zero] using (Real.contDiffOn_polygamma_Ioi 0).continuousOn
  simpa only [Function.comp_def] using (hcont.continuousAt (isOpen_Ioi.mem_nhds hfp)).comp hf

private lemma continuousAt_trigamma_ll {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : ContinuousAt f p) (hfp : 0 < f p) : ContinuousAt (fun q ↦ Real.polygamma 1 (f q)) p := by
  simpa only [Function.comp_def] using
    ((Real.contDiffOn_polygamma_Ioi 1).continuousOn.continuousAt (isOpen_Ioi.mem_nhds hfp)).comp hf

private lemma continuousAt_ll_beta_term {τ α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hτ : 0 ≤ τ)
    (hmom : dpdMomentCondition β τ) (e1 e2 c dp dq : ℝ) (hdp : 0 ≤ dp) (hdq : 0 ≤ dq) :
    ContinuousAt (fun p : ℝ × ℝ ↦ c * (p.2 ^ e1 / p.1 ^ e2) *
      ProbabilityTheory.beta (llBetaP p.2 τ + dp) (llBetaQ p.2 τ + dq)) (α, β) := by
  have h1 : ContinuousAt (fun p : ℝ × ℝ ↦ p.2 ^ e1) (α, β) :=
    continuousAt_snd.rpow_const (Or.inl hβ.ne')
  have h2 : ContinuousAt (fun p : ℝ × ℝ ↦ p.1 ^ e2) (α, β) :=
    continuousAt_fst.rpow_const (Or.inl hα.ne')
  have hb := continuousAt_beta_ll (α := α) hβ hτ hmom dp dq hdp hdq
  fun_prop (disch := exact (Real.rpow_pos_of_pos hα e2).ne')

private lemma continuousAt_ll_dig_term {τ α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hτ : 0 ≤ τ)
    (hmom : dpdMomentCondition β τ) (e1 e2 c dp dq : ℝ) (hdp : 0 ≤ dp) (hdq : 0 ≤ dq) :
    ContinuousAt (fun p : ℝ × ℝ ↦ c * (p.2 ^ e1 / p.1 ^ e2) *
      ProbabilityTheory.beta (llBetaP p.2 τ + dp) (llBetaQ p.2 τ + dq) *
      (Real.digamma (llBetaQ p.2 τ + dq) - Real.digamma (llBetaP p.2 τ + dp))) (α, β) := by
  have ht := continuousAt_ll_beta_term hα hβ hτ hmom e1 e2 c dp dq hdp hdq
  have hP := continuousAt_llBetaP (τ := τ) (α := α) hβ
  have hQ := continuousAt_llBetaQ (τ := τ) (α := α) hβ
  have hdP := continuousAt_digamma_ll (f := fun p : ℝ × ℝ ↦ llBetaP p.2 τ + dp)
    (by fun_prop) (by linarith [llBetaP_pos hβ hτ])
  have hdQ := continuousAt_digamma_ll (f := fun p : ℝ × ℝ ↦ llBetaQ p.2 τ + dq)
    (by fun_prop) (by linarith [llBetaQ_pos hβ hmom])
  fun_prop

private lemma continuousAt_ll_sq_term {τ α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hτ : 0 ≤ τ)
    (hmom : dpdMomentCondition β τ) (c dq : ℝ) (hdq : 0 ≤ dq) :
    ContinuousAt (fun p : ℝ × ℝ ↦ c * (p.2 ^ (τ - 2) / p.1 ^ τ) *
      ProbabilityTheory.beta (llBetaP p.2 τ) (llBetaQ p.2 τ + dq) *
      ((Real.digamma (llBetaQ p.2 τ + dq) - Real.digamma (llBetaP p.2 τ)) ^ 2 +
        Real.polygamma 1 (llBetaQ p.2 τ + dq) + Real.polygamma 1 (llBetaP p.2 τ))) (α, β) := by
  have ht : ContinuousAt (fun p : ℝ × ℝ ↦ c * (p.2 ^ (τ - 2) / p.1 ^ τ) *
      ProbabilityTheory.beta (llBetaP p.2 τ) (llBetaQ p.2 τ + dq)) (α, β) := by
    simpa using continuousAt_ll_beta_term hα hβ hτ hmom (τ - 2) τ c 0 dq le_rfl hdq
  have hP := continuousAt_llBetaP (τ := τ) (α := α) hβ
  have hQ := continuousAt_llBetaQ (τ := τ) (α := α) hβ
  have hp0 := llBetaP_pos hβ hτ
  have hq0 : 0 < llBetaQ β τ + dq := by linarith [llBetaQ_pos hβ hmom]
  have hdP := continuousAt_digamma_ll hP hp0; have htP := continuousAt_trigamma_ll hP hp0
  have hdQ := continuousAt_digamma_ll (f := fun p : ℝ × ℝ ↦ llBetaQ p.2 τ + dq) (by fun_prop) hq0
  have htQ := continuousAt_trigamma_ll (f := fun p : ℝ × ℝ ↦ llBetaQ p.2 τ + dq) (by fun_prop) hq0
  fun_prop

private lemma continuousAt_xiAlpha {τ α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hτ : 0 ≤ τ)
    (hmom : dpdMomentCondition β τ) : ContinuousAt (fun p : ℝ × ℝ ↦ xiAlpha τ p.1 p.2) (α, β) := by
  have h1 : ContinuousAt (fun p : ℝ × ℝ ↦ (p.2 / p.1) ^ (τ + 1)) (α, β) :=
    ContinuousAt.rpow_const (by fun_prop (disch := exact hα.ne')) (Or.inl (div_pos hβ hα).ne')
  have h2 : ContinuousAt (fun p : ℝ × ℝ ↦ ProbabilityTheory.beta (llBetaP p.2 τ) (llBetaQ p.2 τ))
      (α, β) := by simpa using continuousAt_beta_ll (α := α) hβ hτ hmom 0 0 le_rfl le_rfl
  simpa [xiAlpha_def] using show ContinuousAt (fun p : ℝ × ℝ ↦
    (p.2 / p.1) ^ (τ + 1) * ProbabilityTheory.beta (llBetaP p.2 τ) (llBetaQ p.2 τ) *
      (-τ / (p.2 + τ * p.2))) (α, β) by fun_prop (disch := exact (by nlinarith : β + τ * β ≠ 0))

private lemma continuousAt_xiBeta {τ α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hτ : 0 ≤ τ)
    (hmom : dpdMomentCondition β τ) : ContinuousAt (fun p : ℝ × ℝ ↦ xiBeta τ p.1 p.2) (α, β) := by
  have hpre : ContinuousAt (fun p : ℝ × ℝ ↦ (p.2 ^ (τ - 1) / p.1 ^ τ) *
      ProbabilityTheory.beta (llBetaP p.2 τ) (llBetaQ p.2 τ)) (α, β) := by
    simpa using continuousAt_ll_beta_term hα hβ hτ hmom (τ - 1) τ 1 0 0 le_rfl le_rfl
  have hdQ := continuousAt_digamma_ll (continuousAt_llBetaQ (τ := τ) (α := α) hβ)
    (llBetaQ_pos hβ hmom)
  have hdP := continuousAt_digamma_ll (continuousAt_llBetaP (τ := τ) (α := α) hβ)
    (llBetaP_pos hβ hτ)
  simpa [xiBeta_def] using show ContinuousAt (fun p : ℝ × ℝ ↦
    ((p.2 ^ (τ - 1) / p.1 ^ τ) * ProbabilityTheory.beta (llBetaP p.2 τ) (llBetaQ p.2 τ)) *
      (τ / (1 + τ)) * (1 + (Real.digamma (llBetaQ p.2 τ) - Real.digamma (llBetaP p.2 τ)) / p.2))
    (α, β) by fun_prop (disch := exact hβ.ne')

private lemma continuousAt_J11 {τ α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hτ : 0 ≤ τ)
    (hmom : dpdMomentCondition β τ) : ContinuousAt (fun p : ℝ × ℝ ↦ J11 τ p.1 p.2) (α, β) := by
  have h1 : ContinuousAt (fun p : ℝ × ℝ ↦ (p.2 / p.1) ^ (τ + 2)) (α, β) :=
    ContinuousAt.rpow_const (by fun_prop (disch := exact hα.ne')) (Or.inl (div_pos hβ hα).ne')
  have h2 : ContinuousAt (fun p : ℝ × ℝ ↦ ProbabilityTheory.beta (llBetaP p.2 τ) (llBetaQ p.2 τ))
      (α, β) := by simpa using continuousAt_beta_ll (α := α) hβ hτ hmom 0 0 le_rfl le_rfl
  simpa [J11_def] using show ContinuousAt (fun p : ℝ × ℝ ↦
    (p.2 / p.1) ^ (τ + 2) * ProbabilityTheory.beta (llBetaP p.2 τ) (llBetaQ p.2 τ) *
      (2 * ((p.2 * τ + τ + p.2) * (-τ * p.2 - p.2 + τ)) /
        (p.2 ^ 2 * (τ + 1) * (2 * τ + 3)) + 1)) (α, β) by
    fun_prop (disch := exact (by positivity : β ^ 2 * (τ + 1) * (2 * τ + 3) ≠ 0))

private lemma continuousAt_J22 {τ α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hτ : 0 ≤ τ)
    (hmom : dpdMomentCondition β τ) : ContinuousAt (fun p : ℝ × ℝ ↦ J22 τ p.1 p.2) (α, β) := by
  have h1 : ContinuousAt (fun p : ℝ × ℝ ↦ N1 τ p.1 p.2) (α, β) := by
    simpa [N1_def] using continuousAt_ll_beta_term hα hβ hτ hmom (τ - 2) τ 1 0 0 le_rfl le_rfl
  have h2 : ContinuousAt (fun p : ℝ × ℝ ↦ N2 τ p.1 p.2) (α, β) := by
    simpa [N2_def] using continuousAt_ll_dig_term hα hβ hτ hmom (τ - 2) τ 2 0 0 le_rfl le_rfl
  have h3 : ContinuousAt (fun p : ℝ × ℝ ↦ N3 τ p.1 p.2) (α, β) := by
    simpa [N3_def] using
      continuousAt_ll_dig_term hα hβ hτ hmom (τ - 2) τ (-4) 0 1 le_rfl zero_le_one
  have h4 : ContinuousAt (fun p : ℝ × ℝ ↦ N4 τ p.1 p.2) (α, β) := by
    simpa [N4_def] using continuousAt_ll_sq_term hα hβ hτ hmom 1 0 le_rfl
  have h5 : ContinuousAt (fun p : ℝ × ℝ ↦ N5 τ p.1 p.2) (α, β) := by
    simpa [N5_def] using continuousAt_ll_sq_term hα hβ hτ hmom (-4) 1 zero_le_one
  have h6 : ContinuousAt (fun p : ℝ × ℝ ↦ N6 τ p.1 p.2) (α, β) := by
    simpa [N6_def] using continuousAt_ll_sq_term hα hβ hτ hmom 4 2 (by norm_num)
  simpa [J22_def] using show ContinuousAt (fun p : ℝ × ℝ ↦
    N1 τ p.1 p.2 + N2 τ p.1 p.2 + N3 τ p.1 p.2 + N4 τ p.1 p.2 + N5 τ p.1 p.2 + N6 τ p.1 p.2)
    (α, β) by fun_prop

private lemma continuousAt_J12 {τ α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hτ : 0 ≤ τ)
    (hmom : dpdMomentCondition β τ) : ContinuousAt (fun p : ℝ × ℝ ↦ J12 τ p.1 p.2) (α, β) := by
  have h1 : ContinuousAt (fun p : ℝ × ℝ ↦ B1 τ p.1 p.2) (α, β) := by
    simpa [B1_def] using continuousAt_ll_beta_term hα hβ hτ hmom τ (τ + 1) 1 0 0 le_rfl le_rfl
  have h2 : ContinuousAt (fun p : ℝ × ℝ ↦ B2 τ p.1 p.2) (α, β) := by
    simpa [B2_def] using continuousAt_ll_dig_term hα hβ hτ hmom τ (τ + 1) 1 0 0 le_rfl le_rfl
  have h3 : ContinuousAt (fun p : ℝ × ℝ ↦ B3 τ p.1 p.2) (α, β) := by
    simpa [B3_def] using
      continuousAt_ll_dig_term hα hβ hτ hmom τ (τ + 1) (-2) 0 1 le_rfl zero_le_one
  have h4 : ContinuousAt (fun p : ℝ × ℝ ↦ B4 τ p.1 p.2) (α, β) := by
    simpa [B4_def] using
      continuousAt_ll_beta_term hα hβ hτ hmom τ (τ + 1) (-2) 1 0 zero_le_one le_rfl
  have h5 : ContinuousAt (fun p : ℝ × ℝ ↦ B5 τ p.1 p.2) (α, β) := by
    simpa [B5_def] using
      continuousAt_ll_dig_term hα hβ hτ hmom τ (τ + 1) (-2) 1 0 zero_le_one le_rfl
  have h6 : ContinuousAt (fun p : ℝ × ℝ ↦ B6 τ p.1 p.2) (α, β) := by
    simpa [B6_def] using
      continuousAt_ll_dig_term hα hβ hτ hmom τ (τ + 1) 4 1 1 zero_le_one zero_le_one
  simpa [J12_def] using show ContinuousAt (fun p : ℝ × ℝ ↦
    B1 τ p.1 p.2 + B2 τ p.1 p.2 + B3 τ p.1 p.2 + B4 τ p.1 p.2 + B5 τ p.1 p.2 + B6 τ p.1 p.2)
    (α, β) by fun_prop

/-- Continuity of `xiAlpha` on `{p | 0 < p.1 ∧ 0 < p.2 ∧ dpdMomentCondition p.2 τ}`. -/
theorem continuousOn_xiAlpha {τ : ℝ} (hτ : 0 ≤ τ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ xiAlpha τ p.1 p.2)
      {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ dpdMomentCondition p.2 τ} :=
  fun _ hp ↦ (continuousAt_xiAlpha hp.1 hp.2.1 hτ hp.2.2).continuousWithinAt
/-- Continuity of `xiBeta` on `{p | 0 < p.1 ∧ 0 < p.2 ∧ dpdMomentCondition p.2 τ}`. -/
theorem continuousOn_xiBeta {τ : ℝ} (hτ : 0 ≤ τ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ xiBeta τ p.1 p.2)
      {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ dpdMomentCondition p.2 τ} :=
  fun _ hp ↦ (continuousAt_xiBeta hp.1 hp.2.1 hτ hp.2.2).continuousWithinAt
/-- Continuity of `xiVec` on `{p | 0 < p.1 ∧ 0 < p.2 ∧ dpdMomentCondition p.2 τ}`. -/
theorem continuousOn_xiVec {τ : ℝ} (hτ : 0 ≤ τ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ xiVec τ p.1 p.2)
      {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ dpdMomentCondition p.2 τ} := by
  have hpi : ContinuousOn (fun p : ℝ × ℝ ↦ ![xiAlpha τ p.1 p.2, xiBeta τ p.1 p.2])
      {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ dpdMomentCondition p.2 τ} :=
    continuousOn_pi.2 fun i ↦ by
      fin_cases i; exacts [continuousOn_xiAlpha hτ, continuousOn_xiBeta hτ]
  simpa [xiVec_def, Function.comp_def] using
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp_continuousOn hpi

private lemma continuousAt_JMat {τ α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hτ : 0 ≤ τ)
    (hmom : dpdMomentCondition β τ) : ContinuousAt (fun p : ℝ × ℝ ↦ JMat τ p.1 p.2) (α, β) := by
  refine continuousAt_pi.2 fun i ↦ continuousAt_pi.2 fun j ↦ ?_; fin_cases i <;> fin_cases j
  · simpa using continuousAt_J11 hα hβ hτ hmom
  · simpa using continuousAt_J12 hα hβ hτ hmom
  · simpa using continuousAt_J12 hα hβ hτ hmom
  · simpa using continuousAt_J22 hα hβ hτ hmom

/-- Continuity of `JMat` on `{p | 0 < p.1 ∧ 0 < p.2 ∧ dpdMomentCondition p.2 τ}`. -/
theorem continuousOn_JMat {τ : ℝ} (hτ : 0 ≤ τ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ JMat τ p.1 p.2)
      {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ dpdMomentCondition p.2 τ} :=
  fun _ hp ↦ (continuousAt_JMat hp.1 hp.2.1 hτ hp.2.2).continuousWithinAt
/-- Continuity of `J11` on `{p | 0 < p.1 ∧ 0 < p.2 ∧ dpdMomentCondition p.2 τ}`. -/
theorem continuousOn_J11 {τ : ℝ} (hτ : 0 ≤ τ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ J11 τ p.1 p.2)
      {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ dpdMomentCondition p.2 τ} :=
  fun _ hp ↦ (continuousAt_J11 hp.1 hp.2.1 hτ hp.2.2).continuousWithinAt
/-- Continuity of `J12` on `{p | 0 < p.1 ∧ 0 < p.2 ∧ dpdMomentCondition p.2 τ}`. -/
theorem continuousOn_J12 {τ : ℝ} (hτ : 0 ≤ τ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ J12 τ p.1 p.2)
      {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ dpdMomentCondition p.2 τ} :=
  fun _ hp ↦ (continuousAt_J12 hp.1 hp.2.1 hτ hp.2.2).continuousWithinAt
/-- Continuity of `J22` on `{p | 0 < p.1 ∧ 0 < p.2 ∧ dpdMomentCondition p.2 τ}`. -/
theorem continuousOn_J22 {τ : ℝ} (hτ : 0 ≤ τ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ J22 τ p.1 p.2)
      {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ dpdMomentCondition p.2 τ} :=
  fun _ hp ↦ (continuousAt_J22 hp.1 hp.2.1 hτ hp.2.2).continuousWithinAt

private lemma continuousAt_KMat {τ α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hτ : 0 ≤ τ)
    (hmom : dpdMomentCondition β (2 * τ)) :
    ContinuousAt (fun p : ℝ × ℝ ↦ KMat τ p.1 p.2) (α, β) := by
  have hmom1 := dpdMomentCondition_of_le hβ hτ (by linarith) hmom
  have hJ11 := continuousAt_J11 hα hβ (by linarith : 0 ≤ 2 * τ) hmom
  have hJ12 := continuousAt_J12 hα hβ (by linarith : 0 ≤ 2 * τ) hmom
  have hJ22 := continuousAt_J22 hα hβ (by linarith : 0 ≤ 2 * τ) hmom
  have hxa := continuousAt_xiAlpha hα hβ hτ hmom1
  have hxb := continuousAt_xiBeta hα hβ hτ hmom1
  rw [show (fun p : ℝ × ℝ ↦ KMat τ p.1 p.2) = fun p : ℝ × ℝ ↦ Matrix.of ![![K11 τ p.1 p.2,
      K12 τ p.1 p.2], ![K12 τ p.1 p.2, K22 τ p.1 p.2]] from funext fun p ↦ KMat_eq_of τ p.1 p.2]
  refine continuousAt_pi.2 fun i ↦ continuousAt_pi.2 fun j ↦ ?_; fin_cases i <;> fin_cases j
  · simpa [K11_def] using show ContinuousAt (fun q : ℝ × ℝ ↦
      J11 (2 * τ) q.1 q.2 - xiAlpha τ q.1 q.2 * xiAlpha τ q.1 q.2) (α, β) by fun_prop
  · simpa [K12_def] using show ContinuousAt (fun q : ℝ × ℝ ↦
      J12 (2 * τ) q.1 q.2 - xiAlpha τ q.1 q.2 * xiBeta τ q.1 q.2) (α, β) by fun_prop
  · simpa [K12_def] using show ContinuousAt (fun q : ℝ × ℝ ↦
      J12 (2 * τ) q.1 q.2 - xiAlpha τ q.1 q.2 * xiBeta τ q.1 q.2) (α, β) by fun_prop
  · simpa [K22_def] using show ContinuousAt (fun q : ℝ × ℝ ↦
      J22 (2 * τ) q.1 q.2 - xiBeta τ q.1 q.2 * xiBeta τ q.1 q.2) (α, β) by fun_prop

/-- Continuity of `KMat` on `{p | 0 < p.1 ∧ 0 < p.2 ∧ dpdMomentCondition p.2 (2 * τ)}`. -/
theorem continuousOn_KMat {τ : ℝ} (hτ : 0 ≤ τ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ KMat τ p.1 p.2)
      {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ dpdMomentCondition p.2 (2 * τ)} :=
  fun _ hp ↦ (continuousAt_KMat hp.1 hp.2.1 hτ hp.2.2).continuousWithinAt
/-- Continuity of `K11` on `{p | 0 < p.1 ∧ 0 < p.2 ∧ dpdMomentCondition p.2 (2 * τ)}`. -/
theorem continuousOn_K11 {τ : ℝ} (hτ : 0 ≤ τ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ K11 τ p.1 p.2)
      {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ dpdMomentCondition p.2 (2 * τ)} :=
  fun _ hp ↦ by
    have h := continuousAt_pi.1 (continuousAt_pi.1 (continuousAt_KMat hp.1 hp.2.1 hτ hp.2.2) 0) 0
    simpa [KMat_zero_zero] using h.continuousWithinAt
/-- Continuity of `K12` on `{p | 0 < p.1 ∧ 0 < p.2 ∧ dpdMomentCondition p.2 (2 * τ)}`. -/
theorem continuousOn_K12 {τ : ℝ} (hτ : 0 ≤ τ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ K12 τ p.1 p.2)
      {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ dpdMomentCondition p.2 (2 * τ)} :=
  fun _ hp ↦ by
    have h := continuousAt_pi.1 (continuousAt_pi.1 (continuousAt_KMat hp.1 hp.2.1 hτ hp.2.2) 0) 1
    simpa [KMat_zero_one] using h.continuousWithinAt
/-- Continuity of `K22` on `{p | 0 < p.1 ∧ 0 < p.2 ∧ dpdMomentCondition p.2 (2 * τ)}`. -/
theorem continuousOn_K22 {τ : ℝ} (hτ : 0 ≤ τ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ K22 τ p.1 p.2)
      {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ dpdMomentCondition p.2 (2 * τ)} :=
  fun _ hp ↦ by
    have h := continuousAt_pi.1 (continuousAt_pi.1 (continuousAt_KMat hp.1 hp.2.1 hτ hp.2.2) 1) 1
    simpa [KMat_one_one] using h.continuousWithinAt

/-- Continuity of `sigmaMat` on `{p | 0 < p.1 ∧ 0 < p.2 ∧ dpdMomentCondition p.2 (2 * τ)}`. -/
theorem continuousOn_sigmaMat {τ : ℝ} (hτ : 0 ≤ τ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ sigmaMat τ p.1 p.2)
      {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ dpdMomentCondition p.2 (2 * τ)} := by
  intro p hp
  have hmom1 := dpdMomentCondition_of_le hp.2.1 hτ (by linarith) hp.2.2
  have hJ_pos : (JMat τ p.1 p.2).PosDef := posDef_JMat hp.1 hp.2.1 hτ hmom1
  have hinv_ring : ContinuousAt Ring.inverse (JMat τ p.1 p.2).det :=
    (continuousAt_inv₀ hJ_pos.det_pos.ne').congr
      (Filter.Eventually.of_forall fun x ↦ (Ring.inverse_eq_inv x).symm)
  have hJinv : ContinuousAt (fun q : ℝ × ℝ ↦ (JMat τ q.1 q.2)⁻¹) p :=
    (continuousAt_matrix_inv (JMat τ p.1 p.2) hinv_ring).comp
      (f := fun q : ℝ × ℝ ↦ JMat τ q.1 q.2) (continuousAt_JMat hp.1 hp.2.1 hτ hmom1)
  have hK := continuousAt_KMat hp.1 hp.2.1 hτ hp.2.2
  simpa [sigmaMat_def] using (show ContinuousAt (fun q : ℝ × ℝ ↦
    (JMat τ q.1 q.2)⁻¹ * KMat τ q.1 q.2 * (JMat τ q.1 q.2)⁻¹) p by fun_prop).continuousWithinAt

end Papers.arxiv_2503_14447

end
