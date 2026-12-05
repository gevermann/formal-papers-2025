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

public import Papers.arxiv_2503_18656.SpectralBarronOps
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import PaperLib.Analysis.BochnerCompactness.KolmogorovRiesz
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Drift-Resolvent Operator and Compactness (Lemma A.1)

This module formalizes the drift operator `μ · ∇`, the drift-resolvent operator
`𝒯 = (γI - Δ)⁻¹ (μ · ∇)` (together with its regularity-upgrading lift into `𝓑^{s+1}(ℝᵈ)`),
and Lemma A.1 (`lmm:compact`) of Ye Feng and Jianfeng Lu,
*Solution Theory of Hamilton-Jacobi-Bellman Equations in Spectral Barron Spaces*
(`arXiv:2503.18656`), proving that `𝒯 : 𝓑ˢ(ℝᵈ) →L[ℝ] 𝓑ˢ(ℝᵈ)` is a compact operator for
`s ≥ 1`, `γ > 0`, and `μ ∈ 𝓑^{s-1}(ℝᵈ)` via the Kolmogorov–Riesz theorem under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2503_18656.driftOp`: bounded linear drift operator `v ↦ μ · ∇v` from
  `𝓑ˢ(ℝᵈ)` to `𝓑^{s-1}(ℝᵈ)` for `s ≥ 1`.
* `Papers.arxiv_2503_18656.driftResolventOp`: bounded linear operator
  `𝒯 = (γI - Δ)⁻¹ (μ · ∇)` on `𝓑ˢ(ℝᵈ)`.
* `Papers.arxiv_2503_18656.driftResolventLiftOp`: upgraded drift-resolvent operator
  `𝓑ˢ(ℝᵈ) →L[ℝ] 𝓑^{s+1}(ℝᵈ)` with `embedCLM_driftResolventLiftOp`.
* `Papers.arxiv_2503_18656.lmm_compact`: Lemma A.1 (`lmm:compact`), proving
  `IsCompactOperator (driftResolventOp hs hγ μ)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_18656

open MeasureTheory Filter Topology Real Complex
open scoped ENNReal NNReal RealInnerProductSpace BigOperators

/-! ### Drift Operator `μ · ∇` and Drift-Resolvent Operator `𝒯 = (γI - Δ)⁻¹ (μ · ∇)` -/

private theorem hat_sum_ae {d : ℕ} {s : ℝ} {ι : Type*} (S : Finset ι)
    (F : ι → BarronSpace d s) :
    (∑ j ∈ S, F j).hat =ᵐ[volume] fun ξ : Euc d ↦ ∑ j ∈ S, (F j).hat ξ := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      filter_upwards [BarronSpace.hat_zero_ae (d := d) (s := s)] with ξ hξ
      simpa using hξ
  | insert a t ha ih =>
      filter_upwards [BarronSpace.hat_add_ae (F a) (∑ j ∈ t, F j), ih] with ξ h1 h2
      rw [Finset.sum_insert ha, Finset.sum_insert ha, h1, h2]

/-- Bounded linear drift operator `v ↦ μ · ∇v = ∑ᵢ μᵢ ∂ᵢv` from `𝓑ˢ(ℝᵈ)` to `𝓑^{s-1}(ℝᵈ)`
for `s ≥ 1` and `μ ∈ 𝓑^{s-1}(ℝᵈ)`. -/
def driftOp {d : ℕ} {s : ℝ} (hs : 1 ≤ s) (μ : Fin d → BarronSpace d (s - 1)) :
    BarronSpace d s →L[ℝ] BarronSpace d (s - 1) :=
  ∑ i : Fin d,
    (BarronSpace.mulLeftCLM (sub_nonneg.mpr hs) (μ i)).comp
      ((BarronSpace.partialDerivCLM (s := s - 1) i).comp
        (BarronSpace.embedCLM (by linarith : (s - 1) + 1 ≤ s)))

/-- Pointwise application formula for `driftOp`. -/
@[simp]
theorem driftOp_apply {d : ℕ} {s : ℝ} (hs : 1 ≤ s)
    (μ : Fin d → BarronSpace d (s - 1)) (v : BarronSpace d s) :
    driftOp hs μ v =
      ∑ i : Fin d, (μ i).mul (sub_nonneg.mpr hs)
        (BarronSpace.partialDerivCLM (s := s - 1) i
          (BarronSpace.embedCLM (by linarith : (s - 1) + 1 ≤ s) v)) := by
  unfold driftOp
  simp [BarronSpace.mulLeftCLM_apply]

/-- Spectral Barron norm bound `‖μ · ∇v‖_{𝓑^{s-1}} ≤ ‖μ‖_{𝓑^{s-1}} ‖v‖_{𝓑ˢ}`. -/
theorem norm_driftOp_le {d : ℕ} {s : ℝ} (hs : 1 ≤ s)
    (μ : Fin d → BarronSpace d (s - 1)) (v : BarronSpace d s) :
    ‖driftOp hs μ v‖ ≤ vecNorm μ * ‖v‖ := by
  rw [driftOp_apply]
  calc ‖∑ i : Fin d, (μ i).mul (sub_nonneg.mpr hs)
          (BarronSpace.partialDerivCLM (s := s - 1) i
            (BarronSpace.embedCLM (by linarith : (s - 1) + 1 ≤ s) v))‖
      ≤ ∑ i : Fin d, ‖(μ i).mul (sub_nonneg.mpr hs)
          (BarronSpace.partialDerivCLM (s := s - 1) i
            (BarronSpace.embedCLM (by linarith : (s - 1) + 1 ≤ s) v))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ i : Fin d, ‖μ i‖ *
          ‖BarronSpace.partialDerivCLM (s := s - 1) i
            (BarronSpace.embedCLM (by linarith : (s - 1) + 1 ≤ s) v)‖ :=
        Finset.sum_le_sum fun i _ ↦ BarronSpace.norm_mul_le (sub_nonneg.mpr hs) _ _
    _ ≤ ∑ i : Fin d, ‖μ i‖ * ‖v‖ := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        exact (BarronSpace.norm_partialDerivCLM_le i _).trans (BarronSpace.norm_embedCLM_le _ v)
    _ = vecNorm μ * ‖v‖ := by rw [← Finset.sum_mul, vecNorm_def]

/-- Fourier transform of `driftOp hs μ v` is a.e. the convolution sum
`∑ᵢ ∫ η, (μᵢ)̂(ξ - η) (i ηᵢ v̂(η)) dη`. -/
theorem hat_driftOp_ae {d : ℕ} {s : ℝ} (hs : 1 ≤ s)
    (μ : Fin d → BarronSpace d (s - 1)) (v : BarronSpace d s) :
    (driftOp hs μ v).hat =ᵐ[volume]
      fun ξ : Euc d ↦ ∑ i : Fin d,
        ∫ η : Euc d, (μ i).hat (ξ - η) * (Complex.I * (η.ofLp i : ℂ) * v.hat η) := by
  rw [driftOp_apply]
  let dv : Fin d → BarronSpace d (s - 1) := fun i ↦
    BarronSpace.partialDerivCLM (s := s - 1) i
      (BarronSpace.embedCLM (by linarith : (s - 1) + 1 ≤ s) v)
  have hterm : ∀ i : Fin d,
      ((μ i).mul (sub_nonneg.mpr hs) (dv i)).hat =ᵐ[volume]
        fun ξ : Euc d ↦
          ∫ η : Euc d, (μ i).hat (ξ - η) * (Complex.I * (η.ofLp i : ℂ) * v.hat η) := by
    intro i
    filter_upwards [BarronSpace.hat_mul_ae (sub_nonneg.mpr hs) (μ i) (dv i)] with ξ hξ
    rw [hξ, ← integral_sub_left_eq_self (fun η : Euc d ↦ (μ i).hat η * (dv i).hat (ξ - η))
      volume ξ]
    refine integral_congr_ae ?_
    filter_upwards [BarronSpace.hat_partialDerivCLM_ae i
        (BarronSpace.embedCLM (by linarith : (s - 1) + 1 ≤ s) v),
      BarronSpace.hat_embedCLM_ae (by linarith : (s - 1) + 1 ≤ s) v] with η h1 h2
    rw [sub_sub_cancel, h1, h2]
  filter_upwards [hat_sum_ae Finset.univ (fun i ↦ (μ i).mul (sub_nonneg.mpr hs) (dv i)),
    ae_all_iff.mpr hterm] with ξ h1 h2
  rw [h1]
  exact Finset.sum_congr rfl fun i _ ↦ h2 i

/-- Pointwise evaluation of `driftOp hs μ v` equals `∑ᵢ μᵢ(x) (∂ᵢv)(x)`. -/
theorem eval_driftOp {d : ℕ} {s : ℝ} (hs : 1 ≤ s)
    (μ : Fin d → BarronSpace d (s - 1)) (v : BarronSpace d s) (x : Euc d) :
    (driftOp hs μ v).eval x =
      ∑ i : Fin d, (μ i).eval x *
        (BarronSpace.partialDerivCLM (s := s - 1) i
          (BarronSpace.embedCLM (by linarith : (s - 1) + 1 ≤ s) v)).eval x := by
  rw [driftOp_apply, eval_sum (sub_nonneg.mpr hs)]
  exact Finset.sum_congr rfl fun i _ ↦ BarronSpace.eval_mul (sub_nonneg.mpr hs) _ _ x

/-- Compatibility of `driftOp` with `embedCLM` across regularity levels `1 ≤ s₁ ≤ s₂`. -/
theorem embedCLM_driftOp {d : ℕ} {s₁ s₂ : ℝ} (hs₁ : 1 ≤ s₁) (h : s₁ ≤ s₂)
    (μ : Fin d → BarronSpace d (s₂ - 1)) (v : BarronSpace d s₂) :
    BarronSpace.embedCLM (by linarith : s₁ - 1 ≤ s₂ - 1) (driftOp (hs₁.trans h) μ v) =
      driftOp hs₁ (fun i ↦ BarronSpace.embedCLM (by linarith : s₁ - 1 ≤ s₂ - 1) (μ i))
        (BarronSpace.embedCLM h v) := by
  rw [driftOp_apply, driftOp_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [BarronSpace.embedCLM_mul (sub_nonneg.mpr hs₁) (by linarith : s₁ - 1 ≤ s₂ - 1),
    BarronSpace.embedCLM_partialDerivCLM (by linarith : s₁ - 1 ≤ s₂ - 1),
    BarronSpace.embedCLM_comp, BarronSpace.embedCLM_comp]

/-- Drift-resolvent operator `𝒯 = (γI - Δ)⁻¹ (μ · ∇) : 𝓑ˢ(ℝᵈ) →L[ℝ] 𝓑ˢ(ℝᵈ)` for `s ≥ 1`,
`γ > 0`, and `μ ∈ 𝓑^{s-1}(ℝᵈ)`. -/
def driftResolventOp {d : ℕ} {s : ℝ} (hs : 1 ≤ s) {γ : ℝ} (hγ : 0 < γ)
    (μ : Fin d → BarronSpace d (s - 1)) :
    BarronSpace d s →L[ℝ] BarronSpace d s :=
  (BarronSpace.embedCLM (by linarith : s ≤ (s - 1) + 1)).comp
    ((BarronSpace.resolventOneCLM (s := s - 1) γ hγ).comp (driftOp hs μ))

/-- Pointwise application formula for `driftResolventOp`. -/
@[simp]
theorem driftResolventOp_apply {d : ℕ} {s : ℝ} (hs : 1 ≤ s) {γ : ℝ} (hγ : 0 < γ)
    (μ : Fin d → BarronSpace d (s - 1)) (v : BarronSpace d s) :
    driftResolventOp hs hγ μ v =
      BarronSpace.embedCLM (by linarith : s ≤ (s - 1) + 1)
        (BarronSpace.resolventOneCLM (s := s - 1) γ hγ (driftOp hs μ v)) := by
  unfold driftResolventOp; rfl

/-- Regularity-upgrading drift-resolvent operator
`(γI - Δ)⁻¹ (μ · ∇) : 𝓑ˢ(ℝᵈ) →L[ℝ] 𝓑^{s+1}(ℝᵈ)`. -/
def driftResolventLiftOp {d : ℕ} {s : ℝ} (hs : 1 ≤ s) {γ : ℝ} (hγ : 0 < γ)
    (μ : Fin d → BarronSpace d (s - 1)) :
    BarronSpace d s →L[ℝ] BarronSpace d (s + 1) :=
  (BarronSpace.embedCLM (by linarith : s + 1 ≤ (s - 1) + 2)).comp
    ((BarronSpace.resolventTwoCLM (s := s - 1) γ hγ).comp (driftOp hs μ))

/-- Pointwise application formula for `driftResolventLiftOp`. -/
@[simp]
theorem driftResolventLiftOp_apply {d : ℕ} {s : ℝ} (hs : 1 ≤ s) {γ : ℝ} (hγ : 0 < γ)
    (μ : Fin d → BarronSpace d (s - 1)) (v : BarronSpace d s) :
    driftResolventLiftOp hs hγ μ v =
      BarronSpace.embedCLM (by linarith : s + 1 ≤ (s - 1) + 2)
        (BarronSpace.resolventTwoCLM (s := s - 1) γ hγ (driftOp hs μ v)) := by
  unfold driftResolventLiftOp; rfl

/-- Embedding `driftResolventLiftOp` from `𝓑^{s+1}(ℝᵈ)` down to `𝓑ˢ(ℝᵈ)` recovers
`driftResolventOp`. -/
theorem embedCLM_driftResolventLiftOp {d : ℕ} {s : ℝ} (hs : 1 ≤ s) {γ : ℝ} (hγ : 0 < γ)
    (μ : Fin d → BarronSpace d (s - 1)) (v : BarronSpace d s) :
    BarronSpace.embedCLM (by linarith : s ≤ s + 1) (driftResolventLiftOp hs hγ μ v) =
      driftResolventOp hs hγ μ v := by
  apply BarronSpace.ext_hat
  exact (BarronSpace.hat_embedCLM_ae _ _).trans
    ((BarronSpace.hat_embedCLM_ae _ _).trans
      ((BarronSpace.hat_resolventTwoCLM_ae γ hγ _).trans
        ((BarronSpace.hat_resolventOneCLM_ae γ hγ _).symm.trans
          (BarronSpace.hat_embedCLM_ae _ _).symm)))

/-- Fourier transform of `driftResolventOp hs hγ μ v` is `(γ + ‖ξ‖²)⁻¹ (μ · ∇v)̂(ξ)` a.e. -/
theorem hat_driftResolventOp_ae {d : ℕ} {s : ℝ} (hs : 1 ≤ s) {γ : ℝ} (hγ : 0 < γ)
    (μ : Fin d → BarronSpace d (s - 1)) (v : BarronSpace d s) :
    (driftResolventOp hs hγ μ v).hat =ᵐ[volume]
      fun ξ : Euc d ↦ (((γ + ‖ξ‖ ^ 2)⁻¹ : ℝ) : ℂ) * (driftOp hs μ v).hat ξ := by
  rw [driftResolventOp_apply]
  exact (BarronSpace.hat_embedCLM_ae _ _).trans
    (BarronSpace.hat_resolventOneCLM_ae γ hγ (driftOp hs μ v))

/-- Operator norm bound
`‖𝒯 v‖_{𝓑ˢ} ≤ (2 (√(1 + γ) - 1))⁻¹ ‖μ‖_{𝓑^{s-1}} ‖v‖_{𝓑ˢ}`. -/
theorem norm_driftResolventOp_le {d : ℕ} {s : ℝ} (hs : 1 ≤ s) {γ : ℝ} (hγ : 0 < γ)
    (μ : Fin d → BarronSpace d (s - 1)) (v : BarronSpace d s) :
    ‖driftResolventOp hs hγ μ v‖ ≤
      (2 * (Real.sqrt (1 + γ) - 1))⁻¹ * vecNorm μ * ‖v‖ := by
  rw [driftResolventOp_apply]
  have hpos : 0 ≤ (2 * (Real.sqrt (1 + γ) - 1))⁻¹ :=
    inv_nonneg.mpr (two_mul_sqrt_one_add_sub_one_pos hγ).le
  calc ‖BarronSpace.embedCLM (by linarith : s ≤ (s - 1) + 1)
          (BarronSpace.resolventOneCLM (s := s - 1) γ hγ (driftOp hs μ v))‖
      ≤ ‖BarronSpace.resolventOneCLM (s := s - 1) γ hγ (driftOp hs μ v)‖ :=
        BarronSpace.norm_embedCLM_le _ _
    _ ≤ (2 * (Real.sqrt (1 + γ) - 1))⁻¹ * ‖driftOp hs μ v‖ :=
        BarronSpace.norm_resolventOneCLM_le γ hγ _
    _ ≤ (2 * (Real.sqrt (1 + γ) - 1))⁻¹ * (vecNorm μ * ‖v‖) :=
        mul_le_mul_of_nonneg_left (norm_driftOp_le hs μ v) hpos
    _ = (2 * (Real.sqrt (1 + γ) - 1))⁻¹ * vecNorm μ * ‖v‖ := by ring

/-- Compatibility of `driftResolventOp` with `embedCLM` across regularity levels `1 ≤ s₁ ≤ s₂`. -/
theorem embedCLM_driftResolventOp {d : ℕ} {s₁ s₂ : ℝ} (hs₁ : 1 ≤ s₁) (h : s₁ ≤ s₂)
    {γ : ℝ} (hγ : 0 < γ) (μ : Fin d → BarronSpace d (s₂ - 1)) (v : BarronSpace d s₂) :
    BarronSpace.embedCLM h (driftResolventOp (hs₁.trans h) hγ μ v) =
      driftResolventOp hs₁ hγ
        (fun i ↦ BarronSpace.embedCLM (by linarith : s₁ - 1 ≤ s₂ - 1) (μ i))
        (BarronSpace.embedCLM h v) := by
  rw [driftResolventOp_apply, driftResolventOp_apply, BarronSpace.embedCLM_comp]
  have h1 : BarronSpace.embedCLM (by linarith : s₁ ≤ (s₂ - 1) + 1)
        (BarronSpace.resolventOneCLM (s := s₂ - 1) γ hγ (driftOp (hs₁.trans h) μ v)) =
      BarronSpace.embedCLM (by linarith : s₁ ≤ (s₁ - 1) + 1)
        (BarronSpace.embedCLM (by linarith : (s₁ - 1) + 1 ≤ (s₂ - 1) + 1)
          (BarronSpace.resolventOneCLM (s := s₂ - 1) γ hγ (driftOp (hs₁.trans h) μ v))) := by
    rw [BarronSpace.embedCLM_comp]
  rw [h1, BarronSpace.embedCLM_resolventOneCLM_order (by linarith : s₁ - 1 ≤ s₂ - 1) γ hγ,
    embedCLM_driftOp hs₁ h μ v]

/-! ### Auxiliary Analytical Estimates for Lemma A.1 -/

/-- Frequency-space multiplier weight `w(ξ) = (1 + ‖ξ‖)^s / (γ + ‖ξ‖²)`. -/
private def resolventWeight {d : ℕ} (s γ : ℝ) (ξ : Euc d) : ℝ :=
  barronWeight s ξ / (γ + ‖ξ‖ ^ 2)

private theorem resolventWeight_nonneg {d : ℕ} {s γ : ℝ} (hγ : 0 < γ) (ξ : Euc d) :
    0 ≤ resolventWeight s γ ξ :=
  div_nonneg (barronWeight_nonneg s ξ) (by positivity)

private theorem continuous_resolventWeight {d : ℕ} (s : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    Continuous (resolventWeight (d := d) s γ) :=
  (continuous_barronWeight s).div (continuous_const.add (continuous_norm.pow 2))
    fun ξ ↦ ne_of_gt (by positivity : 0 < γ + ‖ξ‖ ^ 2)

private theorem weightedHat_driftResolventOp_ae {d : ℕ} {s : ℝ} (hs : 1 ≤ s) {γ : ℝ}
    (hγ : 0 < γ) (μ : Fin d → BarronSpace d (s - 1)) (v : BarronSpace d s) :
    ((driftResolventOp hs hγ μ v).weightedHat : Euc d → ℂ) =ᵐ[volume]
      fun ξ : Euc d ↦ ((resolventWeight s γ ξ : ℝ) : ℂ) * (driftOp hs μ v).hat ξ := by
  filter_upwards [hat_driftResolventOp_ae hs hγ μ v] with ξ hξ
  have hrec : (driftResolventOp hs hγ μ v).weightedHat ξ =
      ((barronWeight s ξ : ℝ) : ℂ) * (driftResolventOp hs hγ μ v).hat ξ := by
    rw [BarronSpace.hat_def, ← mul_assoc, ← Complex.ofReal_mul, barronWeight_mul_neg_exp,
      Complex.ofReal_one, one_mul]
  rw [hrec, hξ, ← mul_assoc, ← Complex.ofReal_mul, ← div_eq_mul_inv]
  rfl

private theorem integral_norm_hat_le_norm {d : ℕ} {s : ℝ} (hs : 0 ≤ s) (u : BarronSpace d s) :
    ∫ ξ : Euc d, ‖u.hat ξ‖ ≤ ‖u‖ := by
  rw [BarronSpace.norm_eq_integral]
  refine integral_mono (BarronSpace.integrable_hat hs u).norm
    (BarronSpace.integrable_norm_hat_mul_weight u) fun ξ ↦ ?_
  have hw : 1 ≤ (1 + ‖ξ‖) ^ s := by simpa only [barronWeight_def] using one_le_barronWeight hs ξ
  calc ‖u.hat ξ‖ = ‖u.hat ξ‖ * 1 := (mul_one _).symm
    _ ≤ ‖u.hat ξ‖ * (1 + ‖ξ‖) ^ s := mul_le_mul_of_nonneg_left hw (norm_nonneg _)

/-- Auxiliary measure-preserving shear `(ξ, η) ↦ (ξ - η, η)` on `ℝᵈ × ℝᵈ`. -/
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

/-- `L¹` translation continuity bound for convolutions:
`∫ ‖(u * w)̂(ξ + y) - (u * w)̂(ξ)‖ dξ ≤ (∫ ‖û(ζ + y) - û(ζ)‖ dζ) ‖w‖_{𝓑ˢ}`. -/
private theorem integral_norm_conv_sub_le {d : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (u w : BarronSpace d s) (y : Euc d) :
    ∫ ξ : Euc d, ‖(u.mul hs w).hat (ξ + y) - (u.mul hs w).hat ξ‖ ≤
      (∫ ζ : Euc d, ‖u.hat (ζ + y) - u.hat ζ‖) * ‖w‖ := by
  have hu : Integrable u.hat := BarronSpace.integrable_hat hs u
  have hw : Integrable w.hat := BarronSpace.integrable_hat hs w
  have huw : Integrable (u.mul hs w).hat := BarronSpace.integrable_hat hs (u.mul hs w)
  have hprod : Integrable (fun p : Euc d × Euc d ↦ u.hat (p.1 - p.2) * w.hat p.2)
      (volume.prod volume) :=
    ((measurePreserving_shearEquiv d).integrable_comp_emb
      (shearEquiv d).measurableEmbedding).mpr (hu.mul_prod hw)
  have hslice : ∀ᵐ ξ ∂(volume : Measure (Euc d)),
      Integrable (fun η : Euc d ↦ u.hat (ξ - η) * w.hat η) :=
    hprod.prod_right_ae
  have hslice_shift : ∀ᵐ ξ ∂(volume : Measure (Euc d)),
      Integrable (fun η : Euc d ↦ u.hat (ξ + y - η) * w.hat η) :=
    (measurePreserving_add_right (volume : Measure (Euc d)) y).quasiMeasurePreserving.ae hslice
  have hconv : (u.mul hs w).hat =ᵐ[volume]
      fun ξ : Euc d ↦ ∫ η : Euc d, u.hat (ξ - η) * w.hat η := by
    filter_upwards [BarronSpace.hat_mul_ae hs u w] with ξ hξ
    rw [hξ, ← integral_sub_left_eq_self (fun η : Euc d ↦ u.hat η * w.hat (ξ - η)) volume ξ]
    refine integral_congr_ae (.of_forall fun η ↦ ?_)
    dsimp only
    rw [sub_sub_cancel]
  have hconv_shift : (fun ξ : Euc d ↦ (u.mul hs w).hat (ξ + y)) =ᵐ[volume]
      fun ξ : Euc d ↦ ∫ η : Euc d, u.hat (ξ + y - η) * w.hat η :=
    (measurePreserving_add_right (volume : Measure (Euc d)) y).quasiMeasurePreserving.ae hconv
  let φ : Euc d → ℝ := fun ζ ↦ ‖u.hat (ζ + y) - u.hat ζ‖
  have hφ : Integrable φ := ((hu.comp_add_right y).sub hu).norm
  have hG : Integrable (fun p : Euc d × Euc d ↦ φ (p.1 - p.2) * ‖w.hat p.2‖)
      (volume.prod volume) :=
    ((measurePreserving_shearEquiv d).integrable_comp_emb
      (shearEquiv d).measurableEmbedding).mpr (hφ.mul_prod hw.norm)
  have hpoint : ∀ᵐ ξ ∂(volume : Measure (Euc d)),
      ‖(u.mul hs w).hat (ξ + y) - (u.mul hs w).hat ξ‖ ≤
        ∫ η : Euc d, φ (ξ - η) * ‖w.hat η‖ := by
    filter_upwards [hconv, hconv_shift, hslice, hslice_shift] with ξ h1 h2 h3 h4
    rw [h1, h2, ← integral_sub h4 h3]
    calc ‖∫ η : Euc d, (u.hat (ξ + y - η) * w.hat η - u.hat (ξ - η) * w.hat η)‖
        ≤ ∫ η : Euc d, ‖u.hat (ξ + y - η) * w.hat η - u.hat (ξ - η) * w.hat η‖ :=
          norm_integral_le_integral_norm _
      _ = ∫ η : Euc d, φ (ξ - η) * ‖w.hat η‖ := by
          refine integral_congr_ae (.of_forall fun η ↦ ?_)
          dsimp only [φ]
          rw [← sub_mul, norm_mul, sub_add_eq_add_sub]
  calc ∫ ξ : Euc d, ‖(u.mul hs w).hat (ξ + y) - (u.mul hs w).hat ξ‖
      ≤ ∫ ξ : Euc d, ∫ η : Euc d, φ (ξ - η) * ‖w.hat η‖ :=
        integral_mono_ae ((huw.comp_add_right y).sub huw).norm hG.integral_prod_left hpoint
    _ = ∫ η : Euc d, ∫ ξ : Euc d, φ (ξ - η) * ‖w.hat η‖ := integral_integral_swap hG
    _ = ∫ η : Euc d, (∫ ζ : Euc d, φ ζ) * ‖w.hat η‖ := by
        refine integral_congr_ae (.of_forall fun η ↦ ?_)
        dsimp only
        rw [integral_mul_const,
          integral_sub_right_eq_self (μ := (volume : Measure (Euc d))) φ η]
    _ = (∫ ζ : Euc d, φ ζ) * ∫ η : Euc d, ‖w.hat η‖ := integral_const_mul _ _
    _ ≤ (∫ ζ : Euc d, φ ζ) * ‖w‖ :=
        mul_le_mul_of_nonneg_left (integral_norm_hat_le_norm hs w)
          (integral_nonneg fun _ ↦ norm_nonneg _)

private theorem integrable_sum_finset {d : ℕ} {ι : Type*} (S : Finset ι)
    (F : ι → Euc d → ℝ) (hF : ∀ i ∈ S, Integrable (F i) volume) :
    Integrable (fun ξ : Euc d ↦ ∑ i ∈ S, F i ξ) volume := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact (integrable_zero (Euc d) ℝ volume).congr (.of_forall fun _ ↦ rfl)
  | insert a t ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hF a (Finset.mem_insert_self a t)).add
        (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

private theorem integral_sum_finset {d : ℕ} {ι : Type*} (S : Finset ι)
    (F : ι → Euc d → ℝ) (hF : ∀ i ∈ S, Integrable (F i) volume) :
    ∫ ξ : Euc d, ∑ i ∈ S, F i ξ = ∑ i ∈ S, ∫ ξ : Euc d, F i ξ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
      simp only [Finset.sum_insert ha]
      rw [integral_add (hF a (Finset.mem_insert_self a t))
        (integrable_sum_finset t F fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)]

/-- `L¹` translation continuity bound for `driftOp hs μ v`. -/
private theorem integral_norm_driftOp_sub_le {d : ℕ} {s : ℝ} (hs : 1 ≤ s)
    (μ : Fin d → BarronSpace d (s - 1)) (v : BarronSpace d s) (y : Euc d) :
    ∫ ξ : Euc d, ‖(driftOp hs μ v).hat (ξ + y) - (driftOp hs μ v).hat ξ‖ ≤
      (∑ i : Fin d, ∫ ζ : Euc d, ‖(μ i).hat (ζ + y) - (μ i).hat ζ‖) * ‖v‖ := by
  let dv : Fin d → BarronSpace d (s - 1) := fun i ↦
    BarronSpace.partialDerivCLM (s := s - 1) i
      (BarronSpace.embedCLM (by linarith : (s - 1) + 1 ≤ s) v)
  let term : Fin d → BarronSpace d (s - 1) := fun i ↦ (μ i).mul (sub_nonneg.mpr hs) (dv i)
  have hdrift : driftOp hs μ v = ∑ i : Fin d, term i := driftOp_apply hs μ v
  have hsum : (driftOp hs μ v).hat =ᵐ[volume] fun ξ : Euc d ↦ ∑ i : Fin d, (term i).hat ξ := by
    rw [hdrift]
    exact hat_sum_ae Finset.univ term
  have hsum_shift : (fun ξ : Euc d ↦ (driftOp hs μ v).hat (ξ + y)) =ᵐ[volume]
      fun ξ : Euc d ↦ ∑ i : Fin d, (term i).hat (ξ + y) :=
    (measurePreserving_add_right (volume : Measure (Euc d)) y).quasiMeasurePreserving.ae hsum
  have hg : Integrable (driftOp hs μ v).hat :=
    BarronSpace.integrable_hat (sub_nonneg.mpr hs) (driftOp hs μ v)
  have hti : ∀ i : Fin d, Integrable (fun ξ : Euc d ↦ ‖(term i).hat (ξ + y) - (term i).hat ξ‖) :=
    fun i ↦ (((BarronSpace.integrable_hat (sub_nonneg.mpr hs) (term i)).comp_add_right y).sub
      (BarronSpace.integrable_hat (sub_nonneg.mpr hs) (term i))).norm
  calc ∫ ξ : Euc d, ‖(driftOp hs μ v).hat (ξ + y) - (driftOp hs μ v).hat ξ‖
      ≤ ∫ ξ : Euc d, ∑ i : Fin d, ‖(term i).hat (ξ + y) - (term i).hat ξ‖ := by
        refine integral_mono_ae ((hg.comp_add_right y).sub hg).norm
          (integrable_sum_finset Finset.univ _ fun i _ ↦ hti i) ?_
        filter_upwards [hsum, hsum_shift] with ξ h1 h2
        rw [h1, h2, ← Finset.sum_sub_distrib]
        exact norm_sum_le _ _
    _ = ∑ i : Fin d, ∫ ξ : Euc d, ‖(term i).hat (ξ + y) - (term i).hat ξ‖ :=
        integral_sum_finset Finset.univ _ fun i _ ↦ hti i
    _ ≤ ∑ i : Fin d, (∫ ζ : Euc d, ‖(μ i).hat (ζ + y) - (μ i).hat ζ‖) * ‖dv i‖ :=
        Finset.sum_le_sum fun i _ ↦ integral_norm_conv_sub_le (sub_nonneg.mpr hs) (μ i) (dv i) y
    _ ≤ ∑ i : Fin d, (∫ ζ : Euc d, ‖(μ i).hat (ζ + y) - (μ i).hat ζ‖) * ‖v‖ := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_
          (integral_nonneg fun _ ↦ norm_nonneg _)
        exact (BarronSpace.norm_partialDerivCLM_le i _).trans (BarronSpace.norm_embedCLM_le _ v)
    _ = (∑ i : Fin d, ∫ ζ : Euc d, ‖(μ i).hat (ζ + y) - (μ i).hat ζ‖) * ‖v‖ :=
        (Finset.sum_mul _ _ _).symm

/-- Condition (ii) of Kolmogorov–Riesz (`IsLpEquivanishing`) for the weighted image of the unit
ball under `driftResolventOp`. -/
private theorem isLpEquivanishing_driftResolvent {d : ℕ} {s : ℝ} (hs : 1 ≤ s)
    {γ : ℝ} (hγ : 0 < γ) (μ : Fin d → BarronSpace d (s - 1)) :
    IsLpEquivanishing
      ((BarronSpace.toWeightedLpₗᵢ d s) ''
        (driftResolventOp hs hγ μ '' Metric.closedBall (0 : BarronSpace d s) 1)) := by
  rw [isLpEquivanishing_iff_exists_single ENNReal.one_ne_top]
  intro ε hε
  set M : ℝ := vecNorm μ + 1
  have hM : 0 < M := by linarith [vecNorm_nonneg μ]
  set R : ℝ := max 1 (2 * M / ε)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR2 : 2 * M / ε ≤ R := le_max_right _ _
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  refine ⟨R, ?_⟩
  rintro f ⟨_, ⟨v, hv, rfl⟩, rfl⟩
  simp only [ENNReal.toReal_one, Real.rpow_one, BarronSpace.toWeightedLpₗᵢ_apply]
  have hv_norm : ‖v‖ ≤ 1 := by simpa [mem_closedBall_zero_iff] using hv
  set g : BarronSpace d (s - 1) := driftOp hs μ v
  have hS_meas : MeasurableSet {ξ : Euc d | R < ‖ξ‖} :=
    (isOpen_lt continuous_const continuous_norm).measurableSet
  have htail_bound : ∀ ξ : Euc d, R < ‖ξ‖ → (1 + ‖ξ‖) / (γ + ‖ξ‖ ^ 2) ≤ ε / M := by
    intro ξ hξ
    have hξpos : 0 < ‖ξ‖ := hRpos.trans hξ
    have h1 : 1 + ‖ξ‖ ≤ 2 * ‖ξ‖ := by linarith
    have h2 : ‖ξ‖ ^ 2 ≤ γ + ‖ξ‖ ^ 2 := by linarith
    calc (1 + ‖ξ‖) / (γ + ‖ξ‖ ^ 2)
        ≤ (2 * ‖ξ‖) / ‖ξ‖ ^ 2 :=
          div_le_div₀ (by positivity) h1 (by positivity) h2
      _ = 2 / ‖ξ‖ := by rw [sq, mul_div_mul_right _ _ hξpos.ne']
      _ ≤ 2 / R := div_le_div_of_nonneg_left (by norm_num) hRpos hξ.le
      _ ≤ ε / M := by
          rw [div_le_div_iff₀ hRpos hM]
          have hmul := (div_le_iff₀ hε).mp hR2
          linarith
  have hint_dom : Integrable (fun ξ : Euc d ↦ (ε / M) * (‖g.hat ξ‖ * (1 + ‖ξ‖) ^ (s - 1))) :=
    (BarronSpace.integrable_norm_hat_mul_weight g).const_mul (ε / M)
  calc ∫ ξ in {ξ : Euc d | R < ‖ξ‖}, ‖(driftResolventOp hs hγ μ v).weightedHat ξ‖
      ≤ ∫ ξ in {ξ : Euc d | R < ‖ξ‖}, (ε / M) * (‖g.hat ξ‖ * (1 + ‖ξ‖) ^ (s - 1)) := by
        refine integral_mono_ae
          (L1.integrable_coeFn (driftResolventOp hs hγ μ v).weightedHat).norm.integrableOn
          hint_dom.integrableOn ?_
        filter_upwards [ae_restrict_of_ae (weightedHat_driftResolventOp_ae hs hγ μ v),
          ae_restrict_mem hS_meas] with ξ hξ hξR
        rw [hξ, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (resolventWeight_nonneg hγ ξ)]
        have hw : resolventWeight s γ ξ =
            ((1 + ‖ξ‖) / (γ + ‖ξ‖ ^ 2)) * (1 + ‖ξ‖) ^ (s - 1) := by
          unfold resolventWeight
          have hs' : barronWeight s ξ = (1 + ‖ξ‖) ^ (s - 1) * (1 + ‖ξ‖) := by
            rw [barronWeight_def]
            conv_lhs => rw [show s = (s - 1) + 1 by ring]
            rw [Real.rpow_add (by positivity), Real.rpow_one]
          rw [hs']
          ring
        rw [hw]
        calc ((1 + ‖ξ‖) / (γ + ‖ξ‖ ^ 2)) * (1 + ‖ξ‖) ^ (s - 1) * ‖g.hat ξ‖
            = ((1 + ‖ξ‖) / (γ + ‖ξ‖ ^ 2)) * (‖g.hat ξ‖ * (1 + ‖ξ‖) ^ (s - 1)) := by ring
          _ ≤ (ε / M) * (‖g.hat ξ‖ * (1 + ‖ξ‖) ^ (s - 1)) :=
              mul_le_mul_of_nonneg_right (htail_bound ξ hξR) (by positivity)
    _ ≤ ∫ ξ : Euc d, (ε / M) * (‖g.hat ξ‖ * (1 + ‖ξ‖) ^ (s - 1)) :=
        setIntegral_le_integral hint_dom (.of_forall fun _ ↦ by positivity)
    _ = (ε / M) * ‖g‖ := by rw [integral_const_mul, BarronSpace.norm_eq_integral]
    _ ≤ (ε / M) * (vecNorm μ * ‖v‖) :=
        mul_le_mul_of_nonneg_left (norm_driftOp_le hs μ v) (by positivity)
    _ ≤ (ε / M) * vecNorm μ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc vecNorm μ * ‖v‖ ≤ vecNorm μ * 1 :=
              mul_le_mul_of_nonneg_left hv_norm (vecNorm_nonneg μ)
          _ = vecNorm μ := mul_one _
    _ < ε := by
        have hlt : vecNorm μ < M := by dsimp only [M]; linarith
        calc (ε / M) * vecNorm μ < (ε / M) * M := mul_lt_mul_of_pos_left hlt (by positivity)
          _ = ε := div_mul_cancel₀ ε hM.ne'

/-- Condition (iii) of Kolmogorov–Riesz (`IsLpEquicontinuous`) for the weighted image of the unit
ball under `driftResolventOp`. -/
private theorem isLpEquicontinuous_driftResolvent {d : ℕ} {s : ℝ} (hs : 1 ≤ s)
    {γ : ℝ} (hγ : 0 < γ) (μ : Fin d → BarronSpace d (s - 1)) :
    IsLpEquicontinuous
      ((BarronSpace.toWeightedLpₗᵢ d s) ''
        (driftResolventOp hs hγ μ '' Metric.closedBall (0 : BarronSpace d s) 1)) := by
  let F : Set (Lp ℂ 1 (volume : Measure (Euc d))) :=
    (BarronSpace.toWeightedLpₗᵢ d s) ''
      (driftResolventOp hs hγ μ '' Metric.closedBall (0 : BarronSpace d s) 1)
  rw [isLpEquicontinuous_iff_integral ENNReal.one_ne_top]
  intro ε hε
  obtain ⟨R₀, hR₀⟩ :=
    (isLpEquivanishing_iff_exists_single ENNReal.one_ne_top F).mp
      (isLpEquivanishing_driftResolvent hs hγ μ) (ε / 4) (by linarith)
  set R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hR_ge : R₀ ≤ R := le_max_left _ _
  have htail : ∀ f ∈ F, ∫ ξ in {ξ : Euc d | R < ‖ξ‖}, ‖f ξ‖ < ε / 4 := by
    intro f hf
    have hmono : ∫ ξ in {ξ : Euc d | R < ‖ξ‖}, ‖f ξ‖ ≤
        ∫ ξ in {ξ : Euc d | R₀ < ‖ξ‖}, ‖f ξ‖ :=
      setIntegral_mono_set (L1.integrable_coeFn f).norm.integrableOn
        (.of_forall fun _ ↦ norm_nonneg _)
        (Filter.Eventually.of_forall fun ξ (hξ : R < ‖ξ‖) ↦ lt_of_le_of_lt hR_ge hξ)
    have hlt := hR₀ f hf
    simp only [ENNReal.toReal_one, Real.rpow_one] at hlt
    exact lt_of_le_of_lt hmono hlt
  set M : ℝ := vecNorm μ + 1
  have hM : 0 < M := by linarith [vecNorm_nonneg μ]
  set η₁ : ℝ := ε / (4 * M)
  have hη₁ : 0 < η₁ := by positivity
  have huc : UniformContinuousOn (resolventWeight (d := d) s γ)
      (Metric.closedBall (0 : Euc d) (3 * R)) :=
    (isCompact_closedBall (0 : Euc d) (3 * R)).uniformContinuousOn_of_continuous
      (continuous_resolventWeight s hγ).continuousOn
  obtain ⟨δ₁, hδ₁, hδ₁_uc⟩ := Metric.uniformContinuousOn_iff.mp huc η₁ hη₁
  set L₁ : ℝ := (1 + 2 * R) ^ s / γ
  have hL₁ : 0 < L₁ := by positivity
  set η₂ : ℝ := ε / (4 * L₁ * ((d : ℝ) + 1))
  have hη₂ : 0 < η₂ := by positivity
  let μ₀ : Fin d → Lp ℂ 1 (volume : Measure (Euc d)) := fun i ↦
    (BarronSpace.embedCLM (sub_nonneg.mpr hs) (μ i)).weightedHat
  have hμ₀_eq : ∀ i : Fin d, (μ₀ i : Euc d → ℂ) =ᵐ[volume] (μ i).hat := by
    intro i
    filter_upwards [BarronSpace.hat_embedCLM_ae (sub_nonneg.mpr hs) (μ i)] with ξ hξ
    have h0 : (BarronSpace.embedCLM (sub_nonneg.mpr hs) (μ i)).hat ξ = (μ₀ i : Euc d → ℂ) ξ := by
      rw [BarronSpace.hat_def]
      simp [μ₀]
    rw [← h0, hξ]
  have hμ₀_ec : IsLpEquicontinuous (Set.range μ₀) :=
    (Set.finite_range μ₀).isLpEquicontinuous ENNReal.one_ne_top
  obtain ⟨δ₂, hδ₂, hδ₂_ec⟩ :=
    (isLpEquicontinuous_iff_integral ENNReal.one_ne_top (Set.range μ₀)).mp hμ₀_ec η₂ hη₂
  refine ⟨min R (min δ₁ δ₂), lt_min hR_pos (lt_min hδ₁ hδ₂), ?_⟩
  intro y hy f hf
  simp only [ENNReal.toReal_one, Real.rpow_one]
  have hyR : ‖y‖ < R := lt_of_lt_of_le hy (min_le_left _ _)
  have hy1 : ‖y‖ < δ₁ := lt_of_lt_of_le hy ((min_le_right _ _).trans (min_le_left _ _))
  have hy2 : ‖y‖ < δ₂ := lt_of_lt_of_le hy ((min_le_right _ _).trans (min_le_right _ _))
  rcases hf with ⟨_, ⟨v, hv, rfl⟩, rfl⟩
  have hv_norm : ‖v‖ ≤ 1 := by simpa [mem_closedBall_zero_iff] using hv
  set Tv : BarronSpace d s := driftResolventOp hs hγ μ v
  set g : BarronSpace d (s - 1) := driftOp hs μ v
  set A : Set (Euc d) := Metric.closedBall (0 : Euc d) (2 * R)
  have hA_meas : MeasurableSet A := measurableSet_closedBall
  have hTv_int : Integrable (fun ξ : Euc d ↦ (Tv.weightedHat : Euc d → ℂ) ξ) :=
    L1.integrable_coeFn Tv.weightedHat
  have hdiff_int : Integrable (fun ξ : Euc d ↦ ‖Tv.weightedHat (ξ + y) - Tv.weightedHat ξ‖) :=
    ((hTv_int.comp_add_right y).sub hTv_int).norm
  have hsplit : ∫ ξ : Euc d, ‖Tv.weightedHat (ξ + y) - Tv.weightedHat ξ‖ =
      (∫ ξ in A, ‖Tv.weightedHat (ξ + y) - Tv.weightedHat ξ‖) +
        (∫ ξ in Aᶜ, ‖Tv.weightedHat (ξ + y) - Tv.weightedHat ξ‖) :=
    (integral_add_compl hA_meas hdiff_int).symm
  -- Tail estimate on Aᶜ
  have htail_compl : ∫ ξ in Aᶜ, ‖Tv.weightedHat (ξ + y) - Tv.weightedHat ξ‖ < ε / 2 := by
    have htri : ∫ ξ in Aᶜ, ‖Tv.weightedHat (ξ + y) - Tv.weightedHat ξ‖ ≤
        (∫ ξ in Aᶜ, ‖Tv.weightedHat (ξ + y)‖) + (∫ ξ in Aᶜ, ‖Tv.weightedHat ξ‖) := by
      rw [← integral_add (hTv_int.comp_add_right y).norm.integrableOn hTv_int.norm.integrableOn]
      exact integral_mono hdiff_int.integrableOn
        ((hTv_int.comp_add_right y).norm.add hTv_int.norm).integrableOn
        fun ξ ↦ norm_sub_le _ _
    have hS_meas : MeasurableSet {ζ : Euc d | R < ‖ζ‖} :=
      (isOpen_lt continuous_const continuous_norm).measurableSet
    have hshift_le : ∫ ξ in Aᶜ, ‖Tv.weightedHat (ξ + y)‖ ≤
        ∫ ζ in {ζ : Euc d | R < ‖ζ‖}, ‖Tv.weightedHat ζ‖ := by
      rw [← integral_indicator hA_meas.compl, ← integral_indicator hS_meas,
        ← integral_add_right_eq_self
          (fun ζ : Euc d ↦ {ζ : Euc d | R < ‖ζ‖}.indicator (fun ζ ↦ ‖Tv.weightedHat ζ‖) ζ) y]
      refine integral_mono ((hTv_int.comp_add_right y).norm.indicator hA_meas.compl)
        ((hTv_int.norm.indicator hS_meas).comp_add_right y) fun ξ ↦ ?_
      by_cases hξ : ξ ∈ Aᶜ
      · have h2R : 2 * R < ‖ξ‖ := by
          simpa [A, mem_closedBall_zero_iff] using hξ
        have hξy : R < ‖ξ + y‖ := by
          have hsub : ‖ξ‖ - ‖y‖ ≤ ‖ξ + y‖ := by
            have := norm_add_le (ξ + y) (-y)
            simp only [add_neg_cancel_right, norm_neg] at this
            linarith
          linarith
        have hmem : ξ + y ∈ {ζ : Euc d | R < ‖ζ‖} := hξy
        rw [Set.indicator_of_mem hξ, Set.indicator_of_mem hmem]
      · rw [Set.indicator_of_notMem hξ]
        exact Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) _
    have hsub_le : ∫ ξ in Aᶜ, ‖Tv.weightedHat ξ‖ ≤
        ∫ ζ in {ζ : Euc d | R < ‖ζ‖}, ‖Tv.weightedHat ζ‖ :=
      setIntegral_mono_set hTv_int.norm.integrableOn (.of_forall fun _ ↦ norm_nonneg _)
        (Filter.Eventually.of_forall fun ξ hξ ↦ by
          have h2R : 2 * R < ‖ξ‖ := by simpa [A, mem_closedBall_zero_iff] using hξ
          change R < ‖ξ‖
          linarith)
    have hTv_mem : Tv.weightedHat ∈ F := ⟨Tv, ⟨v, hv, rfl⟩, BarronSpace.toWeightedLpₗᵢ_apply Tv⟩
    have hlt := htail Tv.weightedHat hTv_mem
    linarith
  -- Interior estimate on A
  have hg_int : Integrable g.hat := BarronSpace.integrable_hat (sub_nonneg.mpr hs) g
  have hterm1_int : Integrable (fun ξ : Euc d ↦ η₁ * ‖g.hat (ξ + y)‖) :=
    (hg_int.comp_add_right y).norm.const_mul η₁
  have hterm2_int : Integrable (fun ξ : Euc d ↦ L₁ * ‖g.hat (ξ + y) - g.hat ξ‖) :=
    ((hg_int.comp_add_right y).sub hg_int).norm.const_mul L₁
  have hw_bound : ∀ ξ ∈ A, resolventWeight s γ ξ ≤ L₁ := by
    intro ξ hξ
    have hξ2R : ‖ξ‖ ≤ 2 * R := by simpa [A, mem_closedBall_zero_iff] using hξ
    unfold resolventWeight
    rw [barronWeight_def]
    exact div_le_div₀ (by positivity)
      (Real.rpow_le_rpow (by positivity) (by linarith) (by linarith))
      hγ (by linarith [sq_nonneg ‖ξ‖])
  have hw_uc_A : ∀ ξ ∈ A, |resolventWeight s γ (ξ + y) - resolventWeight s γ ξ| ≤ η₁ := by
    intro ξ hξ
    have hξ2R : ‖ξ‖ ≤ 2 * R := by simpa [A, mem_closedBall_zero_iff] using hξ
    have hξK : ξ ∈ Metric.closedBall (0 : Euc d) (3 * R) := by
      rw [mem_closedBall_zero_iff]; linarith
    have hξyK : ξ + y ∈ Metric.closedBall (0 : Euc d) (3 * R) := by
      rw [mem_closedBall_zero_iff]
      calc ‖ξ + y‖ ≤ ‖ξ‖ + ‖y‖ := norm_add_le ξ y
        _ ≤ 3 * R := by linarith
    have hdist : dist (ξ + y) ξ < δ₁ := by
      rw [dist_eq_norm, add_sub_cancel_left]; exact hy1
    have hlt := hδ₁_uc (ξ + y) hξyK ξ hξK hdist
    rw [Real.dist_eq] at hlt
    exact hlt.le
  have hA_bound : ∫ ξ in A, ‖Tv.weightedHat (ξ + y) - Tv.weightedHat ξ‖ ≤
      (∫ ξ in A, η₁ * ‖g.hat (ξ + y)‖) + (∫ ξ in A, L₁ * ‖g.hat (ξ + y) - g.hat ξ‖) := by
    rw [← integral_add hterm1_int.integrableOn hterm2_int.integrableOn]
    refine integral_mono_ae hdiff_int.integrableOn
      (hterm1_int.add hterm2_int).integrableOn ?_
    have hwh := weightedHat_driftResolventOp_ae hs hγ μ v
    have hwh_shift :=
      (measurePreserving_add_right (volume : Measure (Euc d)) y).quasiMeasurePreserving.ae hwh
    filter_upwards [ae_restrict_of_ae hwh, ae_restrict_of_ae hwh_shift,
      ae_restrict_mem hA_meas] with ξ h1 h2 hξA
    rw [h1, h2]
    have hdecomp : ((resolventWeight s γ (ξ + y) : ℝ) : ℂ) * g.hat (ξ + y) -
        ((resolventWeight s γ ξ : ℝ) : ℂ) * g.hat ξ =
        (((resolventWeight s γ (ξ + y) - resolventWeight s γ ξ : ℝ) : ℂ) * g.hat (ξ + y)) +
        (((resolventWeight s γ ξ : ℝ) : ℂ) * (g.hat (ξ + y) - g.hat ξ)) := by
      push_cast; ring
    rw [hdecomp]
    calc ‖(((resolventWeight s γ (ξ + y) - resolventWeight s γ ξ : ℝ) : ℂ) * g.hat (ξ + y)) +
            (((resolventWeight s γ ξ : ℝ) : ℂ) * (g.hat (ξ + y) - g.hat ξ))‖
        ≤ ‖((resolventWeight s γ (ξ + y) - resolventWeight s γ ξ : ℝ) : ℂ) * g.hat (ξ + y)‖ +
          ‖((resolventWeight s γ ξ : ℝ) : ℂ) * (g.hat (ξ + y) - g.hat ξ)‖ :=
          norm_add_le _ _
      _ = |resolventWeight s γ (ξ + y) - resolventWeight s γ ξ| * ‖g.hat (ξ + y)‖ +
          resolventWeight s γ ξ * ‖g.hat (ξ + y) - g.hat ξ‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real,
            Real.norm_of_nonneg (resolventWeight_nonneg hγ ξ)]
      _ ≤ η₁ * ‖g.hat (ξ + y)‖ + L₁ * ‖g.hat (ξ + y) - g.hat ξ‖ :=
          add_le_add
            (mul_le_mul_of_nonneg_right (hw_uc_A ξ hξA) (norm_nonneg _))
            (mul_le_mul_of_nonneg_right (hw_bound ξ hξA) (norm_nonneg _))
  -- First interior term < ε / 4
  have hA1 : ∫ ξ in A, η₁ * ‖g.hat (ξ + y)‖ < ε / 4 := by
    calc ∫ ξ in A, η₁ * ‖g.hat (ξ + y)‖
        ≤ ∫ ξ : Euc d, η₁ * ‖g.hat (ξ + y)‖ :=
          setIntegral_le_integral hterm1_int (.of_forall fun _ ↦ by positivity)
      _ = η₁ * ∫ ξ : Euc d, ‖g.hat (ξ + y)‖ := integral_const_mul _ _
      _ = η₁ * ∫ ζ : Euc d, ‖g.hat ζ‖ := by
          rw [integral_add_right_eq_self (fun ζ : Euc d ↦ ‖g.hat ζ‖) y]
      _ ≤ η₁ * ‖g‖ :=
          mul_le_mul_of_nonneg_left (integral_norm_hat_le_norm (sub_nonneg.mpr hs) g) hη₁.le
      _ ≤ η₁ * (vecNorm μ * ‖v‖) :=
          mul_le_mul_of_nonneg_left (norm_driftOp_le hs μ v) hη₁.le
      _ ≤ η₁ * vecNorm μ := by
          refine mul_le_mul_of_nonneg_left ?_ hη₁.le
          calc vecNorm μ * ‖v‖ ≤ vecNorm μ * 1 :=
                mul_le_mul_of_nonneg_left hv_norm (vecNorm_nonneg μ)
            _ = vecNorm μ := mul_one _
      _ < η₁ * M := mul_lt_mul_of_pos_left (by dsimp only [M]; linarith) hη₁
      _ = ε / 4 := by
          dsimp only [η₁]
          field_simp [hM.ne']
  -- Second interior term < ε / 4
  have hA2 : ∫ ξ in A, L₁ * ‖g.hat (ξ + y) - g.hat ξ‖ < ε / 4 := by
    have hμ_shift : ∀ i : Fin d, ∫ ζ : Euc d, ‖(μ i).hat (ζ + y) - (μ i).hat ζ‖ < η₂ := by
      intro i
      have hlt := hδ₂_ec y hy2 (μ₀ i) ⟨i, rfl⟩
      simp only [ENNReal.toReal_one, Real.rpow_one] at hlt
      have heq : (∫ ζ : Euc d, ‖(μ i).hat (ζ + y) - (μ i).hat ζ‖) =
          ∫ ζ : Euc d, ‖(μ₀ i : Euc d → ℂ) (ζ + y) - (μ₀ i : Euc d → ℂ) ζ‖ := by
        refine integral_congr_ae ?_
        have hshift :=
          (measurePreserving_add_right (volume : Measure (Euc d)) y).quasiMeasurePreserving.ae
            (hμ₀_eq i)
        filter_upwards [hμ₀_eq i, hshift] with ζ h1 h2
        rw [h1, h2]
      rw [heq]
      exact hlt
    have hsum_le : ∑ i : Fin d, ∫ ζ : Euc d, ‖(μ i).hat (ζ + y) - (μ i).hat ζ‖ ≤
        (d : ℝ) * η₂ := by
      calc ∑ i : Fin d, ∫ ζ : Euc d, ‖(μ i).hat (ζ + y) - (μ i).hat ζ‖
          ≤ ∑ _i : Fin d, η₂ := Finset.sum_le_sum fun i _ ↦ (hμ_shift i).le
        _ = (d : ℝ) * η₂ := by simp
    calc ∫ ξ in A, L₁ * ‖g.hat (ξ + y) - g.hat ξ‖
        ≤ ∫ ξ : Euc d, L₁ * ‖g.hat (ξ + y) - g.hat ξ‖ :=
          setIntegral_le_integral hterm2_int (.of_forall fun _ ↦ by positivity)
      _ = L₁ * ∫ ξ : Euc d, ‖g.hat (ξ + y) - g.hat ξ‖ := integral_const_mul _ _
      _ ≤ L₁ * ((∑ i : Fin d, ∫ ζ : Euc d, ‖(μ i).hat (ζ + y) - (μ i).hat ζ‖) * ‖v‖) :=
          mul_le_mul_of_nonneg_left (integral_norm_driftOp_sub_le hs μ v y) hL₁.le
      _ ≤ L₁ * ((∑ i : Fin d, ∫ ζ : Euc d, ‖(μ i).hat (ζ + y) - (μ i).hat ζ‖) * 1) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hv_norm (Finset.sum_nonneg fun i _ ↦
              integral_nonneg fun _ ↦ norm_nonneg _)) hL₁.le
      _ = L₁ * ∑ i : Fin d, ∫ ζ : Euc d, ‖(μ i).hat (ζ + y) - (μ i).hat ζ‖ := by rw [mul_one]
      _ ≤ L₁ * ((d : ℝ) * η₂) := mul_le_mul_of_nonneg_left hsum_le hL₁.le
      _ < L₁ * (((d : ℝ) + 1) * η₂) := by
          refine mul_lt_mul_of_pos_left ?_ hL₁
          exact mul_lt_mul_of_pos_right (by linarith) hη₂
      _ = ε / 4 := by
          dsimp only [η₂]
          have hd1 : ((d : ℝ) + 1) ≠ 0 := by positivity
          field_simp [hL₁.ne', hd1]
  simp only [BarronSpace.toWeightedLpₗᵢ_apply]
  rw [hsplit]
  linarith

/-- Condition (i) of Kolmogorov–Riesz (`IsTotallyBoundedInMean`) for the weighted image of the
unit ball under `driftResolventOp`. -/
private theorem isTotallyBoundedInMean_driftResolvent {d : ℕ} {s : ℝ} (hs : 1 ≤ s)
    {γ : ℝ} (hγ : 0 < γ) (μ : Fin d → BarronSpace d (s - 1)) :
    IsTotallyBoundedInMean
      ((BarronSpace.toWeightedLpₗᵢ d s) ''
        (driftResolventOp hs hγ μ '' Metric.closedBall (0 : BarronSpace d s) 1)) := by
  rw [isTotallyBoundedInMean_def]
  intro S _ _
  set C : ℝ := (2 * (Real.sqrt (1 + γ) - 1))⁻¹ * vecNorm μ
  refine (isCompact_closedBall (0 : ℂ) C).totallyBounded.subset ?_
  rintro z ⟨f, ⟨_, ⟨v, hv, rfl⟩, rfl⟩, rfl⟩
  simp only [BarronSpace.toWeightedLpₗᵢ_apply, mem_closedBall_zero_iff]
  have hv_norm : ‖v‖ ≤ 1 := by simpa [mem_closedBall_zero_iff] using hv
  have hC0 : 0 ≤ C :=
    mul_nonneg (inv_nonneg.mpr (two_mul_sqrt_one_add_sub_one_pos hγ).le) (vecNorm_nonneg μ)
  calc ‖∫ ξ in S, (driftResolventOp hs hγ μ v).weightedHat ξ‖
      ≤ ∫ ξ in S, ‖(driftResolventOp hs hγ μ v).weightedHat ξ‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ ξ : Euc d, ‖(driftResolventOp hs hγ μ v).weightedHat ξ‖ :=
        setIntegral_le_integral
          (L1.integrable_coeFn (driftResolventOp hs hγ μ v).weightedHat).norm
          (.of_forall fun _ ↦ norm_nonneg _)
    _ = ‖driftResolventOp hs hγ μ v‖ := by
        rw [BarronSpace.norm_def, L1.norm_eq_integral_norm]
    _ ≤ C * ‖v‖ := norm_driftResolventOp_le hs hγ μ v
    _ ≤ C * 1 := mul_le_mul_of_nonneg_left hv_norm hC0
    _ = C := mul_one C

/-! ### Lemma A.1 (`lmm:compact`) -/

/-- **Lemma A.1** (`lmm:compact`): for any `s ≥ 1`, `γ > 0`, and `μ ∈ 𝓑^{s-1}(ℝᵈ)`, the
drift-resolvent operator `𝒯 = (γI - Δ)⁻¹ (μ · ∇) : 𝓑ˢ(ℝᵈ) →L[ℝ] 𝓑ˢ(ℝᵈ)` is compact. -/
theorem lmm_compact {d : ℕ} {s : ℝ} (hs : 1 ≤ s) {γ : ℝ} (hγ : 0 < γ)
    (μ : Fin d → BarronSpace d (s - 1)) :
    IsCompactOperator (driftResolventOp hs hγ μ) := by
  change IsCompactOperator (driftResolventOp hs hγ μ).toLinearMap
  rw [isCompactOperator_iff_isCompact_closure_image_closedBall _ zero_lt_one]
  refine isCompact_iff_totallyBounded_isComplete.mpr ⟨?_, isClosed_closure.isComplete⟩
  refine TotallyBounded.closure ?_
  have hF_tb : TotallyBounded
      ((BarronSpace.toWeightedLpₗᵢ d s) ''
        (driftResolventOp hs hγ μ '' Metric.closedBall (0 : BarronSpace d s) 1)) :=
    (totallyBounded_Lp_iff (p := 1) ENNReal.one_ne_top _).mpr
      ⟨isLpEquivanishing_driftResolvent hs hγ μ,
        isLpEquicontinuous_driftResolvent hs hγ μ,
        isTotallyBoundedInMean_driftResolvent hs hγ μ⟩
  exact (totallyBounded_image_iff
    (BarronSpace.toWeightedLpₗᵢ d s).isometry.isUniformInducing).mp hF_tb

end Papers.arxiv_2503_18656

end
end
