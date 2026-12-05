module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jamie M. Taylor, David Pardo, "Stochastic
   Quadrature Rules for Solving PDEs using Neural Networks", arXiv:2504.11976,
   https://arxiv.org/abs/2504.11976v3. Original paper copyright (c) 2026 Jamie M. Taylor, David
   Pardo, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2504_11976.BiasedRuleKernel
public import Papers.arxiv_2504_11976.DeepRitz

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Section 5 Weighted DRM Euler–Lagrange Equation and Homogenized Limit PDE

Formalizes the weighted expected Deep Ritz energy, Euler–Lagrange problem, harmonic mean
coefficient $W_{\mathrm{eff}}$, and homogenized limit PDE from Section 5 of Jamie M. Taylor and
David Pardo, *Stochastic Quadrature Rules for Solving PDEs using Neural Networks*
(`arXiv:2504.11976`).

## Main declarations

1. **Weighted expected DRM energy & Euler–Lagrange equation**: `weightedDrmLoss`,
   `expected_mesh_drm_eq_weightedDrmLoss`, `expected_mesh_drmTrialNet_eq_weightedDrmLoss`,
   `IsWeightedEulerLagrange`, `existsUnique_isWeightedEulerLagrange`, `biasedDrmSolution`,
   `weightedDrmLoss_sub_eq_half_integral`, `isWeightedEulerLagrange_iff_isMin`.
2. **Harmonic mean `biasKernelEff` and homogenized problem**: `biasKernelEff`,
   `biasKernelInvSqMean`, `biasKernelEff_gt_lower`, `biasKernelEff_lt_one`,
   `biasKernelEff_inv_sq_lt_biasKernelInvSqMean`, `IsHomogenizedSolution`, `homogenizedSolution`,
   `homogenizedSolution_ne_poissonSolution`, `homogenizedSolution_ne_zero_of_continuousOn_ne_zero`.

## Source correspondence

* `UnbiasedLossV9.tex` (lines 521–535).

## Formalization Notes

None.

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2504_11976

noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped Topology ContDiff ENNReal InnerProductSpace Gradient intervalIntegral

local notation3 "E^" d:max => EuclideanSpace ℝ (Fin d)

/-! ### 1. Domain Identification, Weighted DRM Loss, and Euler–Lagrange Equation -/

local notation "μ₁" => volume.restrict (unitCubeOpen 1 : Set (E^1))
local notation "W₁" => TauCeti.W1p volume (unitCubeOpen 1) 2
local notation "W₀₁" => TauCeti.W1p0 volume (unitCubeOpen 1) 2

private lemma coe_unitCubeOpen_one_eq_euclidIoo :
    (unitCubeOpen 1 : Set (E^1)) = Quadrature.euclidIoo 0 1 := by
  ext x; simp [coe_unitCubeOpen, Quadrature.euclidIoo_def, Fin.forall_fin_one]

private lemma unitCubeOpen_one_subset_slab :
    ∀ x ∈ (unitCubeOpen 1 : Set (E^1)), x (0 : Fin 1) ∈ Set.Icc (0 : ℝ) 1 :=
  fun _ hx ↦ Set.Ioo_subset_Icc_self (mem_unitCubeOpen_iff.mp hx 0)

private lemma w1p0_gradient_zero_ae :
    (TauCeti.W1p.gradient (0 : W₁) : E^1 → E^1) =ᵐ[μ₁] fun _ ↦ 0 := by
  rw [← TauCeti.W1p.gradientL_apply, map_zero]; exact Lp.coeFn_zero (E^1) 2 μ₁

private lemma w1p0_value_zero_ae :
    (TauCeti.W1p.value (0 : W₁) : E^1 → ℝ) =ᵐ[μ₁] fun _ ↦ 0 := by
  rw [← TauCeti.W1p.valueL_apply, map_zero]; exact Lp.coeFn_zero ℝ 2 μ₁

private lemma w1p0_gradient_sub_ae (u v : W₀₁) :
    (TauCeti.W1p.gradient ((u - v : W₀₁) : W₁) : E^1 → E^1) =ᵐ[μ₁]
      fun x ↦ TauCeti.W1p.gradient (u : W₁) x - TauCeti.W1p.gradient (v : W₁) x := by
  change TauCeti.W1p.gradient ((u : W₁) - (v : W₁)) =ᵐ[μ₁] _; rw [TauCeti.W1p.gradient_sub]
  exact (Lp.coeFn_sub _ _).trans (Eventually.of_forall fun _ ↦ rfl)

private lemma w1p0_value_sub_ae (u v : W₀₁) :
    (TauCeti.W1p.value ((u - v : W₀₁) : W₁) : E^1 → ℝ) =ᵐ[μ₁]
      fun x ↦ TauCeti.W1p.value (u : W₁) x - TauCeti.W1p.value (v : W₁) x :=
  (TauCeti.W1p.value_sub_ae (u : W₁) _).trans (Eventually.of_forall fun _ ↦ rfl)

private lemma w1p0_gradient_smul_ae (c : ℝ) (u : W₀₁) :
    (TauCeti.W1p.gradient ((c • u : W₀₁) : W₁) : E^1 → E^1) =ᵐ[μ₁]
      fun x ↦ c • TauCeti.W1p.gradient (u : W₁) x := by
  have hg : TauCeti.W1p.gradient (c • (u : W₁)) = c • TauCeti.W1p.gradient (u : W₁) := by
    rw [← TauCeti.W1p.gradientL_apply, map_smul, TauCeti.W1p.gradientL_apply]
  change TauCeti.W1p.gradient (c • (u : W₁)) =ᵐ[μ₁] _; rw [hg]
  exact (Lp.coeFn_smul _ _).trans (Eventually.of_forall fun _ ↦ rfl)

private lemma w1p0_eq_inv_smul_of_smul_eq {c : ℝ} (hc : c ≠ 0) {u v : W₀₁} (h : c • u = v) :
    u = c⁻¹ • v := by rw [← h, smul_smul, inv_mul_cancel₀ hc, one_smul]

private lemma w1p0_sub_smul_eq_zero {a b : ℝ} {u : W₀₁} (hab : a • u = b • u) (hne : u ≠ 0) :
    a = b := by
  by_contra hab'
  have hval : (a - b) • TauCeti.W1p.value (u : W₁) = 0 := by
    rw [sub_smul, sub_eq_zero, ← TauCeti.W1p.valueL_apply, ← map_smul, ← map_smul]
    exact congrArg (fun z : W₀₁ ↦ TauCeti.W1p.valueL (z : W₁)) hab
  rcases smul_eq_zero.mp hval with h | h
  · exact hab' (sub_eq_zero.mp h)
  · exact hne (Subtype.ext (TauCeti.W1p.ext_value (h.trans (by
      rw [← TauCeti.W1p.valueL_apply, show ((0 : W₀₁) : W₁) = 0 from rfl, map_zero]))))

private lemma memLp_weighted_mul {W : ℝ → ℝ} {f : E^1 → ℝ} {c_hi : ℝ} (hf : MemLp f 2 μ₁)
    (hW_m : AEStronglyMeasurable (fun x : E^1 ↦ W (x 0)) μ₁)
    (hW_b : ∀ x ∈ (unitCubeOpen 1 : Set (E^1)), ‖W (x 0)‖ ≤ c_hi) :
    MemLp (fun x : E^1 ↦ f x * W (x 0)) 2 μ₁ :=
  hf.mul (memLp_top_of_bound hW_m c_hi
    ((ae_restrict_mem (unitCubeOpen 1).isOpen.measurableSet).mono hW_b))

private lemma integrable_weighted_inner_gradient {W : ℝ → ℝ} {c_hi : ℝ}
    (hW_m : AEStronglyMeasurable (fun x : E^1 ↦ W (x 0)) μ₁)
    (hW_b : ∀ x ∈ (unitCubeOpen 1 : Set (E^1)), ‖W (x 0)‖ ≤ c_hi) (u v : W₀₁) :
    Integrable (fun x : E^1 ↦
      W (x 0) * ⟪TauCeti.W1p.gradient (u : W₁) x, TauCeti.W1p.gradient (v : W₁) x⟫_ℝ) μ₁ :=
  (L2.integrable_inner _ _).bdd_mul hW_m
    ((ae_restrict_mem (unitCubeOpen 1).isOpen.measurableSet).mono hW_b)

private lemma integrable_weighted_rhs_mul_value {W : ℝ → ℝ} {f : E^1 → ℝ} {c_hi : ℝ}
    (hf : MemLp f 2 μ₁) (hW_m : AEStronglyMeasurable (fun x : E^1 ↦ W (x 0)) μ₁)
    (hW_b : ∀ x ∈ (unitCubeOpen 1 : Set (E^1)), ‖W (x 0)‖ ≤ c_hi) (v : W₀₁) :
    Integrable (fun x : E^1 ↦ f x * TauCeti.W1p.value (v : W₁) x * W (x 0)) μ₁ :=
  ((memLp_weighted_mul hf hW_m hW_b).integrable_mul (Lp.memLp (TauCeti.W1p.value (v : W₁)))).congr
    (Eventually.of_forall fun _ ↦ by simp only [Pi.mul_apply]; ring)

/-- Expected weighted 1D Deep Ritz energy functional (`UnbiasedLossV9.tex:523`). -/
def weightedDrmLoss (W : ℝ → ℝ) (f : E^1 → ℝ)
    (u : TauCeti.W1p0 volume (unitCubeOpen 1) 2) : ℝ :=
  ∫ x in (unitCubeOpen 1 : Set (E^1)),
    ((1 / 2 : ℝ) * ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume (unitCubeOpen 1) 2) x‖ ^ 2 +
      f x * TauCeti.W1p.value (u : TauCeti.W1p volume (unitCubeOpen 1) 2) x) * W (x 0)

theorem weightedDrmLoss_def (W : ℝ → ℝ) (f : E^1 → ℝ) :
    weightedDrmLoss W f = fun u : TauCeti.W1p0 volume (unitCubeOpen 1) 2 ↦
      ∫ x in (unitCubeOpen 1 : Set (E^1)),
        ((1 / 2 : ℝ) * ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume (unitCubeOpen 1) 2) x‖ ^ 2 +
          f x * TauCeti.W1p.value (u : TauCeti.W1p volume (unitCubeOpen 1) 2) x) * W (x 0) := by rfl

@[simp] theorem weightedDrmLoss_apply (W : ℝ → ℝ) (f : E^1 → ℝ)
    (u : TauCeti.W1p0 volume (unitCubeOpen 1) 2) :
    weightedDrmLoss W f u = ∫ x in (unitCubeOpen 1 : Set (E^1)),
      ((1 / 2 : ℝ) * ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume (unitCubeOpen 1) 2) x‖ ^ 2 +
        f x * TauCeti.W1p.value (u : TauCeti.W1p volume (unitCubeOpen 1) 2) x) * W (x 0) := by rfl

/-- At `u = 0`, the weighted Deep Ritz loss vanishes. -/
theorem weightedDrmLoss_zero (W : ℝ → ℝ) (f : E^1 → ℝ) : weightedDrmLoss W f 0 = 0 := by
  rw [weightedDrmLoss_apply, show ((0 : W₀₁) : W₁) = 0 from rfl]
  exact (integral_congr_ae (g := fun _ ↦ 0) (by
    filter_upwards [w1p0_gradient_zero_ae, w1p0_value_zero_ae] with x hg hv
    rw [hg, hv]; simp)).trans (by simp)

/-- For unit weight `W = 1`, `weightedDrmLoss` reduces to `drmContinuumLoss`. -/
theorem weightedDrmLoss_one (f : E^1 → ℝ) (u : TauCeti.W1p0 volume (unitCubeOpen 1) 2) :
    weightedDrmLoss (fun _ ↦ 1) f u = drmContinuumLoss (unitCubeOpen 1) f u := by
  simp [weightedDrmLoss_apply, drmContinuumLoss_apply]

/-- Weighted Euler–Lagrange equation (`UnbiasedLossV9.tex:527`):
`∫_0^1 (W(x) ⟪∇u(x), ∇v(x)⟫ + f(x) v(x) W(x)) dx = 0` for all `v ∈ W^{1,2}_0((0, 1))`. -/
def IsWeightedEulerLagrange (W : ℝ → ℝ) (f : E^1 → ℝ)
    (u : TauCeti.W1p0 volume (unitCubeOpen 1) 2) : Prop :=
  ∀ v : TauCeti.W1p0 volume (unitCubeOpen 1) 2,
    ∫ x in (unitCubeOpen 1 : Set (E^1)),
      (W (x 0) * ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume (unitCubeOpen 1) 2) x,
        TauCeti.W1p.gradient (v : TauCeti.W1p volume (unitCubeOpen 1) 2) x⟫_ℝ +
        f x * TauCeti.W1p.value (v : TauCeti.W1p volume (unitCubeOpen 1) 2) x * W (x 0)) = 0

theorem isWeightedEulerLagrange_def (W : ℝ → ℝ) (f : E^1 → ℝ)
    (u : TauCeti.W1p0 volume (unitCubeOpen 1) 2) :
    IsWeightedEulerLagrange W f u = ∀ v : TauCeti.W1p0 volume (unitCubeOpen 1) 2,
      ∫ x in (unitCubeOpen 1 : Set (E^1)),
        (W (x 0) * ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume (unitCubeOpen 1) 2) x,
          TauCeti.W1p.gradient (v : TauCeti.W1p volume (unitCubeOpen 1) 2) x⟫_ℝ +
          f x * TauCeti.W1p.value (v : TauCeti.W1p volume (unitCubeOpen 1) 2) x * W (x 0)) = 0 := by
  rfl

@[simp] theorem isWeightedEulerLagrange_iff {W : ℝ → ℝ} {f : E^1 → ℝ}
    {u : TauCeti.W1p0 volume (unitCubeOpen 1) 2} :
    IsWeightedEulerLagrange W f u ↔ ∀ v : TauCeti.W1p0 volume (unitCubeOpen 1) 2,
      ∫ x in (unitCubeOpen 1 : Set (E^1)),
        (W (x 0) * ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume (unitCubeOpen 1) 2) x,
          TauCeti.W1p.gradient (v : TauCeti.W1p volume (unitCubeOpen 1) 2) x⟫_ℝ +
          f x * TauCeti.W1p.value (v : TauCeti.W1p volume (unitCubeOpen 1) 2) x * W (x 0)) = 0 :=
  Iff.rfl

/-- For unit weight `W = 1`, `IsWeightedEulerLagrange` reduces to `IsWeakPoissonSolution`. -/
theorem isWeightedEulerLagrange_one_iff (f : E^1 → ℝ)
    (u : TauCeti.W1p0 volume (unitCubeOpen 1) 2) :
    IsWeightedEulerLagrange (fun _ ↦ 1) f u ↔ IsWeakPoissonSolution (unitCubeOpen 1) f u := by
  simp [isWeightedEulerLagrange_iff, isWeakPoissonSolution_iff]

/-- Expected discretized DRM loss over an $N$-element uniform mesh of $(0, 1)$ sampled with
`p1BiasedMeasure` equals `weightedDrmLoss (periodicBiasKernel (1 / N))`. -/
theorem expected_mesh_drm_eq_weightedDrmLoss {N : ℕ} (hN : 0 < N) {f g : E^1 → ℝ}
    (hf : IntegrableOn f (unitCubeOpen 1 : Set (E^1)) volume) (hg : ContDiff ℝ 1 g)
    {u : TauCeti.W1p0 volume (unitCubeOpen 1) 2}
    (hu_val : (TauCeti.W1p.value (u : TauCeti.W1p volume (unitCubeOpen 1) 2) : E^1 → ℝ)
        =ᵐ[volume.restrict (unitCubeOpen 1 : Set (E^1))] g)
    (hu_grad : (TauCeti.W1p.gradient (u : TauCeti.W1p volume (unitCubeOpen 1) 2) : E^1 → E^1)
        =ᵐ[volume.restrict (unitCubeOpen 1 : Set (E^1))] ∇ g) :
    (∫ ξ, Quadrature.meshEval unitIntervalElem ξ (drmPointwiseIntegrand f g)
      ∂(Quadrature.meshSampleMeasure p1BiasedMeasure N)) =
      weightedDrmLoss (periodicBiasKernel (1 / (N : ℝ))) f u := by
  have hK := isCompact_unitCubeClosed 1
  have hsub := coe_unitCubeOpen_one_eq_euclidIoo ▸ unitCubeOpen_subset_unitCubeClosed 1
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hg.continuous.continuousOn
  have hf' : IntegrableOn f (Quadrature.euclidIoo 0 1) volume :=
    coe_unitCubeOpen_one_eq_euclidIoo ▸ hf
  have hfg : IntegrableOn (fun x : E^1 ↦ f x * g x) (Quadrature.euclidIoo 0 1) volume :=
    (hf'.norm.const_mul M).mono' (hf'.aestronglyMeasurable.mul hg.continuous.aestronglyMeasurable)
      ((ae_restrict_mem (Quadrature.measurableSet_euclidIoo 0 1)).mono fun x hx ↦ by
        rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs, mul_comm M]
        exact mul_le_mul_of_nonneg_left (hM x (hsub hx)) (norm_nonneg _))
  have hder : IntegrableOn (fun x : E^1 ↦ (1 / 2 : ℝ) * ‖fderiv ℝ g x‖ ^ 2)
      (Quadrature.euclidIoo 0 1) volume :=
    ((continuous_const.mul ((hg.continuous_fderiv one_ne_zero).norm.pow 2)).continuousOn
      |>.integrableOn_compact hK).mono_set hsub
  rw [integral_meshEval_p1BiasedMeasure hN ((hder.add hfg).congr
    (Eventually.of_forall fun x ↦ (drmPointwiseIntegrand_apply f g x).symm)),
    weightedDrmLoss_apply, ← coe_unitCubeOpen_one_eq_euclidIoo]
  exact integral_congr_ae (hu_val.mp (hu_grad.mono fun x hg_ae hv ↦ by
    dsimp only; rw [drmPointwiseIntegrand_eq_gradient, hv, hg_ae]))

/-- Every `C¹` function on `ℝ¹` vanishing at `x₀ ∈ {0, 1}` defines an element of
`W^{1,2}_0((0, 1))` representing `(g, ∇ g)` on `(0, 1)`. -/
theorem exists_w1p0_of_contDiff_boundaryZero {g : E^1 → ℝ} (hg : ContDiff ℝ 1 g)
    (hbnd : ∀ x : E^1, x 0 = 0 ∨ x 0 = 1 → g x = 0) :
    ∃ u : TauCeti.W1p0 volume (unitCubeOpen 1) 2,
      (TauCeti.W1p.value (u : TauCeti.W1p volume (unitCubeOpen 1) 2) : E^1 → ℝ)
        =ᵐ[volume.restrict (unitCubeOpen 1 : Set (E^1))] g ∧
      (TauCeti.W1p.gradient (u : TauCeti.W1p volume (unitCubeOpen 1) 2) : E^1 → E^1)
        =ᵐ[volume.restrict (unitCubeOpen 1 : Set (E^1))] ∇ g := by
  obtain ⟨u, hu_val, hu_grad⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := unitCubeOpen 1) (p := 2) isOpen_univ hg.contDiffOn
    (isCompact_unitCubeClosed 1) (unitCubeOpen_subset_unitCubeClosed 1) (Set.subset_univ _)
  refine ⟨⟨u, TauCeti.W1p.mem_w1p0Submodule_of_continuousOn_closure (by simp)
    (isBounded_unitCubeOpen 1) hg.continuous.continuousOn (fun x hx ↦ hbnd x ?_) hu_val⟩,
    hu_val, hu_grad⟩
  have hx_cl := mem_unitCubeClosed_iff.mp (closure_minimal (unitCubeOpen_subset_unitCubeClosed 1)
    (isCompact_unitCubeClosed 1).isClosed hx.1) 0
  by_contra hne; push Not at hne
  exact hx.2 ((unitCubeOpen 1).isOpen.interior_eq.symm ▸ mem_unitCubeOpen_iff.mpr fun i ↦ by
    fin_cases i; exact ⟨lt_of_le_of_ne hx_cl.1 (Ne.symm hne.1), lt_of_le_of_ne hx_cl.2 hne.2⟩)

/-- Expected mesh-discretized DRM loss of `drmTrialNet 1 c` equals
`weightedDrmLoss (periodicBiasKernel (1 / N))` at its `H¹₀` class. -/
theorem expected_mesh_drmTrialNet_eq_weightedDrmLoss {N : ℕ} (hN : 0 < N)
    (c : NeuralNetwork.ANNChain 1 1) {f : E^1 → ℝ}
    (hf : IntegrableOn f (unitCubeOpen 1 : Set (E^1)) volume) :
    ∃ u : TauCeti.W1p0 volume (unitCubeOpen 1) 2,
      (TauCeti.W1p.value (u : TauCeti.W1p volume (unitCubeOpen 1) 2) : E^1 → ℝ)
        =ᵐ[volume.restrict (unitCubeOpen 1 : Set (E^1))] drmTrialNet 1 c ∧
      (∫ ξ, Quadrature.meshEval unitIntervalElem ξ (drmPointwiseIntegrand f (drmTrialNet 1 c))
        ∂(Quadrature.meshSampleMeasure p1BiasedMeasure N)) =
        weightedDrmLoss (periodicBiasKernel (1 / (N : ℝ))) f u := by
  have hcd : ContDiff ℝ 1 (drmTrialNet 1 c) := (contDiff_drmTrialNet 1 c).of_le (by simp)
  obtain ⟨u, hu_val, hu_grad⟩ := exists_w1p0_of_contDiff_boundaryZero hcd
    fun x hx ↦ drmTrialNet_eq_zero_of_coord_boundary c ⟨0, hx⟩
  exact ⟨u, hu_val, expected_mesh_drm_eq_weightedDrmLoss hN hf hcd hu_val hu_grad⟩

private lemma norm_le_of_bounds {W : ℝ → ℝ} {c_lo c_hi : ℝ} (hc_lo : 0 ≤ c_lo)
    (hW : ∀ x ∈ (unitCubeOpen 1 : Set (E^1)), c_lo ≤ W (x 0) ∧ W (x 0) ≤ c_hi) :
    ∀ x ∈ (unitCubeOpen 1 : Set (E^1)), ‖W (x 0)‖ ≤ c_hi := fun x hx ↦ by
  rw [Real.norm_of_nonneg (hc_lo.trans (hW x hx).1)]; exact (hW x hx).2

private lemma energyFormH1_smul_one_eq {W : ℝ → ℝ} (u v : W₀₁) :
    TauCeti.PDE.energyFormH1 (fun x : E^1 ↦ W (x 0) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0
        (u : W₁) (v : W₁) = ∫ x in (unitCubeOpen 1 : Set (E^1)),
      W (x 0) * ⟪TauCeti.W1p.gradient (u : W₁) x, TauCeti.W1p.gradient (v : W₁) x⟫_ℝ := by
  rw [TauCeti.PDE.energyFormH1_zero_zero_eq_setIntegral]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
    simp only [TauCeti.PDE.matrixBilinearForm_apply, Matrix.smul_mulVec, Matrix.one_mulVec,
      smul_dotProduct, smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct_comm])

/-- Existence and uniqueness of the solution to `IsWeightedEulerLagrange W f`
(`UnbiasedLossV9.tex:525-528`). -/
theorem existsUnique_isWeightedEulerLagrange {W : ℝ → ℝ} {c_lo c_hi : ℝ}
    (hc_lo : 0 < c_lo)
    (hW_meas : AEStronglyMeasurable (fun x : E^1 ↦ W (x 0))
      (volume.restrict (unitCubeOpen 1 : Set (E^1))))
    (hW_bounds : ∀ x ∈ (unitCubeOpen 1 : Set (E^1)), c_lo ≤ W (x 0) ∧ W (x 0) ≤ c_hi)
    {f : E^1 → ℝ} (hf : MemLp f 2 (volume.restrict (unitCubeOpen 1 : Set (E^1)))) :
    ∃! u : TauCeti.W1p0 volume (unitCubeOpen 1) 2, IsWeightedEulerLagrange W f u := by
  obtain ⟨x0, hx0⟩ := unitCubeOpen_nonempty 1
  have hW_norm := norm_le_of_bounds hc_lo.le hW_bounds
  have ha_ell := TauCeti.PDE.uniformlyEllipticOn_smul_one (n := Fin 1) (unitCubeOpen 1 : Set (E^1))
    (fun x ↦ W (x 0)) hc_lo ((hW_bounds x0 hx0).1.trans (hW_bounds x0 hx0).2) hW_bounds
  let rhs := (memLp_weighted_mul hf hW_meas hW_norm).neg.toLp (-fun x : E^1 ↦ f x * W (x 0))
  have hex := TauCeti.PDE.UniformlyEllipticOn.existsUnique_isWeakSolutionDirichlet_of_subset_slab
    (b := (0 : E^1 → E^1)) (c := (0 : E^1 → ℝ)) (beta := 0) (gamma := 0) ha_ell
    ((continuous_id.smul continuous_const).comp_aestronglyMeasurable hW_meas)
    aestronglyMeasurable_const aestronglyMeasurable_const (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
    (fun _ _ ↦ le_rfl) unitCubeOpen_one_subset_slab (by simpa using hc_lo) rhs
  have hiff : ∀ u : W₀₁, TauCeti.PDE.IsWeakSolutionDirichlet
      (fun x : E^1 ↦ W (x 0) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0 rhs u ↔
      IsWeightedEulerLagrange W f u := fun u ↦ by
    rw [TauCeti.PDE.isWeakSolutionDirichlet_iff, isWeightedEulerLagrange_iff]
    refine forall_congr' fun v ↦ ?_
    have hrhs : (∫ x in (unitCubeOpen 1 : Set (E^1)), rhs x * TauCeti.W1p.value (v : W₁) x) =
        -∫ x in (unitCubeOpen 1 : Set (E^1)), f x * TauCeti.W1p.value (v : W₁) x * W (x 0) :=
      (integral_congr_ae ((memLp_weighted_mul hf hW_meas hW_norm).neg.coeFn_toLp.mono fun x hx ↦ by
        rw [hx]; change -(f x * W (x 0)) * _ = _; ring)).trans (integral_neg _)
    rw [integral_add (integrable_weighted_inner_gradient hW_meas hW_norm u v)
      (integrable_weighted_rhs_mul_value hf hW_meas hW_norm v), energyFormH1_smul_one_eq, hrhs]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  simpa only [hiff] using hex

private lemma integrable_weighted_sq_sub {W : ℝ → ℝ} {c_hi : ℝ}
    (hW_meas : AEStronglyMeasurable (fun x : E^1 ↦ W (x 0)) μ₁)
    (hW_bound : ∀ x ∈ (unitCubeOpen 1 : Set (E^1)), ‖W (x 0)‖ ≤ c_hi) (u v : W₀₁) :
    Integrable (fun x : E^1 ↦ W (x 0) *
      ‖TauCeti.W1p.gradient (v : W₁) x - TauCeti.W1p.gradient (u : W₁) x‖ ^ 2) μ₁ := by
  set gv := TauCeti.W1p.gradient (v : W₁); set gu := TauCeti.W1p.gradient (u : W₁)
  exact ((L2.integrable_inner (gv - gu) (gv - gu)).bdd_mul hW_meas
    ((ae_restrict_mem (unitCubeOpen 1).isOpen.measurableSet).mono hW_bound)).congr
    ((Lp.coeFn_sub gv gu).mono fun _ hx ↦ by
      dsimp only at hx ⊢; rw [show (gv - gu) _ = gv _ - gu _ from hx, real_inner_self_eq_norm_sq])

/-- Exact weighted energy-error identity: if `u` solves `IsWeightedEulerLagrange W f u`, then
`weightedDrmLoss W f v - weightedDrmLoss W f u = (1/2) ∫ W(x) ‖∇v(x) - ∇u(x)‖² dx`. -/
theorem weightedDrmLoss_sub_eq_half_integral {W : ℝ → ℝ} {c_hi : ℝ}
    (hW_meas : AEStronglyMeasurable (fun x : E^1 ↦ W (x 0))
      (volume.restrict (unitCubeOpen 1 : Set (E^1))))
    (hW_bound : ∀ x ∈ (unitCubeOpen 1 : Set (E^1)), ‖W (x 0)‖ ≤ c_hi)
    {f : E^1 → ℝ} (hf : MemLp f 2 (volume.restrict (unitCubeOpen 1 : Set (E^1))))
    {u : TauCeti.W1p0 volume (unitCubeOpen 1) 2} (hu : IsWeightedEulerLagrange W f u)
    (v : TauCeti.W1p0 volume (unitCubeOpen 1) 2) :
    weightedDrmLoss W f v - weightedDrmLoss W f u =
      (1 / 2 : ℝ) * ∫ x in (unitCubeOpen 1 : Set (E^1)),
        W (x 0) * ‖TauCeti.W1p.gradient (v : TauCeti.W1p volume (unitCubeOpen 1) 2) x -
          TauCeti.W1p.gradient (u : TauCeti.W1p volume (unitCubeOpen 1) 2) x‖ ^ 2 := by
  set gv := TauCeti.W1p.gradient (v : W₁); set gu := TauCeti.W1p.gradient (u : W₁)
  set vv := TauCeti.W1p.value (v : W₁); set vu := TauCeti.W1p.value (u : W₁)
  have hdiff : Integrable (fun x : E^1 ↦ (1 / 2 : ℝ) * W (x 0) * ‖gv x - gu x‖ ^ 2) μ₁ :=
    ((integrable_weighted_sq_sub hW_meas hW_bound u v).const_mul (1 / 2 : ℝ)).congr
      (Eventually.of_forall fun _ ↦ by dsimp only; ring)
  have hsub_ae : (fun x : E^1 ↦ W (x 0) * ⟪gu x, gv x - gu x⟫_ℝ + f x * (vv x - vu x) * W (x 0))
      =ᵐ[μ₁] fun x : E^1 ↦ W (x 0) * ⟪gu x, TauCeti.W1p.gradient ((v - u : W₀₁) : W₁) x⟫_ℝ +
        f x * TauCeti.W1p.value ((v - u : W₀₁) : W₁) x * W (x 0) :=
    (w1p0_gradient_sub_ae v u).mp ((w1p0_value_sub_ae v u).mono fun x hv hg ↦
      congrArg₂ (· + ·) (congrArg (W (x 0) * ⟪gu x, ·⟫_ℝ) hg.symm)
        (congrArg (fun z ↦ f x * z * W (x 0)) hv.symm))
  have hel_int := ((integrable_weighted_inner_gradient hW_meas hW_bound u (v - u)).add
    (integrable_weighted_rhs_mul_value hf hW_meas hW_bound (v - u))).congr hsub_ae.symm
  have hterm : ∀ w : W₀₁, Integrable (fun x : E^1 ↦ ((1 / 2 : ℝ) *
      ‖TauCeti.W1p.gradient (w : W₁) x‖ ^ 2 + f x * TauCeti.W1p.value (w : W₁) x) * W (x 0)) μ₁ :=
    fun w ↦ (((integrable_weighted_inner_gradient hW_meas hW_bound w w).const_mul (1 / 2)).add
      (integrable_weighted_rhs_mul_value hf hW_meas hW_bound w)).congr
      (Eventually.of_forall fun _ ↦ by simp only [Pi.add_apply, real_inner_self_eq_norm_sq]; ring)
  have hpt : (fun x : E^1 ↦ ((1 / 2 : ℝ) * ‖gv x‖ ^ 2 + f x * vv x) * W (x 0) -
        ((1 / 2 : ℝ) * ‖gu x‖ ^ 2 + f x * vu x) * W (x 0)) =
      fun x : E^1 ↦ (1 / 2 : ℝ) * W (x 0) * ‖gv x - gu x‖ ^ 2 +
        (W (x 0) * ⟪gu x, gv x - gu x⟫_ℝ + f x * (vv x - vu x) * W (x 0)) := funext fun x ↦ by
    rw [inner_sub_right, real_inner_comm (gv x) (gu x), real_inner_self_eq_norm_sq,
      norm_sub_sq_real (gv x) (gu x)]; ring
  rw [weightedDrmLoss_apply, weightedDrmLoss_apply, ← integral_sub (hterm v) (hterm u), hpt,
    integral_add hdiff hel_int, (integral_congr_ae hsub_ae).trans (hu (v - u)), add_zero,
    ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; ring)

/-- Any solution of `IsWeightedEulerLagrange W f u` globally minimizes `weightedDrmLoss W f`
when `W ≥ 0` on `(0, 1)`. -/
theorem weightedDrmLoss_le_of_isWeightedEulerLagrange {W : ℝ → ℝ} {c_hi : ℝ}
    (hW_meas : AEStronglyMeasurable (fun x : E^1 ↦ W (x 0))
      (volume.restrict (unitCubeOpen 1 : Set (E^1))))
    (hW_nonneg : ∀ x ∈ (unitCubeOpen 1 : Set (E^1)), 0 ≤ W (x 0) ∧ W (x 0) ≤ c_hi)
    {f : E^1 → ℝ} (hf : MemLp f 2 (volume.restrict (unitCubeOpen 1 : Set (E^1))))
    {u : TauCeti.W1p0 volume (unitCubeOpen 1) 2} (hu : IsWeightedEulerLagrange W f u)
    (v : TauCeti.W1p0 volume (unitCubeOpen 1) 2) :
    weightedDrmLoss W f u ≤ weightedDrmLoss W f v := by
  have hid := weightedDrmLoss_sub_eq_half_integral hW_meas
    (norm_le_of_bounds le_rfl hW_nonneg) hf hu v
  have hint_nn : 0 ≤ ∫ x in (unitCubeOpen 1 : Set (E^1)),
      W (x 0) * ‖TauCeti.W1p.gradient (v : W₁) x - TauCeti.W1p.gradient (u : W₁) x‖ ^ 2 :=
    setIntegral_nonneg (unitCubeOpen 1).isOpen.measurableSet fun x hx ↦
      mul_nonneg (hW_nonneg x hx).1 (sq_nonneg _)
  linarith

/-- Characterization of minimizers of `weightedDrmLoss W f` for uniformly positive bounded `W`. -/
theorem weightedDrmLoss_eq_min_iff {W : ℝ → ℝ} {c_lo c_hi : ℝ} (hc_lo : 0 < c_lo)
    (hW_meas : AEStronglyMeasurable (fun x : E^1 ↦ W (x 0))
      (volume.restrict (unitCubeOpen 1 : Set (E^1))))
    (hW_bounds : ∀ x ∈ (unitCubeOpen 1 : Set (E^1)), c_lo ≤ W (x 0) ∧ W (x 0) ≤ c_hi)
    {f : E^1 → ℝ} (hf : MemLp f 2 (volume.restrict (unitCubeOpen 1 : Set (E^1))))
    {u v : TauCeti.W1p0 volume (unitCubeOpen 1) 2} (hu : IsWeightedEulerLagrange W f u) :
    weightedDrmLoss W f v = weightedDrmLoss W f u ↔ v = u := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hW_norm := norm_le_of_bounds hc_lo.le hW_bounds
  have hid := weightedDrmLoss_sub_eq_half_integral hW_meas hW_norm hf hu v
  rw [heq, sub_self] at hid
  set gv := TauCeti.W1p.gradient (v : W₁); set gu := TauCeti.W1p.gradient (u : W₁)
  have hmono := (setIntegral_mono_on (integrable_weighted_sq_sub (W := fun _ ↦ c_lo) (c_hi := c_lo)
    aestronglyMeasurable_const (fun _ _ ↦ by rw [Real.norm_of_nonneg hc_lo.le]) u v)
    (integrable_weighted_sq_sub hW_meas hW_norm u v) (unitCubeOpen 1).isOpen.measurableSet
    fun x hx ↦ mul_le_mul_of_nonneg_right (hW_bounds x hx).1 (sq_nonneg _)).trans_eq
    (by linarith : (∫ x in (unitCubeOpen 1 : Set (E^1)), W (x 0) * ‖gv x - gu x‖ ^ 2) = 0)
  rw [integral_const_mul] at hmono
  have hsub : gv - gu = TauCeti.W1p.gradient ((v : W₁) - (u : W₁)) :=
    (TauCeti.W1p.gradient_sub _ _).symm
  have hnorm0 : ‖gv - gu‖ ^ 2 = 0 := le_antisymm (by
    rw [hsub, ← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
    exact (integral_congr_ae ((Lp.coeFn_sub gv gu).mono fun _ hx ↦ by
      rw [← hsub]; exact congrArg (‖·‖ ^ 2) hx.symm)).symm.le.trans
      (nonpos_of_mul_nonpos_right hmono hc_lo)) (sq_nonneg _)
  have hgrad_eq : gv = gu := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))
  exact (existsUnique_isWeightedEulerLagrange hc_lo hW_meas hW_bounds hf).unique (fun w ↦ by
    change ∫ x in (unitCubeOpen 1 : Set (E^1)), (W (x 0) * ⟪gv x, _⟫_ℝ + _) = 0
    rw [hgrad_eq]; exact hu w) hu

/-- Equivalence between `IsWeightedEulerLagrange W f u` and global minimization of
`weightedDrmLoss W f` when `0 < c_lo ≤ W ≤ c_hi`. -/
theorem isWeightedEulerLagrange_iff_isMin {W : ℝ → ℝ} {c_lo c_hi : ℝ} (hc_lo : 0 < c_lo)
    (hW_meas : AEStronglyMeasurable (fun x : E^1 ↦ W (x 0))
      (volume.restrict (unitCubeOpen 1 : Set (E^1))))
    (hW_bounds : ∀ x ∈ (unitCubeOpen 1 : Set (E^1)), c_lo ≤ W (x 0) ∧ W (x 0) ≤ c_hi)
    {f : E^1 → ℝ} (hf : MemLp f 2 (volume.restrict (unitCubeOpen 1 : Set (E^1))))
    (u : TauCeti.W1p0 volume (unitCubeOpen 1) 2) :
    IsWeightedEulerLagrange W f u ↔ ∀ v : TauCeti.W1p0 volume (unitCubeOpen 1) 2,
      weightedDrmLoss W f u ≤ weightedDrmLoss W f v := by
  have hW_nn : ∀ x ∈ (unitCubeOpen 1 : Set (E^1)), 0 ≤ W (x 0) ∧ W (x 0) ≤ c_hi :=
    fun x hx ↦ ⟨hc_lo.le.trans (hW_bounds x hx).1, (hW_bounds x hx).2⟩
  refine ⟨fun hu v ↦ weightedDrmLoss_le_of_isWeightedEulerLagrange hW_meas hW_nn hf hu v,
    fun hmin ↦ ?_⟩
  obtain ⟨uStar, huStar, _⟩ := existsUnique_isWeightedEulerLagrange hc_lo hW_meas hW_bounds hf
  have heq := le_antisymm (hmin uStar)
    (weightedDrmLoss_le_of_isWeightedEulerLagrange hW_meas hW_nn hf huStar u)
  rwa [(weightedDrmLoss_eq_min_iff hc_lo hW_meas hW_bounds hf huStar).mp heq]

private lemma aestronglyMeasurable_periodicBiasKernel (h : ℝ) :
    AEStronglyMeasurable (fun x : E^1 ↦ periodicBiasKernel h (x 0)) μ₁ :=
  (continuous_biasKernel0.measurable.comp ((measurable_const.mul (measurable_fract.comp
    ((EuclideanSpace.proj (0 : Fin 1)).continuous.measurable.div_const h))).sub
    measurable_const)).aestronglyMeasurable.congr
    (Eventually.of_forall fun x ↦ (periodicBiasKernel_def h (x 0)).symm)

private lemma periodicBiasKernel_bounds_real (h t : ℝ) :
    2 - 2 * Real.log 2 ≤ periodicBiasKernel h t ∧ periodicBiasKernel h t ≤ 2 :=
  (periodicBiasKernel_bounds h t).2

private lemma periodicBiasKernel_norm_le (h : ℝ) :
    ∀ x ∈ (unitCubeOpen 1 : Set (E^1)), ‖periodicBiasKernel h (x 0)‖ ≤ 2 :=
  norm_le_of_bounds (periodicBiasKernel_bounds h 0).1.le fun x _ ↦
    periodicBiasKernel_bounds_real h (x 0)

/-- Existence and uniqueness of the weak Euler–Lagrange solution $u_h \in H^1_0(0, 1)$
(`UnbiasedLossV9.tex:525-528`). -/
theorem existsUnique_biasedDrmSolution (h : ℝ) {f : E^1 → ℝ}
    (hf : MemLp f 2 (volume.restrict (unitCubeOpen 1 : Set (E^1)))) :
    ∃! u : TauCeti.W1p0 volume (unitCubeOpen 1) 2,
      IsWeightedEulerLagrange (periodicBiasKernel h) f u :=
  existsUnique_isWeightedEulerLagrange (c_lo := 2 - 2 * Real.log 2) (c_hi := 2)
    (periodicBiasKernel_bounds h 0).1 (aestronglyMeasurable_periodicBiasKernel h)
    (fun x _ ↦ periodicBiasKernel_bounds_real h (x 0)) hf

/-- Unique minimizer and Euler–Lagrange solution $u_h \in W^{1,2}_0((0, 1))$
(`UnbiasedLossV9.tex:525`). -/
def biasedDrmSolution (h : ℝ) {f : E^1 → ℝ}
    (hf : MemLp f 2 (volume.restrict (unitCubeOpen 1 : Set (E^1)))) :
    TauCeti.W1p0 volume (unitCubeOpen 1) 2 := (existsUnique_biasedDrmSolution h hf).choose

/-- `biasedDrmSolution h hf` solves `IsWeightedEulerLagrange (periodicBiasKernel h) f`. -/
theorem biasedDrmSolution_spec (h : ℝ) {f : E^1 → ℝ}
    (hf : MemLp f 2 (volume.restrict (unitCubeOpen 1 : Set (E^1)))) :
    IsWeightedEulerLagrange (periodicBiasKernel h) f (biasedDrmSolution h hf) :=
  (existsUnique_biasedDrmSolution h hf).choose_spec.1

/-- Uniqueness characterization of `biasedDrmSolution h hf`. -/
theorem biasedDrmSolution_eq (h : ℝ) {f : E^1 → ℝ}
    (hf : MemLp f 2 (volume.restrict (unitCubeOpen 1 : Set (E^1))))
    {u : TauCeti.W1p0 volume (unitCubeOpen 1) 2}
    (hu : IsWeightedEulerLagrange (periodicBiasKernel h) f u) : u = biasedDrmSolution h hf :=
  (existsUnique_biasedDrmSolution h hf).choose_spec.2 u hu

/-- `biasedDrmSolution h hf` globally minimizes `weightedDrmLoss (periodicBiasKernel h) f`. -/
theorem biasedDrmSolution_minimizes (h : ℝ) {f : E^1 → ℝ}
    (hf : MemLp f 2 (volume.restrict (unitCubeOpen 1 : Set (E^1))))
    (v : TauCeti.W1p0 volume (unitCubeOpen 1) 2) :
    weightedDrmLoss (periodicBiasKernel h) f (biasedDrmSolution h hf) ≤
      weightedDrmLoss (periodicBiasKernel h) f v :=
  weightedDrmLoss_le_of_isWeightedEulerLagrange (aestronglyMeasurable_periodicBiasKernel h)
    (fun x _ ↦ ⟨(periodicBiasKernel_bounds h 0).1.le.trans (periodicBiasKernel_bounds h (x 0)).2.1,
      (periodicBiasKernel_bounds h (x 0)).2.2⟩) hf (biasedDrmSolution_spec h hf) v

/-- Minimizers of `weightedDrmLoss (periodicBiasKernel h) f` coincide uniquely with
`biasedDrmSolution h hf`. -/
theorem weightedDrmLoss_periodicBiasKernel_eq_min_iff (h : ℝ) {f : E^1 → ℝ}
    (hf : MemLp f 2 (volume.restrict (unitCubeOpen 1 : Set (E^1))))
    (v : TauCeti.W1p0 volume (unitCubeOpen 1) 2) :
    weightedDrmLoss (periodicBiasKernel h) f v =
      weightedDrmLoss (periodicBiasKernel h) f (biasedDrmSolution h hf) ↔
      v = biasedDrmSolution h hf :=
  weightedDrmLoss_eq_min_iff (c_lo := 2 - 2 * Real.log 2) (c_hi := 2)
    (periodicBiasKernel_bounds h 0).1 (aestronglyMeasurable_periodicBiasKernel h)
    (fun x _ ↦ periodicBiasKernel_bounds_real h (x 0)) hf (biasedDrmSolution_spec h hf)

/-! ### 2. Harmonic Mean $W_{\mathrm{eff}}$, Strict Jensen Bounds, and Homogenized Equation -/

private noncomputable def euclidOneLI : E^1 ≃ₗᵢ[ℝ] ℝ where
  toFun x := x 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun t := WithLp.toLp 2 ![t]
  left_inv x := by ext i; fin_cases i; rfl
  right_inv _ := rfl
  norm_map' x := by
    change ‖x 0‖ = ‖x‖
    rw [EuclideanSpace.norm_eq]; simp [Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

private lemma setIntegral_preimage_euclidOneLI {s : Set ℝ} {t : Set (E^1)}
    (h : t = euclidOneLI ⁻¹' s) (φ : ℝ → ℝ) : (∫ x in t, φ (x 0)) = ∫ r in s, φ r := by
  rw [h]; exact euclidOneLI.measurePreserving.setIntegral_preimage_emb
    euclidOneLI.toHomeomorph.measurableEmbedding φ s

private lemma setIntegral_symmCube1_eq_intervalIntegral (φ : ℝ → ℝ) :
    (∫ y in Quadrature.symmCube 1, φ (y 0)) = ∫ t in (-1 : ℝ)..1, φ t := by
  have hpre : Quadrature.symmCube 1 = euclidOneLI ⁻¹' Set.Icc (-1 : ℝ) 1 := by
    ext x; exact ⟨fun h ↦ h 0, fun h i ↦ by fin_cases i; exact h⟩
  rw [setIntegral_preimage_euclidOneLI hpre, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]

private lemma intervalIntegral_symmCube1_eq_two_mul_unit (φ : ℝ → ℝ) :
    (∫ t in (-1 : ℝ)..1, φ t) = 2 * ∫ s in (0 : ℝ)..1, φ (2 * s - 1) := by
  have h := intervalIntegral.integral_comp_mul_add (a := (0 : ℝ)) (b := 1) (f := φ)
    (by norm_num : (2 : ℝ) ≠ 0) (-1 : ℝ)
  have h' : (∫ s in (0 : ℝ)..1, φ (2 * s - 1)) = (2 : ℝ)⁻¹ * ∫ t in (-1 : ℝ)..1, φ t := by
    simpa only [sub_eq_add_neg, smul_eq_mul, mul_zero, zero_add, mul_one,
      show (2 : ℝ) + -1 = 1 by norm_num] using h
  linarith

/-- Effective homogenized diffusion coefficient (`UnbiasedLossV9.tex:531-533`), the harmonic
mean of `biasKernel0` on `[-1, 1]`. -/
def biasKernelEff : ℝ := ((1 / 2 : ℝ) * ∫ y in Quadrature.symmCube 1, (biasKernel0 (y 0))⁻¹)⁻¹

theorem biasKernelEff_def : biasKernelEff =
    ((1 / 2 : ℝ) * ∫ y in Quadrature.symmCube 1, (biasKernel0 (y 0))⁻¹)⁻¹ := by rfl

/-- Second inverse moment $\frac{1}{2} \int_{-1}^1 W_0(x)^{-2}\,\mathrm{d}x$. -/
def biasKernelInvSqMean : ℝ :=
  (1 / 2 : ℝ) * ∫ y in Quadrature.symmCube 1, (biasKernel0 (y 0) ^ 2)⁻¹

theorem biasKernelInvSqMean_def : biasKernelInvSqMean =
    (1 / 2 : ℝ) * ∫ y in Quadrature.symmCube 1, (biasKernel0 (y 0) ^ 2)⁻¹ := by rfl

/-- Interval-integral formula for $W_{\mathrm{eff}}^{-1}$ on $[-1, 1]$. -/
theorem biasKernelEff_inv_eq_intervalIntegral :
    biasKernelEff⁻¹ = (1 / 2 : ℝ) * ∫ t in (-1 : ℝ)..1, (biasKernel0 t)⁻¹ := by
  rw [biasKernelEff_def, inv_inv,
    setIntegral_symmCube1_eq_intervalIntegral (fun t ↦ (biasKernel0 t)⁻¹)]

/-- Periodic unit-interval formula for $W_{\mathrm{eff}}^{-1}$. -/
theorem biasKernelEff_inv_eq_periodic :
    biasKernelEff⁻¹ = ∫ s in (0 : ℝ)..1, (biasKernel0 (2 * s - 1))⁻¹ := by
  rw [biasKernelEff_inv_eq_intervalIntegral, intervalIntegral_symmCube1_eq_two_mul_unit]; ring

/-- Periodic unit-interval formula for `biasKernelInvSqMean`. -/
theorem biasKernelInvSqMean_eq_periodic :
    biasKernelInvSqMean = ∫ s in (0 : ℝ)..1, (biasKernel0 (2 * s - 1) ^ 2)⁻¹ := by
  rw [biasKernelInvSqMean_def,
    setIntegral_symmCube1_eq_intervalIntegral (fun t ↦ (biasKernel0 t ^ 2)⁻¹),
    intervalIntegral_symmCube1_eq_two_mul_unit]; ring

private lemma mem_Icc_negOne_one_zero : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩

private lemma continuousOn_biasKernel0_inv :
    ContinuousOn (fun t ↦ (biasKernel0 t)⁻¹) (Set.Icc (-1 : ℝ) 1) :=
  continuousOn_of_forall_continuousAt fun _ ht ↦ continuous_biasKernel0.continuousAt.inv₀
    ((biasKernel0_bounds mem_Icc_negOne_one_zero).1.trans_le (biasKernel0_bounds ht).2.1).ne'

private lemma intervalIntegrable_biasKernel0_inv :
    IntervalIntegrable (fun t ↦ (biasKernel0 t)⁻¹) volume (-1) 1 :=
  (continuousOn_biasKernel0_inv.mono (Set.uIcc_of_le (by norm_num)).le).intervalIntegrable

private lemma continuous_pos_integral_pos {φ : ℝ → ℝ}
    (hcont : ContinuousOn φ (Set.Icc (-1 : ℝ) 1))
    (hnn : ∀ t ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ φ t) (hpos : 0 < φ 0) :
    0 < ∫ t in (-1 : ℝ)..1, φ t := by
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_Ioc_eq_integral_Ioo,
    setIntegral_pos_iff_support_of_nonneg_ae ((ae_restrict_mem measurableSet_Ioo).mono
      fun t ht ↦ hnn t (Set.Ioo_subset_Icc_self ht))
      ((hcont.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self),
    show Function.support φ ∩ Set.Ioo (-1 : ℝ) 1 = (Set.Ioo (-1 : ℝ) 1) ∩ φ ⁻¹' ({0}ᶜ) by
      ext t; simp [and_comm]]
  exact (hcont.mono Set.Ioo_subset_Icc_self |>.isOpen_inter_preimage isOpen_Ioo
    isOpen_compl_singleton).measure_pos volume ⟨0, ⟨by norm_num, by norm_num⟩, hpos.ne'⟩

/-- Strict lower bound $2 - 2\ln 2 < W_{\mathrm{eff}}$. -/
theorem biasKernelEff_gt_lower : 2 - 2 * Real.log 2 < biasKernelEff := by
  let c_lo := 2 - 2 * Real.log 2
  have hc_lo : 0 < c_lo := (biasKernel0_bounds mem_Icc_negOne_one_zero).1
  have hint := continuous_pos_integral_pos (continuousOn_const.sub continuousOn_biasKernel0_inv)
    (fun _ ht ↦ sub_nonneg.mpr (inv_anti₀ hc_lo (biasKernel0_bounds ht).2.1))
    (by dsimp [Pi.sub_apply]; rw [biasKernel0_zero, sub_pos]
        exact inv_strictAnti₀ hc_lo (by dsimp [c_lo]; linarith [Real.log_pos one_lt_two]))
  dsimp only [Pi.sub_apply] at hint
  rw [intervalIntegral.integral_sub intervalIntegrable_const intervalIntegrable_biasKernel0_inv,
    intervalIntegral.integral_const, show ∫ t in (-1 : ℝ)..1, (biasKernel0 t)⁻¹ =
      2 * biasKernelEff⁻¹ by rw [biasKernelEff_inv_eq_intervalIntegral]; ring] at hint
  have hinv : 0 < biasKernelEff⁻¹ := by
    rw [biasKernelEff_inv_eq_intervalIntegral]
    exact mul_pos (by norm_num) (continuous_pos_integral_pos continuousOn_biasKernel0_inv
      (fun _ ht ↦ inv_nonneg.mpr (hc_lo.le.trans (biasKernel0_bounds ht).2.1))
      (by rw [biasKernel0_zero]; norm_num))
  norm_num at hint; simpa using inv_strictAnti₀ hinv (by linarith : biasKernelEff⁻¹ < c_lo⁻¹)

/-- Strict positivity $0 < W_{\mathrm{eff}}$. -/
theorem biasKernelEff_pos : 0 < biasKernelEff :=
  (biasKernel0_bounds mem_Icc_negOne_one_zero).1.trans biasKernelEff_gt_lower

/-- **Strict Jensen inequality (`UnbiasedLossV9.tex:532`)**: $W_{\mathrm{eff}} < 1$. -/
theorem biasKernelEff_lt_one : biasKernelEff < 1 := by
  have hc_lo := (biasKernel0_bounds mem_Icc_negOne_one_zero).1
  let φ : ℝ → ℝ := fun t ↦ (biasKernel0 t - 1) ^ 2 / biasKernel0 t
  have hcont : ContinuousOn φ (Set.Icc (-1 : ℝ) 1) := continuousOn_of_forall_continuousAt fun _ ht ↦
    ((continuous_biasKernel0.sub continuous_const).pow 2).continuousAt.div
      continuous_biasKernel0.continuousAt (hc_lo.trans_le (biasKernel0_bounds ht).2.1).ne'
  have hint := continuous_pos_integral_pos hcont
    (fun _ ht ↦ div_nonneg (sq_nonneg _) (hc_lo.le.trans (biasKernel0_bounds ht).2.1))
    (by dsimp [φ]; rw [biasKernel0_zero]; norm_num)
  have hint_eq : (∫ t in (-1 : ℝ)..1, φ t) =
      ∫ t in (-1 : ℝ)..1, (biasKernel0 t - 2 + (biasKernel0 t)⁻¹) := intervalIntegral.integral_congr
    (by rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]; intro t ht
        dsimp [φ]; field_simp [(hc_lo.trans_le (biasKernel0_bounds ht).2.1).ne']; ring)
  have hb0 : IntervalIntegrable biasKernel0 volume (-1) 1 :=
    continuous_biasKernel0.intervalIntegrable (-1) 1
  rw [hint_eq, intervalIntegral.integral_add (hb0.sub intervalIntegrable_const)
      intervalIntegrable_biasKernel0_inv, intervalIntegral.integral_sub hb0
      intervalIntegrable_const, ← setIntegral_symmCube1_eq_intervalIntegral biasKernel0,
    setIntegral_biasKernel0, intervalIntegral.integral_const,
    show ∫ t in (-1 : ℝ)..1, (biasKernel0 t)⁻¹ = 2 * biasKernelEff⁻¹ by
      rw [biasKernelEff_inv_eq_intervalIntegral]; ring] at hint
  norm_num at hint; simpa using inv_strictAnti₀ zero_lt_one (by linarith : 1 < biasKernelEff⁻¹)

/-- $W_{\mathrm{eff}} \ne 1$. -/
theorem biasKernelEff_ne_one : biasKernelEff ≠ 1 := biasKernelEff_lt_one.ne

/-- Strict Cauchy–Schwarz / Jensen variance gap: $(W_{\mathrm{eff}}^{-1})^2 <
\frac{1}{2}\int_{-1}^1 W_0(y)^{-2}\,\mathrm{d}y$. -/
theorem biasKernelEff_inv_sq_lt_biasKernelInvSqMean :
    (biasKernelEff⁻¹) ^ 2 < biasKernelInvSqMean := by
  let m1 := biasKernelEff⁻¹
  have hm1_gt : 1 < m1 := by simpa [m1] using inv_strictAnti₀ biasKernelEff_pos biasKernelEff_lt_one
  have hint := continuous_pos_integral_pos
    ((continuousOn_biasKernel0_inv.sub (continuousOn_const (c := m1))).pow 2)
    (fun _ _ ↦ sq_nonneg _)
    (by dsimp [Pi.pow_apply, Pi.sub_apply]; rw [biasKernel0_zero]
        exact sq_pos_of_ne_zero (by linarith))
  have hii2 : IntervalIntegrable (fun t ↦ (biasKernel0 t ^ 2)⁻¹) volume (-1) 1 :=
    ((continuousOn_biasKernel0_inv.pow 2).congr fun t _ ↦ by
      dsimp [Pi.pow_apply]; exact (inv_pow _ 2).symm).mono
      (Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)).le |>.intervalIntegrable
  dsimp only [Pi.pow_apply, Pi.sub_apply] at hint
  rw [show (fun t ↦ ((biasKernel0 t)⁻¹ - m1) ^ 2) = fun t ↦ (biasKernel0 t ^ 2)⁻¹ -
        2 * m1 * (biasKernel0 t)⁻¹ + m1 ^ 2 from funext fun t ↦ by rw [inv_pow]; ring,
    intervalIntegral.integral_add (hii2.sub (intervalIntegrable_biasKernel0_inv.const_mul _))
      intervalIntegrable_const,
    intervalIntegral.integral_sub hii2 (intervalIntegrable_biasKernel0_inv.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
    show ∫ t in (-1 : ℝ)..1, (biasKernel0 t ^ 2)⁻¹ = 2 * biasKernelInvSqMean by
      rw [biasKernelInvSqMean_def,
        setIntegral_symmCube1_eq_intervalIntegral (fun t ↦ (biasKernel0 t ^ 2)⁻¹)]; ring,
    show ∫ t in (-1 : ℝ)..1, (biasKernel0 t)⁻¹ = 2 * m1 by
      dsimp [m1]; rw [biasKernelEff_inv_eq_intervalIntegral]; ring] at hint
  norm_num at hint; linarith

/-- Strict multiplicative variance excess: $1 < W_{\mathrm{inv},2} W_{\mathrm{eff}}^2$. -/
theorem one_lt_biasKernelInvSqMean_mul_biasKernelEff_sq :
    1 < biasKernelInvSqMean * biasKernelEff ^ 2 := by
  have h := mul_lt_mul_of_pos_right biasKernelEff_inv_sq_lt_biasKernelInvSqMean
    (pow_pos biasKernelEff_pos 2)
  rwa [← mul_pow, inv_mul_cancel₀ biasKernelEff_pos.ne', one_pow] at h

/-- Homogenized weak PDE (`UnbiasedLossV9.tex:531`):
`∫_0^1 (W_eff ⟪∇u₀(x), ∇v(x)⟫ + f(x) v(x)) dx = 0` for all `v ∈ W^{1,2}_0((0, 1))`. -/
def IsHomogenizedSolution (f : E^1 → ℝ) (u₀ : TauCeti.W1p0 volume (unitCubeOpen 1) 2) : Prop :=
  ∀ v : TauCeti.W1p0 volume (unitCubeOpen 1) 2,
    ∫ x in (unitCubeOpen 1 : Set (E^1)),
      (biasKernelEff * ⟪TauCeti.W1p.gradient (u₀ : TauCeti.W1p volume (unitCubeOpen 1) 2) x,
        TauCeti.W1p.gradient (v : TauCeti.W1p volume (unitCubeOpen 1) 2) x⟫_ℝ +
        f x * TauCeti.W1p.value (v : TauCeti.W1p volume (unitCubeOpen 1) 2) x) = 0

theorem isHomogenizedSolution_def (f : E^1 → ℝ) (u₀ : TauCeti.W1p0 volume (unitCubeOpen 1) 2) :
    IsHomogenizedSolution f u₀ = ∀ v : TauCeti.W1p0 volume (unitCubeOpen 1) 2,
      ∫ x in (unitCubeOpen 1 : Set (E^1)),
        (biasKernelEff * ⟪TauCeti.W1p.gradient (u₀ : TauCeti.W1p volume (unitCubeOpen 1) 2) x,
          TauCeti.W1p.gradient (v : TauCeti.W1p volume (unitCubeOpen 1) 2) x⟫_ℝ +
          f x * TauCeti.W1p.value (v : TauCeti.W1p volume (unitCubeOpen 1) 2) x) = 0 := by rfl

@[simp] theorem isHomogenizedSolution_iff {f : E^1 → ℝ}
    {u₀ : TauCeti.W1p0 volume (unitCubeOpen 1) 2} :
    IsHomogenizedSolution f u₀ ↔ ∀ v : TauCeti.W1p0 volume (unitCubeOpen 1) 2,
      ∫ x in (unitCubeOpen 1 : Set (E^1)),
        (biasKernelEff * ⟪TauCeti.W1p.gradient (u₀ : TauCeti.W1p volume (unitCubeOpen 1) 2) x,
          TauCeti.W1p.gradient (v : TauCeti.W1p volume (unitCubeOpen 1) 2) x⟫_ℝ +
          f x * TauCeti.W1p.value (v : TauCeti.W1p volume (unitCubeOpen 1) 2) x) = 0 := Iff.rfl

/-- Exact scaling relation between `IsHomogenizedSolution` and `IsWeakPoissonSolution`. -/
theorem isHomogenizedSolution_iff_isWeakPoissonSolution_smul (f : E^1 → ℝ)
    (u₀ : TauCeti.W1p0 volume (unitCubeOpen 1) 2) :
    IsHomogenizedSolution f u₀ ↔
      IsWeakPoissonSolution (unitCubeOpen 1) f (biasKernelEff • u₀) := by
  rw [isHomogenizedSolution_iff, isWeakPoissonSolution_iff]
  refine forall_congr' fun v ↦ Iff.of_eq (congrArg (· = 0) (integral_congr_ae ?_))
  filter_upwards [w1p0_gradient_smul_ae biasKernelEff u₀] with x hx
  have h1 : ⟪TauCeti.W1p.gradient ((biasKernelEff • u₀ : W₀₁) : W₁) x,
      TauCeti.W1p.gradient (v : W₁) x⟫_ℝ =
      biasKernelEff * ⟪TauCeti.W1p.gradient (u₀ : W₁) x, TauCeti.W1p.gradient (v : W₁) x⟫_ℝ := by
    rw [hx]; exact real_inner_smul_left _ _ biasKernelEff
  exact congrArg (· + f x * TauCeti.W1p.value (v : W₁) x) h1.symm

/-- Existence and uniqueness of the homogenized solution $u_0 \in W^{1,2}_0((0, 1))$. -/
theorem existsUnique_isHomogenizedSolution {f : E^1 → ℝ}
    (hf : MemLp f 2 (volume.restrict (unitCubeOpen 1 : Set (E^1)))) :
    ∃! u₀ : TauCeti.W1p0 volume (unitCubeOpen 1) 2, IsHomogenizedSolution f u₀ := by
  obtain ⟨uStar, huStar, huStar_uniq⟩ :=
    existsUnique_isWeakPoissonSolution (isBounded_unitCubeOpen 1) hf
  refine ⟨biasKernelEff⁻¹ • uStar, ?_, fun u₀ hu₀ ↦ w1p0_eq_inv_smul_of_smul_eq
    biasKernelEff_pos.ne' (huStar_uniq _
      ((isHomogenizedSolution_iff_isWeakPoissonSolution_smul f u₀).mp hu₀))⟩
  dsimp only; rw [isHomogenizedSolution_iff_isWeakPoissonSolution_smul, smul_smul,
    mul_inv_cancel₀ biasKernelEff_pos.ne', one_smul]; exact huStar

/-- Unique solution $u_0 \in W^{1,2}_0((0, 1))$ of the homogenized PDE. -/
def homogenizedSolution {f : E^1 → ℝ}
    (hf : MemLp f 2 (volume.restrict (unitCubeOpen 1 : Set (E^1)))) :
    TauCeti.W1p0 volume (unitCubeOpen 1) 2 := (existsUnique_isHomogenizedSolution hf).choose

/-- `homogenizedSolution hf` solves `IsHomogenizedSolution f`. -/
theorem homogenizedSolution_spec {f : E^1 → ℝ}
    (hf : MemLp f 2 (volume.restrict (unitCubeOpen 1 : Set (E^1)))) :
    IsHomogenizedSolution f (homogenizedSolution hf) :=
  (existsUnique_isHomogenizedSolution hf).choose_spec.1

/-- Uniqueness characterization of `homogenizedSolution hf`. -/
theorem homogenizedSolution_eq {f : E^1 → ℝ}
    (hf : MemLp f 2 (volume.restrict (unitCubeOpen 1 : Set (E^1))))
    {u₀ : TauCeti.W1p0 volume (unitCubeOpen 1) 2} (hu₀ : IsHomogenizedSolution f u₀) :
    u₀ = homogenizedSolution hf := (existsUnique_isHomogenizedSolution hf).choose_spec.2 u₀ hu₀

/-- `biasKernelEff • homogenizedSolution hf` solves the unweighted Poisson problem. -/
theorem isWeakPoissonSolution_smul_homogenizedSolution {f : E^1 → ℝ}
    (hf : MemLp f 2 (volume.restrict (unitCubeOpen 1 : Set (E^1)))) :
    IsWeakPoissonSolution (unitCubeOpen 1) f (biasKernelEff • homogenizedSolution hf) :=
  (isHomogenizedSolution_iff_isWeakPoissonSolution_smul f (homogenizedSolution hf)).mp
    (homogenizedSolution_spec hf)

/-- Outside exceptional cases where `u* = 0`, the homogenized limit `u₀` differs from `u*`
(`UnbiasedLossV9.tex:532-533`). -/
theorem homogenizedSolution_ne_poissonSolution {f : E^1 → ℝ}
    (hf : MemLp f 2 (volume.restrict (unitCubeOpen 1 : Set (E^1))))
    {uStar : TauCeti.W1p0 volume (unitCubeOpen 1) 2}
    (huStar : IsWeakPoissonSolution (unitCubeOpen 1) f uStar) (hne : uStar ≠ 0) :
    homogenizedSolution hf ≠ uStar := by
  intro heq
  have huniq := (existsUnique_isWeakPoissonSolution (isBounded_unitCubeOpen 1) hf).unique
    (isWeakPoissonSolution_smul_homogenizedSolution hf) huStar
  rw [heq] at huniq
  exact biasKernelEff_ne_one (w1p0_sub_smul_eq_zero (huniq.trans (one_smul ℝ uStar).symm) hne)

/-- Equivalent criterion: `homogenizedSolution hf ≠ 0` iff `∃ v, ∫ f * v ≠ 0`. -/
theorem homogenizedSolution_ne_zero_iff_exists_integral_ne_zero {f : E^1 → ℝ}
    (hf : MemLp f 2 (volume.restrict (unitCubeOpen 1 : Set (E^1)))) :
    homogenizedSolution hf ≠ 0 ↔ ∃ v : TauCeti.W1p0 volume (unitCubeOpen 1) 2,
      ∫ x in (unitCubeOpen 1 : Set (E^1)),
        f x * TauCeti.W1p.value (v : TauCeti.W1p volume (unitCubeOpen 1) 2) x ≠ 0 := by
  have h0_eq : ∀ v : W₀₁, (∫ x in (unitCubeOpen 1 : Set (E^1)),
      biasKernelEff * ⟪TauCeti.W1p.gradient ((0 : W₀₁) : W₁) x,
        TauCeti.W1p.gradient (v : W₁) x⟫_ℝ + f x * TauCeti.W1p.value (v : W₁) x) =
      ∫ x in (unitCubeOpen 1 : Set (E^1)), f x * TauCeti.W1p.value (v : W₁) x := fun v ↦ by
    rw [show ((0 : W₀₁) : W₁) = 0 from rfl]
    refine integral_congr_ae (w1p0_gradient_zero_ae.mono fun x hx ↦ ?_)
    have h1 : ⟪TauCeti.W1p.gradient (0 : W₁) x, TauCeti.W1p.gradient (v : W₁) x⟫_ℝ = 0 := by
      rw [hx, inner_zero_left]
    dsimp only; rw [h1, mul_zero, zero_add]
  refine ⟨fun hne ↦ by
    by_contra hall; push Not at hall
    exact hne (homogenizedSolution_eq hf (isHomogenizedSolution_iff.mpr fun v ↦
      (h0_eq v).trans (hall v))).symm, fun ⟨v, hv⟩ hzero ↦
    hv ((h0_eq v).symm.trans ((hzero ▸ homogenizedSolution_spec hf) v))⟩

/-- Any continuous nonzero forcing `f` on `(0, 1)` yields a nonzero homogenized solution. -/
theorem homogenizedSolution_ne_zero_of_continuousOn_ne_zero {f : E^1 → ℝ}
    (hf : MemLp f 2 (volume.restrict (unitCubeOpen 1 : Set (E^1))))
    (hcont : ContinuousOn f (unitCubeOpen 1 : Set (E^1)))
    {x₀ : E^1} (hx₀ : x₀ ∈ (unitCubeOpen 1 : Set (E^1))) (hf0 : f x₀ ≠ 0) :
    homogenizedSolution hf ≠ 0 := by
  rw [homogenizedSolution_ne_zero_iff_exists_integral_ne_zero hf]
  have : IsFiniteMeasure μ₁ :=
    isFiniteMeasure_restrict.mpr (isBounded_unitCubeOpen 1).measure_lt_top.ne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (unitCubeOpen 1).isOpen x₀ hx₀
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp ((hcont.continuousAt
    ((unitCubeOpen 1).isOpen.mem_nhds hx₀)).mul_const (f x₀)
    (Ioi_mem_nhds (by nlinarith [sq_pos_iff.mpr hf0] : (f x₀) ^ 2 / 2 < f x₀ * f x₀)))
  let R := min r δ; have hR : 0 < R := lt_min hr hδ
  have hsub : Metric.ball x₀ R ⊆ (unitCubeOpen 1 : Set (E^1)) :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans hball
  let g₀ : E^1 → ℝ := (Metric.ball x₀ R).indicator fun _ ↦ f x₀
  have hg₀_lp : MemLp g₀ 2 μ₁ := (memLp_top_of_bound (aestronglyMeasurable_const.indicator
    measurableSet_ball) |f x₀| (Eventually.of_forall fun x ↦ by
      by_cases hx : x ∈ Metric.ball x₀ R <;> simp [hx])).mono_exponent (by norm_num)
  by_contra hall; push Not at hall
  have h0 : ⟪hf.toLp f, hg₀_lp.toLp g₀⟫_ℝ = 0 :=
    (isClosed_eq (continuous_const.inner continuous_id) continuous_const).closure_subset_iff.mpr
      (Set.range_subset_iff.mpr fun v ↦ by
        simp only [Set.mem_ofPred_eq, id_eq, L2.inner_def, TauCeti.W1p0.valueL_apply]
        exact (integral_congr_ae (hf.coeFn_toLp.mono fun x hx ↦ by
          simp only [RCLike.inner_apply, conj_trivial]; rw [← hx, mul_comm])).trans (hall v))
      ((TauCeti.W1p0.denseRange_valueL_two (mu := volume) (Omega := unitCubeOpen 1)).closure_range
        ▸ Set.mem_univ _)
  have hint_eq : ⟪hf.toLp f, hg₀_lp.toLp g₀⟫_ℝ = ∫ x in Metric.ball x₀ R, f x * f x₀ := by
    have hmul : (fun x : E^1 ↦ f x * g₀ x) = (Metric.ball x₀ R).indicator fun x ↦ f x * f x₀ :=
      funext fun x ↦ by by_cases hx : x ∈ Metric.ball x₀ R <;> simp [g₀, hx]
    rw [L2.inner_def, integral_congr_ae (hf.coeFn_toLp.mp (hg₀_lp.coeFn_toLp.mono fun x hgx hfx ↦
      by simp only [RCLike.inner_apply, conj_trivial]; rw [hfx, hgx, mul_comm])),
      hmul, setIntegral_indicator measurableSet_ball, inter_eq_self_of_subset_right hsub]
  have : IsFiniteMeasure (volume.restrict (Metric.ball x₀ R)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hpos : volume.real (Metric.ball x₀ R) * ((f x₀) ^ 2 / 2) ≤
      ∫ x in Metric.ball x₀ R, f x * f x₀ := by
    simpa using setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
      (((hf.mono_measure (Measure.restrict_mono hsub le_rfl)).integrable (by norm_num)).mul_const
        (f x₀)) measurableSet_ball
      fun x hx ↦ (hδ_sub (Metric.ball_subset_ball (min_le_right _ _) hx)).le
  have hball_pos : 0 < volume.real (Metric.ball x₀ R) := ENNReal.toReal_pos
    (Metric.isOpen_ball.measure_pos volume ⟨x₀, Metric.mem_ball_self hR⟩).ne'
    measure_ball_lt_top.ne
  nlinarith [mul_pos hball_pos (by positivity : 0 < (f x₀) ^ 2 / 2)]


end

end Papers.arxiv_2504_11976
