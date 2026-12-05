module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalmali Bandyopadhyay, F. Ayça Çetinkaya,
   Tom Cuchta, "Prüfer Transformation and Spectral Analysis for a Sturm--Liouville-Type Equation",
   arXiv:2508.12369, https://arxiv.org/abs/2508.12369. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_12369.IntervalSobolevBridge

import Mathlib.Topology.Order.IntermediateValue

/-!
# Self-Adjoint Energy Forms, Coercivity Shift Bounds, and Eigenfunction Normalization

This module defines in Lean with standard axioms the domain-parametric energy and weighted `L^2`
bilinear forms `vsBilinOn` and `vsInnerOn` on `W1p0 volume Ω 2`, establishes Gårding coercivity
shift bounds (`exists_shift_bounds_on`), and proves the normalized weak/classical eigenfunction
correspondence for self-adjoint Sturm--Liouville problems `-(p y')' + Q y = λ ω y` arising
from Section 3.2 of `arXiv:2508.12369v2`.

## Main declarations

- `Papers.arxiv_2508_12369.vsBilinOn`, `Papers.arxiv_2508_12369.vsInnerOn`: domain-parametric
  energy and weighted `L^2` bilinear forms on `W1p0 volume Ω 2`.
- `Papers.arxiv_2508_12369.exists_shift_bounds_on`: Gårding coercivity shift bounds for
  `vsBilinOn` + `C₀ * vsInnerOn`.
- `Papers.arxiv_2508_12369.IsNormalizedEigenpair`,
  `Papers.arxiv_2508_12369.exists_normalized_eigensequence`,
  `Papers.arxiv_2508_12369.quasiSL_weakEigen_collinear_eigensequence`,
  `Papers.arxiv_2508_12369.quasiSL_eigensequence_orthogonal`.

## Source correspondence

- Source paper: `arXiv:2508.12369v2` (`PruferCTSarXiv.tex`),
  Section 3.2 (`(3.3)`–`(3.6)`) and Remark 3.3.

## Formalization notes

- None.
-/

public section

open Filter Function intervalIntegral MeasureTheory Real Set TauCeti TauCeti.PDE TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2508_12369

/-! ### 1. Domain-Parametric Energy and Weighted `L^2` Forms -/

/-- Domain-parametric energy bilinear form `∫_Ω (p u' v' + Q u v)` on `W1p0 volume Ω 2`. -/
noncomputable def vsBilinOn (p Q : ℝ → ℝ) (Ω : Opens (EuclideanSpace ℝ (Fin 1)))
    (u v : W1p0 volume Ω 2) : ℝ :=
  ∫ x in Ω,
    (p (x 0) * W1p.gradient (u : W1p volume Ω 2) x 0 * W1p.gradient (v : W1p volume Ω 2) x 0 +
      Q (x 0) * W1p.value (u : W1p volume Ω 2) x * W1p.value (v : W1p volume Ω 2) x)

/-- Domain-parametric weighted `L^2` inner product `∫_Ω ω u v` on `W1p0 volume Ω 2`. -/
noncomputable def vsInnerOn (ω : ℝ → ℝ) (Ω : Opens (EuclideanSpace ℝ (Fin 1)))
    (u v : W1p0 volume Ω 2) : ℝ :=
  ∫ x in Ω, ω (x 0) * W1p.value (u : W1p volume Ω 2) x * W1p.value (v : W1p volume Ω 2) x

theorem vsInnerOn_apply (ω : ℝ → ℝ) (Ω : Opens (EuclideanSpace ℝ (Fin 1)))
    (u v : W1p0 volume Ω 2) :
    vsInnerOn ω Ω u v =
      ∫ x in Ω, ω (x 0) * W1p.value (u : W1p volume Ω 2) x * W1p.value (v : W1p volume Ω 2) x := by
  rfl

theorem vsBilinOn_intervalDomain (p Q : ℝ → ℝ) (a b : ℝ)
    (u v : W1p0 volume (intervalDomain a b) 2) :
    vsBilinOn p Q (intervalDomain a b) u v = quasiSLBilin p Q a b u v := by
  rw [quasiSLBilin_apply]; rfl

theorem vsInnerOn_intervalDomain (ω : ℝ → ℝ) (a b : ℝ)
    (u v : W1p0 volume (intervalDomain a b) 2) :
    vsInnerOn ω (intervalDomain a b) u v = quasiSLInner ω a b u v := by
  rw [quasiSLInner_apply]; rfl

theorem vsBilinOn_comm (p Q : ℝ → ℝ) (Ω : Opens (EuclideanSpace ℝ (Fin 1)))
    (u v : W1p0 volume Ω 2) : vsBilinOn p Q Ω u v = vsBilinOn p Q Ω v u :=
  setIntegral_congr_fun Ω.isOpen.measurableSet fun _ _ ↦ by ring

theorem vsInnerOn_comm (ω : ℝ → ℝ) (Ω : Opens (EuclideanSpace ℝ (Fin 1)))
    (u v : W1p0 volume Ω 2) : vsInnerOn ω Ω u v = vsInnerOn ω Ω v u :=
  setIntegral_congr_fun Ω.isOpen.measurableSet fun _ _ ↦ by ring

private noncomputable def vsLineEquiv1 : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (OrthonormalBasis.singleton (Fin 1) ℝ).repr

private lemma vsLineEquiv1_apply_zero (t : ℝ) : vsLineEquiv1 t 0 = t := by
  have h : vsLineEquiv1.symm (vsLineEquiv1 t) = vsLineEquiv1 t 0 := by
    rw [LinearIsometryEquiv.symm_apply_eq]; ext i; fin_cases i
    exact (OrthonormalBasis.singleton_repr (ι := Fin 1) (𝕜 := ℝ) (vsLineEquiv1 t 0) 0).symm
  rw [LinearIsometryEquiv.symm_apply_apply] at h
  exact h.symm

private lemma vsExists_norm_bound_Icc {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Icc a b, ‖f x‖ ≤ C := by
  obtain ⟨xmax, _, hxmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.mpr hab⟩ hf.norm
  exact ⟨‖f xmax‖, norm_nonneg _, hxmax⟩

private lemma vsAestronglyMeasurable_on {a b : ℝ} {Ω : Opens (EuclideanSpace ℝ (Fin 1))}
    (hΩ : ∀ x ∈ Ω, x 0 ∈ Ioo a b) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) :
    AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin 1) ↦ f (x 0))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))) :=
  ((hf.mono Ioo_subset_Icc_self).comp
    (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0).continuousOn
    hΩ).aestronglyMeasurable Ω.isOpen.measurableSet

private lemma vsInnerOn_integrable {ω : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    {Ω : Opens (EuclideanSpace ℝ (Fin 1))} (hΩ : ∀ x ∈ Ω, x 0 ∈ Ioo a b)
    (hω : ContinuousOn ω (Icc a b)) (u v : W1p0 volume Ω 2) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦
      ω (x 0) * W1p.value (u : W1p volume Ω 2) x * W1p.value (v : W1p volume Ω 2) x)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))) := by
  obtain ⟨C, _, hC⟩ := vsExists_norm_bound_Icc hab.le hω
  exact (((Lp.memLp (W1p.value (u : W1p volume Ω 2))).integrable_mul
    (Lp.memLp (W1p.value (v : W1p volume Ω 2)))).bdd_mul (c := C)
    (vsAestronglyMeasurable_on hΩ hω)
    (by filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
        exact hC _ (Ioo_subset_Icc_self (hΩ x hx)))).congr
    (ae_of_all _ fun _ ↦ by simp only [Pi.mul_apply]; ring)

private lemma vsBilinOn_integrable {p Q : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    {Ω : Opens (EuclideanSpace ℝ (Fin 1))} (hΩ : ∀ x ∈ Ω, x 0 ∈ Ioo a b)
    (hp : ContinuousOn p (Icc a b)) (hQ : ContinuousOn Q (Icc a b))
    (u v : W1p0 volume Ω 2) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦
      p (x 0) * W1p.gradient (u : W1p volume Ω 2) x 0 * W1p.gradient (v : W1p volume Ω 2) x 0 +
        Q (x 0) * W1p.value (u : W1p volume Ω 2) x * W1p.value (v : W1p volume Ω 2) x)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))) := by
  obtain ⟨Cp, _, hCp⟩ := vsExists_norm_bound_Icc hab.le hp
  have hcoord : ∀ g : Lp (EuclideanSpace ℝ (Fin 1)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))),
      MemLp (fun x ↦ g x 0) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))) := fun g ↦
    MemLp.of_le (Lp.memLp (f := g))
      ((by fun_prop : Continuous fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0).comp_aestronglyMeasurable
        (Lp.memLp (f := g)).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (g x) 0)
  exact ((((hcoord (W1p.gradient (u : W1p volume Ω 2))).integrable_mul
    (hcoord (W1p.gradient (v : W1p volume Ω 2)))).bdd_mul (c := Cp)
    (vsAestronglyMeasurable_on hΩ hp)
    (by filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
        exact hCp _ (Ioo_subset_Icc_self (hΩ x hx)))).congr
    (ae_of_all _ fun _ ↦ by simp only [Pi.mul_apply]; ring)).add
    (vsInnerOn_integrable hab hΩ hQ u v)

private lemma vsValue_add_ae {Ω : Opens (EuclideanSpace ℝ (Fin 1))} (u₁ u₂ : W1p0 volume Ω 2) :
    W1p.value ((u₁ + u₂ : W1p0 volume Ω 2) : W1p volume Ω 2)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))]
      fun x ↦ W1p.value (u₁ : W1p volume Ω 2) x + W1p.value (u₂ : W1p volume Ω 2) x := by
  let v₁ : W1p volume Ω 2 := u₁
  let v₂ : W1p volume Ω 2 := u₂
  have h : W1p.value (v₁ + v₂) = W1p.value v₁ + W1p.value v₂ := by
    rw [← W1p.valueL_apply, map_add, W1p.valueL_apply, W1p.valueL_apply]
  change W1p.value (v₁ + v₂) =ᵐ[_] _; rw [h]; exact Lp.coeFn_add _ _

private lemma vsValue_smul_ae {Ω : Opens (EuclideanSpace ℝ (Fin 1))} (c : ℝ)
    (u : W1p0 volume Ω 2) :
    W1p.value ((c • u : W1p0 volume Ω 2) : W1p volume Ω 2)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))]
      fun x ↦ c * W1p.value (u : W1p volume Ω 2) x := by
  let v : W1p volume Ω 2 := u
  have h : W1p.value (c • v) = c • W1p.value v := by
    rw [← W1p.valueL_apply, map_smul, W1p.valueL_apply]
  change W1p.value (c • v) =ᵐ[_] _; rw [h]
  filter_upwards [Lp.coeFn_smul c (W1p.value v)] with x hx
  simp only [hx, Pi.smul_apply, smul_eq_mul, v]

private lemma vsGradient_add_ae {Ω : Opens (EuclideanSpace ℝ (Fin 1))} (u₁ u₂ : W1p0 volume Ω 2) :
    W1p.gradient ((u₁ + u₂ : W1p0 volume Ω 2) : W1p volume Ω 2)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))]
      fun x ↦ W1p.gradient (u₁ : W1p volume Ω 2) x + W1p.gradient (u₂ : W1p volume Ω 2) x := by
  let v₁ : W1p volume Ω 2 := u₁
  let v₂ : W1p volume Ω 2 := u₂
  have h : W1p.gradient (v₁ + v₂) = W1p.gradient v₁ + W1p.gradient v₂ := by
    rw [← W1p.gradientL_apply, map_add, W1p.gradientL_apply, W1p.gradientL_apply]
  change W1p.gradient (v₁ + v₂) =ᵐ[_] _; rw [h]; exact Lp.coeFn_add _ _

private lemma vsGradient_smul_ae {Ω : Opens (EuclideanSpace ℝ (Fin 1))} (c : ℝ)
    (u : W1p0 volume Ω 2) :
    W1p.gradient ((c • u : W1p0 volume Ω 2) : W1p volume Ω 2)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))]
      fun x ↦ c • W1p.gradient (u : W1p volume Ω 2) x := by
  let v : W1p volume Ω 2 := u
  have h : W1p.gradient (c • v) = c • W1p.gradient v := by
    rw [← W1p.gradientL_apply, map_smul, W1p.gradientL_apply]
  change W1p.gradient (c • v) =ᵐ[_] _; rw [h]; exact Lp.coeFn_smul c _

theorem vsBilinOn_add_left {p Q : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    {Ω : Opens (EuclideanSpace ℝ (Fin 1))} (hΩ : ∀ x ∈ Ω, x 0 ∈ Ioo a b)
    (hp : ContinuousOn p (Icc a b)) (hQ : ContinuousOn Q (Icc a b))
    (u₁ u₂ v : W1p0 volume Ω 2) :
    vsBilinOn p Q Ω (u₁ + u₂) v = vsBilinOn p Q Ω u₁ v + vsBilinOn p Q Ω u₂ v := by
  simp only [vsBilinOn]
  refine (MeasureTheory.integral_congr_ae ?_).trans
    (integral_add (vsBilinOn_integrable hab hΩ hp hQ u₁ v) (vsBilinOn_integrable hab hΩ hp hQ u₂ v))
  filter_upwards [vsGradient_add_ae u₁ u₂, vsValue_add_ae u₁ u₂] with x hg hv
  rw [hg, hv, PiLp.add_apply]; ring

theorem vsBilinOn_smul_left (p Q : ℝ → ℝ) {Ω : Opens (EuclideanSpace ℝ (Fin 1))} (c : ℝ)
    (u v : W1p0 volume Ω 2) : vsBilinOn p Q Ω (c • u) v = c * vsBilinOn p Q Ω u v := by
  simp only [vsBilinOn, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [vsGradient_smul_ae c u, vsValue_smul_ae c u] with x hg hv
  rw [hg, hv, PiLp.smul_apply, smul_eq_mul]; ring

theorem vsBilinOn_zero_left (p Q : ℝ → ℝ) {Ω : Opens (EuclideanSpace ℝ (Fin 1))}
    (v : W1p0 volume Ω 2) : vsBilinOn p Q Ω 0 v = 0 := by
  simpa using vsBilinOn_smul_left p Q 0 v v

theorem vsInnerOn_add_left {ω : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    {Ω : Opens (EuclideanSpace ℝ (Fin 1))} (hΩ : ∀ x ∈ Ω, x 0 ∈ Ioo a b)
    (hω : ContinuousOn ω (Icc a b)) (u₁ u₂ v : W1p0 volume Ω 2) :
    vsInnerOn ω Ω (u₁ + u₂) v = vsInnerOn ω Ω u₁ v + vsInnerOn ω Ω u₂ v := by
  simp only [vsInnerOn]
  refine (MeasureTheory.integral_congr_ae ?_).trans
    (integral_add (vsInnerOn_integrable hab hΩ hω u₁ v) (vsInnerOn_integrable hab hΩ hω u₂ v))
  filter_upwards [vsValue_add_ae u₁ u₂] with x hx; rw [hx]; ring

theorem vsInnerOn_smul_left (ω : ℝ → ℝ) {Ω : Opens (EuclideanSpace ℝ (Fin 1))} (c : ℝ)
    (u v : W1p0 volume Ω 2) : vsInnerOn ω Ω (c • u) v = c * vsInnerOn ω Ω u v := by
  simp only [vsInnerOn, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [vsValue_smul_ae c u] with x hx; rw [hx]; ring

theorem vsInnerOn_zero_left (ω : ℝ → ℝ) {Ω : Opens (EuclideanSpace ℝ (Fin 1))}
    (v : W1p0 volume Ω 2) : vsInnerOn ω Ω 0 v = 0 := by
  simpa using vsInnerOn_smul_left ω 0 v v

/-! ### 2. Sobolev Norm Coercivity and Shift Bounds -/

private lemma vsW1p_norm_sq_eq {Ω : Opens (EuclideanSpace ℝ (Fin 1))} (uw : W1p volume Ω 2) :
    ‖uw‖ ^ 2 = ∫ x in Ω,
      ((W1p.gradient uw x 0) ^ 2 + (W1p.value uw x) ^ 2) := by
  rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq,
    ← W1p.integral_value_sq_eq_norm_value_sq, ← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq,
    ← integral_add (Lp.memLp (W1p.value uw)).integrable_sq
      (Lp.memLp (W1p.gradient uw)).norm.integrable_sq]
  refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ ?_
  have hgn : ‖W1p.gradient uw x‖ ^ 2 = (W1p.gradient uw x 0) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs]
  rw [hgn]; ring

private lemma vsIntegrable_grad_sq_add_val_sq {Ω : Opens (EuclideanSpace ℝ (Fin 1))}
    (w : W1p0 volume Ω 2) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦
      (W1p.gradient (w : W1p volume Ω 2) x 0) ^ 2 + (W1p.value (w : W1p volume Ω 2) x) ^ 2)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))) :=
  (((Lp.memLp (W1p.gradient (w : W1p volume Ω 2))).norm.integrable_sq).congr
    (ae_of_all _ fun x ↦ by
      dsimp only; rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs])).add
    (Lp.memLp (W1p.value (w : W1p volume Ω 2))).integrable_sq

private lemma vsReal_bilin_pointwise_bound {px Qx Cp CQ ug vg uv vv : ℝ}
    (hCp_nn : 0 ≤ Cp) (hCp : ‖px‖ ≤ Cp) (hCQ_nn : 0 ≤ CQ) (hCQ : ‖Qx‖ ≤ CQ) :
    ‖px * ug * vg + Qx * uv * vv‖ ≤
      (Cp + CQ) * (((ug ^ 2 + uv ^ 2) + (vg ^ 2 + vv ^ 2)) / 2) := by
  have hug : ‖ug‖ * ‖vg‖ ≤ (ug ^ 2 + vg ^ 2) / 2 := by
    have h2 := two_mul_le_add_sq ‖ug‖ ‖vg‖; simp only [Real.norm_eq_abs, sq_abs] at h2 ⊢; linarith
  have huv : ‖uv‖ * ‖vv‖ ≤ (uv ^ 2 + vv ^ 2) / 2 := by
    have h3 := two_mul_le_add_sq ‖uv‖ ‖vv‖; simp only [Real.norm_eq_abs, sq_abs] at h3 ⊢; linarith
  have ha : ‖px * ug * vg‖ ≤ Cp * ((ug ^ 2 + vg ^ 2) / 2) := by
    rw [norm_mul, norm_mul, mul_assoc]
    exact (mul_le_mul_of_nonneg_right hCp (by positivity)).trans
      (mul_le_mul_of_nonneg_left hug hCp_nn)
  have hb : ‖Qx * uv * vv‖ ≤ CQ * ((uv ^ 2 + vv ^ 2) / 2) := by
    rw [norm_mul, norm_mul, mul_assoc]
    exact (mul_le_mul_of_nonneg_right hCQ (by positivity)).trans
      (mul_le_mul_of_nonneg_left huv hCQ_nn)
  calc ‖px * ug * vg + Qx * uv * vv‖
      ≤ ‖px * ug * vg‖ + ‖Qx * uv * vv‖ := norm_add_le _ _
    _ ≤ Cp * ((ug ^ 2 + vg ^ 2) / 2) + CQ * ((uv ^ 2 + vv ^ 2) / 2) := add_le_add ha hb
    _ ≤ (Cp + CQ) * ((ug ^ 2 + vg ^ 2) / 2) + (Cp + CQ) * ((uv ^ 2 + vv ^ 2) / 2) :=
        add_le_add (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
          (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    _ = (Cp + CQ) * (((ug ^ 2 + uv ^ 2) + (vg ^ 2 + vv ^ 2)) / 2) := by ring

private lemma vsBilinOn_diag_bound {p Q : ℝ → ℝ} {a b Cp CQ : ℝ} (hab : a < b)
    {Ω : Opens (EuclideanSpace ℝ (Fin 1))} (hΩ : ∀ x ∈ Ω, x 0 ∈ Ioo a b)
    (hp : ContinuousOn p (Icc a b)) (hQ : ContinuousOn Q (Icc a b))
    (hCp_nn : 0 ≤ Cp) (hCp : ∀ x ∈ Icc a b, ‖p x‖ ≤ Cp)
    (hCQ_nn : 0 ≤ CQ) (hCQ : ∀ x ∈ Icc a b, ‖Q x‖ ≤ CQ)
    (u v : W1p0 volume Ω 2) :
    ‖vsBilinOn p Q Ω u v‖ ≤
      (Cp + CQ) * ((‖(u : W1p volume Ω 2)‖ ^ 2 + ‖(v : W1p volume Ω 2)‖ ^ 2) / 2) := by
  rw [vsBilinOn]
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans ((integral_mono_ae
    (vsBilinOn_integrable hab hΩ hp hQ u v).norm
    ((((vsIntegrable_grad_sq_add_val_sq u).add
      (vsIntegrable_grad_sq_add_val_sq v)).div_const 2).const_mul (Cp + CQ)) ?_).trans_eq ?_)
  · filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    have hxI := Ioo_subset_Icc_self (hΩ x hx)
    exact vsReal_bilin_pointwise_bound hCp_nn (hCp (x 0) hxI) hCQ_nn (hCQ (x 0) hxI)
  · rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_div]
    dsimp only [Pi.add_apply]
    rw [integral_add (vsIntegrable_grad_sq_add_val_sq u) (vsIntegrable_grad_sq_add_val_sq v)]
    congr 2
    exact congrArg₂ (· + ·) (vsW1p_norm_sq_eq (u : W1p volume Ω 2)).symm
      (vsW1p_norm_sq_eq (v : W1p volume Ω 2)).symm

/-- Norm on `W1p0 volume Ω 2` induced by `W1p volume Ω 2`. -/
noncomputable def vsW1p0Norm {Ω : Opens (EuclideanSpace ℝ (Fin 1))}
    (u : W1p0 volume Ω 2) : ℝ :=
  ‖(u : W1p volume Ω 2)‖

theorem vsW1p0Norm_eq {Ω : Opens (EuclideanSpace ℝ (Fin 1))}
    (u : W1p0 volume Ω 2) : vsW1p0Norm u = ‖(u : W1p volume Ω 2)‖ := by
  rfl

private lemma vsBilinOn_op_bound {p Q : ℝ → ℝ} {a b Cp CQ : ℝ} (hab : a < b)
    {Ω : Opens (EuclideanSpace ℝ (Fin 1))} (hΩ : ∀ x ∈ Ω, x 0 ∈ Ioo a b)
    (hp : ContinuousOn p (Icc a b)) (hQ : ContinuousOn Q (Icc a b))
    (hCp_nn : 0 ≤ Cp) (hCp : ∀ x ∈ Icc a b, ‖p x‖ ≤ Cp)
    (hCQ_nn : 0 ≤ CQ) (hCQ : ∀ x ∈ Icc a b, ‖Q x‖ ≤ CQ)
    (u v : W1p0 volume Ω 2) :
    ‖vsBilinOn p Q Ω u v‖ ≤ (Cp + CQ) * vsW1p0Norm u * vsW1p0Norm v := by
  by_cases hu0 : (u : W1p volume Ω 2) = 0
  · have hu : u = 0 := Subtype.ext hu0
    subst hu
    rw [vsBilinOn_zero_left, norm_zero]
    have h0 : vsW1p0Norm (0 : W1p0 volume Ω 2) = 0 := by
      change ‖(0 : W1p volume Ω 2)‖ = 0; exact norm_zero
    rw [h0, mul_zero, zero_mul]
  · by_cases hv0 : (v : W1p volume Ω 2) = 0
    · have hv : v = 0 := Subtype.ext hv0
      subst hv
      rw [vsBilinOn_comm, vsBilinOn_zero_left, norm_zero]
      have h0 : vsW1p0Norm (0 : W1p0 volume Ω 2) = 0 := by
        change ‖(0 : W1p volume Ω 2)‖ = 0; exact norm_zero
      rw [h0, mul_zero]
    · have hnu : 0 < vsW1p0Norm u := norm_pos_iff.mpr hu0
      have hnv : 0 < vsW1p0Norm v := norm_pos_iff.mpr hv0
      let u' : W1p0 volume Ω 2 := (vsW1p0Norm u)⁻¹ • u
      let v' : W1p0 volume Ω 2 := (vsW1p0Norm v)⁻¹ • v
      have hnu' : ‖(u' : W1p volume Ω 2)‖ = 1 := by
        change ‖(vsW1p0Norm u)⁻¹ • (u : W1p volume Ω 2)‖ = 1
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnu.le)]
        exact inv_mul_cancel₀ hnu.ne'
      have hnv' : ‖(v' : W1p volume Ω 2)‖ = 1 := by
        change ‖(vsW1p0Norm v)⁻¹ • (v : W1p volume Ω 2)‖ = 1
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnv.le)]
        exact inv_mul_cancel₀ hnv.ne'
      have h1' : ‖vsBilinOn p Q Ω u' v'‖ ≤ Cp + CQ :=
        (vsBilinOn_diag_bound hab hΩ hp hQ hCp_nn hCp hCQ_nn hCQ u' v').trans_eq
          (by rw [hnu', hnv']; norm_num)
      have hb' : vsBilinOn p Q Ω u' v' =
          (vsW1p0Norm u)⁻¹ * ((vsW1p0Norm v)⁻¹ * vsBilinOn p Q Ω u v) := by
        dsimp only [u', v']
        rw [vsBilinOn_smul_left, vsBilinOn_comm p Q Ω u ((vsW1p0Norm v)⁻¹ • v),
          vsBilinOn_smul_left, vsBilinOn_comm p Q Ω v u]
      have hlin : vsBilinOn p Q Ω u v = (vsW1p0Norm u * vsW1p0Norm v) * vsBilinOn p Q Ω u' v' := by
        rw [hb']; field_simp [hnu.ne', hnv.ne']
      rw [hlin, norm_mul, Real.norm_of_nonneg (mul_nonneg hnu.le hnv.le)]
      calc vsW1p0Norm u * vsW1p0Norm v * ‖vsBilinOn p Q Ω u' v'‖
          ≤ vsW1p0Norm u * vsW1p0Norm v * (Cp + CQ) :=
            mul_le_mul_of_nonneg_left h1' (mul_nonneg hnu.le hnv.le)
        _ = (Cp + CQ) * vsW1p0Norm u * vsW1p0Norm v := by ring

private lemma vsReal_coerc_pointwise {c₀ px Qx gw vw : ℝ} (hp : c₀ ≤ px) (hQ : c₀ ≤ Qx) :
    c₀ * (gw ^ 2 + vw ^ 2) ≤ px * gw * gw + Qx * vw * vw := by
  calc c₀ * (gw ^ 2 + vw ^ 2)
      = c₀ * gw ^ 2 + c₀ * vw ^ 2 := by ring
    _ ≤ px * gw ^ 2 + Qx * vw ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_right hp (sq_nonneg gw))
          (mul_le_mul_of_nonneg_right hQ (sq_nonneg vw))
    _ = px * gw * gw + Qx * vw * vw := by ring

private lemma vsBilinOn_coerc_lower {p Q : ℝ → ℝ} {a b c₀ : ℝ} (hab : a < b)
    {Ω : Opens (EuclideanSpace ℝ (Fin 1))} (hΩ : ∀ x ∈ Ω, x 0 ∈ Ioo a b)
    (hp : ContinuousOn p (Icc a b)) (hQ : ContinuousOn Q (Icc a b))
    (hp_ge : ∀ x ∈ Icc a b, c₀ ≤ p x) (hQ_ge : ∀ x ∈ Icc a b, c₀ ≤ Q x)
    (w : W1p0 volume Ω 2) :
    c₀ * vsW1p0Norm w * vsW1p0Norm w ≤ vsBilinOn p Q Ω w w := by
  rw [vsBilinOn]
  calc c₀ * vsW1p0Norm w * vsW1p0Norm w
      = c₀ * ‖(w : W1p volume Ω 2)‖ ^ 2 := by rw [vsW1p0Norm_eq]; ring
    _ = ∫ x in Ω, c₀ *
          ((W1p.gradient (w : W1p volume Ω 2) x 0) ^ 2 +
            (W1p.value (w : W1p volume Ω 2) x) ^ 2) := by
        rw [vsW1p_norm_sq_eq (w : W1p volume Ω 2), ← MeasureTheory.integral_const_mul]
    _ ≤ _ := by
        refine integral_mono_ae ((vsIntegrable_grad_sq_add_val_sq w).const_mul c₀)
          (vsBilinOn_integrable hab hΩ hp hQ w w) ?_
        filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
        have hxI := Ioo_subset_Icc_self (hΩ x hx)
        exact vsReal_coerc_pointwise (hp_ge (x 0) hxI) (hQ_ge (x 0) hxI)

private lemma vsBilinOn_add_const_mul_vsInnerOn {p Q ω : ℝ → ℝ} {a b C₀ : ℝ} (hab : a < b)
    {Ω : Opens (EuclideanSpace ℝ (Fin 1))} (hΩ : ∀ x ∈ Ω, x 0 ∈ Ioo a b)
    (hp : ContinuousOn p (Icc a b)) (hQ : ContinuousOn Q (Icc a b)) (hω : ContinuousOn ω (Icc a b))
    (u v : W1p0 volume Ω 2) :
    vsBilinOn p Q Ω u v + C₀ * vsInnerOn ω Ω u v =
      vsBilinOn p (fun x ↦ Q x + C₀ * ω x) Ω u v := by
  simp only [vsBilinOn, vsInnerOn,
    ← MeasureTheory.integral_const_mul, ← integral_add (vsBilinOn_integrable hab hΩ hp hQ u v)
      ((vsInnerOn_integrable hab hΩ hω u v).const_mul C₀)]
  refine setIntegral_congr_fun Ω.isOpen.measurableSet fun _ _ ↦ by ring

private lemma vsShift_bounds_of_bounds {p Q ω : ℝ → ℝ} {a b C₀ c₀ : ℝ} (hab : a < b)
    {Ω : Opens (EuclideanSpace ℝ (Fin 1))} (hΩ : ∀ x ∈ Ω, x 0 ∈ Ioo a b)
    (hp : ContinuousOn p (Icc a b)) (hQ : ContinuousOn Q (Icc a b)) (hω : ContinuousOn ω (Icc a b))
    (hC₀_pos : 0 < C₀)
    (hp_ge : ∀ x ∈ Icc a b, c₀ ≤ p x)
    (hQs_ge : ∀ x ∈ Icc a b, c₀ ≤ Q x + C₀ * ω x) :
    ∃ Chi : ℝ,
      (∀ u v : W1p0 volume Ω 2,
        ‖vsBilinOn p Q Ω u v + C₀ * vsInnerOn ω Ω u v‖ ≤
          Chi * vsW1p0Norm u * vsW1p0Norm v) ∧
      ∀ w : W1p0 volume Ω 2,
        c₀ * vsW1p0Norm w * vsW1p0Norm w ≤
          vsBilinOn p Q Ω w w + C₀ * vsInnerOn ω Ω w w := by
  obtain ⟨Cp, hCp_nn, hCp⟩ := vsExists_norm_bound_Icc hab.le hp
  obtain ⟨CQ, hCQ_nn, hCQ⟩ := vsExists_norm_bound_Icc hab.le hQ
  obtain ⟨Cω, hCω_nn, hCω⟩ := vsExists_norm_bound_Icc hab.le hω
  have hQ_shift : ContinuousOn (fun x ↦ Q x + C₀ * ω x) (Icc a b) :=
    hQ.add (continuousOn_const.mul hω)
  have hQs_bdd : ∀ x ∈ Icc a b, ‖Q x + C₀ * ω x‖ ≤ CQ + C₀ * Cω := fun x hx ↦
    (norm_add_le _ _).trans (by
      rw [norm_mul, Real.norm_of_nonneg hC₀_pos.le]
      exact add_le_add (hCQ x hx) (mul_le_mul_of_nonneg_left (hCω x hx) hC₀_pos.le))
  refine ⟨Cp + (CQ + C₀ * Cω), fun u v ↦ ?_, fun w ↦ ?_⟩
  · rw [vsBilinOn_add_const_mul_vsInnerOn hab hΩ hp hQ hω u v]
    exact vsBilinOn_op_bound hab hΩ hp hQ_shift hCp_nn hCp
      (add_nonneg hCQ_nn (mul_nonneg hC₀_pos.le hCω_nn)) hQs_bdd u v
  · rw [vsBilinOn_add_const_mul_vsInnerOn hab hΩ hp hQ hω w w]
    exact vsBilinOn_coerc_lower hab hΩ hp hQ_shift hp_ge hQs_ge w

private lemma vsExists_coercivity_constants {p Q ω : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hp : ContinuousOn p (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hQ : ContinuousOn Q (Icc a b)) (hω : ContinuousOn ω (Icc a b))
    (hω_pos : ∀ x ∈ Icc a b, 0 < ω x) :
    ∃ C₀ c₀ : ℝ, 0 < C₀ ∧ 0 < c₀ ∧
      (∀ x ∈ Icc a b, c₀ ≤ p x) ∧ ∀ x ∈ Icc a b, c₀ ≤ Q x + C₀ * ω x := by
  obtain ⟨ωmin, hωmin_mem, hωmin⟩ := isCompact_Icc.exists_isMinOn ⟨a, left_mem_Icc.mpr hab.le⟩ hω
  obtain ⟨CQ, _, hCQ⟩ := vsExists_norm_bound_Icc hab.le hQ
  obtain ⟨C₀, hC₀_eq⟩ : ∃ C₀ : ℝ, C₀ = max 1 (1 + CQ / ω ωmin) := ⟨_, rfl⟩
  have hC₀_pos : 0 < C₀ := hC₀_eq ▸ lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hωmin_pos : 0 < ω ωmin := hω_pos ωmin hωmin_mem
  have hQc_pos : ∀ x ∈ Icc a b, 0 < Q x + C₀ * ω x := fun x hx ↦ by
    have h2 : (1 + CQ / ω ωmin) * ω ωmin ≤ C₀ * ω x :=
      mul_le_mul (hC₀_eq ▸ le_max_right _ _) (hωmin hx) hωmin_pos.le hC₀_pos.le
    have h3 : (1 + CQ / ω ωmin) * ω ωmin = ω ωmin + CQ := by field_simp [hωmin_pos.ne']
    have h4 : -CQ ≤ Q x := neg_le_of_abs_le (by simpa [Real.norm_eq_abs] using hCQ x hx)
    linarith only [h2, h3, h4, hωmin_pos]
  have hQ_shift : ContinuousOn (fun x ↦ Q x + C₀ * ω x) (Icc a b) :=
    hQ.add (continuousOn_const.mul hω)
  obtain ⟨pmin, hpmin_mem, hpmin⟩ := isCompact_Icc.exists_isMinOn ⟨a, left_mem_Icc.mpr hab.le⟩ hp
  obtain ⟨qmin, hqmin_mem, hqmin⟩ :=
    isCompact_Icc.exists_isMinOn ⟨a, left_mem_Icc.mpr hab.le⟩ hQ_shift
  obtain ⟨c₀, hc₀_eq⟩ : ∃ c₀ : ℝ, c₀ = min (p pmin) (Q qmin + C₀ * ω qmin) := ⟨_, rfl⟩
  have hc₀_pos : 0 < c₀ := hc₀_eq ▸ lt_min (hp_pos pmin hpmin_mem) (hQc_pos qmin hqmin_mem)
  exact ⟨C₀, c₀, hC₀_pos, hc₀_pos,
    fun x hx ↦ hc₀_eq ▸ (min_le_left _ _).trans (hpmin hx),
    fun x hx ↦ hc₀_eq ▸ (min_le_right _ _).trans (hqmin hx)⟩

/-- Gårding coercivity shift bounds on `W1p0 volume Ω 2`. -/
theorem exists_shift_bounds_on {p Q ω : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    {Ω : Opens (EuclideanSpace ℝ (Fin 1))} (hΩ : ∀ x ∈ Ω, x 0 ∈ Ioo a b)
    (hp : ContinuousOn p (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hQ : ContinuousOn Q (Icc a b)) (hω : ContinuousOn ω (Icc a b))
    (hω_pos : ∀ x ∈ Icc a b, 0 < ω x) :
    ∃ C₀ c₀ Chi : ℝ, 0 < C₀ ∧ 0 < c₀ ∧
      (∀ u v : W1p0 volume Ω 2,
        ‖vsBilinOn p Q Ω u v + C₀ * vsInnerOn ω Ω u v‖ ≤
          Chi * vsW1p0Norm u * vsW1p0Norm v) ∧
      ∀ w : W1p0 volume Ω 2,
        c₀ * vsW1p0Norm w * vsW1p0Norm w ≤
          vsBilinOn p Q Ω w w + C₀ * vsInnerOn ω Ω w w := by
  obtain ⟨C₀, c₀, hC₀_pos, hc₀_pos, hp_ge, hQs_ge⟩ :=
    vsExists_coercivity_constants hab hp hp_pos hQ hω hω_pos
  obtain ⟨Chi, hb1, hb2⟩ :=
    vsShift_bounds_of_bounds hab hΩ hp hQ hω hC₀_pos hp_ge hQs_ge
  exact ⟨C₀, c₀, Chi, hC₀_pos, hc₀_pos, hb1, hb2⟩

/-! ### 3. Self-Adjoint Normalized Eigenfunctions and Weak-Classical Bridge -/

private lemma contDiffOn_of_isLinearQuasiSLSolOn_selfAdjoint {p W y : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hp : ContinuousOn p (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hsol : IsLinearQuasiSLSolOn p 0 W y (Icc a b)) : ContDiffOn ℝ 1 y (Icc a b) := by
  have hd := (isLinearQuasiSLSolOn_iff.1 hsol).2
  have hqd_cont : ContinuousOn (fun t ↦ p t * quasiDerivWithin 0 y (Icc a b) t) (Icc a b) :=
    fun t ht ↦ (hd t ht).continuousWithinAt
  have hy'_cont : ContinuousOn (derivWithin y (Icc a b)) (Icc a b) := by
    refine (hqd_cont.div hp fun t ht ↦ (hp_pos t ht).ne').congr fun t ht ↦ ?_
    simp only [Pi.div_apply, quasiDerivWithin_apply, Pi.zero_apply, zero_mul, add_zero]
    field_simp [(hp_pos t ht).ne']
  exact (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hab)).mpr
    ⟨(isLinearQuasiSLSolOn_iff.1 hsol).1, hy'_cont⟩

/-- Normalized classical-and-weak eigenfunction predicate for `-(p y')' + Q y = λ ω y`. -/
structure IsNormalizedEigenpair (p Q ω : ℝ → ℝ) (a b lam : ℝ)
    (ψ : W1p0 volume (intervalDomain a b) 2) (y : ℝ → ℝ) (α : ℝ) : Prop where
  alpha_ne : α ≠ 0
  contDiff : ContDiffOn ℝ 1 y (Icc a b)
  sol : IsLinearQuasiSLSolOn p 0 (fun x ↦ Q x - lam * ω x) y (Icc a b)
  ya_eq : y a = 0
  yb_eq : y b = 0
  val_ae : W1p.value (ψ : W1p volume (intervalDomain a b) 2) =ᵐ[
    volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1)))]
      fun x ↦ α * y (x 0)
  denom_eq : quasiSLDenominator ω a b ψ = 1
  weak_eq : ∀ v : W1p0 volume (intervalDomain a b) 2,
    quasiSLBilin p Q a b ψ v = lam * quasiSLInner ω a b ψ v

private lemma vsReal_weak_sub_eq {px Qx ωx lam gx vx gy vy ug uv : ℝ}
    (h1 : gx = gy) (h2 : vx = vy) :
    (px * gx * ug + Qx * vx * uv) - lam * (ωx * vx * uv) =
      px * gy * ug + (Qx - lam * ωx) * vy * uv := by
  subst h1 h2; ring

private lemma vsExists_unnormalized_eigenfunction {p Q ω : ℝ → ℝ} {a b lam : ℝ}
    (hab : a < b) (hp : ContinuousOn p (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hQ : ContinuousOn Q (Icc a b)) (hω : ContinuousOn ω (Icc a b))
    (hω_pos : ∀ x ∈ Icc a b, 0 < ω x)
    (heig : IsQuasiSLDirichletEigenvalue p 0 Q ω a b lam) :
    ∃ (ψ₀ : W1p0 volume (intervalDomain a b) 2) (y₀ : ℝ → ℝ),
      ContDiffOn ℝ 1 y₀ (Icc a b) ∧
      IsLinearQuasiSLSolOn p 0 (fun x ↦ Q x - lam * ω x) y₀ (Icc a b) ∧
      y₀ a = 0 ∧ y₀ b = 0 ∧
      (W1p.value (ψ₀ : W1p volume (intervalDomain a b) 2) =ᵐ[
        volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1)))]
          fun x ↦ y₀ (x 0)) ∧
      0 < quasiSLDenominator ω a b ψ₀ ∧
      ∀ v : W1p0 volume (intervalDomain a b) 2,
        quasiSLBilin p Q a b ψ₀ v = lam * quasiSLInner ω a b ψ₀ v := by
  obtain ⟨y₀, hsol₀, ⟨x₀, hx₀, hyx₀⟩, hya₀, hyb₀⟩ := isQuasiSLDirichletEigenvalue_iff.1 heig
  rw [isQuasiSLEigenSolOn_iff] at hsol₀
  have hy₀_cd := contDiffOn_of_isLinearQuasiSLSolOn_selfAdjoint hab hp hp_pos hsol₀
  obtain ⟨ψ₀, hψ₀_val, hψ₀_grad⟩ := exists_w1p0_of_contDiffOn_Icc hab hy₀_cd hya₀ hyb₀
  have hψ₀_ne : ψ₀ ≠ 0 := fun h0 ↦ by
    have hval0 : W1p.value (ψ₀ : W1p volume (intervalDomain a b) 2) = 0 := by
      subst h0; rw [Submodule.coe_zero, ← W1p.valueL_apply, map_zero]
    have heq0 : EqOn (fun x : EuclideanSpace ℝ (Fin 1) ↦ y₀ (x 0)) 0 (intervalDomain a b) := by
      refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ (intervalDomain a b).isOpen
        (hy₀_cd.continuousOn.comp
          (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0).continuousOn
          fun _ hx ↦ Ioo_subset_Icc_self (mem_intervalDomain.1 hx)) continuousOn_const
      filter_upwards [hψ₀_val, Lp.coeFn_zero ℝ 2
        (volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1))))] with x h1 h2
      rw [← h1, hval0, h2, Pi.zero_apply]
    have hx₀_Ioo : x₀ ∈ Ioo a b :=
      ⟨lt_of_le_of_ne hx₀.1 (fun h ↦ hyx₀ (h ▸ hya₀)),
       lt_of_le_of_ne hx₀.2 (fun h ↦ hyx₀ (h ▸ hyb₀))⟩
    have hmem : vsLineEquiv1 x₀ ∈ intervalDomain a b := by
      rw [mem_intervalDomain, vsLineEquiv1_apply_zero]; exact hx₀_Ioo
    exact hyx₀ (by simpa [vsLineEquiv1_apply_zero] using heq0 hmem)
  refine ⟨ψ₀, y₀, hy₀_cd, hsol₀, hya₀, hyb₀, hψ₀_val,
    quasiSLDenominator_pos hab hω hω_pos hψ₀_ne, fun v ↦ ?_⟩
  have hibp := weak_ibp_of_isLinearQuasiSLSolOn_Icc hab
    (hQ.sub ((continuousOn_const (c := lam)).mul hω)) hy₀_cd hsol₀ v
  rw [← sub_eq_zero, quasiSLBilin_apply, quasiSLInner_apply,
    ← MeasureTheory.integral_const_mul,
    ← integral_sub (quasiSLBilin_integrable hab hp hQ ψ₀ v)
      ((quasiSLInner_integrable hab hω ψ₀ v).const_mul lam)]
  refine (MeasureTheory.integral_congr_ae ?_).trans hibp
  filter_upwards [hψ₀_val, hψ₀_grad] with x hv hg
  exact vsReal_weak_sub_eq hg hv

private lemma exists_normalized_dirichletEigenfunction_selfAdjoint {p Q ω : ℝ → ℝ} {a b lam : ℝ}
    (hab : a < b) (hp : ContinuousOn p (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hQ : ContinuousOn Q (Icc a b)) (hω : ContinuousOn ω (Icc a b))
    (hω_pos : ∀ x ∈ Icc a b, 0 < ω x)
    (heig : IsQuasiSLDirichletEigenvalue p 0 Q ω a b lam) :
    ∃ (ψ : W1p0 volume (intervalDomain a b) 2) (y : ℝ → ℝ) (α : ℝ),
      IsNormalizedEigenpair p Q ω a b lam ψ y α := by
  obtain ⟨ψ₀, y₀, hy₀_cd, hsol₀, hya₀, hyb₀, hψ₀_val, hden_pos, hweak₀⟩ :=
    vsExists_unnormalized_eigenfunction hab hp hp_pos hQ hω hω_pos heig
  obtain ⟨c, hc_eq⟩ : ∃ c : ℝ, c = (Real.sqrt (quasiSLDenominator ω a b ψ₀))⁻¹ := ⟨_, rfl⟩
  obtain ⟨ψ₁, hψ₁_eq⟩ : ∃ ψ₁ : W1p0 volume (intervalDomain a b) 2, ψ₁ = c • ψ₀ := ⟨_, rfl⟩
  have hweak₁ : ∀ v : W1p0 volume (intervalDomain a b) 2,
      quasiSLBilin p Q a b ψ₁ v = lam * quasiSLInner ω a b ψ₁ v := fun v ↦ by
    calc quasiSLBilin p Q a b ψ₁ v
        = quasiSLBilin p Q a b (c • ψ₀) v := congrArg (quasiSLBilin p Q a b · v) hψ₁_eq
      _ = c * quasiSLBilin p Q a b ψ₀ v :=
            quasiSLBilin_smul_left (p := p) (Q := Q) (a := a) (b := b) c ψ₀ v
      _ = c * (lam * quasiSLInner ω a b ψ₀ v) := congrArg (c * ·) (hweak₀ v)
      _ = lam * (c * quasiSLInner ω a b ψ₀ v) := mul_left_comm c lam _
      _ = lam * quasiSLInner ω a b (c • ψ₀) v :=
            congrArg (lam * ·)
              (quasiSLInner_smul_left (ω := ω) (a := a) (b := b) c ψ₀ v).symm
      _ = lam * quasiSLInner ω a b ψ₁ v :=
            congrArg (fun u ↦ lam * quasiSLInner ω a b u v) hψ₁_eq.symm
  have hdenom₁ : quasiSLDenominator ω a b ψ₁ = 1 := by
    have h1 : quasiSLDenominator ω a b ψ₁ = c ^ 2 * quasiSLDenominator ω a b ψ₀ := by
      calc quasiSLDenominator ω a b ψ₁
          = quasiSLInner ω a b ψ₁ ψ₁ := (quasiSLInner_self ω a b ψ₁).symm
        _ = quasiSLInner ω a b (c • ψ₀) ψ₁ := congrArg (quasiSLInner ω a b · ψ₁) hψ₁_eq
        _ = c * quasiSLInner ω a b ψ₀ ψ₁ :=
              quasiSLInner_smul_left (ω := ω) (a := a) (b := b) c ψ₀ ψ₁
        _ = c * quasiSLInner ω a b ψ₁ ψ₀ :=
              congrArg (c * ·) (quasiSLInner_comm ω a b ψ₀ ψ₁)
        _ = c * quasiSLInner ω a b (c • ψ₀) ψ₀ :=
              congrArg (fun u ↦ c * quasiSLInner ω a b u ψ₀) hψ₁_eq
        _ = c * (c * quasiSLInner ω a b ψ₀ ψ₀) :=
              congrArg (c * ·) (quasiSLInner_smul_left (ω := ω) (a := a) (b := b) c ψ₀ ψ₀)
        _ = c ^ 2 * quasiSLDenominator ω a b ψ₀ := by rw [quasiSLInner_self]; ring
    rw [h1, hc_eq, inv_pow, Real.sq_sqrt hden_pos.le, inv_mul_cancel₀ hden_pos.ne']
  refine ⟨ψ₁, y₀, c,
    { alpha_ne := hc_eq ▸ inv_ne_zero (Real.sqrt_ne_zero'.mpr hden_pos)
      contDiff := hy₀_cd
      sol := hsol₀
      ya_eq := hya₀
      yb_eq := hyb₀
      val_ae := by
        rw [hψ₁_eq]
        filter_upwards [vsValue_smul_ae c ψ₀, hψ₀_val] with x h1 h2; rw [h1, h2]
      denom_eq := hdenom₁
      weak_eq := hweak₁ }⟩

private lemma isLinearQuasiSLSolOn_sub_smul {p W y₁ y₂ : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (c₁ c₂ : ℝ) (h₁ : IsLinearQuasiSLSolOn p 0 W y₁ (Icc a b))
    (h₂ : IsLinearQuasiSLSolOn p 0 W y₂ (Icc a b)) :
    IsLinearQuasiSLSolOn p 0 W (fun t ↦ c₁ * y₁ t - c₂ * y₂ t) (Icc a b) := by
  have hU := uniqueDiffOn_Icc hab
  rw [isLinearQuasiSLSolOn_iff] at h₁ h₂ ⊢
  refine ⟨(h₁.1.const_mul c₁).sub (h₂.1.const_mul c₂), fun x hx ↦ ?_⟩
  have hqd : ∀ t ∈ Icc a b,
      p t * quasiDerivWithin 0 (fun s ↦ c₁ * y₁ s - c₂ * y₂ s) (Icc a b) t =
        c₁ * (p t * quasiDerivWithin 0 y₁ (Icc a b) t) -
          c₂ * (p t * quasiDerivWithin 0 y₂ (Icc a b) t) := fun t ht ↦ by
    have hsub : HasDerivWithinAt (fun s ↦ c₁ * y₁ s - c₂ * y₂ s)
        (c₁ * derivWithin y₁ (Icc a b) t - c₂ * derivWithin y₂ (Icc a b) t) (Icc a b) t :=
      ((h₁.1 t ht).hasDerivWithinAt.const_mul c₁).sub
        ((h₂.1 t ht).hasDerivWithinAt.const_mul c₂)
    simp only [quasiDerivWithin_apply, Pi.zero_apply, zero_mul, add_zero,
      hsub.derivWithin (hU t ht)]
    ring
  simpa only [Pi.zero_apply, zero_mul, zero_add, mul_sub, mul_left_comm] using
    (((h₁.2 x hx).const_mul c₁).sub ((h₂.2 x hx).const_mul c₂)).congr hqd (hqd x hx)

private lemma weakEigen_exists_classical_and_collinear {p Q ω : ℝ → ℝ} {a b μ : ℝ} (hab : a < b)
    (hp : ContinuousOn p (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hQ : ContinuousOn Q (Icc a b)) (hω : ContinuousOn ω (Icc a b))
    (u : W1p0 volume (intervalDomain a b) 2) (hu : u ≠ 0)
    (hweak : ∀ v : W1p0 volume (intervalDomain a b) 2,
      quasiSLBilin p Q a b u v = μ * quasiSLInner ω a b u v) :
    IsQuasiSLDirichletEigenvalue p 0 Q ω a b μ ∧
    ∀ y : ℝ → ℝ, IsLinearQuasiSLSolOn p 0 (fun x ↦ Q x - μ * ω x) y (Icc a b) →
      y a = 0 → (∃ t₀ ∈ Icc a b, y t₀ ≠ 0) →
      ∃ β : ℝ, W1p.value (u : W1p volume (intervalDomain a b) 2) =ᵐ[
        volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1)))]
        fun x ↦ β * y (x 0) := by
  have hu_weak : ∀ v : W1p0 volume (intervalDomain a b) 2,
      ∫ x in intervalDomain a b,
        (p (x 0) * W1p.gradient (u : W1p volume (intervalDomain a b) 2) x 0 *
            W1p.gradient (v : W1p volume (intervalDomain a b) 2) x 0 +
          (Q (x 0) - μ * ω (x 0)) * W1p.value (u : W1p volume (intervalDomain a b) 2) x *
            W1p.value (v : W1p volume (intervalDomain a b) 2) x) = 0 := fun v ↦ by
    have h1 := hweak v
    rw [quasiSLBilin_apply, quasiSLInner_apply, ← MeasureTheory.integral_const_mul,
      ← sub_eq_zero, ← integral_sub (quasiSLBilin_integrable hab hp hQ u v)
        ((quasiSLInner_integrable hab hω u v).const_mul μ)] at h1
    exact (MeasureTheory.integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only [Pi.sub_apply]; ring)).trans h1
  rcases exists_contDiffOn_Icc_of_weakEigen hab hp hp_pos hQ hω u hu_weak with
    ⟨zx, hzx_cd, hzx_sol, hzxa, hzxb, hzx_ae⟩
  have hzx_nt : ∃ t₀ ∈ Icc a b, zx t₀ ≠ 0 := by
    by_contra hall; push Not at hall
    refine hu (Subtype.ext (W1p.ext_value (Lp.ext ?_)))
    have h0 : W1p.value ((0 : W1p0 volume (intervalDomain a b) 2) :
        W1p volume (intervalDomain a b) 2) = 0 := by
      rw [Submodule.coe_zero, ← W1p.valueL_apply, map_zero]
    rw [h0]
    filter_upwards [hzx_ae, Lp.coeFn_zero ℝ 2
        (volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1)))),
      ae_restrict_mem (intervalDomain a b).isOpen.measurableSet] with t h1 h2 ht
    rw [h1, hall _ (Ioo_subset_Icc_self (mem_intervalDomain.1 ht)), h2, Pi.zero_apply]
  refine ⟨isQuasiSLDirichletEigenvalue_iff.mpr
    ⟨zx, isQuasiSLEigenSolOn_iff.mpr hzx_sol, hzx_nt, hzxa, hzxb⟩,
    fun y hy_sol hya ⟨t₀, ht₀, hyt₀⟩ ↦ ?_⟩
  have hy_cd := contDiffOn_of_isLinearQuasiSLSolOn_selfAdjoint hab hp hp_pos hy_sol
  let d₁ := quasiDerivWithin 0 y (Icc a b) a
  let d₂ := quasiDerivWithin 0 zx (Icc a b) a
  have hd₁_ne : d₁ ≠ 0 := fun hd0 ↦ hyt₀ (eqOn_zero_of_isLinearQuasiSLSolOn hab hp hp_pos
    continuousOn_const (hQ.sub (continuousOn_const.mul hω))
    (left_mem_Icc.mpr hab.le) hy_sol hya hd0 ht₀)
  have hw_sol := isLinearQuasiSLSolOn_sub_smul hab d₁ d₂ hzx_sol hy_sol
  have hwa : d₁ * zx a - d₂ * y a = 0 := by rw [hzxa, hya]; ring
  have hwda : quasiDerivWithin 0 (fun t ↦ d₁ * zx t - d₂ * y t) (Icc a b) a = 0 := by
    have ha := left_mem_Icc.mpr hab.le
    have hsub : HasDerivWithinAt (fun s ↦ d₁ * zx s - d₂ * y s)
        (d₁ * derivWithin zx (Icc a b) a - d₂ * derivWithin y (Icc a b) a) (Icc a b) a :=
      ((hzx_cd.differentiableOn one_ne_zero a ha).hasDerivWithinAt.const_mul d₁).sub
        ((hy_cd.differentiableOn one_ne_zero a ha).hasDerivWithinAt.const_mul d₂)
    have hdw := hsub.derivWithin (uniqueDiffOn_Icc hab a ha)
    rw [quasiDerivWithin_apply, Pi.zero_apply, zero_mul, add_zero, hdw]
    dsimp only [d₁, d₂]
    rw [quasiDerivWithin_apply, quasiDerivWithin_apply, Pi.zero_apply, zero_mul, add_zero]; ring
  have hw_zero := eqOn_zero_of_isLinearQuasiSLSolOn hab hp hp_pos continuousOn_const
    (hQ.sub (continuousOn_const.mul hω)) (left_mem_Icc.mpr hab.le) hw_sol hwa hwda
  refine ⟨d₂ / d₁, ?_⟩
  filter_upwards [hzx_ae, ae_restrict_mem (intervalDomain a b).isOpen.measurableSet] with t h1 ht
  have hwt : d₁ * zx (t 0) - d₂ * y (t 0) = 0 :=
    hw_zero (Ioo_subset_Icc_self (mem_intervalDomain.1 ht))
  rw [h1]; field_simp [hd₁_ne]; linarith only [hwt]

/-- Choice of normalized eigenfunctions indexed by `k ≥ 1`. -/
lemma exists_normalized_eigensequence {p Q ω : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hp : ContinuousOn p (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hQ : ContinuousOn Q (Icc a b)) (hω : ContinuousOn ω (Icc a b))
    (hω_pos : ∀ x ∈ Icc a b, 0 < ω x) {lam : ℕ → ℝ}
    (hlam_eig : ∀ k : ℕ, 1 ≤ k → IsQuasiSLDirichletEigenvalue p 0 Q ω a b (lam k)) :
    ∃ (ψ : ℕ → W1p0 volume (intervalDomain a b) 2) (y : ℕ → ℝ → ℝ) (α : ℕ → ℝ),
      ∀ k : ℕ, 1 ≤ k → IsNormalizedEigenpair p Q ω a b (lam k) (ψ k) (y k) (α k) := by
  have hex : ∀ k : ℕ, 1 ≤ k →
      ∃ (ψk : W1p0 volume (intervalDomain a b) 2) (yk : ℝ → ℝ) (αk : ℝ),
        IsNormalizedEigenpair p Q ω a b (lam k) ψk yk αk :=
    fun k hk ↦ exists_normalized_dirichletEigenfunction_selfAdjoint hab hp hp_pos hQ hω hω_pos
      (hlam_eig k hk)
  refine ⟨fun k ↦ if hk : 1 ≤ k then (hex k hk).choose else 0,
    fun k ↦ if hk : 1 ≤ k then (hex k hk).choose_spec.choose else 0,
    fun k ↦ if hk : 1 ≤ k then (hex k hk).choose_spec.choose_spec.choose else 1,
    fun k hk ↦ ?_⟩
  simp only [hk, dite_true]; exact (hex k hk).choose_spec.choose_spec.choose_spec

/-- Every nontrivial shifted weak eigenfunction is proportional in `L^2(a, b)` to some `ψ_{m+1}`. -/
lemma quasiSL_weakEigen_collinear_eigensequence {p Q ω : ℝ → ℝ} {a b C₀ : ℝ}
    (hab : a < b) (hp : ContinuousOn p (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hQ : ContinuousOn Q (Icc a b)) (hω : ContinuousOn ω (Icc a b))
    {lam : ℕ → ℝ} (hlam_surj : ∀ μ : ℝ, IsQuasiSLDirichletEigenvalue p 0 Q ω a b μ →
      ∃ k : ℕ, 1 ≤ k ∧ μ = lam k)
    {ψ : ℕ → W1p0 volume (intervalDomain a b) 2} {y : ℕ → ℝ → ℝ} {α : ℕ → ℝ}
    (hψ_spec : ∀ k : ℕ, 1 ≤ k → IsNormalizedEigenpair p Q ω a b (lam k) (ψ k) (y k) (α k))
    (T : Lp ℝ 2 (volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1)))) →L[ℝ]
      Lp ℝ 2 (volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1)))))
    (hT_ae : ∀ f, (T f : EuclideanSpace ℝ (Fin 1) → ℝ)
      =ᵐ[volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1)))]
      fun x ↦ Real.sqrt (ω (x 0)) * f x)
    (μ₀ : ℝ) (u : W1p0 volume (intervalDomain a b) 2) (hu_ne : u ≠ 0)
    (hweak_u : ∀ v : W1p0 volume (intervalDomain a b) 2,
      vsBilinOn p Q (intervalDomain a b) u v + C₀ * vsInnerOn ω (intervalDomain a b) u v =
        μ₀ * vsInnerOn ω (intervalDomain a b) u v) :
    ∃ (m : ℕ) (γ : ℝ),
      T (W1p.value (u : W1p volume (intervalDomain a b) 2)) =
        γ • T (W1p.value (ψ (m + 1) : W1p volume (intervalDomain a b) 2)) := by
  have hweak_u' : ∀ v : W1p0 volume (intervalDomain a b) 2,
      quasiSLBilin p Q a b u v = (μ₀ - C₀) * quasiSLInner ω a b u v := fun v ↦ by
    have h1 := hweak_u v
    rw [vsBilinOn_intervalDomain, vsInnerOn_intervalDomain] at h1
    rw [sub_mul]; linarith
  rcases weakEigen_exists_classical_and_collinear hab hp hp_pos hQ hω u hu_ne hweak_u'
    with ⟨heig_cls, hcol⟩
  rcases hlam_surj (μ₀ - C₀) heig_cls with ⟨k, hk1, hlam_k⟩
  have hspec_k := hψ_spec k hk1
  have hyk_nt : ∃ t₀ ∈ Icc a b, y k t₀ ≠ 0 := by
    by_contra hall; push Not at hall
    have hd0 : quasiSLDenominator ω a b (ψ k) = 0 := by
      rw [quasiSLDenominator_apply]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hspec_k.val_ae,
        ae_restrict_mem (intervalDomain a b).isOpen.measurableSet] with t h1 ht
      rw [h1, hall _ (Ioo_subset_Icc_self (mem_intervalDomain.1 ht)), mul_zero,
        zero_pow two_ne_zero, mul_zero, Pi.zero_apply]
    have hden1 := hspec_k.denom_eq
    rw [hd0] at hden1; exact zero_ne_one hden1
  rw [hlam_k] at hcol
  rcases hcol (y k) hspec_k.sol hspec_k.ya_eq hyk_nt with ⟨β, hβ_ae⟩
  refine ⟨k - 1, β / α k, Lp.ext ?_⟩
  rw [Nat.sub_add_cancel hk1]
  filter_upwards [hT_ae (W1p.value (u : W1p volume (intervalDomain a b) 2)),
    Lp.coeFn_smul (β / α k) (T (W1p.value (ψ k : W1p volume (intervalDomain a b) 2))),
    hT_ae (W1p.value (ψ k : W1p volume (intervalDomain a b) 2)),
    hβ_ae, hspec_k.val_ae] with t h1 h2 h3 h4 h5
  rw [h1, h4, h2, Pi.smul_apply, smul_eq_mul, h3, h5]
  field_simp [hspec_k.alpha_ne]

/-- Distinct Dirichlet eigenfunctions are `ω`-orthogonal. -/
lemma quasiSL_eigensequence_orthogonal {p Q ω : ℝ → ℝ} {a b : ℝ} {lam : ℕ → ℝ}
    (hlam_mono : StrictMonoOn lam (Ici 1))
    {ψ : ℕ → W1p0 volume (intervalDomain a b) 2} {y : ℕ → ℝ → ℝ} {α : ℕ → ℝ}
    (hψ_spec : ∀ k : ℕ, 1 ≤ k → IsNormalizedEigenpair p Q ω a b (lam k) (ψ k) (y k) (α k))
    {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) (hne : j ≠ k) :
    quasiSLInner ω a b (ψ j) (ψ k) = 0 := by
  have h1 := (hψ_spec j hj).weak_eq (ψ k)
  have h2 := (hψ_spec k hk).weak_eq (ψ j)
  rw [quasiSLBilin_comm p Q a b (ψ j) (ψ k), h2, quasiSLInner_comm ω a b (ψ k) (ψ j)] at h1
  have hlam_ne : lam j ≠ lam k := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (hlam_mono hj hk hlt).ne
    · exact (hlam_mono hk hj hgt).ne'
  have hmul : (lam j - lam k) * quasiSLInner ω a b (ψ j) (ψ k) = 0 := by rw [sub_mul]; linarith
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hlam_ne)

end Papers.arxiv_2508_12369
