module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: José M. Ramón, Juan Ruiz-Álvarez, and
Dionisio F. Yáñez, "Non-linear Partition of Unity method", arXiv:2501.09381 (v1),
https://arxiv.org/abs/2501.09381. Original paper copyright (c) 2025 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.ScatteredData.LocalReproduction
public import PaperLib.NumericalAnalysis.ScatteredData.MaternKernel
public import PaperLib.NumericalAnalysis.ScatteredData.PowerFunctionBound

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Hölder-$C^{2k, \nu}$ Radial Basis Function Native-Space Error Bounds and Ball Cone Lemma

This module formalizes the Hölder-$C^{2k, \nu}(\mathbb{R}^n)$ native-space scattered-data
interpolation error bounds and the interior cone condition for Euclidean balls in Section 2 of
José M. Ramón, Juan Ruiz-Álvarez, and Dionisio F. Yáñez, "Non-linear Partition of Unity method"
(`arXiv:2501.09381v1`).

## Main declarations

* `Papers.«arxiv-2501.09381».IsHolderC2k`, `MemHolderC2k`, `IsHolderC2k.const_mul`,
  `MemHolderC2k.const_mul`, `memHolderC2k_one_of_contDiff`: Hölder-$C^{2k, \nu}$ regularity of
  order-$2k$ iterated Fréchet derivatives at the origin, nonnegative scalar scaling, and inclusion
  $C^{2k+1}(\mathbb{R}^n) \subseteq C^{2k, 1}(\mathbb{R}^n)$.
* `Papers.«arxiv-2501.09381».exists_hasInteriorConeCondition_ball`,
  `exists_hasInteriorConeCondition_closedBall`: Lemma 2.1 — every open or closed Euclidean ball of
  radius $\delta > 0$ in $\mathbb{R}^n$ ($n \ge 1$) satisfies the interior cone condition with
  radius $\delta$ and half-aperture angle $\theta = \pi / 3$.
* `Papers.«arxiv-2501.09381».exists_coneNormingConst`, `holderTaylorPoly`,
  `holderTaylorPoly_self`, `holderTaylorPoly_mem_euclideanPolySubspace`, `holderTaylorConst`,
  `holderTaylorConst_pos`, `abs_sub_holderTaylorPoly_le`: scale-invariant local polynomial
  reproduction on bounded interior-cone domains and degree-$2k$ Hölder Taylor remainder bounds.
* `Papers.«arxiv-2501.09381».exists_conePowerFunction_le_holderC2k`,
  `exists_rbfInterp_error_le_holderC2k`, `exists_kolmogorov_rbfInterp_error_le_holderC2k`,
  `exists_rbfInterp_error_of_memHolderC2k`, `exists_kolmogorov_rbfInterp_error_of_memHolderC2k`:
  Theorem 2.1 (`\label{thrbf}`) — scale-uniform $O(\sqrt{M}\,h^{k + \nu/2})$ bounds for
  `RKHS.powerFunction` and native-space RBF interpolation error on bounded interior-cone domains.

## Source correspondence

* `yanezetal.tex` (`arXiv:2501.09381v1`), Section 2
  (`\label{rbfinterpolation}`), lines 209–226:
  - Line 210: fill distance (`Metric.fillDistance`).
  - Line 212: regularity space $\mathcal{C}^{2k, \nu}(\mathbb{R}^n)$ (`IsHolderC2k`,
    `MemHolderC2k`).
  - Lines 213–215: interior cone condition (`Metric.HasInteriorConeCondition`).
  - Lines 217–219 (Lemma 2.1): `exists_hasInteriorConeCondition_ball`,
    `exists_hasInteriorConeCondition_closedBall`.
  - Lines 222–226 (`\label{thrbf}`, Theorem 2.1): `exists_rbfInterp_error_le_holderC2k`,
    `exists_kolmogorov_rbfInterp_error_le_holderC2k`, `exists_rbfInterp_error_of_memHolderC2k`,
    `exists_kolmogorov_rbfInterp_error_of_memHolderC2k`.

## Formalization notes

Two statement discrepancies in Section 2 (`arXiv:2501.09381v1`) are repaired here and refuted by
compiling counterexamples in `Papers.arxiv-2501.09381.KernelFamiliesAndErrata`:
1. Line 212 writes $D^{\boldsymbol{\beta}} f(\mathbf{x}) = O(\|\mathbf{x}\|_2^\nu)$ as
   $\|\mathbf{x}\|_2 \to 0$ for $|\boldsymbol{\beta}| = 2k$, omitting subtraction of the origin
   jet $D^{\boldsymbol{\beta}} f(\mathbf{0})$ (incompatible with strict positive definiteness for
   $\nu > 0$). Subtracting $D^{\boldsymbol{\beta}} f(\mathbf{0})$ recovers `IsHolderC2k` and
   `MemHolderC2k`.
2. Lines 222–226 (`\label{thrbf}`) omit the $\sqrt{M}$ scaling dependence of $C$ on $\Phi$ under
   $\Phi \mapsto \alpha\Phi$ ($\alpha > 0$) and write $\mathcal{N}_\Phi(\Omega)$ as the finite
   nodal span; factoring out $\sqrt{M}$ yields a constant $C$ depending only on
   $(n, k, \nu, \theta)$.
-/

@[expose] public section

open Set Function Filter MeasureTheory
open scoped InnerProductSpace Topology ContDiff

namespace Papers.arxiv_2501_09381

/-! ### 1. Repaired Hölder Space $\mathcal{C}^{2k, \nu}(\mathbb{R}^n)$ -/

/-- Quantitative Hölder-$C^{2k, \nu}(\mathbb{R}^n)$ regularity at the origin: `0 ≤ ν`, `0 ≤ M`,
`0 < ρ₀`, `Φ` is globally $C^{2k}$ on `EuclideanSpace ℝ (Fin n)`, and its order-$2k$ iterated
Fréchet derivative satisfies `‖D^{2k} Φ(z) - D^{2k} Φ(0)‖ ≤ M * ‖z‖ ^ ν` for all `‖z‖ ≤ ρ₀`. -/
def IsHolderC2k {n : ℕ} (k : ℕ) (ν M ρ₀ : ℝ) (Φ : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  0 ≤ ν ∧ 0 ≤ M ∧ 0 < ρ₀ ∧ ContDiff ℝ (2 * k : ℕ) Φ ∧
    ∀ z : EuclideanSpace ℝ (Fin n), ‖z‖ ≤ ρ₀ →
      ‖iteratedFDeriv ℝ (2 * k) Φ z - iteratedFDeriv ℝ (2 * k) Φ 0‖ ≤ M * ‖z‖ ^ ν

/-- Definitional unfolding of `IsHolderC2k`. -/
theorem isHolderC2k_def {n : ℕ} (k : ℕ) (ν M ρ₀ : ℝ) (Φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsHolderC2k k ν M ρ₀ Φ ↔
      0 ≤ ν ∧ 0 ≤ M ∧ 0 < ρ₀ ∧ ContDiff ℝ (2 * k : ℕ) Φ ∧
        ∀ z : EuclideanSpace ℝ (Fin n), ‖z‖ ≤ ρ₀ →
          ‖iteratedFDeriv ℝ (2 * k) Φ z - iteratedFDeriv ℝ (2 * k) Φ 0‖ ≤ M * ‖z‖ ^ ν :=
  Iff.rfl

@[simp, grind =]
theorem isHolderC2k_iff {n : ℕ} {k : ℕ} {ν M ρ₀ : ℝ} {Φ : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsHolderC2k k ν M ρ₀ Φ ↔
      0 ≤ ν ∧ 0 ≤ M ∧ 0 < ρ₀ ∧ ContDiff ℝ (2 * k : ℕ) Φ ∧
        ∀ z : EuclideanSpace ℝ (Fin n), ‖z‖ ≤ ρ₀ →
          ‖iteratedFDeriv ℝ (2 * k) Φ z - iteratedFDeriv ℝ (2 * k) Φ 0‖ ≤ M * ‖z‖ ^ ν :=
  Iff.rfl

/-- Membership in the Hölder-$C^{2k, \nu}(\mathbb{R}^n)$ space: existence of `M ≥ 0` and `ρ₀ > 0`
such that `IsHolderC2k k ν M ρ₀ Φ` holds. -/
def MemHolderC2k {n : ℕ} (k : ℕ) (ν : ℝ) (Φ : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∃ M ρ₀, IsHolderC2k k ν M ρ₀ Φ

/-- Definitional unfolding of `MemHolderC2k`. -/
theorem memHolderC2k_def {n : ℕ} (k : ℕ) (ν : ℝ) (Φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    MemHolderC2k k ν Φ ↔ ∃ M ρ₀, IsHolderC2k k ν M ρ₀ Φ :=
  Iff.rfl

@[simp, grind =]
theorem memHolderC2k_iff {n : ℕ} {k : ℕ} {ν : ℝ} {Φ : EuclideanSpace ℝ (Fin n) → ℝ} :
    MemHolderC2k k ν Φ ↔ ∃ M ρ₀, IsHolderC2k k ν M ρ₀ Φ :=
  Iff.rfl

/-- Nonnegative scalar multiplication scales the Hölder constant `M` in `IsHolderC2k` to `α * M`
while preserving the radius `ρ₀`. -/
theorem IsHolderC2k.const_mul {n k : ℕ} {ν M ρ₀ α : ℝ} {Φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΦ : IsHolderC2k k ν M ρ₀ Φ) (hα : 0 ≤ α) :
    IsHolderC2k k ν (α * M) ρ₀ (fun z ↦ α * Φ z) := by
  obtain ⟨hν, hM, hρ₀, hcd, hbound⟩ := hΦ
  refine ⟨hν, mul_nonneg hα hM, hρ₀, contDiff_const.mul hcd, fun z hz ↦ ?_⟩
  have heq : (fun z ↦ α * Φ z) = α • Φ := rfl
  rw [heq, iteratedFDeriv_const_smul_apply hcd.contDiffAt,
    iteratedFDeriv_const_smul_apply hcd.contDiffAt, ← smul_sub, norm_smul, Real.norm_of_nonneg hα,
    mul_assoc]
  exact mul_le_mul_of_nonneg_left (hbound z hz) hα

/-- Nonnegative scalar multiplication preserves membership in `MemHolderC2k k ν`. -/
theorem MemHolderC2k.const_mul {n k : ℕ} {ν α : ℝ} {Φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΦ : MemHolderC2k k ν Φ) (hα : 0 ≤ α) :
    MemHolderC2k k ν (fun z ↦ α * Φ z) := by
  obtain ⟨M, ρ₀, hM⟩ := hΦ
  exact ⟨α * M, ρ₀, hM.const_mul hα⟩

/-- Every globally $C^{2k+1}$ function on `EuclideanSpace ℝ (Fin n)` belongs to
`MemHolderC2k k 1`. -/
theorem memHolderC2k_one_of_contDiff {n k : ℕ} {Φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΦ : ContDiff ℝ (2 * k + 1 : ℕ) Φ) :
    MemHolderC2k k 1 Φ := by
  have hcd_2k : ContDiff ℝ (2 * k : ℕ) Φ := hΦ.of_le (by exact_mod_cast Nat.le_succ (2 * k))
  have hcd1 : ContDiff ℝ (1 : ℕ) (iteratedFDeriv ℝ (2 * k) Φ) :=
    hΦ.iteratedFDeriv_right (m := (1 : ℕ)) (i := 2 * k)
      (by exact_mod_cast (Nat.add_comm 1 (2 * k)).le)
  let B : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 1
  obtain ⟨w₀, _, hw₀_max⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).exists_isMaxOn
    (Metric.nonempty_closedBall.mpr zero_le_one)
    ((hcd1.continuous_fderiv one_ne_zero).norm.continuousOn)
  refine ⟨‖fderiv ℝ (iteratedFDeriv ℝ (2 * k) Φ) w₀‖, 1, zero_le_one, norm_nonneg _, zero_lt_one,
    hcd_2k, fun z hz ↦ ?_⟩
  have hzB : z ∈ B := by rwa [Metric.mem_closedBall, dist_zero_right]
  have hmvt :=
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).norm_image_sub_le_of_norm_fderiv_le
      (fun w _ ↦ (hcd1.differentiable one_ne_zero) w) (fun w hw ↦ hw₀_max hw)
      (Metric.mem_closedBall_self zero_le_one) hzB
  simpa [Real.rpow_one] using hmvt

/-! ### 2. Interior Cone Condition for Euclidean Balls (Lemma 2.1) -/

private lemma norm_sub_sq_lt_of_cone_pi_div_three {n : ℕ} {c x y ξ : EuclideanSpace ℝ (Fin n)}
    {r δ : ℝ} (hr : 0 < r) (hrδ : r < δ) (hx : dist x c < δ) (hy_norm : ‖y - x‖ ≤ r)
    (hξ_dir : ‖c - x‖ • ξ = c - x)
    (hy_cone : ‖y - x‖ * Real.cos (Real.pi / 3) ≤ ⟪y - x, ξ⟫_ℝ) :
    dist y c < δ := by
  have hxc_norm : ‖c - x‖ < δ := by rwa [dist_eq_norm, norm_sub_rev] at hx
  have hy_lt : ‖y - x‖ < δ := hy_norm.trans_lt hrδ
  have hinner_cx : (1 / 2 : ℝ) * (‖y - x‖ * ‖c - x‖) ≤ ⟪y - x, c - x⟫_ℝ := by
    have hmul := mul_le_mul_of_nonneg_left hy_cone (norm_nonneg (c - x))
    rw [← real_inner_smul_right, hξ_dir, Real.cos_pi_div_three] at hmul
    linarith
  have hsq_eq : ‖y - c‖ ^ 2 = ‖y - x‖ ^ 2 - 2 * ⟪y - x, c - x⟫_ℝ + ‖c - x‖ ^ 2 := by
    rw [show y - c = (y - x) - (c - x) by abel, norm_sub_sq_real]
  have hsq_le : ‖y - c‖ ^ 2 ≤ ‖y - x‖ ^ 2 - ‖y - x‖ * ‖c - x‖ + ‖c - x‖ ^ 2 := by
    linarith
  have hδ_pos : 0 < δ := hr.trans hrδ
  have hsq_lt : ‖y - c‖ ^ 2 < δ ^ 2 := by
    nlinarith [norm_nonneg (y - x), norm_nonneg (c - x)]
  rw [dist_eq_norm]
  exact (sq_lt_sq₀ (norm_nonneg _) hδ_pos.le).mp hsq_lt

private lemma norm_sub_sq_le_of_cone_pi_div_three {n : ℕ} {c x y ξ : EuclideanSpace ℝ (Fin n)}
    {δ : ℝ} (hδ : 0 < δ) (hx : dist x c ≤ δ) (hy_norm : ‖y - x‖ ≤ δ)
    (hξ_dir : ‖c - x‖ • ξ = c - x)
    (hy_cone : ‖y - x‖ * Real.cos (Real.pi / 3) ≤ ⟪y - x, ξ⟫_ℝ) :
    dist y c ≤ δ := by
  have hxc_norm : ‖c - x‖ ≤ δ := by rwa [dist_eq_norm, norm_sub_rev] at hx
  have hinner_cx : (1 / 2 : ℝ) * (‖y - x‖ * ‖c - x‖) ≤ ⟪y - x, c - x⟫_ℝ := by
    have hmul := mul_le_mul_of_nonneg_left hy_cone (norm_nonneg (c - x))
    rw [← real_inner_smul_right, hξ_dir, Real.cos_pi_div_three] at hmul
    linarith
  have hsq_eq : ‖y - c‖ ^ 2 = ‖y - x‖ ^ 2 - 2 * ⟪y - x, c - x⟫_ℝ + ‖c - x‖ ^ 2 := by
    rw [show y - c = (y - x) - (c - x) by abel, norm_sub_sq_real]
  have hsq_le : ‖y - c‖ ^ 2 ≤ ‖y - x‖ ^ 2 - ‖y - x‖ * ‖c - x‖ + ‖c - x‖ ^ 2 := by
    linarith
  have hsq_bound : ‖y - c‖ ^ 2 ≤ δ ^ 2 := by
    nlinarith [norm_nonneg (y - x), norm_nonneg (c - x)]
  rw [dist_eq_norm]
  exact (sq_le_sq₀ (norm_nonneg _) hδ.le).mp hsq_bound

private lemma exists_unit_axis_to_center {n : ℕ} [NeZero n]
    (c x : EuclideanSpace ℝ (Fin n)) :
    ∃ ξ : EuclideanSpace ℝ (Fin n), ‖ξ‖ = 1 ∧ ‖c - x‖ • ξ = c - x := by
  by_cases hcx : c - x = 0
  · refine ⟨EuclideanSpace.single 0 (1 : ℝ), ?_, ?_⟩
    · simp
    · simp [hcx]
  · refine ⟨‖c - x‖⁻¹ • (c - x), ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hcx)]
    · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hcx), one_smul]

/-- **Open Ball Interior Cone Condition**: in `EuclideanSpace ℝ (Fin n)` (`n ≥ 1`),
every open Euclidean ball `Metric.ball c δ` of radius `δ > 0` satisfies the interior cone condition
with any radius `0 < r < δ` (in particular `r = δ / 2`) and half-aperture angle `θ = π / 3`. -/
theorem exists_hasInteriorConeCondition_ball {n : ℕ} [NeZero n]
    (c : EuclideanSpace ℝ (Fin n)) {r δ : ℝ} (hr : 0 < r) (hrδ : r < δ) :
    Metric.HasInteriorConeCondition r (Real.pi / 3) (Metric.ball c δ) := by
  refine ⟨hr, ⟨by positivity, by linarith [Real.pi_pos]⟩, fun x hx ↦ ?_⟩
  obtain ⟨ξ, hξ_norm, hξ_dir⟩ := exists_unit_axis_to_center c x
  refine ⟨ξ, hξ_norm, fun y hy ↦ ?_⟩
  rw [Metric.mem_euclideanCone_iff] at hy
  exact Metric.mem_ball.mpr
    (norm_sub_sq_lt_of_cone_pi_div_three hr hrδ (Metric.mem_ball.mp hx) hy.1 hξ_dir hy.2)

/-- **Closed Ball Interior Cone Condition**: in `EuclideanSpace ℝ (Fin n)` (`n ≥ 1`),
every closed Euclidean ball `Metric.closedBall c δ` of radius `δ > 0` satisfies the interior cone
condition with radius `δ` and half-aperture angle `θ = π / 3`. -/
theorem exists_hasInteriorConeCondition_closedBall {n : ℕ} [NeZero n]
    (c : EuclideanSpace ℝ (Fin n)) {δ : ℝ} (hδ : 0 < δ) :
    Metric.HasInteriorConeCondition δ (Real.pi / 3) (Metric.closedBall c δ) := by
  refine ⟨hδ, ⟨by positivity, by linarith [Real.pi_pos]⟩, fun x hx ↦ ?_⟩
  obtain ⟨ξ, hξ_norm, hξ_dir⟩ := exists_unit_axis_to_center c x
  refine ⟨ξ, hξ_norm, fun y hy ↦ ?_⟩
  rw [Metric.mem_euclideanCone_iff] at hy
  exact Metric.mem_closedBall.mpr
    (norm_sub_sq_le_of_cone_pi_div_three hδ (Metric.mem_closedBall.mp hx) hy.1 hξ_dir hy.2)

/-! ### 3. Scale-Invariant Cone Local Polynomial Reproduction -/

/-- **Scale-Invariant Cone Local Polynomial Reproduction**: for `n ≥ 1`, `deg : ℕ`, and
`θ ∈ (0, π / 2)`, there exist constants `C₀ ≥ 1` and `C₂ > 0` depending only on `(n, deg, θ)`
(independent of the cone radius `R`) such that for any bounded `Ω ⊆ EuclideanSpace ℝ (Fin n)`
satisfying `Metric.HasInteriorConeCondition R θ Ω` and any finite nonempty node family `x` with
`C₀ * Metric.fillDistance (Set.range x) Ω ≤ R`, every `z ∈ Ω` admits weights `u : ι → ℝ`
reproducing `RadialBasis.euclideanPolySubspace n deg` at `z` with `∑ j, |u j| ≤ 2` and active nodes
inside `Metric.ball z (C₂ * Metric.fillDistance (Set.range x) Ω)`. -/
theorem exists_coneNormingConst (n deg : ℕ) [NeZero n] {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    ∃ C₀ ≥ 1, ∃ C₂ > 0,
      ∀ {R : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))},
        Metric.HasInteriorConeCondition R θ Ω →
        Bornology.IsBounded Ω →
        ∀ {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → EuclideanSpace ℝ (Fin n)),
          C₀ * Metric.fillDistance (Set.range x) Ω ≤ R →
          ∀ z ∈ Ω, ∃ u : ι → ℝ,
            (∀ p ∈ RadialBasis.euclideanPolySubspace n deg, ∑ j, u j * p (x j) = p z) ∧
            (∑ j, |u j| ≤ 2) ∧
            (∀ j, u j ≠ 0 → x j ∈ Metric.ball z (C₂ * Metric.fillDistance (Set.range x) Ω)) := by
  obtain ⟨h₀_ref, hh₀_ref, C₂_ref, hC₂_ref, huni⟩ :=
    RadialBasis.exists_localPolyReproduction_uniform_of_interiorCone n deg zero_lt_one hθ
  let C₀ : ℝ := max h₀_ref⁻¹ 1
  have hC₀_ge : 1 ≤ C₀ := le_max_right _ _
  have hC₀_pos : 0 < C₀ := zero_lt_one.trans_le hC₀_ge
  refine ⟨C₀, hC₀_ge, C₂_ref, hC₂_ref, ?_⟩
  intro R Ω hΩ hbdd ι _ _ x hr_le_R z hz
  have hR_pos : 0 < R := hΩ.1
  let Ω' : Set (EuclideanSpace ℝ (Fin n)) := (fun y ↦ R⁻¹ • y) '' Ω
  have hΩ'_bdd : Bornology.IsBounded Ω' := by
    obtain ⟨B, hB⟩ := hbdd.subset_closedBall 0
    refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin n)))
      (r := R⁻¹ * B)).subset ?_
    rintro _ ⟨y, hy, rfl⟩
    have hyB := Metric.mem_closedBall.mp (hB hy)
    rw [dist_zero_right] at hyB
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le)]
    exact mul_le_mul_of_nonneg_left hyB (inv_nonneg.mpr hR_pos.le)
  have hΩ'_cone : Metric.HasInteriorConeCondition 1 θ Ω' := by
    refine ⟨zero_lt_one, hθ, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨ξ, hξ, hcone_w⟩ := hΩ.2.2 w hw
    refine ⟨ξ, hξ, fun u hu ↦ ⟨R • u, hcone_w ?_, by simp [smul_smul, inv_mul_cancel₀ hR_pos.ne']⟩⟩
    rw [Metric.mem_euclideanCone_iff] at hu ⊢
    have hsub : R • u - w = R • (u - R⁻¹ • w) := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hR_pos.ne', one_smul]
    rw [hsub, norm_smul, Real.norm_of_nonneg hR_pos.le, real_inner_smul_left]
    exact ⟨by simpa using mul_le_mul_of_nonneg_left hu.1 hR_pos.le,
      by simpa [mul_assoc] using mul_le_mul_of_nonneg_left hu.2 hR_pos.le⟩
  let x' : ι → EuclideanSpace ℝ (Fin n) := fun j ↦ R⁻¹ • x j
  have hfill_eq : Metric.fillDistance (Set.range x') Ω' =
      R⁻¹ * Metric.fillDistance (Set.range x) Ω := by
    set h := Metric.fillDistance (Set.range x) Ω
    have hΩ'_ne : Ω'.Nonempty := ⟨R⁻¹ • z, z, hz, rfl⟩
    refine le_antisymm ?_ ?_
    · rw [Metric.fillDistance_le_iff hΩ'_ne hΩ'_bdd]
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨_, ⟨j, rfl⟩, hj_eq⟩ :=
        (Set.finite_range x).isCompact.exists_infDist_eq_dist (Set.range_nonempty x) w
      calc Metric.infDist (R⁻¹ • w) (Set.range x')
          ≤ dist (R⁻¹ • w) (x' j) := Metric.infDist_le_dist_of_mem ⟨j, rfl⟩
        _ = R⁻¹ * dist w (x j) := by
            simp [x', dist_eq_norm, ← smul_sub, norm_smul,
              Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le)]
        _ ≤ R⁻¹ * h := mul_le_mul_of_nonneg_left
            (hj_eq ▸ Metric.le_fillDistance_of_mem hbdd hw) (inv_nonneg.mpr hR_pos.le)
    · suffices h_unscaled : h ≤ R * Metric.fillDistance (Set.range x') Ω' by
        exact (mul_le_mul_of_nonneg_left h_unscaled (inv_nonneg.mpr hR_pos.le)).trans_eq
          (inv_mul_cancel_left₀ hR_pos.ne' _)
      rw [Metric.fillDistance_le_iff ⟨z, hz⟩ hbdd]
      intro w hw
      have hw' : R⁻¹ • w ∈ Ω' := ⟨w, hw, rfl⟩
      obtain ⟨_, ⟨j, rfl⟩, hj'_eq⟩ :=
        (Set.finite_range x').isCompact.exists_infDist_eq_dist (Set.range_nonempty x') (R⁻¹ • w)
      calc Metric.infDist w (Set.range x)
          ≤ dist w (x j) := Metric.infDist_le_dist_of_mem ⟨j, rfl⟩
        _ = R * dist (R⁻¹ • w) (x' j) := by
            simp [x', dist_eq_norm, ← smul_sub, norm_smul,
              Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le), ← mul_assoc,
              mul_inv_cancel₀ hR_pos.ne']
        _ ≤ R * Metric.fillDistance (Set.range x') Ω' := mul_le_mul_of_nonneg_left
            (hj'_eq ▸ Metric.le_fillDistance_of_mem hΩ'_bdd hw') hR_pos.le
  have hh'_le : Metric.fillDistance (Set.range x') Ω' ≤ h₀_ref := by
    rw [hfill_eq]
    have h1 : Metric.fillDistance (Set.range x) Ω ≤ R / C₀ :=
      (le_div_iff₀' hC₀_pos).mpr hr_le_R
    have h2 : C₀⁻¹ ≤ h₀_ref := inv_le_of_inv_le₀ hh₀_ref (le_max_left _ _)
    calc R⁻¹ * Metric.fillDistance (Set.range x) Ω
        ≤ R⁻¹ * (R / C₀) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hR_pos.le)
      _ = C₀⁻¹ := by field_simp [hR_pos.ne', hC₀_pos.ne']
      _ ≤ h₀_ref := h2
  obtain ⟨u, hu_repro, hu_l1, hu_supp⟩ := huni hΩ'_cone hΩ'_bdd x' hh'_le (R⁻¹ • z) ⟨z, hz, rfl⟩
  refine ⟨u, fun p hp ↦ ?_, hu_l1, fun j huj ↦ ?_⟩
  · let A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := R • LinearMap.id
    let q : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ p (A y + 0)
    have hq_mem : q ∈ RadialBasis.euclideanPolySubspace n deg :=
      RadialBasis.comp_linearMap_add_mem_euclideanPolySubspace hp A 0
    have hval := hu_repro q hq_mem
    simpa [q, A, x', smul_smul, mul_inv_cancel₀ hR_pos.ne'] using hval
  · have hm := hu_supp j huj
    rw [Metric.mem_ball, hfill_eq] at hm
    have hdist : dist (x' j) (R⁻¹ • z) = R⁻¹ * dist (x j) z := by
      simp [x', dist_eq_norm, ← smul_sub, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le)]
    rw [hdist, show C₂_ref * (R⁻¹ * Metric.fillDistance (Set.range x) Ω) =
      R⁻¹ * (C₂_ref * Metric.fillDistance (Set.range x) Ω) by ring] at hm
    exact Metric.mem_ball.mpr (lt_of_mul_lt_mul_left hm (inv_nonneg.mpr hR_pos.le))

/-! ### 4. Degree-`2k` Hölder Taylor Polynomial and Remainder Estimate -/

/-- Degree-`2k` multivariate Taylor polynomial
$P_w(z) = T_{2k}^{\mathbb{R}^n}[\Phi(w - \cdot); w](z)$ of $z \mapsto \Phi(w - z)$ expanded around
$z = w$. -/
noncomputable def holderTaylorPoly {n : ℕ} (k : ℕ) (Φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (w z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  RadialBasis.taylorPolyWithin (2 * k) Set.univ w (fun u ↦ Φ (w - u)) z

/-- Definitional unfolding of `holderTaylorPoly`. -/
theorem holderTaylorPoly_def {n : ℕ} (k : ℕ) (Φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (w z : EuclideanSpace ℝ (Fin n)) :
    holderTaylorPoly k Φ w z =
      RadialBasis.taylorPolyWithin (2 * k) Set.univ w (fun u ↦ Φ (w - u)) z :=
  rfl

/-- At the expansion center `z = w`, `holderTaylorPoly k Φ w w = Φ 0`. -/
@[simp, grind =]
theorem holderTaylorPoly_self {n : ℕ} (k : ℕ) (Φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (w : EuclideanSpace ℝ (Fin n)) :
    holderTaylorPoly k Φ w w = Φ 0 := by
  simp [holderTaylorPoly_def]

/-- For every `w`, `holderTaylorPoly k Φ w` belongs to
`RadialBasis.euclideanPolySubspace n (2 * k)`. -/
theorem holderTaylorPoly_mem_euclideanPolySubspace {n : ℕ} (k : ℕ)
    (Φ : EuclideanSpace ℝ (Fin n) → ℝ) (w : EuclideanSpace ℝ (Fin n)) :
    holderTaylorPoly k Φ w ∈ RadialBasis.euclideanPolySubspace n (2 * k) :=
  RadialBasis.taylorPolyWithin_mem_euclideanPolySubspace (2 * k) Set.univ w (fun u ↦ Φ (w - u))

/-- Explicit combinatorial Taylor remainder constant $((2k)!)^{-1}$ depending only on `k`. -/
noncomputable def holderTaylorConst (k : ℕ) : ℝ :=
  ((2 * k).factorial : ℝ)⁻¹

/-- Definitional unfolding of `holderTaylorConst`. -/
theorem holderTaylorConst_def (k : ℕ) :
    holderTaylorConst k = ((2 * k).factorial : ℝ)⁻¹ :=
  rfl

/-- Strict positivity of `holderTaylorConst k`. -/
theorem holderTaylorConst_pos (k : ℕ) : 0 < holderTaylorConst k := by
  rw [holderTaylorConst_def]; positivity

private lemma iteratedFDeriv_sub_left {n m : ℕ} {Φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hcd : ContDiff ℝ (m : ℕ) Φ) (w u : EuclideanSpace ℝ (Fin n)) :
    iteratedFDeriv ℝ m (fun x ↦ Φ (w - x)) u =
      (-1 : ℝ) ^ m • iteratedFDeriv ℝ m Φ (w - u) := by
  let ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ Φ (-y)
  have heq : (fun x ↦ Φ (w - x)) = fun x ↦ ψ (x - w) := by ext x; simp [ψ, neg_sub]
  have hneg : iteratedFDeriv ℝ m ψ (u - w) = (-1 : ℝ) ^ m • iteratedFDeriv ℝ m Φ (w - u) := by
    simpa [ψ, neg_one_smul, neg_sub] using
      congrFun (iteratedFDeriv_comp_const_smul (-1 : ℝ) hcd) (u - w)
  rw [heq, iteratedFDeriv_comp_sub m w u, hneg]

/-- **Degree-`2k` Hölder Taylor Remainder Estimate**: for every `k : ℕ` (both `k = 0` and
`k ≥ 1`), if `Φ` satisfies `IsHolderC2k k ν M ρ₀ Φ`, then for any center `w` and any `z` with
`‖z - w‖ ≤ ρ₀`,
`|Φ (w - z) - holderTaylorPoly k Φ w z| ≤ holderTaylorConst k * M * ‖z - w‖ ^ ((2 * k : ℝ) + ν)`. -/
theorem abs_sub_holderTaylorPoly_le {n k : ℕ} {ν M ρ₀ : ℝ} {Φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΦ : IsHolderC2k k ν M ρ₀ Φ) (w : EuclideanSpace ℝ (Fin n)) {z : EuclideanSpace ℝ (Fin n)}
    (hz : ‖z - w‖ ≤ ρ₀) :
    |Φ (w - z) - holderTaylorPoly k Φ w z| ≤
      holderTaylorConst k * M * ‖z - w‖ ^ ((2 * k : ℝ) + ν) := by
  obtain ⟨hν, hM, _, hcd, hbound⟩ := hΦ
  rcases k with _ | k'
  · simp only [Nat.cast_zero, mul_zero, zero_add, holderTaylorConst_def, Nat.factorial_zero,
      Nat.cast_one, inv_one, one_mul, holderTaylorPoly_def, RadialBasis.taylorPolyWithin_def,
      Finset.range_one, Finset.sum_singleton, iteratedFDerivWithin_zero_apply, sub_self]
    have h0 : ‖iteratedFDeriv ℝ 0 Φ (w - z) - iteratedFDeriv ℝ 0 Φ 0‖ ≤ M * ‖z - w‖ ^ ν := by
      simpa [norm_sub_rev] using hbound (w - z) (by rwa [norm_sub_rev])
    have hle : |Φ (w - z) - Φ 0| ≤ ‖iteratedFDeriv ℝ 0 Φ (w - z) - iteratedFDeriv ℝ 0 Φ 0‖ := by
      simpa [Real.norm_eq_abs] using
        (iteratedFDeriv ℝ 0 Φ (w - z) - iteratedFDeriv ℝ 0 Φ 0).le_opNorm 0
    exact hle.trans h0
  · set m : ℕ := 2 * (k' + 1)
    have hm_pos : 1 ≤ m := by omega
    let g : EuclideanSpace ℝ (Fin n) → ℝ := fun u ↦ Φ (w - u)
    have hg_cd : ContDiff ℝ (m : ℕ) g := hcd.comp (contDiff_const.sub contDiff_id)
    have hint_univ : (interior (Set.univ : Set (EuclideanSpace ℝ (Fin n)))).Nonempty := by simp
    have hrem_m1 := RadialBasis.sub_taylorPolyWithin_eq_integral hm_pos convex_univ hint_univ
      hg_cd.contDiffOn (Set.mem_univ w) (Set.mem_univ z)
    have hsplit : holderTaylorPoly (k' + 1) Φ w z =
        RadialBasis.taylorPolyWithin (m - 1) Set.univ w g z +
          (m.factorial : ℝ)⁻¹ * iteratedFDerivWithin ℝ m g Set.univ w (fun _ ↦ z - w) := by
      change RadialBasis.taylorPolyWithin m Set.univ w g z = _
      rw [RadialBasis.taylorPolyWithin_def, RadialBasis.taylorPolyWithin_def]
      have hm_eq : m - 1 + 1 = m := by omega
      rw [hm_eq, Finset.sum_range_succ]
    have hconst_int : (∫ t in (0 : ℝ)..1, (1 - t) ^ (m - 1)) = ((m : ℕ) : ℝ)⁻¹ := by
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ ↦ -((m : ℝ)⁻¹) * (1 - s) ^ m) ((1 - t) ^ (m - 1)) t := fun t _ ↦ by
        have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
          simpa using (hasDerivAt_id t).const_sub 1
        refine ((h1.pow m).const_mul (-((m : ℝ)⁻¹))).congr_deriv ?_
        have hne : (m : ℝ) ≠ 0 := by positivity
        field_simp
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by fun_prop : Continuous fun t : ℝ ↦ (1 - t) ^ (m - 1)).intervalIntegrable 0 1)]
      have hm_ne : m ≠ 0 := by omega
      simp [zero_pow hm_ne]
    have hfac_eq : ((m - 1).factorial : ℝ)⁻¹ * ((m : ℝ)⁻¹ *
        iteratedFDerivWithin ℝ m g Set.univ w (fun _ ↦ z - w)) =
        (m.factorial : ℝ)⁻¹ * iteratedFDerivWithin ℝ m g Set.univ w (fun _ ↦ z - w) := by
      have hm_eq : m = (m - 1) + 1 := by omega
      conv_rhs => rw [hm_eq, Nat.factorial_succ, ← hm_eq]
      push_cast; ring
    have hdiff_id : Φ (w - z) - holderTaylorPoly (k' + 1) Φ w z =
        ((m - 1).factorial : ℝ)⁻¹ * ∫ t in (0 : ℝ)..1, (1 - t) ^ (m - 1) *
          (iteratedFDeriv ℝ m g (w + t • (z - w)) - iteratedFDeriv ℝ m g w) (fun _ ↦ z - w) := by
      have hcont_seg : Continuous (fun t : ℝ ↦ (1 - t) ^ (m - 1) *
          iteratedFDeriv ℝ m g (w + t • (z - w)) (fun _ ↦ z - w)) :=
        (by fun_prop : Continuous fun t : ℝ ↦ (1 - t) ^ (m - 1)).mul
          (((hg_cd.continuous_iteratedFDeriv le_rfl).comp
            (by fun_prop : Continuous fun t : ℝ ↦ w + t • (z - w))).eval_const _)
      have hint1 : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ (m - 1) *
          iteratedFDeriv ℝ m g (w + t • (z - w)) (fun _ ↦ z - w)) volume 0 1 :=
        hcont_seg.intervalIntegrable 0 1
      have hint2 : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ (m - 1) *
          iteratedFDeriv ℝ m g w (fun _ ↦ z - w)) volume 0 1 :=
        (by fun_prop : Continuous fun t : ℝ ↦ (1 - t) ^ (m - 1) * _).intervalIntegrable 0 1
      have hrew : (fun t : ℝ ↦ (1 - t) ^ (m - 1) *
          (iteratedFDeriv ℝ m g (w + t • (z - w)) - iteratedFDeriv ℝ m g w) (fun _ ↦ z - w)) =
          fun t ↦ (1 - t) ^ (m - 1) * iteratedFDeriv ℝ m g (w + t • (z - w)) (fun _ ↦ z - w) -
            (1 - t) ^ (m - 1) * iteratedFDeriv ℝ m g w (fun _ ↦ z - w) := by
        ext t; simp [mul_sub]
      simp_rw [iteratedFDerivWithin_univ] at hrem_m1 hsplit hfac_eq
      rw [hrew, intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_mul_const,
        hconst_int, mul_sub, hfac_eq, hsplit]
      linarith [hrem_m1]
    rw [hdiff_id, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((m - 1).factorial : ℝ)⁻¹)]
    have hsign : (-1 : ℝ) ^ m = 1 := by simp [m, pow_mul]
    have hpoint : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |(iteratedFDeriv ℝ m g (w + t • (z - w)) - iteratedFDeriv ℝ m g w) (fun _ ↦ z - w)| ≤
          M * ‖z - w‖ ^ ((m : ℝ) + ν) := fun t ht ↦ by
      have hg_t : iteratedFDeriv ℝ m g (w + t • (z - w)) =
          iteratedFDeriv ℝ m Φ (-(t • (z - w))) := by
        rw [iteratedFDeriv_sub_left hcd w (w + t • (z - w)), hsign, one_smul]; congr 1; abel
      have hg_0 : iteratedFDeriv ℝ m g w = iteratedFDeriv ℝ m Φ 0 := by
        rw [iteratedFDeriv_sub_left hcd w w, hsign, one_smul, sub_self]
      rw [hg_t, hg_0, ← Real.norm_eq_abs]
      have hnorm_arg : ‖-(t • (z - w))‖ = t * ‖z - w‖ := by
        rw [norm_neg, norm_smul, Real.norm_of_nonneg ht.1]
      have harg_le : ‖-(t • (z - w))‖ ≤ ρ₀ := by
        rw [hnorm_arg]; exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hz
      have hle_op := (iteratedFDeriv ℝ m Φ (-(t • (z - w))) -
        iteratedFDeriv ℝ m Φ 0).le_opNorm (fun _ ↦ z - w)
      have hprod : (∏ _ : Fin m, ‖z - w‖) = ‖z - w‖ ^ m := by simp
      have ht_rpow : (t * ‖z - w‖) ^ ν ≤ ‖z - w‖ ^ ν :=
        Real.rpow_le_rpow (mul_nonneg ht.1 (norm_nonneg _))
          (mul_le_of_le_one_left (norm_nonneg _) ht.2) hν
      calc ‖(iteratedFDeriv ℝ m Φ (-(t • (z - w))) - iteratedFDeriv ℝ m Φ 0) (fun _ ↦ z - w)‖
          ≤ ‖iteratedFDeriv ℝ m Φ (-(t • (z - w))) - iteratedFDeriv ℝ m Φ 0‖ * ‖z - w‖ ^ m := by
            rwa [hprod] at hle_op
        _ ≤ (M * (t * ‖z - w‖) ^ ν) * ‖z - w‖ ^ m := by
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg _) m)
            simpa [hnorm_arg] using hbound (-(t • (z - w))) harg_le
        _ ≤ (M * ‖z - w‖ ^ ν) * ‖z - w‖ ^ m :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht_rpow hM)
              (pow_nonneg (norm_nonneg _) m)
        _ = M * (‖z - w‖ ^ m * ‖z - w‖ ^ ν) := by ring
        _ = M * ‖z - w‖ ^ ((m : ℝ) + ν) := by
            rcases (norm_nonneg (z - w)).eq_or_lt with h0 | hpos
            · have hm0 : (m : ℝ) + ν ≠ 0 := by positivity
              rw [← h0, zero_pow (by omega), zero_mul, Real.zero_rpow hm0]
            · rw [← Real.rpow_natCast ‖z - w‖ m, ← Real.rpow_add hpos]
    set B : ℝ := M * ‖z - w‖ ^ ((m : ℝ) + ν)
    have hint_le : ‖∫ t in (0 : ℝ)..1, (1 - t) ^ (m - 1) *
        (iteratedFDeriv ℝ m g (w + t • (z - w)) - iteratedFDeriv ℝ m g w) (fun _ ↦ z - w)‖ ≤
        ∫ t in (0 : ℝ)..1, (1 - t) ^ (m - 1) * B := by
      refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_
        ((by fun_prop : Continuous fun t : ℝ ↦ (1 - t) ^ (m - 1) * B).intervalIntegrable 0 1)
      filter_upwards with t ht
      have ht' : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self ht
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (sub_nonneg.mpr ht'.2) _)]
      exact mul_le_mul_of_nonneg_left (hpoint t ht') (pow_nonneg (sub_nonneg.mpr ht'.2) _)
    rw [← Real.norm_eq_abs]
    have hexp_eq : (m : ℝ) + ν = (2 : ℝ) * ((k' + 1 : ℕ) : ℝ) + ν := by
      dsimp only [m]; push_cast; ring
    have hcomb : ((m - 1).factorial : ℝ)⁻¹ * (((m : ℝ)⁻¹ * B)) =
        holderTaylorConst (k' + 1) * M * ‖z - w‖ ^ ((2 : ℝ) * ((k' + 1 : ℕ) : ℝ) + ν) := by
      rw [holderTaylorConst_def, show 2 * (k' + 1) = m from rfl]
      have hm_eq : m = (m - 1) + 1 := by omega
      conv_rhs => rw [hm_eq, Nat.factorial_succ, ← hm_eq]
      dsimp only [B]; rw [hexp_eq]; push_cast; ring
    exact (mul_le_mul_of_nonneg_left hint_le (by positivity)).trans_eq
      (by rw [intervalIntegral.integral_mul_const, hconst_int, hcomb])

/-! ### 5. Scale-Uniform Power-Function and Native-Space RBF Error Bounds (Theorem 2.1) -/

private lemma rkhs_kernel_one_symm {Ω : Type*} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Ω ℝ] (a b : Ω) :
    RKHS.kernel H a b 1 = RKHS.kernel H b a 1 := by
  have h := (RKHS.kernel_inner H a b (1 : ℝ) (1 : ℝ)).trans
    ((real_inner_comm _ _).trans (RKHS.kernel_inner H b a (1 : ℝ) (1 : ℝ)).symm)
  simpa using h

private lemma abs_sum_mul_le_of_support {ι : Type*} [Fintype ι] {u a : ι → ℝ} {C₁ B : ℝ}
    (hB : 0 ≤ B) (hl1 : ∑ j, |u j| ≤ C₁) (ha : ∀ j, u j ≠ 0 → |a j| ≤ B) :
    |∑ j, u j * a j| ≤ C₁ * B := by
  calc |∑ j, u j * a j| ≤ ∑ j, |u j * a j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |u j| * B := Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul]; by_cases hj : u j = 0
        · simp [hj]
        · exact mul_le_mul_of_nonneg_left (ha j hj) (abs_nonneg _)
    _ = (∑ j, |u j|) * B := (Finset.sum_mul ..).symm
    _ ≤ C₁ * B := mul_le_mul_of_nonneg_right hl1 hB

/-- **Scale-Uniform Cone Power-Function Bound in $\mathcal{C}^{2k, \nu}(\mathbb{R}^n)$**: for
`n ≥ 1`, `k : ℕ`, `0 ≤ ν`, and `θ ∈ (0, π / 2)`, there exist constants `C₀ ≥ 1`, `C₂ > 0`, and
`C > 0` depending **only** on `(n, k, ν, θ)` such that for any bounded
`Ω ⊆ EuclideanSpace ℝ (Fin n)` satisfying `Metric.HasInteriorConeCondition R θ Ω`, any RKHS `H` on
`Ω` whose kernel agrees with `(a, b) ↦ Φ (a.1 - b.1)` for `Φ` satisfying
`IsHolderC2k k ν M ρ₀ Φ`, and any finite nonempty `x : ι → Ω` whose fill distance `h` satisfies
`C₀ * h ≤ R` and `2 * C₂ * h ≤ ρ₀`, every `y : Ω` satisfies
`RKHS.powerFunction H x y ≤ C * Real.sqrt M * h ^ ((k : ℝ) + ν / 2)`. -/
theorem exists_conePowerFunction_le_holderC2k (n k : ℕ) [NeZero n] {ν θ : ℝ} (hν : 0 ≤ ν)
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    ∃ C₀ ≥ 1, ∃ C₂ > 0, ∃ C > 0,
      ∀ {R : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))},
        Metric.HasInteriorConeCondition R θ Ω →
        Bornology.IsBounded Ω →
        ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
          [RKHS ℝ H Ω ℝ] {M ρ₀ : ℝ} {Φ : EuclideanSpace ℝ (Fin n) → ℝ},
          (∀ a b : Ω, RKHS.kernel H a b 1 = Φ (a.1 - b.1)) →
          IsHolderC2k k ν M ρ₀ Φ →
          ∀ {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → Ω),
            C₀ * Metric.fillDistance (Set.range fun j ↦ (x j).1) Ω ≤ R →
            2 * C₂ * Metric.fillDistance (Set.range fun j ↦ (x j).1) Ω ≤ ρ₀ →
            ∀ y : Ω,
              RKHS.powerFunction H x y ≤
                C * Real.sqrt M *
                  (Metric.fillDistance (Set.range fun j ↦ (x j).1) Ω) ^ ((k : ℝ) + ν / 2) := by
  obtain ⟨C₀, hC₀, C₂, hC₂, hrepro_cone⟩ :=
    exists_coneNormingConst n (2 * k) hθ
  have hCtay_pos : 0 < holderTaylorConst k := holderTaylorConst_pos k
  let A : ℝ := 8 * holderTaylorConst k * (2 * C₂) ^ ((2 * k : ℝ) + ν)
  have hA_pos : 0 < A := by positivity
  let C : ℝ := Real.sqrt A
  refine ⟨C₀, hC₀, C₂, hC₂, C, Real.sqrt_pos.mpr hA_pos, ?_⟩
  intro R Ω hΩ hbdd H _ _ _ _ M ρ₀ Φ hκ_eq hΦ_hold ι _ _ x hR_le hρ_le y
  have hM : 0 ≤ M := hΦ_hold.2.1
  set h := Metric.fillDistance (Set.range fun j ↦ (x j).1) Ω
  have hh_pos : 0 < h :=
    Metric.fillDistance_pos_of_hasInteriorConeCondition hΩ hbdd ⟨y.1, y.2⟩ (fun j ↦ (x j).1)
  obtain ⟨u, hrepro, hl1, hsupp⟩ :=
    hrepro_cone hΩ hbdd (fun j ↦ (x j).1) hR_le y.1 y.2
  set r := 2 * C₂ * h
  have hr_pos : 0 < r := by positivity
  set B : ℝ := holderTaylorConst k * M * r ^ ((2 * k : ℝ) + ν)
  have hB_nonneg : 0 ≤ B := by positivity
  have hres_y : |Φ (y.1 - y.1) - ∑ j : ι, u j * Φ (y.1 - (x j).1)| ≤ 2 * B := by
    let P := holderTaylorPoly k Φ y.1
    have hP_repro : ∑ j : ι, u j * P (x j).1 = Φ 0 := by
      rw [hrepro P (holderTaylorPoly_mem_euclideanPolySubspace k Φ y.1)]
      exact holderTaylorPoly_self k Φ y.1
    have hident : Φ (y.1 - y.1) - ∑ j : ι, u j * Φ (y.1 - (x j).1) =
        -∑ j : ι, u j * (Φ (y.1 - (x j).1) - P (x j).1) := by
      rw [sub_self]; simp_rw [mul_sub, Finset.sum_sub_distrib, hP_repro]; ring
    rw [hident, abs_neg]
    refine abs_sum_mul_le_of_support hB_nonneg hl1 fun j huj ↦ ?_
    have hxj : ‖(x j).1 - y.1‖ ≤ r := by
      have hm := hsupp j huj; rw [Metric.mem_ball, dist_eq_norm] at hm
      exact hm.le.trans (by dsimp [r]; linarith [mul_pos hC₂ hh_pos])
    exact (abs_sub_holderTaylorPoly_le hΦ_hold y.1 (hxj.trans hρ_le)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hxj (by positivity))
        (mul_nonneg hCtay_pos.le hM))
  have hres_w : ∀ w : EuclideanSpace ℝ (Fin n), ‖w - y.1‖ ≤ C₂ * h →
      |Φ (w - y.1) - ∑ j : ι, u j * Φ (w - (x j).1)| ≤ 3 * B := fun w hw ↦ by
    let P := holderTaylorPoly k Φ w
    have hP_repro : ∑ j : ι, u j * P (x j).1 = P y.1 :=
      hrepro P (holderTaylorPoly_mem_euclideanPolySubspace k Φ w)
    have hdiff_y : |Φ (w - y.1) - P y.1| ≤ B := by
      have hyw : ‖y.1 - w‖ ≤ r := by
        rw [norm_sub_rev]; exact hw.trans (by dsimp [r]; linarith [mul_pos hC₂ hh_pos])
      exact (abs_sub_holderTaylorPoly_le hΦ_hold w (hyw.trans hρ_le)).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hyw (by positivity))
          (mul_nonneg hCtay_pos.le hM))
    have hsum_j : |∑ j : ι, u j * (Φ (w - (x j).1) - P (x j).1)| ≤ 2 * B := by
      refine abs_sum_mul_le_of_support hB_nonneg hl1 fun j huj ↦ ?_
      have hxj : ‖(x j).1 - y.1‖ ≤ C₂ * h := by
        have hm := hsupp j huj; rw [Metric.mem_ball, dist_eq_norm] at hm; exact hm.le
      have hxjw : ‖(x j).1 - w‖ ≤ r := by
        calc ‖(x j).1 - w‖ = ‖((x j).1 - y.1) - (w - y.1)‖ := by congr 1; abel
          _ ≤ ‖(x j).1 - y.1‖ + ‖w - y.1‖ := norm_sub_le _ _
          _ ≤ C₂ * h + C₂ * h := add_le_add hxj hw
          _ = r := by dsimp [r]; ring
      exact (abs_sub_holderTaylorPoly_le hΦ_hold w (hxjw.trans hρ_le)).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hxjw (by positivity))
          (mul_nonneg hCtay_pos.le hM))
    have hident : Φ (w - y.1) - ∑ j : ι, u j * Φ (w - (x j).1) =
        (Φ (w - y.1) - P y.1) - ∑ j : ι, u j * (Φ (w - (x j).1) - P (x j).1) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, hP_repro]; ring
    rw [hident]
    exact (abs_sub _ _).trans ((add_le_add hdiff_y hsum_j).trans_eq (by ring))
  have hp_le_norm : RKHS.powerFunction H x y ≤
      ‖RKHS.kerFun H y 1 - ∑ j : ι, u j • RKHS.kerFun H (x j) 1‖ := by
    rw [RKHS.powerFunction_def]
    exact csInf_le ⟨0, by rintro _ ⟨_, rfl⟩; exact norm_nonneg _⟩ ⟨u, rfl⟩
  have hΦ_symm : ∀ a b : Ω, Φ (a.1 - b.1) = Φ (b.1 - a.1) := fun a b ↦ by
    rw [← hκ_eq a b, ← hκ_eq b a, rkhs_kernel_one_symm]
  have hnorm_sq : ‖RKHS.kerFun H y 1 - ∑ j : ι, u j • RKHS.kerFun H (x j) 1‖ ^ 2 =
      (Φ (y.1 - y.1) - ∑ j : ι, u j * Φ (y.1 - (x j).1)) -
        ∑ i : ι, u i * (Φ ((x i).1 - y.1) - ∑ j : ι, u j * Φ ((x i).1 - (x j).1)) := by
    have hq := RKHS.norm_quadratureErrorCLM_sq (RKHS.kerFun H y 1) x u
    rw [RKHS.norm_quadratureErrorCLM_eq, RKHS.quadratureRepresenter_def] at hq
    have hyy : ‖RKHS.kerFun H y 1‖ ^ 2 = Φ (y.1 - y.1) := by
      rw [← real_inner_self_eq_norm_sq]
      have hi := RKHS.kernel_inner H y y (1 : ℝ) (1 : ℝ)
      rw [hκ_eq y y] at hi; simpa using hi.symm
    have hyx : ∀ j : ι, (RKHS.kerFun H y 1) (x j) = Φ (y.1 - (x j).1) := fun j ↦ by
      rw [RKHS.kerFun_apply, rkhs_kernel_one_symm, hκ_eq]
    simp_rw [hyy, hyx, hκ_eq] at hq
    have hsym_sum : (∑ i : ι, u i * Φ ((x i).1 - y.1)) = ∑ j : ι, u j * Φ (y.1 - (x j).1) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hΦ_symm (x i) y]
    have hsplit : (∑ i : ι, u i * (Φ ((x i).1 - y.1) - ∑ j : ι, u j * Φ ((x i).1 - (x j).1))) =
        (∑ i : ι, u i * Φ ((x i).1 - y.1)) -
          ∑ i : ι, ∑ j : ι, u i * u j * Φ ((x i).1 - (x j).1) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_sub, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hq, hsplit, hsym_sum]; ring
  have hsum2_le : |∑ i : ι, u i * (Φ ((x i).1 - y.1) - ∑ j : ι, u j * Φ ((x i).1 - (x j).1))| ≤
      2 * (3 * B) :=
    abs_sum_mul_le_of_support (by positivity) hl1 fun i hui ↦ hres_w (x i).1 <| by
      have hm := hsupp i hui; rw [Metric.mem_ball, dist_eq_norm] at hm; exact hm.le
  have hsq_le : (RKHS.powerFunction H x y) ^ 2 ≤ 8 * B := by
    have h1 := pow_le_pow_left₀ (RKHS.powerFunction_nonneg x y) hp_le_norm 2
    have h2 : ‖RKHS.kerFun H y 1 - ∑ j : ι, u j • RKHS.kerFun H (x j) 1‖ ^ 2 ≤
        2 * B + 2 * (3 * B) := by
      rw [hnorm_sq]
      exact (le_abs_self _).trans ((abs_sub _ _).trans (add_le_add hres_y hsum2_le))
    exact h1.trans (h2.trans_eq (by ring))
  have hrpow_sq : (h ^ ((k : ℝ) + ν / 2)) ^ 2 = h ^ ((2 * k : ℝ) + ν) := by
    rw [← Real.rpow_natCast (h ^ ((k : ℝ) + ν / 2)) 2, ← Real.rpow_mul hh_pos.le]
    congr 1; push_cast; ring
  have hr_rpow : r ^ ((2 * k : ℝ) + ν) = (2 * C₂) ^ ((2 * k : ℝ) + ν) * h ^ ((2 * k : ℝ) + ν) :=
    Real.mul_rpow (by positivity) hh_pos.le
  have hrhs_eq : 8 * B = (C * Real.sqrt M * h ^ ((k : ℝ) + ν / 2)) ^ 2 := by
    calc 8 * B
        = A * M * h ^ ((2 * k : ℝ) + ν) := by dsimp [A, B]; rw [hr_rpow]; ring
      _ = C ^ 2 * (Real.sqrt M) ^ 2 * (h ^ ((k : ℝ) + ν / 2)) ^ 2 := by
          rw [Real.sq_sqrt hA_pos.le, Real.sq_sqrt hM, hrpow_sq]
      _ = (C * Real.sqrt M * h ^ ((k : ℝ) + ν / 2)) ^ 2 := by ring
  exact (sq_le_sq₀ (RKHS.powerFunction_nonneg x y) (by positivity)).mp (hsq_le.trans_eq hrhs_eq)

/-- **Native-Space RBF Interpolation Error Bound in $\mathcal{C}^{2k, \nu}(\mathbb{R}^n)$
(Polymorphic RKHS Form)**: on any bounded domain `Ω ⊆ EuclideanSpace ℝ (Fin n)` (`n ≥ 1`)
satisfying `Metric.HasInteriorConeCondition R θ Ω`, there exists a constant `C > 0` depending
**only** on `(n, k, ν, θ)` (strictly independent of `x`, `f`, and `Φ`) such that for any strictly
positive definite `Φ` satisfying `IsHolderC2k k ν M ρ₀ Φ` and any RKHS `H` on `Ω` realizing
`(a, b) ↦ Φ (a.1 - b.1)`, there exists `h₀ > 0` such that for every finite nonempty injective
`x : ι → Ω` with `h ≤ h₀`, every `f : H`, and every `y : Ω`,
`|f y - RKHS.kernelInterpolant H x (fun i ↦ f (x i)) y| ≤ C * √M * h ^ (k + ν / 2) * ‖f‖`. -/
theorem exists_rbfInterp_error_le_holderC2k {n : ℕ} [NeZero n] (k : ℕ) {ν R θ : ℝ}
    (hν : 0 ≤ ν) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : Metric.HasInteriorConeCondition R θ Ω) (hbdd : Bornology.IsBounded Ω) :
    ∃ C > 0,
      ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        [RKHS ℝ H Ω ℝ] {M ρ₀ : ℝ} {Φ : EuclideanSpace ℝ (Fin n) → ℝ},
        Matrix.IsStrictlyPosDefKernel (fun u v ↦ Φ (u - v)) →
        (∀ a b : Ω, RKHS.kernel H a b 1 = Φ (a.1 - b.1)) →
        IsHolderC2k k ν M ρ₀ Φ →
        ∃ h₀ > 0,
          ∀ {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] (x : ι → Ω),
            Function.Injective x →
            Metric.fillDistance (Set.range fun j ↦ (x j).1) Ω ≤ h₀ →
            ∀ (f : H) (y : Ω),
              |f y - RKHS.kernelInterpolant H x (fun i ↦ f (x i)) y| ≤
                C * Real.sqrt M *
                  (Metric.fillDistance (Set.range fun j ↦ (x j).1) Ω) ^ ((k : ℝ) + ν / 2) *
                  ‖f‖ := by
  obtain ⟨C₀, hC₀, C₂, hC₂, C, hC, hpow⟩ :=
    exists_conePowerFunction_le_holderC2k n k hν hΩ.2.1
  have hC₀_pos : 0 < C₀ := zero_lt_one.trans_le hC₀
  refine ⟨C, hC, ?_⟩
  intro H _ _ _ _ M ρ₀ Φ hΦ_spd hκ_eq hΦ_hold
  let h₀ : ℝ := min (R / C₀) (ρ₀ / (2 * C₂))
  refine ⟨h₀, lt_min (div_pos hΩ.1 hC₀_pos) (div_pos hΦ_hold.2.2.1 (by positivity)), ?_⟩
  intro ι _ _ _ x hx hh_le f y
  set h := Metric.fillDistance (Set.range fun j ↦ (x j).1) Ω
  have hR_le : C₀ * h ≤ R :=
    (mul_le_mul_of_nonneg_left (hh_le.trans (min_le_left _ _)) hC₀_pos.le).trans_eq
      (mul_div_cancel₀ R hC₀_pos.ne')
  have hρ_le : 2 * C₂ * h ≤ ρ₀ :=
    (mul_le_mul_of_nonneg_left (hh_le.trans (min_le_right _ _)) (by positivity)).trans_eq
      (mul_div_cancel₀ ρ₀ (by positivity))
  have hK_spd : Matrix.IsStrictlyPosDefKernel (fun a b : Ω ↦ RKHS.kernel H a b 1) := by
    rw [show (fun a b : Ω ↦ RKHS.kernel H a b 1) = fun a b : Ω ↦ Φ (a.1 - b.1) from
      funext fun a ↦ funext fun b ↦ hκ_eq a b]
    exact hΦ_spd.comp_injective Subtype.val_injective
  have hposDef : (RKHS.collocationMatrix H x).PosDef :=
    RKHS.posDef_collocationMatrix_of_isStrictlyPosDefKernel H hK_spd hx
  exact (RKHS.abs_sub_apply_le_powerFunction_mul_norm
    (RKHS.kernelInterpolant_mem_nodalSubspace H x (fun i ↦ f (x i)))
    (fun j ↦ RKHS.kernelInterpolant_apply_node hposDef (fun i ↦ f (x i)) j) y).trans
    (mul_le_mul_of_nonneg_right (hpow hΩ hbdd hκ_eq hΦ_hold x hR_le hρ_le y) (norm_nonneg f))

/-- **Native-Space RBF Interpolation Error Bound in $\mathcal{C}^{2k, \nu}(\mathbb{R}^n)$
(Canonical Kolmogorov Space Form)**: specialization of `exists_rbfInterp_error_le_holderC2k` to
the canonical Kolmogorov native space `(hΦ.posSemidef.submatrix Subtype.val).KolmogorovSpace` of
a strictly positive definite radial basis function `Φ` on `Ω`. -/
theorem exists_kolmogorov_rbfInterp_error_le_holderC2k {n : ℕ} [NeZero n] (k : ℕ) {ν R θ : ℝ}
    (hν : 0 ≤ ν) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : Metric.HasInteriorConeCondition R θ Ω) (hbdd : Bornology.IsBounded Ω) :
    ∃ C > 0,
      ∀ {M ρ₀ : ℝ} {Φ : EuclideanSpace ℝ (Fin n) → ℝ}
        (hΦ : Matrix.IsStrictlyPosDefKernel (fun u v ↦ Φ (u - v))),
        IsHolderC2k k ν M ρ₀ Φ →
        let hk : Matrix.PosSemidef (fun a b : Ω ↦ Φ (a.1 - b.1)) :=
          hΦ.posSemidef.submatrix Subtype.val
        let _ : RKHS ℝ hk.KolmogorovSpace Ω ℝ := hk.rkhs
        ∃ h₀ > 0,
          ∀ {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] (x : ι → Ω),
            Function.Injective x →
            Metric.fillDistance (Set.range fun j ↦ (x j).1) Ω ≤ h₀ →
            ∀ (f : hk.KolmogorovSpace) (y : Ω),
              |f y - RKHS.kernelInterpolant hk.KolmogorovSpace x (fun i ↦ f (x i)) y| ≤
                C * Real.sqrt M *
                  (Metric.fillDistance (Set.range fun j ↦ (x j).1) Ω) ^ ((k : ℝ) + ν / 2) *
                  ‖f‖ := by
  obtain ⟨C, hC, hpoly⟩ := exists_rbfInterp_error_le_holderC2k k hν hΩ hbdd
  refine ⟨C, hC, fun {M ρ₀ Φ} hΦ hΦ_hold ↦ ?_⟩
  let hk : Matrix.PosSemidef (fun a b : Ω ↦ Φ (a.1 - b.1)) :=
    hΦ.posSemidef.submatrix Subtype.val
  let _ : RKHS ℝ hk.KolmogorovSpace Ω ℝ := hk.rkhs
  exact hpoly hΦ (fun a b ↦ hk.rkhs_kernel_one a b) hΦ_hold

/-- **Qualitative $\mathcal{C}^{2k, \nu}(\mathbb{R}^n)$ RBF Error Bound**: for any strictly positive
definite `Φ` belonging to `MemHolderC2k k ν Φ` on a bounded interior-cone domain `Ω`, there exist
`h₀ > 0` and a kernel-dependent constant `C_Φ > 0` bounding the native-space interpolation error
at rate $O(h^{k + \nu/2})$. -/
theorem exists_rbfInterp_error_of_memHolderC2k {n : ℕ} [NeZero n] (k : ℕ) {ν R θ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : Metric.HasInteriorConeCondition R θ Ω)
    (hbdd : Bornology.IsBounded Ω) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H Ω ℝ] {Φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΦ_spd : Matrix.IsStrictlyPosDefKernel (fun u v ↦ Φ (u - v)))
    (hκ_eq : ∀ a b : Ω, RKHS.kernel H a b 1 = Φ (a.1 - b.1))
    (hΦ_mem : MemHolderC2k k ν Φ) :
    ∃ h₀ > 0, ∃ C_Φ > 0,
      ∀ {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] (x : ι → Ω),
        Function.Injective x →
        Metric.fillDistance (Set.range fun j ↦ (x j).1) Ω ≤ h₀ →
        ∀ (f : H) (y : Ω),
          |f y - RKHS.kernelInterpolant H x (fun i ↦ f (x i)) y| ≤
            C_Φ * (Metric.fillDistance (Set.range fun j ↦ (x j).1) Ω) ^ ((k : ℝ) + ν / 2) *
              ‖f‖ := by
  obtain ⟨M, ρ₀, hΦ_hold⟩ := hΦ_mem
  obtain ⟨C, hC, hmain⟩ := exists_rbfInterp_error_le_holderC2k k hΦ_hold.1 hΩ hbdd
  obtain ⟨h₀, hh₀, herr⟩ := hmain hΦ_spd hκ_eq hΦ_hold
  refine ⟨h₀, hh₀, C * Real.sqrt M + 1, by positivity,
    fun x hx hh f y ↦ (herr x hx hh f y).trans ?_⟩
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg f)
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (Metric.fillDistance_nonneg _ _) _)
  linarith

/-- **Qualitative Kolmogorov $\mathcal{C}^{2k, \nu}(\mathbb{R}^n)$ RBF Error Bound**: canonical
Kolmogorov native-space specialization of `exists_rbfInterp_error_of_memHolderC2k`. -/
theorem exists_kolmogorov_rbfInterp_error_of_memHolderC2k {n : ℕ} [NeZero n] (k : ℕ) {ν R θ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : Metric.HasInteriorConeCondition R θ Ω)
    (hbdd : Bornology.IsBounded Ω) {Φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΦ : Matrix.IsStrictlyPosDefKernel (fun u v ↦ Φ (u - v)))
    (hΦ_mem : MemHolderC2k k ν Φ) :
    let hk : Matrix.PosSemidef (fun a b : Ω ↦ Φ (a.1 - b.1)) :=
      hΦ.posSemidef.submatrix Subtype.val
    let _ : RKHS ℝ hk.KolmogorovSpace Ω ℝ := hk.rkhs
    ∃ h₀ > 0, ∃ C_Φ > 0,
      ∀ {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] (x : ι → Ω),
        Function.Injective x →
        Metric.fillDistance (Set.range fun j ↦ (x j).1) Ω ≤ h₀ →
        ∀ (f : hk.KolmogorovSpace) (y : Ω),
          |f y - RKHS.kernelInterpolant hk.KolmogorovSpace x (fun i ↦ f (x i)) y| ≤
            C_Φ * (Metric.fillDistance (Set.range fun j ↦ (x j).1) Ω) ^ ((k : ℝ) + ν / 2) *
              ‖f‖ := by
  intro hk _
  exact exists_rbfInterp_error_of_memHolderC2k k hΩ hbdd hΦ
    (fun a b ↦ hk.rkhs_kernel_one a b) hΦ_mem

end Papers.arxiv_2501_09381
