

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchao He, Mengda Wu, Yonghui Xia, Meirong
   Zhang, "A novel and application-oriented inverse nodal problem for Sturm-Liouville
   operators", arXiv:2505.19129, https://arxiv.org/abs/2505.19129. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.SturmLiouvilleNodal.NodeDerivative
public import PaperLib.MeasureTheory.Function.LpSmooth
public import Papers.arxiv_2505_19129.Basic

import PaperLib.Analysis.ODE.SturmLiouvilleNodal.WeakContinuity
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Existence of Optimal Potentials and Critical Nonlinear Schrödinger System

Section 2 (Sections 2.1 and 2.2) of Y. He, M. Wu, Y. Xia, and M. Zhang, *A novel and
application-oriented inverse nodal problem for Sturm-Liouville operators* (`arXiv:2505.19129`,
`INP20250626.tex`), formalized on `Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))`:

1. **Section 2.1 — Nodal Fréchet calculus on `[0, 1]` and existence of optimal potentials**:
   - Unit-interval specializations of strict Fréchet differentiability of `ODE.slDirichletNode` on
     `L^p([0, 1])` (`1 ≤ p ≤ ∞`), `C¹([0, 1])` regularity of `ODE.slNodeGradKernel`, nodal weight
     mass balance, and zero-mean kernel identity.
   - Existence of optimal nodal potentials `exists_isOptimalNodalPotential` and
     `exists_isOptimalNodalPotential_eq_dist` for `1 < p < ∞`, `1 ≤ i < m`, `T_* ∈ (0, 1)`, and
     any `q₀ ∈ L^p([0, 1])`, together with the inverse spectral analogue
     `exists_isOptimalSpectralPotential` for `1 ≤ m` and `λ_* ∈ ℝ`.
2. **Section 2.2 — Piecewise scaled eigenfunction `u_m`, Lagrange multiplier, and critical system**:
   - Explicit piecewise scaled eigenfunctions `scaledNodalEigenfunLeft`, `scaledNodalEigenfunRight`,
     `scaledNodalEigenfunDerivLeft`, `scaledNodalEigenfunDerivRight`, and `scaledNodalEigenfun`,
     with branch agreement at `T_*`, continuity on `[0, 1]`, endpoint/nodal vanishing,
     nonvanishing on both subintervals, and exact interior nodal zero counts `i - 1` on `(0, T_*)`
     and `m - 1 - i` on `(T_*, 1)`.
   - Uniqueness of the Lagrange multiplier `eq_of_ae_eq_mul_slNodeGradKernel` and derivation of the
     Euler–Lagrange equation, piecewise `φ_p` and inverted `q_hat - q₀` formulas, mass-balance
     identity `∫₀^{T_*} u_m² = ∫_{T_*}^1 u_m²`, minimal-distance `L^{2 p^*}` norm identities, and
     the coupled Carathéodory nonlinear Schrödinger ODEs on `[0, T_*]` and `[T_*, 1]`.
   - Classical `C²` half-wave upgrade `isDirichletHalfWaveOn_scaledNodalEigenfun_left` and
     `isDirichletHalfWaveOn_scaledNodalEigenfun_right` when `q₀ =ᵐ c₀`, producing
     `ODE.IsDirichletHalfWaveOn` witnesses on `[0, T_*]` (mode `i`, sign `ε`) and `[T_*, 1]` (mode
     `m - i`, sign `-ε`) for direct downstream half-wave quadrature analysis.
3. **Domain-authentic `[Nontrivial]` witness**: active non-vacuity witness on
   `Lp ℝ 2 (volume.restrict (Icc 0 1))` for `i = 1, m = 2, T_* = 1 / 4, q₀ = 0`, exhibiting an
   optimal potential `q_hat ≠ 0`, a nonzero Lagrange multiplier `c`, and its critical system.

## Main declarations

* `hasStrictFDerivAt_slDirichletNode_unit`, `contDiffOn_one_slNodeGradKernel_unit`,
  `intervalIntegral_slNodeWeightLeft_mul_sq_eq_right`,
  `intervalIntegral_slNodeGradKernel_unit_eq_zero`, `exists_isOptimalNodalPotential`,
  `exists_isOptimalNodalPotential_eq_dist`, `exists_isOptimalSpectralPotential`.
* `scaledNodalEigenfunLeft`, `scaledNodalEigenfunLeft_def`, `scaledNodalEigenfunLeft_apply`,
  `scaledNodalEigenfunRight`, `scaledNodalEigenfunRight_def`, `scaledNodalEigenfunRight_apply`,
  `scaledNodalEigenfunDerivLeft`, `scaledNodalEigenfunDerivLeft_def`,
  `scaledNodalEigenfunDerivLeft_apply`, `scaledNodalEigenfunDerivRight`,
  `scaledNodalEigenfunDerivRight_def`, `scaledNodalEigenfunDerivRight_apply`,
  `scaledNodalEigenfun`, `scaledNodalEigenfun_def`, `scaledNodalEigenfun_apply`,
  `scaledNodalEigenfun_of_le`, `scaledNodalEigenfun_of_gt`, `eqOn_scaledNodalEigenfun_left`,
  `eqOn_scaledNodalEigenfun_right`, `continuousOn_scaledNodalEigenfun`,
  `scaledNodalEigenfun_zero`, `scaledNodalEigenfun_node`, `scaledNodalEigenfun_one`,
  `not_eqOn_zero_scaledNodalEigenfun_left`, `not_eqOn_zero_scaledNodalEigenfun_right`,
  `finite_zeros_scaledNodalEigenfun_left`, `finite_zeros_scaledNodalEigenfun_right`,
  `ncard_zeros_scaledNodalEigenfun_left`, `ncard_zeros_scaledNodalEigenfun_right`.
* `eq_of_ae_eq_mul_slNodeGradKernel`, `ae_eq_piecewise_lpDualPower_of_ae_eq_mul_kernel`,
  `ae_eq_sub_of_ae_eq_mul_kernel`, `mul_lpDualPower_sq_eq`,
  `setIntegral_sq_scaledNodalEigenfun_eq`, `intervalIntegral_sq_scaledNodalEigenfun_eq`,
  `norm_sub_rpow_eq_intervalIntegral_scaledNodalEigenfun`,
  `optimalNodalDist_eq_intervalIntegral_rpow`, `optimalNodalDist_eq_lp_norm_rpow`,
  `isCaratheodorySLSolOn_scaledNodalEigenfun_left`,
  `isCaratheodorySLSolOn_scaledNodalEigenfun_right`,
  `isDirichletHalfWaveOn_scaledNodalEigenfun_left`,
  `isDirichletHalfWaveOn_scaledNodalEigenfun_right`,
  `exists_nodalLagrangeMultiplier_critical_system`,
  `exists_nontrivial_optimalNodal_critical_system_witness`.

## Source correspondence

Corresponds to `INP20250626.tex` (arXiv v2):
* Section 2.1, Lemma 2.1: `hasStrictFDerivAt_slDirichletNode_unit`,
  `contDiffOn_one_slNodeGradKernel_unit` (bridging `ODE.slNodeFDeriv`,
  `ODE.hasStrictFDerivAt_slDirichletNode_lp`, and `ODE.contDiffOn_one_slNodeGradKernel`),
  `intervalIntegral_slNodeWeightLeft_mul_sq_eq_right`,
  `intervalIntegral_slNodeGradKernel_unit_eq_zero` (bridging
  `ODE.setIntegral_slNodeWeightLeft_mul_sq_eq_right` and
  `ODE.intervalIntegral_slNodeGradKernel_eq_zero`).
* Section 2.1, Theorem 2.2: `exists_isOptimalNodalPotential`,
  `exists_isOptimalNodalPotential_eq_dist`, and spectral counterpart
  `exists_isOptimalSpectralPotential`.
* Section 2.2, Theorem 2.3 and Remark 2.4: `scaledNodalEigenfun`,
  `eq_of_ae_eq_mul_slNodeGradKernel`, `ae_eq_piecewise_lpDualPower_of_ae_eq_mul_kernel`,
  `ae_eq_sub_of_ae_eq_mul_kernel`, `intervalIntegral_sq_scaledNodalEigenfun_eq`,
  `optimalNodalDist_eq_intervalIntegral_rpow`, `optimalNodalDist_eq_lp_norm_rpow`,
  `isCaratheodorySLSolOn_scaledNodalEigenfun_left`,
  `isCaratheodorySLSolOn_scaledNodalEigenfun_right`,
  `isDirichletHalfWaveOn_scaledNodalEigenfun_left`,
  `isDirichletHalfWaveOn_scaledNodalEigenfun_right`,
  `exists_nodalLagrangeMultiplier_critical_system`.
-/

@[expose] public section

open Filter Function MeasureTheory ODE Set
open scoped ENNReal Topology

namespace Papers.«arxiv_2505_19129»

/-! ### 1. Nodal Fréchet Calculus on `[0, 1]` and Existence of Optimal Potentials -/

section Existence

/-- Unit-interval specialization of strict Fréchet differentiability of `ODE.slDirichletNode` on
`Lp ℝ p (volume.restrict (Icc 0 1))` (`1 ≤ p ≤ ∞`, `1 ≤ i < m`). -/
theorem hasStrictFDerivAt_slDirichletNode_unit (p : ℝ≥0∞) [Fact (1 ≤ p)] {i m : ℕ}
    (hi : 1 ≤ i) (him : i < m) (q : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))) :
    HasStrictFDerivAt
      (fun v : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1)) ↦ slDirichletNode v 0 1 i m)
      (slNodeFDeriv p 0 1 i m q) q :=
  hasStrictFDerivAt_slDirichletNode_lp p zero_lt_one hi him q

/-- Unit-interval `C¹([0, 1])` regularity of `ODE.slNodeGradKernel` for `q ∈ Lp` (`1 ≤ p`,
`1 ≤ i < m`). -/
theorem contDiffOn_one_slNodeGradKernel_unit {p : ℝ≥0∞} [Fact (1 ≤ p)] {i m : ℕ}
    (hi : 1 ≤ i) (him : i < m) (q : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))) :
    ContDiffOn ℝ 1 (slNodeGradKernel q 0 1 i m) (Icc (0 : ℝ) 1) :=
  contDiffOn_one_slNodeGradKernel zero_lt_one (lpIntegrableOn q) hi him

/-- Interval-integral nodal weight balance on `[0, 1]` (`1 ≤ i < m`, `q ∈ L¹([0, 1])`):
`∫ v in 0..T_{i,m}(q), a_{i,m}(q) * E_m(v; q)^2` equals
`∫ v in T_{i,m}(q)..1, b_{i,m}(q) * E_m(v; q)^2`. -/
theorem intervalIntegral_slNodeWeightLeft_mul_sq_eq_right {q : ℝ → ℝ} {i m : ℕ}
    (hq : IntegrableOn q (Icc (0 : ℝ) 1)) (hi : 1 ≤ i) (him : i < m) :
    ∫ v in (0 : ℝ)..(slDirichletNode q 0 1 i m),
        slNodeWeightLeft q 0 1 i m * slDirichletEigenfun q 0 1 m v ^ 2 =
      ∫ v in (slDirichletNode q 0 1 i m)..(1 : ℝ),
        slNodeWeightRight q 0 1 i m * slDirichletEigenfun q 0 1 m v ^ 2 := by
  have hT := slDirichletNode_mem_Ioo zero_lt_one hq hi him
  rw [intervalIntegral.integral_of_le hT.1.le, intervalIntegral.integral_of_le hT.2.le,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
  exact setIntegral_slNodeWeightLeft_mul_sq_eq_right q 0 1 i m

/-- Zero-mean identity `∫ v in 0..1, slNodeGradKernel q 0 1 i m v = 0` on `[0, 1]` (`1 ≤ p`,
`1 ≤ i < m`). -/
theorem intervalIntegral_slNodeGradKernel_unit_eq_zero {p : ℝ≥0∞} [Fact (1 ≤ p)] {i m : ℕ}
    (hi : 1 ≤ i) (him : i < m) (q : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))) :
    ∫ v in (0 : ℝ)..(1 : ℝ), slNodeGradKernel q 0 1 i m v = 0 :=
  intervalIntegral_slNodeGradKernel_eq_zero zero_lt_one (lpIntegrableOn q) hi him

/-- **Existence of an optimal nodal potential**: for `1 < p < ∞`, `1 ≤ i < m`, `T_* ∈ (0, 1)`, and
any target potential `q₀ ∈ Lp ℝ p (volume.restrict (Icc 0 1))`, there exists `q_hat` satisfying
`ODE.IsOptimalNodalPotential p i m T_star q₀ q_hat`. -/
theorem exists_isOptimalNodalPotential {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    {i m : ℕ} {T_star : ℝ} (hi : 1 ≤ i) (him : i < m) (hT : T_star ∈ Ioo (0 : ℝ) 1)
    (q₀ : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))) :
    ∃ q_hat : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1)),
      IsOptimalNodalPotential p i m T_star q₀ q_hat := by
  obtain ⟨q_hat, hmem, hmin⟩ :=
    exists_isMinOn_norm_sub_slDirichletNode_eq hp hp_top zero_lt_one hi him hT q₀
  exact ⟨q_hat, hmem, hmin⟩

/-- **Existence of an optimal nodal potential attaining `R_{T_*}`**: for `1 < p < ∞`, `1 ≤ i < m`,
`T_* ∈ (0, 1)`, and `q₀ ∈ Lp`, there exists `q_hat` with `slDirichletNode q_hat 0 1 i m = T_star`
and `‖q_hat - q₀‖ = optimalNodalDist p i m T_star q₀`. -/
theorem exists_isOptimalNodalPotential_eq_dist {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ ∞) {i m : ℕ} {T_star : ℝ} (hi : 1 ≤ i) (him : i < m)
    (hT : T_star ∈ Ioo (0 : ℝ) 1) (q₀ : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))) :
    ∃ q_hat : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1)),
      slDirichletNode q_hat 0 1 i m = T_star ∧
        ‖q_hat - q₀‖ = optimalNodalDist p i m T_star q₀ := by
  obtain ⟨q_hat, hopt⟩ := exists_isOptimalNodalPotential hp hp_top hi him hT q₀
  exact ⟨q_hat, hopt.node_eq, hopt.norm_sub_eq_optimalNodalDist⟩

/-- **Existence of an optimal spectral potential**: for `1 < p < ∞`, `1 ≤ m`, `lam_star : ℝ`, and
any target potential `q₀ ∈ Lp ℝ p (volume.restrict (Icc 0 1))`, there exists `q_hat` minimizing
`‖q - q₀‖` subject to `slDirichletEigenvalue q 0 1 m = lam_star`. -/
theorem exists_isOptimalSpectralPotential {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    {m : ℕ} (hm : 1 ≤ m) (lam_star : ℝ) (q₀ : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))) :
    ∃ q_hat : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1)),
      IsOptimalSpectralPotential p m lam_star q₀ q_hat := by
  obtain ⟨q_hat, hmem, hmin⟩ :=
    exists_isMinOn_norm_sub_slDirichletEigenvalue_eq hp hp_top zero_lt_one hm lam_star q₀
  exact ⟨q_hat, hmem, hmin⟩

end Existence

/-! ### 2. Piecewise Scaled Eigenfunction `u_m` and Nodal Structure -/

section ScaledNodalEigenfun

/-- Left-branch scaled eigenfunction
`√|‖q_hat - q₀‖ ^ (p.toReal - 1) * a_{i,m}(q_hat) * c| * E_m(x; q_hat)`. -/
noncomputable def scaledNodalEigenfunLeft (p : ℝ≥0∞) (i m : ℕ)
    (q₀ q_hat : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))) (c x : ℝ) : ℝ :=
  Real.sqrt |‖q_hat - q₀‖ ^ (p.toReal - 1) * slNodeWeightLeft q_hat 0 1 i m * c| *
    slDirichletEigenfun q_hat 0 1 m x

/-- Function-level unfolding of `ODE.scaledNodalEigenfunLeft`. -/
theorem scaledNodalEigenfunLeft_def (p : ℝ≥0∞) (i m : ℕ)
    (q₀ q_hat : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))) (c : ℝ) :
    scaledNodalEigenfunLeft p i m q₀ q_hat c = fun x ↦
      Real.sqrt |‖q_hat - q₀‖ ^ (p.toReal - 1) * slNodeWeightLeft q_hat 0 1 i m * c| *
        slDirichletEigenfun q_hat 0 1 m x := rfl

@[simp, grind =]
theorem scaledNodalEigenfunLeft_apply (p : ℝ≥0∞) (i m : ℕ)
    (q₀ q_hat : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))) (c x : ℝ) :
    scaledNodalEigenfunLeft p i m q₀ q_hat c x =
      Real.sqrt |‖q_hat - q₀‖ ^ (p.toReal - 1) * slNodeWeightLeft q_hat 0 1 i m * c| *
        slDirichletEigenfun q_hat 0 1 m x := rfl

/-- Right-branch scaled eigenfunction
`√|‖q_hat - q₀‖ ^ (p.toReal - 1) * b_{i,m}(q_hat) * c| * E_m(x; q_hat)`. -/
noncomputable def scaledNodalEigenfunRight (p : ℝ≥0∞) (i m : ℕ)
    (q₀ q_hat : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))) (c x : ℝ) : ℝ :=
  Real.sqrt |‖q_hat - q₀‖ ^ (p.toReal - 1) * slNodeWeightRight q_hat 0 1 i m * c| *
    slDirichletEigenfun q_hat 0 1 m x

/-- Function-level unfolding of `ODE.scaledNodalEigenfunRight`. -/
theorem scaledNodalEigenfunRight_def (p : ℝ≥0∞) (i m : ℕ)
    (q₀ q_hat : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))) (c : ℝ) :
    scaledNodalEigenfunRight p i m q₀ q_hat c = fun x ↦
      Real.sqrt |‖q_hat - q₀‖ ^ (p.toReal - 1) * slNodeWeightRight q_hat 0 1 i m * c| *
        slDirichletEigenfun q_hat 0 1 m x := rfl

@[simp, grind =]
theorem scaledNodalEigenfunRight_apply (p : ℝ≥0∞) (i m : ℕ)
    (q₀ q_hat : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))) (c x : ℝ) :
    scaledNodalEigenfunRight p i m q₀ q_hat c x =
      Real.sqrt |‖q_hat - q₀‖ ^ (p.toReal - 1) * slNodeWeightRight q_hat 0 1 i m * c| *
        slDirichletEigenfun q_hat 0 1 m x := rfl

/-- Left-branch scaled eigenfunction derivative
`√|‖q_hat - q₀‖ ^ (p.toReal - 1) * a_{i,m}(q_hat) * c| * E_m'(x; q_hat)`. -/
noncomputable def scaledNodalEigenfunDerivLeft (p : ℝ≥0∞) (i m : ℕ)
    (q₀ q_hat : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))) (c x : ℝ) : ℝ :=
  Real.sqrt |‖q_hat - q₀‖ ^ (p.toReal - 1) * slNodeWeightLeft q_hat 0 1 i m * c| *
    slDirichletEigenfunDeriv q_hat 0 1 m x

/-- Function-level unfolding of `ODE.scaledNodalEigenfunDerivLeft`. -/
theorem scaledNodalEigenfunDerivLeft_def (p : ℝ≥0∞) (i m : ℕ)
    (q₀ q_hat : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))) (c : ℝ) :
    scaledNodalEigenfunDerivLeft p i m q₀ q_hat c = fun x ↦
      Real.sqrt |‖q_hat - q₀‖ ^ (p.toReal - 1) * slNodeWeightLeft q_hat 0 1 i m * c| *
        slDirichletEigenfunDeriv q_hat 0 1 m x := rfl

@[simp, grind =]
theorem scaledNodalEigenfunDerivLeft_apply (p : ℝ≥0∞) (i m : ℕ)
    (q₀ q_hat : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))) (c x : ℝ) :
    scaledNodalEigenfunDerivLeft p i m q₀ q_hat c x =
      Real.sqrt |‖q_hat - q₀‖ ^ (p.toReal - 1) * slNodeWeightLeft q_hat 0 1 i m * c| *
        slDirichletEigenfunDeriv q_hat 0 1 m x := rfl

/-- Right-branch scaled eigenfunction derivative
`√|‖q_hat - q₀‖ ^ (p.toReal - 1) * b_{i,m}(q_hat) * c| * E_m'(x; q_hat)`. -/
noncomputable def scaledNodalEigenfunDerivRight (p : ℝ≥0∞) (i m : ℕ)
    (q₀ q_hat : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))) (c x : ℝ) : ℝ :=
  Real.sqrt |‖q_hat - q₀‖ ^ (p.toReal - 1) * slNodeWeightRight q_hat 0 1 i m * c| *
    slDirichletEigenfunDeriv q_hat 0 1 m x

/-- Function-level unfolding of `ODE.scaledNodalEigenfunDerivRight`. -/
theorem scaledNodalEigenfunDerivRight_def (p : ℝ≥0∞) (i m : ℕ)
    (q₀ q_hat : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))) (c : ℝ) :
    scaledNodalEigenfunDerivRight p i m q₀ q_hat c = fun x ↦
      Real.sqrt |‖q_hat - q₀‖ ^ (p.toReal - 1) * slNodeWeightRight q_hat 0 1 i m * c| *
        slDirichletEigenfunDeriv q_hat 0 1 m x := rfl

@[simp, grind =]
theorem scaledNodalEigenfunDerivRight_apply (p : ℝ≥0∞) (i m : ℕ)
    (q₀ q_hat : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))) (c x : ℝ) :
    scaledNodalEigenfunDerivRight p i m q₀ q_hat c x =
      Real.sqrt |‖q_hat - q₀‖ ^ (p.toReal - 1) * slNodeWeightRight q_hat 0 1 i m * c| *
        slDirichletEigenfunDeriv q_hat 0 1 m x := rfl

/-- Piecewise scaled eigenfunction `u_m(x)` equal to `ODE.scaledNodalEigenfunLeft` on
`x ≤ T_{i,m}(q_hat)` and `ODE.scaledNodalEigenfunRight` on `T_{i,m}(q_hat) < x`. -/
noncomputable def scaledNodalEigenfun (p : ℝ≥0∞) (i m : ℕ)
    (q₀ q_hat : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))) (c x : ℝ) : ℝ :=
  if x ≤ slDirichletNode q_hat 0 1 i m then
    scaledNodalEigenfunLeft p i m q₀ q_hat c x
  else
    scaledNodalEigenfunRight p i m q₀ q_hat c x

/-- Function-level unfolding of `ODE.scaledNodalEigenfun`. -/
theorem scaledNodalEigenfun_def (p : ℝ≥0∞) (i m : ℕ)
    (q₀ q_hat : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))) (c : ℝ) :
    scaledNodalEigenfun p i m q₀ q_hat c = fun x ↦
      if x ≤ slDirichletNode q_hat 0 1 i m then
        scaledNodalEigenfunLeft p i m q₀ q_hat c x
      else
        scaledNodalEigenfunRight p i m q₀ q_hat c x := rfl

@[simp, grind =]
theorem scaledNodalEigenfun_apply (p : ℝ≥0∞) (i m : ℕ)
    (q₀ q_hat : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))) (c x : ℝ) :
    scaledNodalEigenfun p i m q₀ q_hat c x =
      if x ≤ slDirichletNode q_hat 0 1 i m then
        scaledNodalEigenfunLeft p i m q₀ q_hat c x
      else
        scaledNodalEigenfunRight p i m q₀ q_hat c x := rfl

/-- Left-branch evaluation of `ODE.scaledNodalEigenfun` for `x ≤ slDirichletNode q_hat 0 1 i m`. -/
theorem scaledNodalEigenfun_of_le {p : ℝ≥0∞} {i m : ℕ}
    {q₀ q_hat : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))} {c x : ℝ}
    (hx : x ≤ slDirichletNode q_hat 0 1 i m) :
    scaledNodalEigenfun p i m q₀ q_hat c x = scaledNodalEigenfunLeft p i m q₀ q_hat c x := by
  rw [scaledNodalEigenfun_apply, ite_eq_left_iff]
  exact fun h ↦ absurd hx h

/-- Right-branch evaluation of `ODE.scaledNodalEigenfun` for
`slDirichletNode q_hat 0 1 i m < x`. -/
theorem scaledNodalEigenfun_of_gt {p : ℝ≥0∞} {i m : ℕ}
    {q₀ q_hat : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))} {c x : ℝ}
    (hx : slDirichletNode q_hat 0 1 i m < x) :
    scaledNodalEigenfun p i m q₀ q_hat c x = scaledNodalEigenfunRight p i m q₀ q_hat c x := by
  rw [scaledNodalEigenfun_apply, ite_eq_right_iff]
  exact fun h ↦ absurd h hx.not_ge

/-- Left-endpoint vanishing `scaledNodalEigenfun p i m q₀ q_hat c 0 = 0`. -/
theorem scaledNodalEigenfun_zero (p : ℝ≥0∞) (i m : ℕ)
    (q₀ q_hat : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))) (c : ℝ) :
    scaledNodalEigenfun p i m q₀ q_hat c 0 = 0 := by
  rw [scaledNodalEigenfun_apply]
  split_ifs <;> simp

/-- Interior nodal vanishing `scaledNodalEigenfun p i m q₀ q_hat c (slDirichletNode q_hat 0 1 i m) =
0` (`1 ≤ p`, `1 ≤ i < m`). -/
theorem scaledNodalEigenfun_node {p : ℝ≥0∞} [Fact (1 ≤ p)] {i m : ℕ}
    (hi : 1 ≤ i) (him : i < m) (q₀ q_hat : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))) (c : ℝ) :
    scaledNodalEigenfun p i m q₀ q_hat c (slDirichletNode q_hat 0 1 i m) = 0 := by
  rw [scaledNodalEigenfun_of_le le_rfl, scaledNodalEigenfunLeft_apply,
    slDirichletEigenfun_slDirichletNode zero_lt_one (lpIntegrableOn q_hat) hi him, mul_zero]

/-- Right-endpoint vanishing `scaledNodalEigenfun p i m q₀ q_hat c 1 = 0` (`1 ≤ p`, `1 ≤ m`). -/
theorem scaledNodalEigenfun_one {p : ℝ≥0∞} [Fact (1 ≤ p)] {i m : ℕ} (hm : 1 ≤ m)
    (q₀ q_hat : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))) (c : ℝ) :
    scaledNodalEigenfun p i m q₀ q_hat c 1 = 0 := by
  rw [scaledNodalEigenfun_apply]
  split_ifs <;> simp [slDirichletEigenfun_right zero_lt_one (lpIntegrableOn q_hat) hm]

/-- Agreement of `ODE.scaledNodalEigenfun` with `ODE.scaledNodalEigenfunLeft` on
`Icc 0 (slDirichletNode q_hat 0 1 i m)`. -/
theorem eqOn_scaledNodalEigenfun_left (p : ℝ≥0∞) (i m : ℕ)
    (q₀ q_hat : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))) (c : ℝ) :
    EqOn (scaledNodalEigenfun p i m q₀ q_hat c) (scaledNodalEigenfunLeft p i m q₀ q_hat c)
      (Icc 0 (slDirichletNode q_hat 0 1 i m)) := fun _ hx ↦
  scaledNodalEigenfun_of_le hx.2

/-- Agreement of `ODE.scaledNodalEigenfun` with `ODE.scaledNodalEigenfunRight` on
`Icc (slDirichletNode q_hat 0 1 i m) 1` (`1 ≤ p`, `1 ≤ i < m`), including at the node where both
branches vanish. -/
theorem eqOn_scaledNodalEigenfun_right {p : ℝ≥0∞} [Fact (1 ≤ p)] {i m : ℕ}
    (hi : 1 ≤ i) (him : i < m) (q₀ q_hat : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))) (c : ℝ) :
    EqOn (scaledNodalEigenfun p i m q₀ q_hat c) (scaledNodalEigenfunRight p i m q₀ q_hat c)
      (Icc (slDirichletNode q_hat 0 1 i m) 1) := fun x hx ↦ by
  rcases hx.1.eq_or_lt with rfl | hgt
  · rw [scaledNodalEigenfun_node hi him, scaledNodalEigenfunRight_apply,
      slDirichletEigenfun_slDirichletNode zero_lt_one (lpIntegrableOn q_hat) hi him, mul_zero]
  · exact scaledNodalEigenfun_of_gt hgt

/-- Continuity of `ODE.scaledNodalEigenfun` on `Icc 0 1` (`1 ≤ p`, `1 ≤ i < m`). -/
theorem continuousOn_scaledNodalEigenfun {p : ℝ≥0∞} [Fact (1 ≤ p)] {i m : ℕ}
    (hi : 1 ≤ i) (him : i < m) (q₀ q_hat : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))) (c : ℝ) :
    ContinuousOn (scaledNodalEigenfun p i m q₀ q_hat c) (Icc (0 : ℝ) 1) := by
  have hT := slDirichletNode_mem_Ioo zero_lt_one (lpIntegrableOn q_hat) hi him
  have hφ := continuousOn_slDirichletEigenfun (m := m) zero_lt_one (lpIntegrableOn q_hat)
  rw [← Icc_union_Icc_eq_Icc hT.1.le hT.2.le,
    continuousOn_union_iff_of_isClosed isClosed_Icc isClosed_Icc]
  refine ⟨?_, ?_⟩
  · exact (continuousOn_const.mul (hφ.mono (Icc_subset_Icc_right hT.2.le))).congr
      (eqOn_scaledNodalEigenfun_left p i m q₀ q_hat c)
  · exact (continuousOn_const.mul (hφ.mono (Icc_subset_Icc_left hT.1.le))).congr
      (eqOn_scaledNodalEigenfun_right hi him q₀ q_hat c)

private lemma sqrt_left_coeff_pos {p : ℝ≥0∞} [Fact (1 ≤ p)] {i m : ℕ}
    {q₀ q_hat : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))} {c : ℝ}
    (hi : 1 ≤ i) (him : i < m) (hq_ne : q_hat ≠ q₀) (hc : c ≠ 0) :
    0 < Real.sqrt |‖q_hat - q₀‖ ^ (p.toReal - 1) * slNodeWeightLeft q_hat 0 1 i m * c| := by
  have hN : 0 < ‖q_hat - q₀‖ := norm_sub_pos_iff.mpr hq_ne
  have ha : 0 < slNodeWeightLeft q_hat 0 1 i m :=
    slNodeWeightLeft_pos zero_lt_one (lpIntegrableOn q_hat) hi him
  exact Real.sqrt_pos.mpr (abs_pos.mpr (mul_ne_zero (mul_ne_zero
    (Real.rpow_pos_of_pos hN _).ne' ha.ne') hc))

private lemma sqrt_right_coeff_pos {p : ℝ≥0∞} [Fact (1 ≤ p)] {i m : ℕ}
    {q₀ q_hat : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))} {c : ℝ}
    (hi : 1 ≤ i) (him : i < m) (hq_ne : q_hat ≠ q₀) (hc : c ≠ 0) :
    0 < Real.sqrt |‖q_hat - q₀‖ ^ (p.toReal - 1) * slNodeWeightRight q_hat 0 1 i m * c| := by
  have hN : 0 < ‖q_hat - q₀‖ := norm_sub_pos_iff.mpr hq_ne
  have hb : 0 < slNodeWeightRight q_hat 0 1 i m :=
    slNodeWeightRight_pos zero_lt_one (lpIntegrableOn q_hat) hi him
  exact Real.sqrt_pos.mpr (abs_pos.mpr (mul_ne_zero (mul_ne_zero
    (Real.rpow_pos_of_pos hN _).ne' hb.ne') hc))

/-- Nonvanishing of `ODE.scaledNodalEigenfun` on `Icc 0 (slDirichletNode q_hat 0 1 i m)` when
`q_hat ≠ q₀` and `c ≠ 0` (`1 ≤ p`, `1 ≤ i < m`). -/
theorem not_eqOn_zero_scaledNodalEigenfun_left {p : ℝ≥0∞} [Fact (1 ≤ p)] {i m : ℕ}
    {q₀ q_hat : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))} {c : ℝ}
    (hi : 1 ≤ i) (him : i < m) (hq_ne : q_hat ≠ q₀) (hc : c ≠ 0) :
    ¬ EqOn (scaledNodalEigenfun p i m q₀ q_hat c) 0 (Icc 0 (slDirichletNode q_hat 0 1 i m)) := by
  intro hzero
  have hsq_pos : 0 < ∫ x in Icc 0 (slDirichletNode q_hat 0 1 i m),
      slDirichletEigenfun q_hat 0 1 m x ^ 2 :=
    setIntegral_slDirichletEigenfun_sq_Icc_left_pos zero_lt_one (lpIntegrableOn q_hat) hi him
  have hcoeff_ne := (sqrt_left_coeff_pos hi him hq_ne hc).ne'
  have hzero_int : ∫ x in Icc 0 (slDirichletNode q_hat 0 1 i m),
      slDirichletEigenfun q_hat 0 1 m x ^ 2 = 0 := by
    have hfun : EqOn (fun x ↦ slDirichletEigenfun q_hat 0 1 m x ^ 2) 0
        (Icc 0 (slDirichletNode q_hat 0 1 i m)) := fun x hx ↦ by
      have hx0 := hzero hx
      rw [eqOn_scaledNodalEigenfun_left p i m q₀ q_hat c hx, scaledNodalEigenfunLeft_apply,
        Pi.zero_apply, mul_eq_zero] at hx0
      simp [hx0.resolve_left hcoeff_ne]
    rw [setIntegral_congr_fun measurableSet_Icc hfun]
    simp
  linarith

/-- Nonvanishing of `ODE.scaledNodalEigenfun` on `Icc (slDirichletNode q_hat 0 1 i m) 1` when
`q_hat ≠ q₀` and `c ≠ 0` (`1 ≤ p`, `1 ≤ i < m`). -/
theorem not_eqOn_zero_scaledNodalEigenfun_right {p : ℝ≥0∞} [Fact (1 ≤ p)] {i m : ℕ}
    {q₀ q_hat : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))} {c : ℝ}
    (hi : 1 ≤ i) (him : i < m) (hq_ne : q_hat ≠ q₀) (hc : c ≠ 0) :
    ¬ EqOn (scaledNodalEigenfun p i m q₀ q_hat c) 0 (Icc (slDirichletNode q_hat 0 1 i m) 1) := by
  intro hzero
  have hsq_pos : 0 < ∫ x in Icc (slDirichletNode q_hat 0 1 i m) 1,
      slDirichletEigenfun q_hat 0 1 m x ^ 2 :=
    setIntegral_slDirichletEigenfun_sq_Icc_right_pos zero_lt_one (lpIntegrableOn q_hat) hi him
  have hcoeff_ne := (sqrt_right_coeff_pos hi him hq_ne hc).ne'
  have hzero_int : ∫ x in Icc (slDirichletNode q_hat 0 1 i m) 1,
      slDirichletEigenfun q_hat 0 1 m x ^ 2 = 0 := by
    have hfun : EqOn (fun x ↦ slDirichletEigenfun q_hat 0 1 m x ^ 2) 0
        (Icc (slDirichletNode q_hat 0 1 i m) 1) := fun x hx ↦ by
      have hx0 := hzero hx
      rw [eqOn_scaledNodalEigenfun_right hi him q₀ q_hat c hx, scaledNodalEigenfunRight_apply,
        Pi.zero_apply, mul_eq_zero] at hx0
      simp [hx0.resolve_left hcoeff_ne]
    rw [setIntegral_congr_fun measurableSet_Icc hfun]
    simp
  linarith

private lemma setOf_zeros_scaledNodalEigenfun_left_eq {p : ℝ≥0∞} [Fact (1 ≤ p)] {i m : ℕ}
    {q₀ q_hat : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))} {c : ℝ}
    (hi : 1 ≤ i) (him : i < m) (hq_ne : q_hat ≠ q₀) (hc : c ≠ 0) :
    {x ∈ Ioo (0 : ℝ) (slDirichletNode q_hat 0 1 i m) |
        scaledNodalEigenfun p i m q₀ q_hat c x = 0} =
      {x ∈ Ioo (0 : ℝ) (slDirichletNode q_hat 0 1 i m) |
        slDirichletEigenfun q_hat 0 1 m x = 0} := by
  have hcoeff_ne := (sqrt_left_coeff_pos hi him hq_ne hc).ne'
  ext x
  simp only [Set.mem_ofPred_eq, and_congr_right_iff]
  intro hx
  rw [scaledNodalEigenfun_of_le hx.2.le, scaledNodalEigenfunLeft_apply, mul_eq_zero,
    or_iff_right hcoeff_ne]

private lemma setOf_zeros_scaledNodalEigenfun_right_eq {p : ℝ≥0∞} [Fact (1 ≤ p)] {i m : ℕ}
    {q₀ q_hat : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))} {c : ℝ}
    (hi : 1 ≤ i) (him : i < m) (hq_ne : q_hat ≠ q₀) (hc : c ≠ 0) :
    {x ∈ Ioo (slDirichletNode q_hat 0 1 i m) (1 : ℝ) |
        scaledNodalEigenfun p i m q₀ q_hat c x = 0} =
      {x ∈ Ioo (slDirichletNode q_hat 0 1 i m) (1 : ℝ) |
        slDirichletEigenfun q_hat 0 1 m x = 0} := by
  have hcoeff_ne := (sqrt_right_coeff_pos hi him hq_ne hc).ne'
  ext x
  simp only [Set.mem_ofPred_eq, and_congr_right_iff]
  intro hx
  rw [scaledNodalEigenfun_of_gt hx.1, scaledNodalEigenfunRight_apply, mul_eq_zero,
    or_iff_right hcoeff_ne]

/-- Finiteness of the interior zero set of `ODE.scaledNodalEigenfun` on
`(0, slDirichletNode q_hat 0 1 i m)` (`1 ≤ p`, `1 ≤ i < m`, `q_hat ≠ q₀`, `c ≠ 0`). -/
theorem finite_zeros_scaledNodalEigenfun_left {p : ℝ≥0∞} [Fact (1 ≤ p)] {i m : ℕ}
    {q₀ q_hat : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))} {c : ℝ}
    (hi : 1 ≤ i) (him : i < m) (hq_ne : q_hat ≠ q₀) (hc : c ≠ 0) :
    Set.Finite {x ∈ Ioo (0 : ℝ) (slDirichletNode q_hat 0 1 i m) |
      scaledNodalEigenfun p i m q₀ q_hat c x = 0} := by
  rw [setOf_zeros_scaledNodalEigenfun_left_eq hi him hq_ne hc]
  have hT := slDirichletNode_mem_Ioo zero_lt_one (lpIntegrableOn q_hat) hi him
  have hfin : Set.Finite {x ∈ Ioo (0 : ℝ) 1 | slDirichletEigenfun q_hat 0 1 m x = 0} := by
    rw [setOf_mem_Ioo_slDirichletEigenfun_eq_zero zero_lt_one (lpIntegrableOn q_hat) (by omega)]
    exact (Set.finite_Ico 1 m).image _
  exact hfin.subset fun x hx ↦ ⟨⟨hx.1.1, hx.1.2.trans hT.2⟩, hx.2⟩

/-- Finiteness of the interior zero set of `ODE.scaledNodalEigenfun` on
`(slDirichletNode q_hat 0 1 i m, 1)` (`1 ≤ p`, `1 ≤ i < m`, `q_hat ≠ q₀`, `c ≠ 0`). -/
theorem finite_zeros_scaledNodalEigenfun_right {p : ℝ≥0∞} [Fact (1 ≤ p)] {i m : ℕ}
    {q₀ q_hat : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))} {c : ℝ}
    (hi : 1 ≤ i) (him : i < m) (hq_ne : q_hat ≠ q₀) (hc : c ≠ 0) :
    Set.Finite {x ∈ Ioo (slDirichletNode q_hat 0 1 i m) (1 : ℝ) |
      scaledNodalEigenfun p i m q₀ q_hat c x = 0} := by
  rw [setOf_zeros_scaledNodalEigenfun_right_eq hi him hq_ne hc]
  have hT := slDirichletNode_mem_Ioo zero_lt_one (lpIntegrableOn q_hat) hi him
  have hfin : Set.Finite {x ∈ Ioo (0 : ℝ) 1 | slDirichletEigenfun q_hat 0 1 m x = 0} := by
    rw [setOf_mem_Ioo_slDirichletEigenfun_eq_zero zero_lt_one (lpIntegrableOn q_hat) (by omega)]
    exact (Set.finite_Ico 1 m).image _
  exact hfin.subset fun x hx ↦ ⟨⟨hT.1.trans hx.1.1, hx.1.2⟩, hx.2⟩

/-- Exact left-subinterval interior zero count `i - 1` of `ODE.scaledNodalEigenfun` on
`(0, slDirichletNode q_hat 0 1 i m)` (`1 ≤ p`, `1 ≤ i < m`, `q_hat ≠ q₀`, `c ≠ 0`). -/
theorem ncard_zeros_scaledNodalEigenfun_left {p : ℝ≥0∞} [Fact (1 ≤ p)] {i m : ℕ}
    {q₀ q_hat : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))} {c : ℝ}
    (hi : 1 ≤ i) (him : i < m) (hq_ne : q_hat ≠ q₀) (hc : c ≠ 0) :
    {x ∈ Ioo (0 : ℝ) (slDirichletNode q_hat 0 1 i m) |
      scaledNodalEigenfun p i m q₀ q_hat c x = 0}.ncard = i - 1 := by
  rw [setOf_zeros_scaledNodalEigenfun_left_eq hi him hq_ne hc]
  exact ncard_setOf_mem_Ioo_left_slDirichletEigenfun_eq_zero zero_lt_one
    (lpIntegrableOn q_hat) hi him

/-- Exact right-subinterval interior zero count `m - 1 - i` of `ODE.scaledNodalEigenfun` on
`(slDirichletNode q_hat 0 1 i m, 1)` (`1 ≤ p`, `1 ≤ i < m`, `q_hat ≠ q₀`, `c ≠ 0`). -/
theorem ncard_zeros_scaledNodalEigenfun_right {p : ℝ≥0∞} [Fact (1 ≤ p)] {i m : ℕ}
    {q₀ q_hat : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))} {c : ℝ}
    (hi : 1 ≤ i) (him : i < m) (hq_ne : q_hat ≠ q₀) (hc : c ≠ 0) :
    {x ∈ Ioo (slDirichletNode q_hat 0 1 i m) (1 : ℝ) |
      scaledNodalEigenfun p i m q₀ q_hat c x = 0}.ncard = m - 1 - i := by
  rw [setOf_zeros_scaledNodalEigenfun_right_eq hi him hq_ne hc]
  exact ncard_setOf_mem_Ioo_right_slDirichletEigenfun_eq_zero zero_lt_one
    (lpIntegrableOn q_hat) hi him

end ScaledNodalEigenfun

/-! ### 3. Lagrange Multiplier, Mass-Balance Identities, and Critical Schrödinger System -/

section CriticalSystem

private lemma lpDualPower_conj_eq_sign_mul_abs_rpow {r : ℝ} (hr : 1 < r) (ε a u : ℝ)
    (hε : ε = 1 ∨ ε = -1) (ha : 0 ≤ a) :
    Real.lpDualPower r.conjExponent (ε * (a * u ^ 2)) =
      ε * |(Real.sqrt a * u)| ^ (2 * r.conjExponent - 2) := by
  have hq : 1 < r.conjExponent := (Real.HolderConjugate.conjExponent hr).symm.lt
  have hε_eq : Real.lpDualPower r.conjExponent ε = ε := by
    rcases hε with rfl | rfl <;> simp
  have hau : a * u ^ 2 = |Real.sqrt a * u| ^ (2 : ℝ) := by
    rw [Real.rpow_two, sq_abs, mul_pow, Real.sq_sqrt ha]
  rw [Real.lpDualPower_mul, hε_eq, Real.lpDualPower_of_nonneg hq (mul_nonneg ha (sq_nonneg u)),
    hau, ← Real.rpow_mul (abs_nonneg _)]
  congr 2
  ring

/-- **Uniqueness of the nodal Lagrange multiplier**: because `ODE.slNodeFDeriv p 0 1 i m q_hat ≠ 0`
(`1 ≤ p`, `1 ≤ i < m`), any two scalars `c₁, c₂` whose multiples of `ODE.slNodeGradKernel` agree
almost everywhere on `[0, 1]` are equal. -/
theorem eq_of_ae_eq_mul_slNodeGradKernel {p : ℝ≥0∞} [Fact (1 ≤ p)] {i m : ℕ}
    (hi : 1 ≤ i) (him : i < m) (q_hat : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1)))
    {c₁ c₂ : ℝ} {g : ℝ → ℝ}
    (h₁ : g =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun x ↦ c₁ * slNodeGradKernel q_hat 0 1 i m x)
    (h₂ : g =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun x ↦ c₂ * slNodeGradKernel q_hat 0 1 i m x) :
    c₁ = c₂ := by
  have hne : slNodeFDeriv p 0 1 i m q_hat ≠ 0 :=
    slNodeFDeriv_ne_zero p zero_lt_one hi him q_hat
  have h12 : (fun x ↦ c₁ * slNodeGradKernel q_hat 0 1 i m x) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
      fun x ↦ c₂ * slNodeGradKernel q_hat 0 1 i m x := h₁.symm.trans h₂
  have hclm : c₁ • slNodeFDeriv p 0 1 i m q_hat = c₂ • slNodeFDeriv p 0 1 i m q_hat := by
    ext h
    simp only [smul_apply, smul_eq_mul, slNodeFDeriv_apply, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [h12] with x hx
    calc c₁ * (slNodeGradKernel q_hat 0 1 i m x * h x)
        = (c₁ * slNodeGradKernel q_hat 0 1 i m x) * h x := by ring
      _ = (c₂ * slNodeGradKernel q_hat 0 1 i m x) * h x := by rw [hx]
      _ = c₂ * (slNodeGradKernel q_hat 0 1 i m x * h x) := by ring
  have hsub : (c₁ - c₂) • slNodeFDeriv p 0 1 i m q_hat = 0 := by
    rw [sub_smul, hclm, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hne)

/-- Piecewise `Real.lpDualPower` formulation derived from the dual Euler–Lagrange relation
`‖q_hat - q₀‖ ^ (1 - p.toReal) * Real.lpDualPower p.toReal (q_hat - q₀)` equals
`c * K_{i,m}(·; q_hat)` almost everywhere on `[0, 1]`. -/
theorem ae_eq_piecewise_lpDualPower_of_ae_eq_mul_kernel {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {i m : ℕ} {q₀ q_hat : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))} {c : ℝ}
    (hq_ne : q_hat ≠ q₀)
    (hdual : (fun x ↦ ‖q_hat - q₀‖ ^ (1 - p.toReal) * Real.lpDualPower p.toReal (q_hat x - q₀ x))
      =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun x ↦ c * slNodeGradKernel q_hat 0 1 i m x) :
    (fun x ↦ Real.lpDualPower p.toReal (q_hat x - q₀ x)) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
      fun x ↦
        if x ≤ slDirichletNode q_hat 0 1 i m then
          (‖q_hat - q₀‖ ^ (p.toReal - 1) * slNodeWeightLeft q_hat 0 1 i m * c) *
            slDirichletEigenfun q_hat 0 1 m x ^ 2
        else
          -(‖q_hat - q₀‖ ^ (p.toReal - 1) * slNodeWeightRight q_hat 0 1 i m * c) *
            slDirichletEigenfun q_hat 0 1 m x ^ 2 := by
  have hN : 0 < ‖q_hat - q₀‖ := norm_sub_pos_iff.mpr hq_ne
  have hmul : ‖q_hat - q₀‖ ^ (p.toReal - 1) * ‖q_hat - q₀‖ ^ (1 - p.toReal) = 1 := by
    rw [← Real.rpow_add hN, sub_add_sub_cancel, sub_self, Real.rpow_zero]
  filter_upwards [hdual] with x hx
  have hiso : Real.lpDualPower p.toReal (q_hat x - q₀ x) =
      ‖q_hat - q₀‖ ^ (p.toReal - 1) * (c * slNodeGradKernel q_hat 0 1 i m x) := by
    calc Real.lpDualPower p.toReal (q_hat x - q₀ x)
        = (‖q_hat - q₀‖ ^ (p.toReal - 1) * ‖q_hat - q₀‖ ^ (1 - p.toReal)) *
            Real.lpDualPower p.toReal (q_hat x - q₀ x) := by rw [hmul, one_mul]
      _ = ‖q_hat - q₀‖ ^ (p.toReal - 1) *
            (‖q_hat - q₀‖ ^ (1 - p.toReal) * Real.lpDualPower p.toReal (q_hat x - q₀ x)) := by
          ring
      _ = ‖q_hat - q₀‖ ^ (p.toReal - 1) * (c * slNodeGradKernel q_hat 0 1 i m x) := by rw [hx]
  rw [hiso]
  split_ifs with hle
  · rw [slNodeGradKernel_of_le hle]; ring
  · rw [slNodeGradKernel_of_gt (lt_of_not_ge hle)]; ring

/-- Inverted potential representation: from the dual Euler–Lagrange relation with `1 < p < ∞`,
`1 ≤ i < m`, `q_hat ≠ q₀`, and `c ≠ 0`, `q_hat - q₀` equals `± ε * |u_m(x)| ^ (2 p^* - 2)` almost
everywhere on `[0, 1]`, where `ε = if 0 < c then 1 else -1`, `p^* = p.toReal.conjExponent`, and
`u_m = ODE.scaledNodalEigenfun p i m q₀ q_hat c`. -/
theorem ae_eq_sub_of_ae_eq_mul_kernel {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    {i m : ℕ} {q₀ q_hat : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))} {c : ℝ}
    (hi : 1 ≤ i) (him : i < m) (hq_ne : q_hat ≠ q₀) (hc : c ≠ 0)
    (hdual : (fun x ↦ ‖q_hat - q₀‖ ^ (1 - p.toReal) * Real.lpDualPower p.toReal (q_hat x - q₀ x))
      =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun x ↦ c * slNodeGradKernel q_hat 0 1 i m x) :
    let ε : ℝ := if 0 < c then 1 else -1
    let p_star : ℝ := p.toReal.conjExponent
    let u : ℝ → ℝ := scaledNodalEigenfun p i m q₀ q_hat c
    (fun x ↦ q_hat x - q₀ x) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
      fun x ↦
        if x ≤ slDirichletNode q_hat 0 1 i m then
          ε * |u x| ^ (2 * p_star - 2)
        else
          -ε * |u x| ^ (2 * p_star - 2) := by
  intro ε p_star u
  have hr1 : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp
  have hpq : p.toReal.HolderConjugate p_star := Real.HolderConjugate.conjExponent hr1
  have hN : 0 < ‖q_hat - q₀‖ := norm_sub_pos_iff.mpr hq_ne
  have ha_pos : 0 < slNodeWeightLeft q_hat 0 1 i m :=
    slNodeWeightLeft_pos zero_lt_one (lpIntegrableOn q_hat) hi him
  have hb_pos : 0 < slNodeWeightRight q_hat 0 1 i m :=
    slNodeWeightRight_pos zero_lt_one (lpIntegrableOn q_hat) hi him
  have hε_cases : ε = 1 ∨ ε = -1 := by
    dsimp [ε]; split_ifs <;> simp
  have hneg_ε_cases : -ε = 1 ∨ -ε = -1 := by
    rcases hε_cases with h | h <;> simp [h]
  have hpos_scale_l : 0 < ‖q_hat - q₀‖ ^ (p.toReal - 1) * slNodeWeightLeft q_hat 0 1 i m :=
    mul_pos (Real.rpow_pos_of_pos hN _) ha_pos
  have hpos_scale_r : 0 < ‖q_hat - q₀‖ ^ (p.toReal - 1) * slNodeWeightRight q_hat 0 1 i m :=
    mul_pos (Real.rpow_pos_of_pos hN _) hb_pos
  have hc_eq : c = ε * |c| := by
    dsimp [ε]
    rcases lt_or_gt_of_ne hc with hlt | hgt
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt.not_gt, abs_of_neg hlt]; ring
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hgt h, abs_of_pos hgt]; ring
  have hL_eq : ‖q_hat - q₀‖ ^ (p.toReal - 1) * slNodeWeightLeft q_hat 0 1 i m * c =
      ε * |‖q_hat - q₀‖ ^ (p.toReal - 1) * slNodeWeightLeft q_hat 0 1 i m * c| := by
    rw [abs_mul, abs_of_pos hpos_scale_l]
    conv_lhs => rw [hc_eq]
    ring
  have hR_eq : -(‖q_hat - q₀‖ ^ (p.toReal - 1) * slNodeWeightRight q_hat 0 1 i m * c) =
      (-ε) * |‖q_hat - q₀‖ ^ (p.toReal - 1) * slNodeWeightRight q_hat 0 1 i m * c| := by
    rw [abs_mul, abs_of_pos hpos_scale_r]
    conv_lhs => rw [hc_eq]
    ring
  filter_upwards [ae_eq_piecewise_lpDualPower_of_ae_eq_mul_kernel hq_ne hdual] with x hx
  have hinv := congrArg (Real.lpDualPower p_star) hx
  rw [Real.lpDualPower_comp_symm hpq] at hinv
  rw [hinv]
  split_ifs with hle
  · rw [hL_eq, mul_assoc, lpDualPower_conj_eq_sign_mul_abs_rpow hr1 ε _ _ hε_cases (abs_nonneg _),
      show u x = scaledNodalEigenfunLeft p i m q₀ q_hat c x from scaledNodalEigenfun_of_le hle,
      scaledNodalEigenfunLeft_apply]
  · rw [hR_eq, mul_assoc,
      lpDualPower_conj_eq_sign_mul_abs_rpow hr1 (-ε) _ _ hneg_ε_cases (abs_nonneg _),
      show u x = scaledNodalEigenfunRight p i m q₀ q_hat c x from
        scaledNodalEigenfun_of_gt (lt_of_not_ge hle),
      scaledNodalEigenfunRight_apply]

/-- Scalar identity `ε * Real.lpDualPower p_star (s ^ 2) = ε * |s| ^ (2 * p_star - 2)` for
`1 < p_star`. -/
theorem mul_lpDualPower_sq_eq {p_star : ℝ} (hp : 1 < p_star) (ε s : ℝ) :
    ε * Real.lpDualPower p_star (s ^ 2) = ε * |s| ^ (2 * p_star - 2) := by
  rw [Real.lpDualPower_of_nonneg hp (sq_nonneg s), ← sq_abs s, ← Real.rpow_two |s|,
    ← Real.rpow_mul (abs_nonneg s)]
  congr 2
  ring

/-- Set-integral mass balance for `ODE.scaledNodalEigenfun`: for `1 ≤ p` and `1 ≤ i < m`,
`∫ x in Icc 0 T_{i,m}(q_hat), u_m(x)^2 = ∫ x in Icc T_{i,m}(q_hat) 1, u_m(x)^2`. -/
theorem setIntegral_sq_scaledNodalEigenfun_eq {p : ℝ≥0∞} [Fact (1 ≤ p)] {i m : ℕ}
    (hi : 1 ≤ i) (him : i < m) (q₀ q_hat : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))) (c : ℝ) :
    ∫ x in Icc (0 : ℝ) (slDirichletNode q_hat 0 1 i m),
        scaledNodalEigenfun p i m q₀ q_hat c x ^ 2 =
      ∫ x in Icc (slDirichletNode q_hat 0 1 i m) (1 : ℝ),
        scaledNodalEigenfun p i m q₀ q_hat c x ^ 2 := by
  let A : ℝ := ‖q_hat - q₀‖ ^ (p.toReal - 1) * |c|
  have ha_pos : 0 < slNodeWeightLeft q_hat 0 1 i m :=
    slNodeWeightLeft_pos zero_lt_one (lpIntegrableOn q_hat) hi him
  have hb_pos : 0 < slNodeWeightRight q_hat 0 1 i m :=
    slNodeWeightRight_pos zero_lt_one (lpIntegrableOn q_hat) hi him
  have hL_abs : |‖q_hat - q₀‖ ^ (p.toReal - 1) * slNodeWeightLeft q_hat 0 1 i m * c| =
      A * slNodeWeightLeft q_hat 0 1 i m := by
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), abs_of_pos ha_pos]
    dsimp [A]; ring
  have hR_abs : |‖q_hat - q₀‖ ^ (p.toReal - 1) * slNodeWeightRight q_hat 0 1 i m * c| =
      A * slNodeWeightRight q_hat 0 1 i m := by
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), abs_of_pos hb_pos]
    dsimp [A]; ring
  have hL : (∫ x in Icc (0 : ℝ) (slDirichletNode q_hat 0 1 i m),
      scaledNodalEigenfun p i m q₀ q_hat c x ^ 2) =
      A * ∫ x in Icc (0 : ℝ) (slDirichletNode q_hat 0 1 i m),
        slNodeWeightLeft q_hat 0 1 i m * slDirichletEigenfun q_hat 0 1 m x ^ 2 := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
    rw [eqOn_scaledNodalEigenfun_left p i m q₀ q_hat c hx, scaledNodalEigenfunLeft_apply,
      mul_pow, Real.sq_sqrt (abs_nonneg _), hL_abs, mul_assoc]
  have hR : (∫ x in Icc (slDirichletNode q_hat 0 1 i m) (1 : ℝ),
      scaledNodalEigenfun p i m q₀ q_hat c x ^ 2) =
      A * ∫ x in Icc (slDirichletNode q_hat 0 1 i m) (1 : ℝ),
        slNodeWeightRight q_hat 0 1 i m * slDirichletEigenfun q_hat 0 1 m x ^ 2 := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
    rw [eqOn_scaledNodalEigenfun_right hi him q₀ q_hat c hx, scaledNodalEigenfunRight_apply,
      mul_pow, Real.sq_sqrt (abs_nonneg _), hR_abs, mul_assoc]
  rw [hL, hR, setIntegral_slNodeWeightLeft_mul_sq_eq_right]

/-- Interval-integral mass balance for `ODE.scaledNodalEigenfun`: for `1 ≤ p` and `1 ≤ i < m`,
`∫ x in 0..T_{i,m}(q_hat), u_m(x)^2 = ∫ x in T_{i,m}(q_hat)..1, u_m(x)^2`. -/
theorem intervalIntegral_sq_scaledNodalEigenfun_eq {p : ℝ≥0∞} [Fact (1 ≤ p)] {i m : ℕ}
    (hi : 1 ≤ i) (him : i < m) (q₀ q_hat : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))) (c : ℝ) :
    ∫ x in (0 : ℝ)..(slDirichletNode q_hat 0 1 i m),
        scaledNodalEigenfun p i m q₀ q_hat c x ^ 2 =
      ∫ x in (slDirichletNode q_hat 0 1 i m)..(1 : ℝ),
        scaledNodalEigenfun p i m q₀ q_hat c x ^ 2 := by
  have hT := slDirichletNode_mem_Ioo zero_lt_one (lpIntegrableOn q_hat) hi him
  rw [intervalIntegral.integral_of_le hT.1.le, intervalIntegral.integral_of_le hT.2.le,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
  exact setIntegral_sq_scaledNodalEigenfun_eq hi him q₀ q_hat c

/-- `L^p` norm power identity:
`‖q_hat - q₀‖ ^ p.toReal = ∫ x in 0..1, |u_m(x)| ^ (2 * p^*)` (`1 < p < ∞`, `1 ≤ i < m`). -/
theorem norm_sub_rpow_eq_intervalIntegral_scaledNodalEigenfun {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) {i m : ℕ}
    {q₀ q_hat : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))} {c : ℝ}
    (hi : 1 ≤ i) (him : i < m) (hq_ne : q_hat ≠ q₀) (hc : c ≠ 0)
    (hdual : (fun x ↦ ‖q_hat - q₀‖ ^ (1 - p.toReal) * Real.lpDualPower p.toReal (q_hat x - q₀ x))
      =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun x ↦ c * slNodeGradKernel q_hat 0 1 i m x) :
    ‖q_hat - q₀‖ ^ p.toReal =
      ∫ x in (0 : ℝ)..(1 : ℝ),
        |scaledNodalEigenfun p i m q₀ q_hat c x| ^ (2 * p.toReal.conjExponent) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hr1 : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp
  have hpq : p.toReal.HolderConjugate p.toReal.conjExponent :=
    Real.HolderConjugate.conjExponent hr1
  have hexp : (2 * p.toReal.conjExponent - 2) * p.toReal = 2 * p.toReal.conjExponent := by
    have hmul : (p.toReal.conjExponent - 1) * p.toReal = p.toReal.conjExponent :=
      hpq.symm.sub_one_mul_conj
    linarith
  have hε_abs : |(if (0 : ℝ) < c then (1 : ℝ) else -1)| = 1 := by split_ifs <;> norm_num
  rw [← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top (q_hat - q₀),
    intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub q_hat q₀,
    ae_eq_sub_of_ae_eq_mul_kernel hp hp_top hi him hq_ne hc hdual] with x hsub hinv
  rw [hsub, Pi.sub_apply, Real.norm_eq_abs, hinv]
  by_cases hle : x ≤ slDirichletNode q_hat 0 1 i m
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h, abs_mul, hε_abs, one_mul,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), ← Real.rpow_mul (abs_nonneg _), hexp]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hle, abs_mul, abs_neg, hε_abs, one_mul,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), ← Real.rpow_mul (abs_nonneg _), hexp]

/-- First minimal-distance integral representation:
`optimalNodalDist p i m T_star q₀ = (∫ x in 0..1, |u_m(x)| ^ (2 * p^*)) ^ (1 / p.toReal)`. -/
theorem optimalNodalDist_eq_intervalIntegral_rpow {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) {i m : ℕ} {T_star : ℝ}
    {q₀ q_hat : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))} {c : ℝ}
    (hi : 1 ≤ i) (him : i < m) (hopt : IsOptimalNodalPotential p i m T_star q₀ q_hat)
    (hq_ne : q_hat ≠ q₀) (hc : c ≠ 0)
    (hdual : (fun x ↦ ‖q_hat - q₀‖ ^ (1 - p.toReal) * Real.lpDualPower p.toReal (q_hat x - q₀ x))
      =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun x ↦ c * slNodeGradKernel q_hat 0 1 i m x) :
    optimalNodalDist p i m T_star q₀ =
      (∫ x in (0 : ℝ)..(1 : ℝ),
        |scaledNodalEigenfun p i m q₀ q_hat c x| ^ (2 * p.toReal.conjExponent)) ^
          (1 / p.toReal) := by
  have hr_pos : 0 < p.toReal := zero_lt_one.trans (by
    simpa using ENNReal.toReal_strict_mono hp_top hp)
  rw [← hopt.norm_sub_eq_optimalNodalDist,
    ← norm_sub_rpow_eq_intervalIntegral_scaledNodalEigenfun hp hp_top hi him hq_ne hc hdual,
    one_div, Real.rpow_rpow_inv (norm_nonneg _) hr_pos.ne']

/-- Second minimal-distance `L^{2 p^*}`-norm representation:
`optimalNodalDist p i m T_star q₀ = ((∫ x in 0..1, |u_m(x)| ^ (2 * p^*)) ^ (1 / (2 * p^*))) ^
(2 / (p.toReal - 1))`. -/
theorem optimalNodalDist_eq_lp_norm_rpow {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) {i m : ℕ} {T_star : ℝ}
    {q₀ q_hat : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))} {c : ℝ}
    (hi : 1 ≤ i) (him : i < m) (hopt : IsOptimalNodalPotential p i m T_star q₀ q_hat)
    (hq_ne : q_hat ≠ q₀) (hc : c ≠ 0)
    (hdual : (fun x ↦ ‖q_hat - q₀‖ ^ (1 - p.toReal) * Real.lpDualPower p.toReal (q_hat x - q₀ x))
      =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun x ↦ c * slNodeGradKernel q_hat 0 1 i m x) :
    optimalNodalDist p i m T_star q₀ =
      ((∫ x in (0 : ℝ)..(1 : ℝ),
        |scaledNodalEigenfun p i m q₀ q_hat c x| ^ (2 * p.toReal.conjExponent)) ^
          (1 / (2 * p.toReal.conjExponent))) ^ (2 / (p.toReal - 1)) := by
  have hr1 : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp
  have hpq : p.toReal.HolderConjugate p.toReal.conjExponent :=
    Real.HolderConjugate.conjExponent hr1
  have hint_nn : 0 ≤ ∫ x in (0 : ℝ)..(1 : ℝ),
      |scaledNodalEigenfun p i m q₀ q_hat c x| ^ (2 * p.toReal.conjExponent) := by
    rw [← norm_sub_rpow_eq_intervalIntegral_scaledNodalEigenfun hp hp_top hi him hq_ne hc hdual]
    exact Real.rpow_nonneg (norm_nonneg _) _
  rw [optimalNodalDist_eq_intervalIntegral_rpow hp hp_top hi him hopt hq_ne hc hdual,
    ← Real.rpow_mul hint_nn]
  congr 1
  have hr_pos : 0 < p.toReal := zero_lt_one.trans hr1
  have hsub_pos : 0 < p.toReal - 1 := sub_pos.mpr hr1
  have hq_eq : p.toReal.conjExponent = p.toReal / (p.toReal - 1) := hpq.conjExponent_eq.symm ▸ rfl
  rw [hq_eq]
  field_simp [hr_pos.ne', hsub_pos.ne']

/-- Left-subinterval Carathéodory nonlinear Schrödinger ODE on `[0, slDirichletNode q_hat 0 1 i m]`
with potential `q₀(x) + ε * |u_m(x)| ^ (2 p^* - 2)` and eigenvalue `λ_m(q_hat)`. -/
theorem isCaratheodorySLSolOn_scaledNodalEigenfun_left {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) {i m : ℕ}
    {q₀ q_hat : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))} {c : ℝ}
    (hi : 1 ≤ i) (him : i < m) (hq_ne : q_hat ≠ q₀) (hc : c ≠ 0)
    (hdual : (fun x ↦ ‖q_hat - q₀‖ ^ (1 - p.toReal) * Real.lpDualPower p.toReal (q_hat x - q₀ x))
      =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun x ↦ c * slNodeGradKernel q_hat 0 1 i m x) :
    let ε : ℝ := if 0 < c then 1 else -1
    let p_star : ℝ := p.toReal.conjExponent
    let u : ℝ → ℝ := scaledNodalEigenfun p i m q₀ q_hat c
    let uL' : ℝ → ℝ := scaledNodalEigenfunDerivLeft p i m q₀ q_hat c
    IsCaratheodorySLSolOn (fun x ↦ q₀ x + ε * |u x| ^ (2 * p_star - 2))
      (slDirichletEigenvalue q_hat 0 1 m) 0 (slDirichletNode q_hat 0 1 i m) u uL' := by
  intro ε p_star u uL'
  let T := slDirichletNode q_hat 0 1 i m
  have hT := slDirichletNode_mem_Ioo zero_lt_one (lpIntegrableOn q_hat) hi him
  have hsub_Icc : Icc (0 : ℝ) T ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hT.2.le
  have hsol_base := ((isCaratheodorySLSolOn_slDirichletEigenfun (m := m) zero_lt_one
    (lpIntegrableOn q_hat)).const_mul
    (Real.sqrt |‖q_hat - q₀‖ ^ (p.toReal - 1) * slNodeWeightLeft q_hat 0 1 i m * c|)).mono_Icc
    le_rfl hT.1.le hT.2.le
  have hae_q : (q_hat : ℝ → ℝ) =ᵐ[volume.restrict (Icc (0 : ℝ) T)]
      fun x ↦ q₀ x + ε * |u x| ^ (2 * p_star - 2) := by
    have hae_sub := ae_restrict_of_ae_restrict_of_subset hsub_Icc
      (ae_eq_sub_of_ae_eq_mul_kernel hp hp_top hi him hq_ne hc hdual)
    filter_upwards [hae_sub, ae_restrict_mem measurableSet_Icc] with x hx hxT
    have hxT' : x ≤ slDirichletNode q_hat 0 1 i m := hxT.2
    have hinv : q_hat x - q₀ x = ε * |u x| ^ (2 * p_star - 2) := by
      simpa only [ε, p_star, u, hxT', ↓reduceIte] using hx
    linarith
  exact hsol_base.congr hae_q (eqOn_scaledNodalEigenfun_left p i m q₀ q_hat c).symm
    (fun _ _ ↦ rfl)

/-- Right-subinterval Carathéodory nonlinear Schrödinger ODE on `[slDirichletNode q_hat 0 1 i m, 1]`
with potential `q₀(x) - ε * |u_m(x)| ^ (2 p^* - 2)` and eigenvalue `λ_m(q_hat)`. -/
theorem isCaratheodorySLSolOn_scaledNodalEigenfun_right {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) {i m : ℕ}
    {q₀ q_hat : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))} {c : ℝ}
    (hi : 1 ≤ i) (him : i < m) (hq_ne : q_hat ≠ q₀) (hc : c ≠ 0)
    (hdual : (fun x ↦ ‖q_hat - q₀‖ ^ (1 - p.toReal) * Real.lpDualPower p.toReal (q_hat x - q₀ x))
      =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun x ↦ c * slNodeGradKernel q_hat 0 1 i m x) :
    let ε : ℝ := if 0 < c then 1 else -1
    let p_star : ℝ := p.toReal.conjExponent
    let u : ℝ → ℝ := scaledNodalEigenfun p i m q₀ q_hat c
    let uR' : ℝ → ℝ := scaledNodalEigenfunDerivRight p i m q₀ q_hat c
    IsCaratheodorySLSolOn (fun x ↦ q₀ x - ε * |u x| ^ (2 * p_star - 2))
      (slDirichletEigenvalue q_hat 0 1 m) (slDirichletNode q_hat 0 1 i m) 1 u uR' := by
  intro ε p_star u uR'
  let T := slDirichletNode q_hat 0 1 i m
  have hT := slDirichletNode_mem_Ioo zero_lt_one (lpIntegrableOn q_hat) hi him
  have hsub_Icc : Icc T (1 : ℝ) ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left hT.1.le
  have hsol_base := ((isCaratheodorySLSolOn_slDirichletEigenfun (m := m) zero_lt_one
    (lpIntegrableOn q_hat)).const_mul
    (Real.sqrt |‖q_hat - q₀‖ ^ (p.toReal - 1) * slNodeWeightRight q_hat 0 1 i m * c|)).mono_Icc
    hT.1.le hT.2.le le_rfl
  have hae_q : (q_hat : ℝ → ℝ) =ᵐ[volume.restrict (Icc T (1 : ℝ))]
      fun x ↦ q₀ x - ε * |u x| ^ (2 * p_star - 2) := by
    have hae_sub := ae_restrict_of_ae_restrict_of_subset hsub_Icc
      (ae_eq_sub_of_ae_eq_mul_kernel hp hp_top hi him hq_ne hc hdual)
    have hne_T : ∀ᵐ x ∂volume.restrict (Icc T (1 : ℝ)), x ≠ T := by
      rw [ae_restrict_iff' measurableSet_Icc]
      have hne : ∀ᵐ x : ℝ, x ≠ T := by simp [ae_iff, measure_singleton]
      filter_upwards [hne] with x hx _ using hx
    filter_upwards [hae_sub, ae_restrict_mem measurableSet_Icc, hne_T] with x hx hxT hne
    have hgt : slDirichletNode q_hat 0 1 i m < x := lt_of_le_of_ne hxT.1 hne.symm
    have hinv : q_hat x - q₀ x = -ε * |u x| ^ (2 * p_star - 2) := by
      simpa only [ε, p_star, u, not_le.mpr hgt, ↓reduceIte] using hx
    linarith
  exact hsol_base.congr hae_q (eqOn_scaledNodalEigenfun_right hi him q₀ q_hat c).symm
    (fun _ _ ↦ rfl)

private lemma isDirichletHalfWaveOn_of_isCaratheodorySLSolOn_power
    {lam c₀ ε p_star a b : ℝ} {k : ℕ} {u u' : ℝ → ℝ}
    (hab : a < b) (hk : 1 ≤ k) (hp_star : 1 < p_star)
    (hsol : IsCaratheodorySLSolOn (fun x ↦ c₀ + ε * |u x| ^ (2 * p_star - 2)) lam a b u u')
    (hua : u a = 0) (hub : u b = 0) (hne : ¬ EqOn u 0 (Icc a b))
    (hfin : Set.Finite {x ∈ Ioo a b | u x = 0})
    (hcard : {x ∈ Ioo a b | u x = 0}.ncard = k - 1) :
    IsDirichletHalfWaveOn (lam - c₀) ε (2 * p_star - 1) a b k u := by
  have hexp_nn : 0 ≤ 2 * p_star - 2 := by linarith
  have hq_cont : ContinuousOn (fun x ↦ c₀ + ε * |u x| ^ (2 * p_star - 2)) (Icc a b) :=
    continuousOn_const.add (continuousOn_const.mul
      (hsol.continuousOn_left.abs.rpow_const fun _ _ ↦ Or.inr hexp_nn))
  obtain ⟨hc2, hd1, hd2⟩ := (isCaratheodorySLSolOn_iff_contDiffOn_two hab hq_cont).mp hsol
  refine ⟨hab, hk, hc2, fun x hx ↦ ?_, hua, hub, hne, hfin, hcard⟩
  have hnhds : Icc a b ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
  have hev_u' : deriv u =ᶠ[𝓝 x] u' := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2), hd1 y (Ioo_subset_Icc_self hy)]
  rw [hev_u'.deriv_eq, ← derivWithin_of_mem_nhds hnhds, hd2 x (Ioo_subset_Icc_self hx),
    planarForceQ_apply, signedPow_apply, show (2 * p_star - 1) - 1 = 2 * p_star - 2 by ring]
  ring

/-- **Classical `C²` half-wave upgrade on `[0, T_{i,m}(q_hat)]`** when `q₀ =ᵐ c₀`:
`u_m` satisfies `ODE.IsDirichletHalfWaveOn (λ_m(q_hat) - c₀) ε (2 p^* - 1) 0 T_{i,m}(q_hat) i`. -/
theorem isDirichletHalfWaveOn_scaledNodalEigenfun_left {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) {i m : ℕ} {c₀ : ℝ}
    {q₀ q_hat : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))} {c : ℝ}
    (hi : 1 ≤ i) (him : i < m) (hq_ne : q_hat ≠ q₀) (hc : c ≠ 0)
    (hq₀ : q₀ =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun _ ↦ c₀)
    (hdual : (fun x ↦ ‖q_hat - q₀‖ ^ (1 - p.toReal) * Real.lpDualPower p.toReal (q_hat x - q₀ x))
      =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun x ↦ c * slNodeGradKernel q_hat 0 1 i m x) :
    let ε : ℝ := if 0 < c then 1 else -1
    let p_star : ℝ := p.toReal.conjExponent
    IsDirichletHalfWaveOn (slDirichletEigenvalue q_hat 0 1 m - c₀) ε (2 * p_star - 1) 0
      (slDirichletNode q_hat 0 1 i m) i (scaledNodalEigenfun p i m q₀ q_hat c) := by
  intro ε p_star
  have hr1 : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp
  have hp_star : 1 < p_star := (Real.HolderConjugate.conjExponent hr1).symm.lt
  have hT := slDirichletNode_mem_Ioo zero_lt_one (lpIntegrableOn q_hat) hi him
  have hsol_orig := isCaratheodorySLSolOn_scaledNodalEigenfun_left hp hp_top hi him hq_ne hc hdual
  have hae_pot :
      (fun x ↦ q₀ x + ε * |scaledNodalEigenfun p i m q₀ q_hat c x| ^ (2 * p_star - 2))
        =ᵐ[volume.restrict (Icc (0 : ℝ) (slDirichletNode q_hat 0 1 i m))]
      fun x ↦ c₀ + ε * |scaledNodalEigenfun p i m q₀ q_hat c x| ^ (2 * p_star - 2) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hT.2.le) hq₀]
      with x hx
    rw [hx]
  exact isDirichletHalfWaveOn_of_isCaratheodorySLSolOn_power hT.1 hi hp_star
    (hsol_orig.congr hae_pot (fun _ _ ↦ rfl) (fun _ _ ↦ rfl))
    (scaledNodalEigenfun_zero p i m q₀ q_hat c)
    (scaledNodalEigenfun_node hi him q₀ q_hat c)
    (not_eqOn_zero_scaledNodalEigenfun_left hi him hq_ne hc)
    (finite_zeros_scaledNodalEigenfun_left hi him hq_ne hc)
    (ncard_zeros_scaledNodalEigenfun_left hi him hq_ne hc)

/-- **Classical `C²` half-wave upgrade on `[T_{i,m}(q_hat), 1]`** when `q₀ =ᵐ c₀`:
`u_m` satisfies `ODE.IsDirichletHalfWaveOn (λ_m(q_hat) - c₀) (-ε) (2 p^* - 1) T_{i,m}(q_hat) 1
(m - i)`. -/
theorem isDirichletHalfWaveOn_scaledNodalEigenfun_right {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) {i m : ℕ} {c₀ : ℝ}
    {q₀ q_hat : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))} {c : ℝ}
    (hi : 1 ≤ i) (him : i < m) (hq_ne : q_hat ≠ q₀) (hc : c ≠ 0)
    (hq₀ : q₀ =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun _ ↦ c₀)
    (hdual : (fun x ↦ ‖q_hat - q₀‖ ^ (1 - p.toReal) * Real.lpDualPower p.toReal (q_hat x - q₀ x))
      =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun x ↦ c * slNodeGradKernel q_hat 0 1 i m x) :
    let ε : ℝ := if 0 < c then 1 else -1
    let p_star : ℝ := p.toReal.conjExponent
    IsDirichletHalfWaveOn (slDirichletEigenvalue q_hat 0 1 m - c₀) (-ε) (2 * p_star - 1)
      (slDirichletNode q_hat 0 1 i m) 1 (m - i) (scaledNodalEigenfun p i m q₀ q_hat c) := by
  intro ε p_star
  have hr1 : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp
  have hp_star : 1 < p_star := (Real.HolderConjugate.conjExponent hr1).symm.lt
  have hT := slDirichletNode_mem_Ioo zero_lt_one (lpIntegrableOn q_hat) hi him
  have hsol_orig := isCaratheodorySLSolOn_scaledNodalEigenfun_right hp hp_top hi him hq_ne hc hdual
  have hae_pot :
      (fun x ↦ q₀ x - ε * |scaledNodalEigenfun p i m q₀ q_hat c x| ^ (2 * p_star - 2))
        =ᵐ[volume.restrict (Icc (slDirichletNode q_hat 0 1 i m) (1 : ℝ))]
      fun x ↦ c₀ + (-ε) * |scaledNodalEigenfun p i m q₀ q_hat c x| ^ (2 * p_star - 2) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_left hT.1.le) hq₀]
      with x hx
    rw [hx]; ring
  exact isDirichletHalfWaveOn_of_isCaratheodorySLSolOn_power hT.2 (by omega) hp_star
    (hsol_orig.congr hae_pot (fun _ _ ↦ rfl) (fun _ _ ↦ rfl))
    (scaledNodalEigenfun_node hi him q₀ q_hat c)
    (scaledNodalEigenfun_one (by omega) q₀ q_hat c)
    (not_eqOn_zero_scaledNodalEigenfun_right hi him hq_ne hc)
    (finite_zeros_scaledNodalEigenfun_right hi him hq_ne hc)
    (by rw [ncard_zeros_scaledNodalEigenfun_right hi him hq_ne hc]; omega)

/-- **Lagrange multiplier and critical nonlinear Schrödinger system**: for `1 < p < ∞`,
`1 ≤ i < m`, an optimal nodal potential `q_hat` for `(p, i, m, T_star, q₀)`, and
`slDirichletNode q₀ 0 1 i m ≠ T_star`, there exists a nonzero Lagrange multiplier `c ≠ 0` such that
the piecewise scaled eigenfunction `u = ODE.scaledNodalEigenfun p i m q₀ q_hat c` satisfies the
dual Euler–Lagrange equation, piecewise `Real.lpDualPower` and inverted `q_hat - q₀` formulas,
subinterval `L²` mass balance, minimal-distance `L^{2 p^*}` norm identities, Carathéodory
nonlinear Schrödinger ODEs on `[0, T_star]` and `[T_star, 1]`, boundary and nodal vanishing, and
finite interior zero sets with exact counts `i - 1` on `(0, T_star)` and `m - 1 - i` on
`(T_star, 1)`. -/
theorem exists_nodalLagrangeMultiplier_critical_system {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) {i m : ℕ} {T_star : ℝ}
    {q₀ q_hat : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))}
    (hi : 1 ≤ i) (him : i < m) (hopt : IsOptimalNodalPotential p i m T_star q₀ q_hat)
    (hne : slDirichletNode q₀ 0 1 i m ≠ T_star) :
    ∃ c : ℝ, c ≠ 0 ∧
      let ε : ℝ := if 0 < c then 1 else -1
      let p_star : ℝ := p.toReal.conjExponent
      let u : ℝ → ℝ := scaledNodalEigenfun p i m q₀ q_hat c
      let uL' : ℝ → ℝ := scaledNodalEigenfunDerivLeft p i m q₀ q_hat c
      let uR' : ℝ → ℝ := scaledNodalEigenfunDerivRight p i m q₀ q_hat c
      ((fun x ↦ ‖q_hat - q₀‖ ^ (1 - p.toReal) * Real.lpDualPower p.toReal (q_hat x - q₀ x))
        =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun x ↦ c * slNodeGradKernel q_hat 0 1 i m x) ∧
      ((fun x ↦ Real.lpDualPower p.toReal (q_hat x - q₀ x)) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
        fun x ↦
          if x ≤ T_star then
            (‖q_hat - q₀‖ ^ (p.toReal - 1) * slNodeWeightLeft q_hat 0 1 i m * c) *
              slDirichletEigenfun q_hat 0 1 m x ^ 2
          else
            -(‖q_hat - q₀‖ ^ (p.toReal - 1) * slNodeWeightRight q_hat 0 1 i m * c) *
              slDirichletEigenfun q_hat 0 1 m x ^ 2) ∧
      ((fun x ↦ q_hat x - q₀ x) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
        fun x ↦
          if x ≤ T_star then ε * |u x| ^ (2 * p_star - 2)
          else -ε * |u x| ^ (2 * p_star - 2)) ∧
      (∫ x in (0 : ℝ)..T_star, u x ^ 2 = ∫ x in T_star..(1 : ℝ), u x ^ 2) ∧
      (‖q_hat - q₀‖ ^ p.toReal = ∫ x in (0 : ℝ)..(1 : ℝ), |u x| ^ (2 * p_star)) ∧
      (optimalNodalDist p i m T_star q₀ =
        (∫ x in (0 : ℝ)..(1 : ℝ), |u x| ^ (2 * p_star)) ^ (1 / p.toReal)) ∧
      (optimalNodalDist p i m T_star q₀ =
        ((∫ x in (0 : ℝ)..(1 : ℝ), |u x| ^ (2 * p_star)) ^ (1 / (2 * p_star))) ^
          (2 / (p.toReal - 1))) ∧
      IsCaratheodorySLSolOn (fun x ↦ q₀ x + ε * |u x| ^ (2 * p_star - 2))
        (slDirichletEigenvalue q_hat 0 1 m) 0 T_star u uL' ∧
      IsCaratheodorySLSolOn (fun x ↦ q₀ x - ε * |u x| ^ (2 * p_star - 2))
        (slDirichletEigenvalue q_hat 0 1 m) T_star 1 u uR' ∧
      u 0 = 0 ∧ u T_star = 0 ∧ u 1 = 0 ∧
      Set.Finite {x ∈ Ioo (0 : ℝ) T_star | u x = 0} ∧
      {x ∈ Ioo (0 : ℝ) T_star | u x = 0}.ncard = i - 1 ∧
      Set.Finite {x ∈ Ioo T_star (1 : ℝ) | u x = 0} ∧
      {x ∈ Ioo T_star (1 : ℝ) | u x = 0}.ncard = m - 1 - i := by
  have hq_ne : q_hat ≠ q₀ := hopt.ne_of_node_ne hne
  have hT_eq : slDirichletNode q_hat 0 1 i m = T_star := hopt.node_eq
  let q := p.conjExponent
  have hconj : p.HolderConjugate q := ENNReal.HolderConjugate.conjExponent Fact.out
  have hq1 : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  have hK : MemLp (slNodeGradKernel q_hat 0 1 i m) q (volume.restrict (Icc (0 : ℝ) 1)) :=
    memLp_slNodeGradKernel (lpIntegrableOn q_hat) q
  have hF'_int : ∀ h : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1)),
      slNodeFDeriv p 0 1 i m q_hat h =
        ∫ x in Icc (0 : ℝ) 1, slNodeGradKernel q_hat 0 1 i m x * h x :=
    fun h ↦ slNodeFDeriv_apply p 0 1 i m q_hat h
  have hF' := hasStrictFDerivAt_slDirichletNode_unit p hi him q_hat
  have hF'_ne := slNodeFDeriv_ne_zero p zero_lt_one hi him q_hat
  have hmin : IsMinOn (fun v : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1)) ↦ ‖v - q₀‖)
      {v | slDirichletNode v 0 1 i m = slDirichletNode q_hat 0 1 i m} q_hat := by
    rw [hT_eq]
    exact hopt.isMinOn
  obtain ⟨c, hc_ne, -, hdual, -⟩ :=
    MeasureTheory.Lp.exists_multiplier_of_isMinOn_norm_sub (p := p) (q := q)
      hp hp_top hq_ne hK hF'_int hF' hF'_ne hmin
  refine ⟨c, hc_ne, hdual, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [hT_eq] using ae_eq_piecewise_lpDualPower_of_ae_eq_mul_kernel hq_ne hdual
  · simpa only [hT_eq] using ae_eq_sub_of_ae_eq_mul_kernel hp hp_top hi him hq_ne hc_ne hdual
  · simpa only [hT_eq] using intervalIntegral_sq_scaledNodalEigenfun_eq hi him q₀ q_hat c
  · exact norm_sub_rpow_eq_intervalIntegral_scaledNodalEigenfun hp hp_top hi him hq_ne hc_ne hdual
  · exact optimalNodalDist_eq_intervalIntegral_rpow hp hp_top hi him hopt hq_ne hc_ne hdual
  · exact optimalNodalDist_eq_lp_norm_rpow hp hp_top hi him hopt hq_ne hc_ne hdual
  · simpa only [hT_eq] using
      isCaratheodorySLSolOn_scaledNodalEigenfun_left hp hp_top hi him hq_ne hc_ne hdual
  · simpa only [hT_eq] using
      isCaratheodorySLSolOn_scaledNodalEigenfun_right hp hp_top hi him hq_ne hc_ne hdual
  · exact scaledNodalEigenfun_zero p i m q₀ q_hat c
  · simpa only [hT_eq] using scaledNodalEigenfun_node hi him q₀ q_hat c
  · exact scaledNodalEigenfun_one (by omega) q₀ q_hat c
  · simpa only [hT_eq] using finite_zeros_scaledNodalEigenfun_left hi him hq_ne hc_ne
  · simpa only [hT_eq] using ncard_zeros_scaledNodalEigenfun_left hi him hq_ne hc_ne
  · simpa only [hT_eq] using finite_zeros_scaledNodalEigenfun_right hi him hq_ne hc_ne
  · simpa only [hT_eq] using ncard_zeros_scaledNodalEigenfun_right hi him hq_ne hc_ne

end CriticalSystem

/-! ### 4. Active `[Nontrivial]` Optimal-Potential and Critical-System Witness -/

section Witness

/-- Active non-vacuity witness on the nontrivial Banach space
`Lp ℝ 2 (volume.restrict (Icc 0 1))`: for `i = 1, m = 2, T_* = 1 / 4, q₀ = 0`, there exist an
optimal nodal potential `q_hat ≠ 0` and a nonzero Lagrange multiplier `c ≠ 0` satisfying both
`ODE.IsDirichletHalfWaveOn` critical half-wave equations on `[0, 1 / 4]` and `[1 / 4, 1]`. -/
theorem exists_nontrivial_optimalNodal_critical_system_witness :
    ∃ (q_hat : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) (c : ℝ),
      Nontrivial (Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) ∧
      IsOptimalNodalPotential 2 1 2 (1 / 4) 0 q_hat ∧
      q_hat ≠ 0 ∧ c ≠ 0 ∧
      let ε : ℝ := if 0 < c then 1 else -1
      IsDirichletHalfWaveOn (slDirichletEigenvalue q_hat 0 1 2) ε 3 0 (1 / 4) 1
        (scaledNodalEigenfun 2 1 2 0 q_hat c) ∧
      IsDirichletHalfWaveOn (slDirichletEigenvalue q_hat 0 1 2) (-ε) 3 (1 / 4) 1 1
        (scaledNodalEigenfun 2 1 2 0 q_hat c) := by
  have hp : (1 : ℝ≥0∞) < 2 := by norm_num
  have hp_top : (2 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
  have hT : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  obtain ⟨q_hat, hopt⟩ :=
    exists_isOptimalNodalPotential (p := 2) hp hp_top le_rfl one_lt_two hT 0
  have hne : slDirichletNode (0 : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) 0 1 1 2 ≠ 1 / 4 := by
    rw [slDirichletNode_zero_lp 2 le_rfl one_lt_two]
    norm_num
  have hq_ne : q_hat ≠ 0 := hopt.ne_of_node_ne hne
  obtain ⟨c, hc_ne, hdual, -⟩ :=
    exists_nodalLagrangeMultiplier_critical_system hp hp_top le_rfl one_lt_two hopt hne
  have hq0_ae : ((0 : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) : ℝ → ℝ) =ᵐ[
      volume.restrict (Icc (0 : ℝ) 1)] fun _ ↦ (0 : ℝ) := Lp.coeFn_zero ℝ 2 _
  have hhwL := isDirichletHalfWaveOn_scaledNodalEigenfun_left hp hp_top le_rfl one_lt_two
    hq_ne hc_ne hq0_ae hdual
  have hhwR := isDirichletHalfWaveOn_scaledNodalEigenfun_right hp hp_top le_rfl one_lt_two
    hq_ne hc_ne hq0_ae hdual
  have hconj2 : (2 : ℝ≥0∞).toReal.conjExponent = 2 := by
    rw [ENNReal.toReal_ofNat]
    exact Real.HolderConjugate.two_two.conjExponent_eq
  have hq_val : 2 * (2 : ℝ≥0∞).toReal.conjExponent - 1 = 3 := by rw [hconj2]; norm_num
  have hsub21 : (2 : ℕ) - 1 = 1 := rfl
  dsimp only at hhwL hhwR
  rw [hopt.node_eq, sub_zero, hq_val] at hhwL hhwR
  rw [hsub21] at hhwR
  exact ⟨q_hat, c, MeasureTheory.Lp.nontrivial_lp_two_Icc_zero_one, hopt, hq_ne, hc_ne,
    hhwL, hhwR⟩

end Witness

end Papers.«arxiv_2505_19129»
