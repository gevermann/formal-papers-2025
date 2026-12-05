/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rishi Mishra, Smriti, Ganapathy
   Krishnamurthi, Balaji Srinivasan, Sundararajan Natarajan, "Eig-PIELM: A Mesh-Free Approach
   for Efficient Eigen-Analysis with Physics-Informed Extreme Learning Machines",
   arXiv:2508.15343 (v1), https://arxiv.org/abs/2508.15343, DOI:
   https://doi.org/10.1016/j.cma.2025.118674. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_15343.BeamBenchmarks

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Analytical Clamped and Cantilever Beam Benchmarks for Eig-PIELM

Analytical mode shapes, characteristic wavenumber equations, existence, uniqueness, strict
monotonicity, and spectral completeness of wavenumbers, $L^2$-orthogonality, and cantilever
boundary-nullspace Bernstein projections for Section 4.1 of `arXiv:2508.15343v1`.

## Main declarations

- **Fixed–fixed (clamped) beam**: `Papers.arxiv_2508_15343.sin_sub_sinh_ne_zero`,
  `Papers.arxiv_2508_15343.clampedMode`, `Papers.arxiv_2508_15343.clampedMode_def`,
  `Papers.arxiv_2508_15343.contDiff_clampedMode`,
  `Papers.arxiv_2508_15343.iteratedDeriv_four_clampedMode`,
  `Papers.arxiv_2508_15343.eulerBernoulliSpatialOp_clampedMode`,
  `Papers.arxiv_2508_15343.eulerBernoulliPDE_timeHarmonic_clampedMode`,
  `Papers.arxiv_2508_15343.isFixedFixedBC_clampedMode_iff`,
  `Papers.arxiv_2508_15343.isContinuousEigenpair_clampedMode`,
  `Papers.arxiv_2508_15343.integral_clampedMode_mul_eq_zero`,
  `Papers.arxiv_2508_15343.cos_mul_cosh_lt_one_of_mem_Ioc_pi`,
  `Papers.arxiv_2508_15343.existsUnique_clampedWavenumber_in_Ioo`,
  `Papers.arxiv_2508_15343.clampedWavenumber`, `Papers.arxiv_2508_15343.clampedWavenumber_def`,
  `Papers.arxiv_2508_15343.clampedWavenumber_spec`,
  `Papers.arxiv_2508_15343.clampedWavenumber_pos`,
  `Papers.arxiv_2508_15343.clampedWavenumber_unique`,
  `Papers.arxiv_2508_15343.strictMonoOn_clampedWavenumber`,
  `Papers.arxiv_2508_15343.clampedFreq`, `Papers.arxiv_2508_15343.clampedFreq_def`,
  `Papers.arxiv_2508_15343.existsUnique_clampedWavenumber_eq`.
- **Cantilever (fixed–free) beam**: `Papers.arxiv_2508_15343.sin_add_sinh_pos`,
  `Papers.arxiv_2508_15343.cantileverMode`, `Papers.arxiv_2508_15343.cantileverMode_def`,
  `Papers.arxiv_2508_15343.contDiff_cantileverMode`,
  `Papers.arxiv_2508_15343.iteratedDeriv_four_cantileverMode`,
  `Papers.arxiv_2508_15343.eulerBernoulliSpatialOp_cantileverMode`,
  `Papers.arxiv_2508_15343.eulerBernoulliPDE_timeHarmonic_cantileverMode`,
  `Papers.arxiv_2508_15343.isFixedFreeBC_cantileverMode_iff`,
  `Papers.arxiv_2508_15343.isContinuousEigenpair_cantileverMode`,
  `Papers.arxiv_2508_15343.integral_cantileverMode_mul_eq_zero`,
  `Papers.arxiv_2508_15343.existsUnique_cantileverWavenumber_in_Ioo`,
  `Papers.arxiv_2508_15343.cantileverWavenumber`,
  `Papers.arxiv_2508_15343.cantileverWavenumber_def`,
  `Papers.arxiv_2508_15343.cantileverWavenumber_spec`,
  `Papers.arxiv_2508_15343.cantileverWavenumber_pos`,
  `Papers.arxiv_2508_15343.cantileverWavenumber_unique`,
  `Papers.arxiv_2508_15343.strictMonoOn_cantileverWavenumber`,
  `Papers.arxiv_2508_15343.cantileverFreq`, `Papers.arxiv_2508_15343.cantileverFreq_def`,
  `Papers.arxiv_2508_15343.existsUnique_cantileverWavenumber_eq`,
  `Papers.arxiv_2508_15343.iteratedDeriv_three_eval_scaledBernsteinPoly_right`,
  `Papers.arxiv_2508_15343.cantilever_scaledBernstein_iff`,
  `Papers.arxiv_2508_15343.cantileverBernsteinNullMatrix`,
  `Papers.arxiv_2508_15343.cantileverBernsteinNullMatrix_def`,
  `Papers.arxiv_2508_15343.cantileverBernsteinNullMatrix_apply`,
  `Papers.arxiv_2508_15343.injective_cantileverBernsteinNullMatrix_mulVec`,
  `Papers.arxiv_2508_15343.exists_cantileverBernsteinNullMatrix_mulVec_iff`,
  `Papers.arxiv_2508_15343.isFixedFreeBC_cantileverBernsteinNullMatrix`,
  `Papers.arxiv_2508_15343.posDef_cantileverBernsteinReducedGram`.

## Source correspondence

- `\label{sec:fixed_fixed_transverse}` (lines 1060–1219):
  `Papers.arxiv_2508_15343.clampedMode`, `Papers.arxiv_2508_15343.clampedWavenumber`,
  `Papers.arxiv_2508_15343.clampedFreq`, `Papers.arxiv_2508_15343.cantileverMode`,
  `Papers.arxiv_2508_15343.cantileverWavenumber`, `Papers.arxiv_2508_15343.cantileverFreq`,
  `Papers.arxiv_2508_15343.cantileverBernsteinNullMatrix`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_15343

open Filter Polynomial Set
open scoped Matrix Real Topology

/-! ### 1. Fixed–Fixed (Clamped) Euler–Bernoulli Beam -/

section ClampedBeam

private lemma contDiff_iteratedDeriv_real {m k : ℕ} {n : WithTop ℕ∞} {f : ℝ → ℝ}
    (hf : ContDiff ℝ n f) (hmk : (m + k : WithTop ℕ∞) ≤ n) : ContDiff ℝ m (iteratedDeriv k f) :=
  contDiff_iff_contDiffAt.mpr fun x ↦ by
    rw [iteratedDeriv_eq_equiv_comp]
    exact ((ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k) ℝ).symm.contDiff.contDiffAt).comp x
      (hf.contDiffAt.iteratedFDeriv_right hmk)

/-- For `β ≠ 0`, `Real.sin β - Real.sinh β ≠ 0`. -/
theorem sin_sub_sinh_ne_zero {β : ℝ} (hβ : β ≠ 0) : Real.sin β - Real.sinh β ≠ 0 := by
  have hpos : ∀ t, 0 < t → Real.sin t < Real.sinh t := fun t ht ↦ by
    let f : ℝ → ℝ := fun s ↦ Real.sinh s - Real.sin s
    have hmono : StrictMonoOn f (Set.Ici 0) :=
      strictMonoOn_of_deriv_pos (convex_Ici 0)
        (Real.continuous_sinh.sub Real.continuous_sin).continuousOn fun s hs ↦ by
        rw [interior_Ici, Set.mem_Ioi] at hs
        have hd : deriv f s = Real.cosh s - Real.cos s := by
          change deriv (Real.sinh - Real.sin) s = _
          rw [deriv_sub Real.differentiableAt_sinh Real.differentiableAt_sin, Real.deriv_sinh,
            Real.deriv_sin]
        rw [hd, sub_pos]; exact (Real.cos_le_one s).trans_lt (Real.one_lt_cosh.mpr hs.ne')
    have h0 := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht.le) ht
    rw [show f 0 = 0 by simp [f]] at h0; exact sub_pos.mp h0
  rcases lt_trichotomy β 0 with hlt | rfl | hgt
  · have h := hpos (-β) (neg_pos.mpr hlt); rw [Real.sin_neg, Real.sinh_neg] at h; linarith
  · exact absurd rfl hβ
  · exact (sub_neg.mpr (hpos β hgt)).ne

private lemma beamCombo_contDiff (c L β : ℝ) (k : WithTop ℕ∞) :
    ContDiff ℝ k (fun x ↦ (Real.cos (β * x / L) - Real.cosh (β * x / L)) -
      c * (Real.sin (β * x / L) - Real.sinh (β * x / L))) := by
  have hlin : ContDiff ℝ k (fun x : ℝ ↦ (β / L) * x) := contDiff_const.mul contDiff_id
  rw [show (fun x ↦ (Real.cos (β * x / L) - Real.cosh (β * x / L)) -
      c * (Real.sin (β * x / L) - Real.sinh (β * x / L))) =
      fun x ↦ (Real.cos ((β / L) * x) - Real.cosh ((β / L) * x)) -
        c * (Real.sin ((β / L) * x) - Real.sinh ((β / L) * x)) by ext x; rw [mul_div_right_comm]]
  exact ((Real.contDiff_cos.comp hlin).sub (Real.contDiff_cosh.comp hlin)).sub
    (contDiff_const.mul ((Real.contDiff_sin.comp hlin).sub (Real.contDiff_sinh.comp hlin)))

private lemma beamCombo_derivs (c L β : ℝ) :
    let F : ℝ → ℝ := fun x ↦ (Real.cos (β * x / L) - Real.cosh (β * x / L)) -
      c * (Real.sin (β * x / L) - Real.sinh (β * x / L))
    (deriv F = fun x ↦ (β / L) * ((-Real.sin (β * x / L) - Real.sinh (β * x / L)) -
      c * (Real.cos (β * x / L) - Real.cosh (β * x / L)))) ∧
    (iteratedDeriv 2 F = fun x ↦ (β / L) ^ 2 * ((-Real.cos (β * x / L) - Real.cosh (β * x / L)) -
      c * (-Real.sin (β * x / L) - Real.sinh (β * x / L)))) ∧
    (iteratedDeriv 3 F = fun x ↦ (β / L) ^ 3 * ((Real.sin (β * x / L) - Real.sinh (β * x / L)) -
      c * (-Real.cos (β * x / L) - Real.cosh (β * x / L)))) ∧
    (iteratedDeriv 4 F = fun x ↦ (β / L) ^ 4 * F x) := by
  intro F; let α : ℝ := β / L
  have heq : F = fun x ↦ (Real.cos (α * x) - Real.cosh (α * x)) -
      c * (Real.sin (α * x) - Real.sinh (α * x)) := by
    ext x; dsimp only [F, α]; rw [mul_div_right_comm]
  have hcs : ∀ x, HasDerivAt (fun y : ℝ ↦ Real.cos (α * y)) (-Real.sin (α * x) * α) x :=
    fun x ↦ by simpa using ((hasDerivAt_id' x).const_mul α).cos
  have hsn : ∀ x, HasDerivAt (fun y : ℝ ↦ Real.sin (α * y)) (Real.cos (α * x) * α) x :=
    fun x ↦ by simpa using ((hasDerivAt_id' x).const_mul α).sin
  have hch : ∀ x, HasDerivAt (fun y : ℝ ↦ Real.cosh (α * y)) (Real.sinh (α * x) * α) x :=
    fun x ↦ by simpa using ((hasDerivAt_id' x).const_mul α).cosh
  have hsh : ∀ x, HasDerivAt (fun y : ℝ ↦ Real.sinh (α * y)) (Real.cosh (α * x) * α) x :=
    fun x ↦ by simpa using ((hasDerivAt_id' x).const_mul α).sinh
  have hncs : ∀ x, HasDerivAt (fun y : ℝ ↦ -Real.cos (α * y)) (-(-Real.sin (α * x) * α)) x :=
    fun x ↦ by simpa [Function.comp_def] using (hasDerivAt_neg (Real.cos (α * x))).comp x (hcs x)
  have hnsn : ∀ x, HasDerivAt (fun y : ℝ ↦ -Real.sin (α * y)) (-(Real.cos (α * x) * α)) x :=
    fun x ↦ by simpa [Function.comp_def] using (hasDerivAt_neg (Real.sin (α * x))).comp x (hsn x)
  have hd1 : deriv F = fun x ↦ α * ((-Real.sin (α * x) - Real.sinh (α * x)) -
      c * (Real.cos (α * x) - Real.cosh (α * x))) := by
    rw [heq]; ext x
    have h1 : HasDerivAt (fun y ↦ (Real.cos (α * y) - Real.cosh (α * y)) -
        c * (Real.sin (α * y) - Real.sinh (α * y))) _ x :=
      ((hcs x).sub (hch x)).sub (((hsn x).sub (hsh x)).const_mul c)
    rw [h1.deriv]; ring
  have hd2 : iteratedDeriv 2 F = fun x ↦ α ^ 2 * ((-Real.cos (α * x) - Real.cosh (α * x)) -
      c * (-Real.sin (α * x) - Real.sinh (α * x))) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hd1]; ext x
    have h1 : HasDerivAt (fun y ↦ α * ((-Real.sin (α * y) - Real.sinh (α * y)) -
        c * (Real.cos (α * y) - Real.cosh (α * y)))) _ x :=
      (((hnsn x).sub (hsh x)).sub (((hcs x).sub (hch x)).const_mul c)).const_mul α
    rw [h1.deriv]; ring
  have hd3 : iteratedDeriv 3 F = fun x ↦ α ^ 3 * ((Real.sin (α * x) - Real.sinh (α * x)) -
      c * (-Real.cos (α * x) - Real.cosh (α * x))) := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, hd2]; ext x
    have h1 : HasDerivAt (fun y ↦ α ^ 2 * ((-Real.cos (α * y) - Real.cosh (α * y)) -
        c * (-Real.sin (α * y) - Real.sinh (α * y)))) _ x :=
      (((hncs x).sub (hch x)).sub (((hnsn x).sub (hsh x)).const_mul c)).const_mul (α ^ 2)
    rw [h1.deriv]; ring
  have hd4 : iteratedDeriv 4 F = fun x ↦ α ^ 4 * F x := by
    rw [show (4 : ℕ) = 3 + 1 from rfl, iteratedDeriv_succ, hd3]; ext x
    have h1 : HasDerivAt (fun y ↦ α ^ 3 * ((Real.sin (α * y) - Real.sinh (α * y)) -
        c * (-Real.cos (α * y) - Real.cosh (α * y)))) _ x :=
      (((hsn x).sub (hsh x)).sub (((hncs x).sub (hch x)).const_mul c)).const_mul (α ^ 3)
    rw [h1.deriv, heq]; ring
  have harg : ∀ x : ℝ, α * x = β * x / L := fun x ↦ by dsimp [α]; rw [mul_div_right_comm]
  exact ⟨by rw [hd1]; ext x; simp only [harg]; ring, by rw [hd2]; ext x; simp only [harg]; rfl,
    by rw [hd3]; ext x; simp only [harg]; rfl, hd4⟩

private lemma exists_ne_zero_Ioo_of_iteratedDeriv_two_ne_zero {f : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hf : ContDiff ℝ 2 f) (hf2 : iteratedDeriv 2 f 0 ≠ 0) : ∃ x ∈ Set.Ioo 0 L, f x ≠ 0 := by
  by_contra hall; push Not at hall
  have h1 : ∀ x ∈ Set.Ioo 0 L, deriv f x = 0 := fun x hx ↦ by
    have h := Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) hall)
    simpa using h
  have h2 : ∀ x ∈ Set.Ioo 0 L, iteratedDeriv 2 f x = 0 := fun x hx ↦ by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    have h := Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) h1)
    simpa using h
  have hcont := (contDiff_iteratedDeriv_real (m := 0) (k := 2) hf (by norm_num)).continuous
  exact hf2 (tendsto_nhds_unique (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' ((Filter.eventually_of_mem (Ioo_mem_nhdsGT hL) h2).mono
      fun _ h ↦ h.symm)))

/-- Exact fixed–fixed (clamped) Euler–Bernoulli beam mode shape on `[0, L]`. -/
def clampedMode (L β x : ℝ) : ℝ :=
  (Real.cos (β * x / L) - Real.cosh (β * x / L)) -
    ((Real.cos β - Real.cosh β) / (Real.sin β - Real.sinh β)) *
      (Real.sin (β * x / L) - Real.sinh (β * x / L))

/-- Definitional expansion of `Papers.arxiv_2508_15343.clampedMode`. -/
theorem clampedMode_def (L β x : ℝ) :
    clampedMode L β x = (Real.cos (β * x / L) - Real.cosh (β * x / L)) -
      ((Real.cos β - Real.cosh β) / (Real.sin β - Real.sinh β)) *
        (Real.sin (β * x / L) - Real.sinh (β * x / L)) := by rfl

private lemma clampedMode_eq (L β : ℝ) :
    clampedMode L β = fun x ↦ (Real.cos (β * x / L) - Real.cosh (β * x / L)) -
      ((Real.cos β - Real.cosh β) / (Real.sin β - Real.sinh β)) *
        (Real.sin (β * x / L) - Real.sinh (β * x / L)) := by rfl

/-- Smoothness (`ContDiff ℝ k`) of `Papers.arxiv_2508_15343.clampedMode`. -/
theorem contDiff_clampedMode (L β : ℝ) (k : WithTop ℕ∞) : ContDiff ℝ k (clampedMode L β) := by
  rw [clampedMode_eq]; exact beamCombo_contDiff _ L β k

/-- Fourth-derivative eigenvalue identity for `Papers.arxiv_2508_15343.clampedMode`. -/
theorem iteratedDeriv_four_clampedMode (L β x : ℝ) :
    iteratedDeriv 4 (clampedMode L β) x = (β / L) ^ 4 * clampedMode L β x := by
  rw [clampedMode_eq]; exact congrFun (beamCombo_derivs _ L β).2.2.2 x

/-- Spatial Euler–Bernoulli operator identity for `Papers.arxiv_2508_15343.clampedMode`. -/
theorem eulerBernoulliSpatialOp_clampedMode {E I ρ A L β : ℝ} (hEI : 0 ≤ E * I) (hρ : 0 < ρ)
    (hA : 0 < A) (x : ℝ) :
    eulerBernoulliSpatialOp (fun _ ↦ E * I) (clampedMode L β) x =
      ρ * A * (beamEigenfreq E I ρ A L β) ^ 2 * clampedMode L β x := by
  rw [eulerBernoulliSpatialOp_const, iteratedDeriv_four_clampedMode, smul_eq_mul,
    rho_mul_beamEigenfreq_sq hEI hρ hA]; ring

/-- Time-harmonic Euler–Bernoulli PDE satisfaction for `Papers.arxiv_2508_15343.clampedMode`. -/
theorem eulerBernoulliPDE_timeHarmonic_clampedMode {E I ρ A L β : ℝ} (hEI : 0 ≤ E * I)
    (hρ : 0 < ρ) (hA : 0 < A) (x t : ℝ) :
    eulerBernoulliPDE (fun _ ↦ E * I) (fun _ ↦ ρ * A)
      (timeHarmonicBeam (fun y ↦ (clampedMode L β y : ℂ)) (beamEigenfreq E I ρ A L β)) x t := by
  refine (eulerBernoulliPDE_timeHarmonicBeam_ofReal_iff (x := x)).mpr ?_ t
  rw [eulerBernoulliSpatialOp_clampedMode hEI hρ hA x, sub_self]

/-- Characteristic wavenumber equivalence for the fixed–fixed beam (`L ≠ 0`, `β ≠ 0`). -/
theorem isFixedFixedBC_clampedMode_iff {L β : ℝ} (hL : L ≠ 0) (hβ : β ≠ 0) :
    IsFixedFixedBC L (clampedMode L β) ↔ Real.cos β * Real.cosh β = 1 := by
  have hden := sin_sub_sinh_ne_zero hβ
  have h0 : clampedMode L β 0 = 0 := by simp [clampedMode_def]
  have hd0 : deriv (clampedMode L β) 0 = 0 := by
    rw [clampedMode_eq, (beamCombo_derivs _ L β).1]; simp
  have hL0 : clampedMode L β L = 0 := by
    rw [clampedMode_def, mul_div_cancel_right₀ _ hL]; field_simp [hden]; ring
  have hdL : deriv (clampedMode L β) L =
      (β / L) * (2 * (Real.cos β * Real.cosh β - 1) / (Real.sin β - Real.sinh β)) := by
    rw [clampedMode_eq, (beamCombo_derivs _ L β).1]; dsimp only; rw [mul_div_cancel_right₀ _ hL]
    congr 1; have htrig := Real.cos_sq_add_sin_sq β; have hhyp := Real.cosh_sq_sub_sinh_sq β
    field_simp [hden]; linear_combination -htrig - hhyp
  rw [isFixedFixedBC_iff, h0, hd0, hL0, hdL]
  have hβL : β / L ≠ 0 := div_ne_zero hβ hL
  simp only [true_and, mul_eq_zero, hβL, false_or, div_eq_zero_iff, hden, or_false,
    OfNat.ofNat_ne_zero, sub_eq_zero]

/-- Continuous eigenpair formulation for `clampedMode`. -/
theorem isContinuousEigenpair_clampedMode {E I ρ A L β : ℝ} (hEI : 0 ≤ E * I) (hρ : 0 < ρ)
    (hA : 0 < A) (hL : 0 < L) (hβ : β ≠ 0) (hroot : Real.cos β * Real.cosh β = 1) :
    IsContinuousEigenpair (eulerBernoulliSpatialOp (fun _ ↦ E * I))
      (fun v x ↦ v x ^ 2 + deriv v x ^ 2) (Set.Ioo 0 L) {0, L}
      (ρ * A * (beamEigenfreq E I ρ A L β) ^ 2) (clampedMode L β) := by
  have hbc := (isFixedFixedBC_iff).mp ((isFixedFixedBC_clampedMode_iff hL.ne' hβ).mpr hroot)
  have hnz : ∃ x ∈ Set.Ioo 0 L, clampedMode L β x ≠ 0 :=
    exists_ne_zero_Ioo_of_iteratedDeriv_two_ne_zero hL (contDiff_clampedMode L β 2) (by
      rw [clampedMode_eq, (beamCombo_derivs _ L β).2.1]; dsimp only; simp [hβ, hL.ne']; norm_num)
  refine (isContinuousEigenpair_iff).mpr ⟨hnz,
    fun x _ ↦ by rw [smul_eq_mul, eulerBernoulliSpatialOp_clampedMode hEI hρ hA x], fun x hx ↦ ?_⟩
  rcases hx with rfl | rfl <;> [rw [hbc.1, hbc.2.1]; rw [hbc.2.2.1, hbc.2.2.2]] <;> norm_num

/-- Pairwise `L²(0, L)` orthogonality of distinct clamped beam modes. -/
theorem integral_clampedMode_mul_eq_zero {L β₁ β₂ : ℝ} (hL : 0 < L) (hβ₁ : 0 < β₁)
    (hβ₂ : 0 < β₂) (hne : β₁ ≠ β₂) (hr₁ : Real.cos β₁ * Real.cosh β₁ = 1)
    (hr₂ : Real.cos β₂ * Real.cosh β₂ = 1) :
    ∫ x in (0 : ℝ)..L, clampedMode L β₁ x * clampedMode L β₂ x = 0 := by
  have hsymm := eulerBernoulliSpatialOp_symm_of_fixedFixed (EI := fun _ ↦ (1 : ℝ))
    (contDiff_const (c := (1 : ℝ))) (contDiff_clampedMode L β₁ 4) (contDiff_clampedMode L β₂ 4)
    ((isFixedFixedBC_clampedMode_iff hL.ne' hβ₁.ne').mpr hr₁)
    ((isFixedFixedBC_clampedMode_iff hL.ne' hβ₂.ne').mpr hr₂)
  have hlam : (β₁ / L) ^ 4 ≠ (β₂ / L) ^ 4 := fun h ↦ hne (div_left_inj₀ hL.ne' |>.mp
    ((pow_left_inj₀ (div_nonneg hβ₁.le hL.le) (div_nonneg hβ₂.le hL.le) (by norm_num)).mp h))
  exact interval_eigenfunction_orthogonal_of_symm hL.le hsymm
    (fun x _ ↦ by
      rw [eulerBernoulliSpatialOp_const, iteratedDeriv_four_clampedMode, smul_eq_mul, one_mul])
    (fun x _ ↦ by
      rw [eulerBernoulliSpatialOp_const, iteratedDeriv_four_clampedMode, smul_eq_mul, one_mul])
    hlam

/-- Absence of clamped roots in `(0, π]`: `Real.cos β * Real.cosh β < 1` on `Set.Ioc 0 π`. -/
theorem cos_mul_cosh_lt_one_of_mem_Ioc_pi {β : ℝ} (hβ : β ∈ Set.Ioc 0 π) :
    Real.cos β * Real.cosh β < 1 := by
  let h : ℝ → ℝ := fun t ↦ Real.cos t * Real.cosh t
  let h' : ℝ → ℝ := fun t ↦ Real.cos t * Real.sinh t - Real.sin t * Real.cosh t
  have hh'_anti : StrictAntiOn h' (Set.Icc 0 π) :=
    strictAntiOn_of_deriv_neg (convex_Icc 0 π)
      (((Real.continuous_cos.mul Real.continuous_sinh).sub
        (Real.continuous_sin.mul Real.continuous_cosh)).continuousOn) fun t ht ↦ by
      rw [interior_Icc, Set.mem_Ioo] at ht
      have hd : HasDerivAt h' (-2 * Real.sin t * Real.sinh t) t := by
        convert ((Real.hasDerivAt_cos t).mul (Real.hasDerivAt_sinh t)).sub
          ((Real.hasDerivAt_sin t).mul (Real.hasDerivAt_cosh t)) using 1; ring
      rw [hd.deriv]; nlinarith [Real.sin_pos_of_mem_Ioo ht, Real.sinh_pos_iff.mpr ht.1]
  have hh_anti : StrictAntiOn h (Set.Icc 0 π) :=
    strictAntiOn_of_deriv_neg (convex_Icc 0 π)
      (Real.continuous_cos.mul Real.continuous_cosh).continuousOn fun t ht ↦ by
        rw [interior_Icc] at ht
        have hd : HasDerivAt h (h' t) t := by
          convert (Real.hasDerivAt_cos t).mul (Real.hasDerivAt_cosh t) using 1
          dsimp only [h']; ring
        rw [hd.deriv, ← show h' 0 = 0 by simp [h']]
        exact hh'_anti (Set.left_mem_Icc.mpr Real.pi_pos.le) (Ioo_subset_Icc_self ht) ht.1
  rw [← show h 0 = 1 by simp [h]]
  exact hh_anti (Set.left_mem_Icc.mpr Real.pi_pos.le) (Ioc_subset_Icc_self hβ) hβ.1

private lemma two_lt_cosh_pi : 2 < Real.cosh π := by
  have hexp_pos : 0 < Real.exp (-π) := Real.exp_pos (-π)
  have hpi_gt : 3 < π := Real.pi_gt_three
  have h1 : 4 < Real.exp π := by linarith [Real.add_one_lt_exp (by linarith : π ≠ 0)]
  rw [Real.cosh_eq]; linarith

private lemma existsUnique_cos_mul_cosh_eq_one_shift {a : ℝ} (ha : 2 < Real.cosh a)
    (ha_nonneg : 0 ≤ a) : ∃! t ∈ Set.Ioo 0 π, Real.cos t * Real.cosh (a + t) = 1 := by
  let g : ℝ → ℝ := fun t ↦ Real.cos t * Real.cosh (a + t)
  have hg_cont : Continuous g :=
    Real.continuous_cos.mul (Real.continuous_cosh.comp (continuous_const.add continuous_id))
  have hgt_one : ∀ t ∈ Set.Ioc 0 (π / 4), 1 < g t := fun t ht ↦ by
    have hcos_ge : √2 / 2 ≤ Real.cos t := by
      rw [← Real.cos_pi_div_four]
      exact Real.cos_le_cos_of_nonneg_of_le_pi ht.1.le (by linarith [Real.pi_pos]) ht.2
    have hsq2 : 1 < √2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    have hch : 2 < Real.cosh (a + t) := ha.trans_le (Real.cosh_le_cosh.mpr (by
      rw [abs_of_nonneg ha_nonneg, abs_of_nonneg (add_nonneg ha_nonneg ht.1.le)]; linarith [ht.1]))
    dsimp only [g]; nlinarith
  have hle_zero : ∀ t ∈ Set.Ico (π / 2) π, g t ≤ 0 := fun t ht ↦ by
    have hcos_nonpos : Real.cos t ≤ 0 := by
      rcases eq_or_lt_of_le ht.1 with rfl | hlt
      · simp
      · exact (Real.cos_neg_of_pi_div_two_lt_of_lt hlt (ht.2.trans (by linarith [Real.pi_pos]))).le
    exact mul_nonpos_of_nonpos_of_nonneg hcos_nonpos (Real.cosh_pos _).le
  have hg_anti : StrictAntiOn g (Set.Icc (π / 4) (π / 2)) :=
    strictAntiOn_of_deriv_neg (convex_Icc (π / 4) (π / 2)) hg_cont.continuousOn fun t ht ↦ by
      rw [interior_Icc, Set.mem_Ioo] at ht
      have hch : HasDerivAt (fun s ↦ Real.cosh (a + s)) (Real.sinh (a + t)) t := by
        simpa using ((hasDerivAt_id' t).const_add a).cosh
      have hd : HasDerivAt g (-Real.sin t * Real.cosh (a + t) + Real.cos t * Real.sinh (a + t)) t :=
        by convert (Real.hasDerivAt_cos t).mul hch using 1
      have hsin_gt : Real.cos t < Real.sin t := by
        rw [← Real.sin_pi_div_two_sub t]
        exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [ht.2]) ht.2.le
          (by linarith [ht.1])
      have hcos_pos := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, ht.1], ht.2⟩
      have hsh_lt : Real.sinh (a + t) < Real.cosh (a + t) := Real.sinh_lt_cosh (a + t)
      have hsh_nn : 0 ≤ Real.sinh (a + t) :=
        Real.sinh_nonneg_iff.mpr (add_nonneg ha_nonneg (by linarith [ht.1]))
      have hmul : Real.cos t * Real.sinh (a + t) < Real.sin t * Real.cosh (a + t) := by gcongr
      rw [hd.deriv]; linarith
  obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := intermediate_value_Icc'
    (by linarith [Real.pi_pos] : π / 4 ≤ π / 2) hg_cont.continuousOn
    ⟨(by simp [g] : g (π / 2) ≤ 1), (hgt_one (π / 4) ⟨by positivity, le_rfl⟩).le⟩
  refine ⟨t₀, ⟨⟨lt_of_lt_of_le (by positivity) ht₀_mem.1,
    lt_of_le_of_lt ht₀_mem.2 (by linarith [Real.pi_pos])⟩, ht₀_eq⟩, fun t ⟨ht_Ioo, ht_eq⟩ ↦ ?_⟩
  have ht_ge : π / 4 ≤ t := by by_contra h; push Not at h; linarith [hgt_one t ⟨ht_Ioo.1, h.le⟩]
  have ht_le : t ≤ π / 2 := by by_contra h; push Not at h; linarith [hle_zero t ⟨h.le, ht_Ioo.2⟩]
  exact hg_anti.injOn ⟨ht_ge, ht_le⟩ ht₀_mem (ht_eq.trans ht₀_eq.symm)

private lemma existsUnique_neg_cos_mul_cosh_eq_one_shift {a : ℝ} (ha_nonneg : 0 ≤ a) :
    ∃! t ∈ Set.Ioo 0 π, -Real.cos t * Real.cosh (a + t) = 1 := by
  let h : ℝ → ℝ := fun t ↦ -Real.cos t * Real.cosh (a + t)
  have hh_cont : Continuous h :=
    (Real.continuous_cos.neg).mul (Real.continuous_cosh.comp (continuous_const.add continuous_id))
  have hle_zero : ∀ t ∈ Set.Ioc 0 (π / 2), h t ≤ 0 := fun t ht ↦ mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, ht.1], ht.2⟩))
    (Real.cosh_pos _).le
  have hh_mono : StrictMonoOn h (Set.Icc (π / 2) π) :=
    strictMonoOn_of_deriv_pos (convex_Icc (π / 2) π) hh_cont.continuousOn fun t ht ↦ by
      rw [interior_Icc, Set.mem_Ioo] at ht
      have hncos : HasDerivAt (fun s ↦ -Real.cos s) (Real.sin t) t := by
        simpa [Function.comp_def] using (hasDerivAt_neg (Real.cos t)).comp t (Real.hasDerivAt_cos t)
      have hch : HasDerivAt (fun s ↦ Real.cosh (a + s)) (Real.sinh (a + t)) t := by
        simpa using ((hasDerivAt_id' t).const_add a).cosh
      have hd : HasDerivAt h
          (Real.sin t * Real.cosh (a + t) + (-Real.cos t) * Real.sinh (a + t)) t :=
        hncos.mul hch
      rw [hd.deriv]
      have h1 : 0 < Real.sin t := Real.sin_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, ht.1], ht.2⟩
      have h2 : 0 < -Real.cos t :=
        neg_pos.mpr (Real.cos_neg_of_pi_div_two_lt_of_lt ht.1 (by linarith [Real.pi_pos, ht.2]))
      have h3 : 0 < Real.sinh (a + t) :=
        Real.sinh_pos_iff.mpr (by linarith [ha_nonneg, Real.pi_pos, ht.1])
      have h4 : 0 < Real.cosh (a + t) := Real.cosh_pos (a + t)
      positivity
  have hval_hi : 1 < h π := by
    dsimp only [h]; rw [Real.cos_pi, neg_neg, one_mul]
    have hle : Real.cosh π ≤ Real.cosh (a + π) := Real.cosh_le_cosh.mpr (by
      rw [abs_of_nonneg Real.pi_pos.le, abs_of_nonneg (add_nonneg ha_nonneg Real.pi_pos.le)]
      linarith)
    linarith [two_lt_cosh_pi]
  obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := intermediate_value_Icc
    (by linarith [Real.pi_pos] : π / 2 ≤ π) hh_cont.continuousOn
    ⟨(by simp [h] : h (π / 2) ≤ 1), hval_hi.le⟩
  refine ⟨t₀, ⟨⟨lt_of_lt_of_le (by positivity) ht₀_mem.1,
    lt_of_le_of_ne ht₀_mem.2 fun heq ↦ by linarith [heq ▸ ht₀_eq]⟩, ht₀_eq⟩,
    fun t ⟨ht_Ioo, ht_eq⟩ ↦ ?_⟩
  have ht_ge : π / 2 ≤ t := by by_contra h; push Not at h; linarith [hle_zero t ⟨ht_Ioo.1, h.le⟩]
  exact hh_mono.injOn ⟨ht_ge, ht_Ioo.2.le⟩ ht₀_mem (ht_eq.trans ht₀_eq.symm)

private lemma existsUnique_cos_mul_cosh_pm_one {m : ℕ} {s : ℝ}
    (hs : s = 1 ∨ s = -1) (hm : s = 1 → 1 ≤ m) :
    ∃! β, β ∈ Set.Ioo ((m : ℝ) * π) (((m : ℝ) + 1) * π) ∧ Real.cos β * Real.cosh β = s := by
  have ha_nonneg : 0 ≤ (m : ℝ) * π := by positivity
  have hcosh_gt2 : 1 ≤ m → 2 < Real.cosh ((m : ℝ) * π) := fun hm1 ↦ by
    have h1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm1
    exact two_lt_cosh_pi.trans_le (Real.cosh_le_cosh.mpr (by
      rw [abs_of_nonneg Real.pi_pos.le, abs_of_nonneg ha_nonneg]; nlinarith [Real.pi_pos]))
  have hshift : ∀ t : ℝ, Real.cos ((m : ℝ) * π + t) = (-1) ^ m * Real.cos t := fun t ↦ by
    rw [Real.cos_add, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi, zero_mul, sub_zero]
  have hpow : ((-1 : ℝ) ^ m) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  by_cases hsign : (-1 : ℝ) ^ m * s = 1
  · have hm1 : 1 ≤ m := by
      rcases eq_or_ne m 0 with rfl | hne
      · rcases hs with rfl | rfl <;> [exact hm rfl; norm_num at hsign]
      · omega
    obtain ⟨t₀, ⟨ht₀_mem, ht₀_eq⟩, ht₀_uniq⟩ :=
      existsUnique_cos_mul_cosh_eq_one_shift (hcosh_gt2 hm1) ha_nonneg
    refine ⟨(m : ℝ) * π + t₀, ⟨⟨by linarith [ht₀_mem.1], by linarith [ht₀_mem.2]⟩, ?_⟩,
      fun β ⟨hβ_mem, hβ_eq⟩ ↦ ?_⟩
    · rw [hshift, mul_assoc, ht₀_eq]
      calc (-1 : ℝ) ^ m * 1 = (-1) ^ m * ((-1) ^ m * s) := by rw [hsign]
        _ = ((-1) ^ m) ^ 2 * s := by ring
        _ = s := by rw [hpow, one_mul]
    · have hc := hshift (β - (m : ℝ) * π); rw [add_sub_cancel] at hc
      have huniq := ht₀_uniq (β - (m : ℝ) * π) ⟨⟨by linarith [hβ_mem.1], by linarith [hβ_mem.2]⟩, by
        calc Real.cos (β - (m : ℝ) * π) * Real.cosh ((m : ℝ) * π + (β - (m : ℝ) * π))
            = ((-1 : ℝ) ^ m) ^ 2 * Real.cos (β - (m : ℝ) * π) * Real.cosh β := by
              rw [hpow, one_mul, add_sub_cancel]
          _ = (-1 : ℝ) ^ m * (Real.cos β * Real.cosh β) := by rw [hc]; ring
          _ = 1 := by rw [hβ_eq, hsign]⟩
      linarith
  · have hsign' : (-1 : ℝ) ^ m * s = -1 := by
      rcases Nat.even_or_odd m with h | h <;>
        [rw [h.neg_one_pow] at hsign ⊢; rw [h.neg_one_pow] at hsign ⊢] <;>
        rcases hs with rfl | rfl <;> simp_all
    obtain ⟨t₀, ⟨ht₀_mem, ht₀_eq⟩, ht₀_uniq⟩ := existsUnique_neg_cos_mul_cosh_eq_one_shift ha_nonneg
    refine ⟨(m : ℝ) * π + t₀, ⟨⟨by linarith [ht₀_mem.1], by linarith [ht₀_mem.2]⟩, ?_⟩,
      fun β ⟨hβ_mem, hβ_eq⟩ ↦ ?_⟩
    · rw [hshift]
      calc (-1 : ℝ) ^ m * Real.cos t₀ * Real.cosh ((m : ℝ) * π + t₀)
          = -((-1 : ℝ) ^ m * (-Real.cos t₀ * Real.cosh ((m : ℝ) * π + t₀))) := by ring
        _ = -((-1 : ℝ) ^ m * 1) := by rw [ht₀_eq]
        _ = -((-1 : ℝ) ^ m * (-((-1 : ℝ) ^ m * s))) := by rw [hsign']; ring
        _ = ((-1 : ℝ) ^ m) ^ 2 * s := by ring
        _ = s := by rw [hpow, one_mul]
    · have hc := hshift (β - (m : ℝ) * π); rw [add_sub_cancel] at hc
      have huniq := ht₀_uniq (β - (m : ℝ) * π) ⟨⟨by linarith [hβ_mem.1], by linarith [hβ_mem.2]⟩, by
        calc -Real.cos (β - (m : ℝ) * π) * Real.cosh ((m : ℝ) * π + (β - (m : ℝ) * π))
            = -(((-1 : ℝ) ^ m) ^ 2 * Real.cos (β - (m : ℝ) * π) * Real.cosh β) := by
              rw [hpow, one_mul, add_sub_cancel]; ring
          _ = -((-1 : ℝ) ^ m * (Real.cos β * Real.cosh β)) := by rw [hc]; ring
          _ = 1 := by rw [hβ_eq, hsign']; ring⟩
      linarith

/-- **Existence and uniqueness of the `n`-th clamped wavenumber** in `(n π, (n + 1) π)`. -/
theorem existsUnique_clampedWavenumber_in_Ioo {n : ℕ} (hn : 1 ≤ n) :
    ∃! β, β ∈ Set.Ioo ((n : ℝ) * π) (((n : ℝ) + 1) * π) ∧ Real.cos β * Real.cosh β = 1 :=
  existsUnique_cos_mul_cosh_pm_one (Or.inl rfl) (fun _ ↦ hn)

/-- Canonical `n`-th dimensionless wavenumber `β_n` of the clamped beam (`1 ≤ n`). -/
def clampedWavenumber (n : ℕ) : ℝ :=
  if hn : 1 ≤ n then (existsUnique_clampedWavenumber_in_Ioo hn).choose else 0

/-- Definitional expansion of `Papers.arxiv_2508_15343.clampedWavenumber`. -/
theorem clampedWavenumber_def (n : ℕ) :
    clampedWavenumber n =
      if hn : 1 ≤ n then (existsUnique_clampedWavenumber_in_Ioo hn).choose else 0 := by rfl

/-- Interval bound and characteristic equation `cos β_n * cosh β_n = 1` for `clampedWavenumber`. -/
theorem clampedWavenumber_spec {n : ℕ} (hn : 1 ≤ n) :
    clampedWavenumber n ∈ Set.Ioo ((n : ℝ) * π) (((n : ℝ) + 1) * π) ∧
      Real.cos (clampedWavenumber n) * Real.cosh (clampedWavenumber n) = 1 := by
  rw [clampedWavenumber_def, dite_eq_left hn]
  exact (existsUnique_clampedWavenumber_in_Ioo hn).choose_spec.1

/-- Strict positivity of `Papers.arxiv_2508_15343.clampedWavenumber n` for `1 ≤ n`. -/
theorem clampedWavenumber_pos {n : ℕ} (hn : 1 ≤ n) : 0 < clampedWavenumber n :=
  lt_of_le_of_lt (by positivity) (clampedWavenumber_spec hn).1.1

/-- Uniqueness of `Papers.arxiv_2508_15343.clampedWavenumber n` in `(n π, (n + 1) π)`. -/
theorem clampedWavenumber_unique {n : ℕ} (hn : 1 ≤ n) {β : ℝ}
    (hmem : β ∈ Set.Ioo ((n : ℝ) * π) (((n : ℝ) + 1) * π))
    (hroot : Real.cos β * Real.cosh β = 1) : β = clampedWavenumber n := by
  rw [clampedWavenumber_def, dite_eq_left hn]
  exact (existsUnique_clampedWavenumber_in_Ioo hn).choose_spec.2 β ⟨hmem, hroot⟩

/-- Strict monotonicity of `Papers.arxiv_2508_15343.clampedWavenumber` on `n ≥ 1`. -/
theorem strictMonoOn_clampedWavenumber : StrictMonoOn clampedWavenumber (Set.Ici 1) := by
  intro m hm n hn hmn
  have hm1 := (clampedWavenumber_spec (Set.mem_Ici.mp hm)).1
  have hn1 := (clampedWavenumber_spec (Set.mem_Ici.mp hn)).1
  have hmn' : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : m + 1 ≤ n)
  nlinarith [Real.pi_pos, hm1.2, hn1.1]

/-- Exact `n`-th natural angular frequency of a clamped Euler–Bernoulli beam. -/
def clampedFreq (E I ρ A L : ℝ) (n : ℕ) : ℝ := beamEigenfreq E I ρ A L (clampedWavenumber n)

/-- Definitional expansion of `Papers.arxiv_2508_15343.clampedFreq`. -/
theorem clampedFreq_def (E I ρ A L : ℝ) (n : ℕ) :
    clampedFreq E I ρ A L n = beamEigenfreq E I ρ A L (clampedWavenumber n) := by rfl

private lemma floor_div_pi_mem_Ioo {β s : ℝ} (hβ : 0 < β) (hs : s = 1 ∨ s = -1)
    (hroot : Real.cos β * Real.cosh β = s) :
    β ∈ Set.Ioo ((Int.toNat ⌊β / π⌋ : ℝ) * π) (((Int.toNat ⌊β / π⌋ : ℝ) + 1) * π) := by
  set m : ℕ := Int.toNat ⌊β / π⌋
  have hfl : 0 ≤ ⌊β / π⌋ := Int.floor_nonneg.mpr (div_nonneg hβ.le Real.pi_pos.le)
  have hm_cast : (m : ℝ) = (⌊β / π⌋ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hfl
  have hm_le : (m : ℝ) * π ≤ β := by
    rw [hm_cast]; exact (le_div_iff₀ Real.pi_pos).mp (Int.floor_le (β / π))
  have hlt_succ : β < ((m : ℝ) + 1) * π := by
    rw [hm_cast]; exact (div_lt_iff₀ Real.pi_pos).mp (Int.lt_floor_add_one (β / π))
  have hne_mul : β ≠ (m : ℝ) * π := fun heq ↦ by
    rcases eq_or_ne m 0 with hm0 | hm0
    · rw [hm0, Nat.cast_zero, zero_mul] at heq; linarith
    · have ha_pos : 0 < (m : ℝ) * π :=
        mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)) Real.pi_pos
      have hcosh : 1 < Real.cosh ((m : ℝ) * π) := Real.one_lt_cosh.mpr ha_pos.ne'
      have hgt : 1 < |Real.cos ((m : ℝ) * π) * Real.cosh ((m : ℝ) * π)| := by
        rwa [Real.cos_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_pos (Real.cosh_pos _)]
      rw [← heq, hroot] at hgt; rcases hs with rfl | rfl <;> simp at hgt
  exact ⟨lt_of_le_of_ne hm_le hne_mul.symm, hlt_succ⟩

/-- Completeness of `clampedWavenumber` over all positive roots `β > 0` of `cos β * cosh β = 1`. -/
theorem existsUnique_clampedWavenumber_eq {β : ℝ} (hβ : 0 < β)
    (hroot : Real.cos β * Real.cosh β = 1) : ∃! n : ℕ, 1 ≤ n ∧ β = clampedWavenumber n := by
  set n : ℕ := Int.toNat ⌊β / π⌋
  have hmem := floor_div_pi_mem_Ioo hβ (Or.inl rfl) hroot
  have hn1 : 1 ≤ n := by
    by_contra hlt; have hn0 : n = 0 := by omega
    have hmem0 : β ∈ Set.Ioo (0 : ℝ) π := by
      have hm := hmem; change β ∈ Set.Ioo ((n : ℝ) * π) (((n : ℝ) + 1) * π) at hm
      rw [hn0, Nat.cast_zero, zero_mul, zero_add, one_mul] at hm; exact hm
    linarith [cos_mul_cosh_lt_one_of_mem_Ioc_pi ⟨hmem0.1, hmem0.2.le⟩]
  refine ⟨n, ⟨hn1, clampedWavenumber_unique hn1 hmem hroot⟩, ?_⟩
  rintro m ⟨hm1, rfl⟩
  exact strictMonoOn_clampedWavenumber.injOn (Set.mem_Ici.mpr hm1) (Set.mem_Ici.mpr hn1)
    (clampedWavenumber_unique hn1 hmem hroot)

end ClampedBeam

/-! ### 2. Cantilever (Fixed–Free) Euler–Bernoulli Beam -/

section CantileverBeam

/-- Strict positivity `0 < Real.sin β + Real.sinh β` for `0 < β`. -/
theorem sin_add_sinh_pos {β : ℝ} (hβ : 0 < β) : 0 < Real.sin β + Real.sinh β := by
  let f : ℝ → ℝ := fun t ↦ Real.sin t + Real.sinh t
  have hmono : StrictMonoOn f (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0)
      (Real.continuous_sin.add Real.continuous_sinh).continuousOn fun t ht ↦ by
      rw [interior_Ici, Set.mem_Ioi] at ht
      have hd : deriv f t = Real.cos t + Real.cosh t := by
        change deriv (Real.sin + Real.sinh) t = _
        rw [deriv_add Real.differentiableAt_sin Real.differentiableAt_sinh, Real.deriv_sin,
          Real.deriv_sinh]
      rw [hd]; linarith [Real.neg_one_le_cos t, Real.one_lt_cosh.mpr ht.ne']
  have h0 := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hβ.le) hβ
  rwa [show f 0 = 0 by simp [f]] at h0

/-- Exact cantilever (fixed–free) Euler–Bernoulli beam mode shape on `[0, L]`. -/
def cantileverMode (L β x : ℝ) : ℝ :=
  (Real.cos (β * x / L) - Real.cosh (β * x / L)) -
    ((Real.cos β + Real.cosh β) / (Real.sin β + Real.sinh β)) *
      (Real.sin (β * x / L) - Real.sinh (β * x / L))

/-- Definitional expansion of `Papers.arxiv_2508_15343.cantileverMode`. -/
theorem cantileverMode_def (L β x : ℝ) :
    cantileverMode L β x = (Real.cos (β * x / L) - Real.cosh (β * x / L)) -
      ((Real.cos β + Real.cosh β) / (Real.sin β + Real.sinh β)) *
        (Real.sin (β * x / L) - Real.sinh (β * x / L)) := by rfl

private lemma cantileverMode_eq (L β : ℝ) :
    cantileverMode L β = fun x ↦ (Real.cos (β * x / L) - Real.cosh (β * x / L)) -
      ((Real.cos β + Real.cosh β) / (Real.sin β + Real.sinh β)) *
        (Real.sin (β * x / L) - Real.sinh (β * x / L)) := by rfl

/-- Smoothness (`ContDiff ℝ k`) of `Papers.arxiv_2508_15343.cantileverMode`. -/
theorem contDiff_cantileverMode (L β : ℝ) (k : WithTop ℕ∞) :
    ContDiff ℝ k (cantileverMode L β) := by
  rw [cantileverMode_eq]; exact beamCombo_contDiff _ L β k

/-- Fourth-derivative eigenvalue identity for `Papers.arxiv_2508_15343.cantileverMode`. -/
theorem iteratedDeriv_four_cantileverMode (L β x : ℝ) :
    iteratedDeriv 4 (cantileverMode L β) x = (β / L) ^ 4 * cantileverMode L β x := by
  rw [cantileverMode_eq]; exact congrFun (beamCombo_derivs _ L β).2.2.2 x

/-- Spatial Euler–Bernoulli operator identity for `Papers.arxiv_2508_15343.cantileverMode`. -/
theorem eulerBernoulliSpatialOp_cantileverMode {E I ρ A L β : ℝ} (hEI : 0 ≤ E * I) (hρ : 0 < ρ)
    (hA : 0 < A) (x : ℝ) :
    eulerBernoulliSpatialOp (fun _ ↦ E * I) (cantileverMode L β) x =
      ρ * A * (beamEigenfreq E I ρ A L β) ^ 2 * cantileverMode L β x := by
  rw [eulerBernoulliSpatialOp_const, iteratedDeriv_four_cantileverMode, smul_eq_mul,
    rho_mul_beamEigenfreq_sq hEI hρ hA]; ring

/-- Time-harmonic Euler–Bernoulli PDE satisfaction for `Papers.arxiv_2508_15343.cantileverMode`.
-/
theorem eulerBernoulliPDE_timeHarmonic_cantileverMode {E I ρ A L β : ℝ} (hEI : 0 ≤ E * I)
    (hρ : 0 < ρ) (hA : 0 < A) (x t : ℝ) :
    eulerBernoulliPDE (fun _ ↦ E * I) (fun _ ↦ ρ * A)
      (timeHarmonicBeam (fun y ↦ (cantileverMode L β y : ℂ)) (beamEigenfreq E I ρ A L β)) x t := by
  refine (eulerBernoulliPDE_timeHarmonicBeam_ofReal_iff (x := x)).mpr ?_ t
  rw [eulerBernoulliSpatialOp_cantileverMode hEI hρ hA x, sub_self]

/-- Characteristic wavenumber equivalence for the cantilever beam (`L ≠ 0`, `0 < β`). -/
theorem isFixedFreeBC_cantileverMode_iff {L β : ℝ} (hL : L ≠ 0) (hβ : 0 < β) :
    IsFixedFreeBC L (cantileverMode L β) ↔ Real.cos β * Real.cosh β + 1 = 0 := by
  have hden := (sin_add_sinh_pos hβ).ne'
  have h0 : cantileverMode L β 0 = 0 := by simp [cantileverMode_def]
  have hd0 : deriv (cantileverMode L β) 0 = 0 := by
    rw [cantileverMode_eq, (beamCombo_derivs _ L β).1]; simp
  have hd2L : iteratedDeriv 2 (cantileverMode L β) L = 0 := by
    rw [cantileverMode_eq, (beamCombo_derivs _ L β).2.1]; dsimp only
    rw [mul_div_cancel_right₀ _ hL]; field_simp [hden]; ring
  have hd3L : iteratedDeriv 3 (cantileverMode L β) L =
      (β / L) ^ 3 * (2 * (Real.cos β * Real.cosh β + 1) / (Real.sin β + Real.sinh β)) := by
    rw [cantileverMode_eq, (beamCombo_derivs _ L β).2.2.1]; dsimp only
    rw [mul_div_cancel_right₀ _ hL]
    congr 1; have htrig := Real.cos_sq_add_sin_sq β; have hhyp := Real.cosh_sq_sub_sinh_sq β
    field_simp [hden]; linear_combination htrig + hhyp
  rw [isFixedFreeBC_iff, h0, hd0, hd2L, hd3L]
  have hβL3 : (β / L) ^ 3 ≠ 0 := pow_ne_zero 3 (div_ne_zero hβ.ne' hL)
  simp only [true_and, mul_eq_zero, hβL3, false_or, div_eq_zero_iff, hden, or_false,
    OfNat.ofNat_ne_zero]

/-- Continuous eigenpair formulation for `cantileverMode`. -/
theorem isContinuousEigenpair_cantileverMode {E I ρ A L β : ℝ} (hEI : 0 ≤ E * I) (hρ : 0 < ρ)
    (hA : 0 < A) (hL : 0 < L) (hβ : 0 < β) (hroot : Real.cos β * Real.cosh β + 1 = 0) :
    IsContinuousEigenpair (eulerBernoulliSpatialOp (fun _ ↦ E * I))
      (fun v x ↦ if x = 0 then v x ^ 2 + deriv v x ^ 2
        else iteratedDeriv 2 v x ^ 2 + iteratedDeriv 3 v x ^ 2)
      (Set.Ioo 0 L) {0, L} (ρ * A * (beamEigenfreq E I ρ A L β) ^ 2) (cantileverMode L β) := by
  have hbc := (isFixedFreeBC_iff).mp ((isFixedFreeBC_cantileverMode_iff hL.ne' hβ).mpr hroot)
  have hnz : ∃ x ∈ Set.Ioo 0 L, cantileverMode L β x ≠ 0 :=
    exists_ne_zero_Ioo_of_iteratedDeriv_two_ne_zero hL (contDiff_cantileverMode L β 2) (by
      rw [cantileverMode_eq, (beamCombo_derivs _ L β).2.1]; dsimp only
      simp [hβ.ne', hL.ne']; norm_num)
  refine (isContinuousEigenpair_iff).mpr ⟨hnz, fun x _ ↦ ?_, fun x hx ↦ ?_⟩
  · rw [smul_eq_mul, eulerBernoulliSpatialOp_cantileverMode hEI hρ hA x]
  · rcases hx with rfl | rfl <;> [simp [hbc.1, hbc.2.1]; simp [hL.ne', hbc.2.2.1, hbc.2.2.2]]

/-- Pairwise `L²(0, L)` orthogonality of distinct cantilever beam modes. -/
theorem integral_cantileverMode_mul_eq_zero {L β₁ β₂ : ℝ} (hL : 0 < L) (hβ₁ : 0 < β₁)
    (hβ₂ : 0 < β₂) (hne : β₁ ≠ β₂) (hr₁ : Real.cos β₁ * Real.cosh β₁ + 1 = 0)
    (hr₂ : Real.cos β₂ * Real.cosh β₂ + 1 = 0) :
    ∫ x in (0 : ℝ)..L, cantileverMode L β₁ x * cantileverMode L β₂ x = 0 := by
  have hbc₁ := (isFixedFreeGradedBC_const_iff one_ne_zero
    (contDiff_cantileverMode L β₁ 3).contDiffAt).mpr
    ((isFixedFreeBC_cantileverMode_iff hL.ne' hβ₁).mpr hr₁)
  have hbc₂ := (isFixedFreeGradedBC_const_iff one_ne_zero
    (contDiff_cantileverMode L β₂ 3).contDiffAt).mpr
    ((isFixedFreeBC_cantileverMode_iff hL.ne' hβ₂).mpr hr₂)
  have hsymm := eulerBernoulliSpatialOp_symm_of_fixedFreeGraded (EI := fun _ ↦ (1 : ℝ))
    (contDiff_const (c := (1 : ℝ))) (contDiff_cantileverMode L β₁ 4)
    (contDiff_cantileverMode L β₂ 4) hbc₁ hbc₂
  have hlam : (β₁ / L) ^ 4 ≠ (β₂ / L) ^ 4 := fun h ↦ hne (div_left_inj₀ hL.ne' |>.mp
    ((pow_left_inj₀ (div_nonneg hβ₁.le hL.le) (div_nonneg hβ₂.le hL.le) (by norm_num)).mp h))
  exact interval_eigenfunction_orthogonal_of_symm hL.le hsymm
    (fun x _ ↦ by
      rw [eulerBernoulliSpatialOp_const, iteratedDeriv_four_cantileverMode, smul_eq_mul, one_mul])
    (fun x _ ↦ by
      rw [eulerBernoulliSpatialOp_const, iteratedDeriv_four_cantileverMode, smul_eq_mul, one_mul])
    hlam

/-- **Existence and uniqueness of the `n`-th cantilever wavenumber** (`1 ≤ n`). -/
theorem existsUnique_cantileverWavenumber_in_Ioo {n : ℕ} (hn : 1 ≤ n) :
    ∃! β, β ∈ Set.Ioo (((n - 1 : ℕ) : ℝ) * π) ((n : ℝ) * π) ∧
      Real.cos β * Real.cosh β + 1 = 0 := by
  have h := existsUnique_cos_mul_cosh_pm_one (m := n - 1) (Or.inr rfl) (fun h ↦ by norm_num at h)
  have hpi : (((n - 1 : ℕ) : ℝ) + 1) * π = (n : ℝ) * π := by
    have : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel hn
    rw [this]
  simpa [hpi, ← add_eq_zero_iff_eq_neg] using h

/-- Canonical `n`-th dimensionless wavenumber `β_n` of the cantilever beam (`1 ≤ n`). -/
def cantileverWavenumber (n : ℕ) : ℝ :=
  if hn : 1 ≤ n then (existsUnique_cantileverWavenumber_in_Ioo hn).choose else 0

/-- Definitional expansion of `Papers.arxiv_2508_15343.cantileverWavenumber`. -/
theorem cantileverWavenumber_def (n : ℕ) :
    cantileverWavenumber n =
      if hn : 1 ≤ n then (existsUnique_cantileverWavenumber_in_Ioo hn).choose else 0 := by rfl

/-- Interval membership and `cos β_n * cosh β_n + 1 = 0` for `cantileverWavenumber`. -/
theorem cantileverWavenumber_spec {n : ℕ} (hn : 1 ≤ n) :
    cantileverWavenumber n ∈ Set.Ioo (((n - 1 : ℕ) : ℝ) * π) ((n : ℝ) * π) ∧
      Real.cos (cantileverWavenumber n) * Real.cosh (cantileverWavenumber n) + 1 = 0 := by
  rw [cantileverWavenumber_def, dite_eq_left hn]
  exact (existsUnique_cantileverWavenumber_in_Ioo hn).choose_spec.1

/-- Strict positivity of `Papers.arxiv_2508_15343.cantileverWavenumber n` for `1 ≤ n`. -/
theorem cantileverWavenumber_pos {n : ℕ} (hn : 1 ≤ n) : 0 < cantileverWavenumber n :=
  lt_of_le_of_lt (by positivity) (cantileverWavenumber_spec hn).1.1

/-- Uniqueness of `Papers.arxiv_2508_15343.cantileverWavenumber n` in `((n - 1) π, n π)`. -/
theorem cantileverWavenumber_unique {n : ℕ} (hn : 1 ≤ n) {β : ℝ}
    (hmem : β ∈ Set.Ioo (((n - 1 : ℕ) : ℝ) * π) ((n : ℝ) * π))
    (hroot : Real.cos β * Real.cosh β + 1 = 0) : β = cantileverWavenumber n := by
  rw [cantileverWavenumber_def, dite_eq_left hn]
  exact (existsUnique_cantileverWavenumber_in_Ioo hn).choose_spec.2 β ⟨hmem, hroot⟩

/-- Strict monotonicity of `Papers.arxiv_2508_15343.cantileverWavenumber` on `n ≥ 1`. -/
theorem strictMonoOn_cantileverWavenumber : StrictMonoOn cantileverWavenumber (Set.Ici 1) := by
  intro m hm n hn hmn
  have hm1 := (cantileverWavenumber_spec (Set.mem_Ici.mp hm)).1
  have hn1 := (cantileverWavenumber_spec (Set.mem_Ici.mp hn)).1
  have hmn' : (m : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ n - 1)
  nlinarith [Real.pi_pos, hm1.2, hn1.1]

/-- Exact `n`-th natural angular frequency of a cantilever Euler–Bernoulli beam. -/
def cantileverFreq (E I ρ A L : ℝ) (n : ℕ) : ℝ := beamEigenfreq E I ρ A L (cantileverWavenumber n)

/-- Definitional expansion of `Papers.arxiv_2508_15343.cantileverFreq`. -/
theorem cantileverFreq_def (E I ρ A L : ℝ) (n : ℕ) :
    cantileverFreq E I ρ A L n = beamEigenfreq E I ρ A L (cantileverWavenumber n) := by rfl

/-- Completeness of `cantileverWavenumber` over all positive roots `β > 0` of
`cos β * cosh β + 1 = 0`. -/
theorem existsUnique_cantileverWavenumber_eq {β : ℝ} (hβ : 0 < β)
    (hroot : Real.cos β * Real.cosh β + 1 = 0) :
    ∃! n : ℕ, 1 ≤ n ∧ β = cantileverWavenumber n := by
  set m : ℕ := Int.toNat ⌊β / π⌋; let n : ℕ := m + 1; have hn1 : 1 ≤ n := by omega
  have hmem0 := floor_div_pi_mem_Ioo hβ (Or.inr rfl) (by linarith : Real.cos β * Real.cosh β = -1)
  have hmem : β ∈ Set.Ioo (((n - 1 : ℕ) : ℝ) * π) ((n : ℝ) * π) := by
    rw [show n - 1 = m by omega, show (n : ℝ) = (m : ℝ) + 1 by dsimp [n]; push_cast; ring]
    exact hmem0
  refine ⟨n, ⟨hn1, cantileverWavenumber_unique hn1 hmem hroot⟩, ?_⟩
  rintro r ⟨hr1, rfl⟩
  exact strictMonoOn_cantileverWavenumber.injOn (Set.mem_Ici.mpr hr1) (Set.mem_Ici.mpr hn1)
    (cantileverWavenumber_unique hn1 hmem hroot)

private lemma eval_bernsteinInt_one_aux (m : ℕ) (j : ℤ) :
    (Polynomial.bernsteinInt ℝ m j).eval 1 = if j = (m : ℤ) then 1 else 0 := by
  by_cases hj : 0 ≤ j
  · rw [Polynomial.bernsteinInt_apply ℝ m hj, bernsteinPolynomial.eval_at_1]
    split_ifs <;> first | omega | rfl
  · push Not at hj; rw [Polynomial.bernsteinInt_of_neg ℝ m hj, eval_zero]
    split_ifs <;> first | omega | rfl

private lemma iterate_derivative_three_bernsteinInt (n : ℕ) (k : ℤ) :
    Polynomial.derivative^[3] (Polynomial.bernsteinInt ℝ n k) =
      (n : ℝ[X]) * ((n - 1 : ℕ) : ℝ[X]) * ((n - 2 : ℕ) : ℝ[X]) *
        (Polynomial.bernsteinInt ℝ (n - 3) (k - 3) -
          3 * Polynomial.bernsteinInt ℝ (n - 3) (k - 2) +
          3 * Polynomial.bernsteinInt ℝ (n - 3) (k - 1) - Polynomial.bernsteinInt ℝ (n - 3) k) := by
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
    Polynomial.derivative_bernsteinInt, derivative_natCast_mul, Polynomial.derivative_sub]
  rw [show n - 1 - 1 - 1 = n - 3 by omega, show n - 1 - 1 = n - 2 by omega,
    show k - 1 - 1 - 1 = k - 3 by omega, show k - 1 - 1 = k - 2 by omega]; ring

/-- Third derivative of `scaledBernsteinPoly L n k` at the right endpoint `x = L` (`L ≠ 0`). -/
theorem iteratedDeriv_three_eval_scaledBernsteinPoly_right {L : ℝ} (hL : L ≠ 0) (n k : ℕ) :
    iteratedDeriv 3 (fun t ↦ (scaledBernsteinPoly L n k).eval t) L =
      (n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) * L⁻¹ ^ 3 *
        if k = n then 1 else if k + 1 = n then -3
        else if k + 2 = n then 3 else if k + 3 = n then -1 else 0 := by
  rw [iteratedDeriv_eval_scaledBernsteinPoly]
  simp only [inv_mul_cancel₀ hL, ← Polynomial.bernsteinInt_natCast ℝ n k,
    iterate_derivative_three_bernsteinInt, eval_mul, eval_natCast, eval_add, eval_sub,
    eval_ofNat, eval_bernsteinInt_one_aux]
  rcases n with _ | _ | _ | m <;> [simp; simp; simp;
    (simp only [show m + 3 - 3 = m by omega, Nat.cast_add]; split_ifs <;> first | omega | ring)]

private lemma iteratedDeriv_eval_polynomial_aux (p : ℝ[X]) (m : ℕ) :
    iteratedDeriv m (fun t : ℝ ↦ p.eval t) = fun t : ℝ ↦ (Polynomial.derivative^[m] p).eval t := by
  induction m generalizing p with
  | zero => rfl
  | succ m ih =>
    ext x; rw [iteratedDeriv_succ',
      show deriv (fun t : ℝ ↦ p.eval t) = fun t ↦ (Polynomial.derivative p).eval t from
        funext fun t ↦ p.deriv, ih (Polynomial.derivative p), Function.iterate_succ_apply]

private lemma iteratedDeriv_sum_scaledBernsteinPoly (L : ℝ) (n m : ℕ) (β : Fin (n + 1) → ℝ)
    (x : ℝ) :
    iteratedDeriv m (fun t ↦ ∑ k : Fin (n + 1), β k * (scaledBernsteinPoly L n k).eval t) x =
      ∑ k : Fin (n + 1), β k * iteratedDeriv m (fun t ↦ (scaledBernsteinPoly L n k).eval t) x := by
  let p : ℝ[X] := ∑ k : Fin (n + 1), β k • scaledBernsteinPoly L n k
  have hp : (fun t : ℝ ↦ ∑ k : Fin (n + 1), β k * (scaledBernsteinPoly L n k).eval t) =
      fun t ↦ p.eval t := by ext t; simp [p, eval_finsetSum]
  rw [hp, congrFun (iteratedDeriv_eval_polynomial_aux p m) x]
  simp only [p, iterate_derivative_sum, iterate_derivative_smul, eval_finsetSum, eval_smul,
    smul_eq_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [congrFun (iteratedDeriv_eval_polynomial_aux (scaledBernsteinPoly L n k) m) x]

/-- Cantilever (fixed–free) endpoint characterization for a degree-`n` Bernstein expansion. -/
theorem cantilever_scaledBernstein_iff {L : ℝ} (hL : L ≠ 0) {n : ℕ} (hn : 4 ≤ n)
    (β : Fin (n + 1) → ℝ) :
    IsFixedFreeBC L (fun x ↦ ∑ k : Fin (n + 1), β k * (scaledBernsteinPoly L n k).eval x) ↔
      β ⟨0, by omega⟩ = 0 ∧ β ⟨1, by omega⟩ = 0 ∧
        β ⟨n - 2, by omega⟩ = 2 * β ⟨n - 1, by omega⟩ - β ⟨n, by omega⟩ ∧
        β ⟨n - 3, by omega⟩ = 3 * β ⟨n - 1, by omega⟩ - 2 * β ⟨n, by omega⟩ := by
  have hn1 : 1 ≤ n := by omega
  have hscale1 : (n : ℝ) * L⁻¹ ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (inv_ne_zero hL)
  have hscale2 : (n : ℝ) * ((n - 1 : ℕ) : ℝ) * L⁻¹ ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
      (Nat.cast_ne_zero.mpr (by omega))) (pow_ne_zero 2 (inv_ne_zero hL))
  have hscale3 : (n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) * L⁻¹ ^ 3 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
      (Nat.cast_ne_zero.mpr (by omega))) (Nat.cast_ne_zero.mpr (by omega)))
      (pow_ne_zero 3 (inv_ne_zero hL))
  have hd2_right :
      iteratedDeriv 2 (fun x ↦ ∑ k : Fin (n + 1), β k * (scaledBernsteinPoly L n k).eval x) L =
        (n : ℝ) * ((n - 1 : ℕ) : ℝ) * L⁻¹ ^ 2 *
          (β ⟨n, by omega⟩ - 2 * β ⟨n - 1, by omega⟩ + β ⟨n - 2, by omega⟩) := by
    rw [iteratedDeriv_sum_scaledBernsteinPoly]
    simp_rw [iteratedDeriv_two_eval_scaledBernsteinPoly_right hL, mul_left_comm (β _)]
    rw [← Finset.mul_sum]; congr 1
    let j0 : Fin (n + 1) := ⟨n - 2, by omega⟩; let j1 : Fin (n + 1) := ⟨n - 1, by omega⟩
    let j2 : Fin (n + 1) := ⟨n, by omega⟩
    rw [← Finset.sum_subset (Finset.subset_univ ({j0, j1, j2} : Finset (Fin (n + 1))))]
    · rw [Finset.sum_insert (by simp [j0, j1, j2, Fin.ext_iff]; omega),
        Finset.sum_pair (by simp [j1, j2, Fin.ext_iff]; omega)]
      simp only [j0, j1, j2]; split_ifs <;> first | omega | ring
    · intro k _ hk; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      have hkn : (k : ℕ) ≠ n := fun h ↦ hk.2.2 (Fin.ext h)
      have hkn1 : (k : ℕ) + 1 ≠ n := fun h ↦ hk.2.1 (Fin.ext (by dsimp [j1]; omega))
      have hkn2 : (k : ℕ) + 2 ≠ n := fun h ↦ hk.1 (Fin.ext (by dsimp [j0]; omega))
      split_ifs <;> first | contradiction | ring
  have hd3_right :
      iteratedDeriv 3 (fun x ↦ ∑ k : Fin (n + 1), β k * (scaledBernsteinPoly L n k).eval x) L =
        (n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) * L⁻¹ ^ 3 *
          (β ⟨n, by omega⟩ - 3 * β ⟨n - 1, by omega⟩ + 3 * β ⟨n - 2, by omega⟩ -
            β ⟨n - 3, by omega⟩) := by
    rw [iteratedDeriv_sum_scaledBernsteinPoly]
    simp_rw [iteratedDeriv_three_eval_scaledBernsteinPoly_right hL, mul_left_comm (β _)]
    rw [← Finset.mul_sum]; congr 1
    let k0 : Fin (n + 1) := ⟨n - 3, by omega⟩; let k1 : Fin (n + 1) := ⟨n - 2, by omega⟩
    let k2 : Fin (n + 1) := ⟨n - 1, by omega⟩; let k3 : Fin (n + 1) := ⟨n, by omega⟩
    rw [← Finset.sum_subset (Finset.subset_univ ({k0, k1, k2, k3} : Finset (Fin (n + 1))))]
    · rw [Finset.sum_insert (by simp [k0, k1, k2, k3, Fin.ext_iff]; omega),
        Finset.sum_insert (by simp [k1, k2, k3, Fin.ext_iff]; omega),
        Finset.sum_pair (by simp [k2, k3, Fin.ext_iff]; omega)]
      simp only [k0, k1, k2, k3]; split_ifs <;> first | omega | ring
    · intro k _ hk; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      have hkn : (k : ℕ) ≠ n := fun h ↦ hk.2.2.2 (Fin.ext h)
      have hkn1 : (k : ℕ) + 1 ≠ n := fun h ↦ hk.2.2.1 (Fin.ext (by dsimp [k2]; omega))
      have hkn2 : (k : ℕ) + 2 ≠ n := fun h ↦ hk.2.1 (Fin.ext (by dsimp [k1]; omega))
      have hkn3 : (k : ℕ) + 3 ≠ n := fun h ↦ hk.1 (Fin.ext (by dsimp [k0]; omega))
      split_ifs <;> first | contradiction | ring
  rw [isFixedFreeBC_iff, sum_eval_scaledBernsteinPoly_zero,
    deriv_sum_eval_scaledBernsteinPoly_zero L hn1, hd2_right, hd3_right]
  change (β ⟨0, by omega⟩ = 0 ∧ (n : ℝ) * L⁻¹ * (β ⟨1, by omega⟩ - β ⟨0, by omega⟩) = 0 ∧
      _ = 0 ∧ _ = 0) ↔ _
  simp only [mul_eq_zero, hscale1, hscale2, hscale3, false_or, sub_eq_zero]
  constructor
  · rintro ⟨h0, h1, h2, h3⟩; exact ⟨h0, h1.trans h0, by linarith, by linarith⟩
  · rintro ⟨h0, h1, h2, h3⟩; exact ⟨h0, h1.trans h0.symm, by linarith, by linarith⟩

private lemma sum_ite_val_mul {r : ℕ} (k : ℕ) (hk : k < r) (c : ℝ) (y : Fin r → ℝ) :
    (∑ j : Fin r, (if j.val = k then c else 0) * y j) = c * y ⟨k, hk⟩ := by
  rw [Finset.sum_eq_single ⟨k, hk⟩ (fun j _ hj ↦ by
    simp [show j.val ≠ k from fun h ↦ hj (Fin.ext h)]) (fun h ↦ absurd (Finset.mem_univ _) h)]; simp

private lemma sum_ite_val_two_mul {r : ℕ} (k₁ k₂ : ℕ) (hk₁ : k₁ < r) (hk₂ : k₂ < r)
    (hne : k₁ ≠ k₂) (c₁ c₂ : ℝ) (y : Fin r → ℝ) :
    (∑ j : Fin r, (if j.val = k₁ then c₁ else if j.val = k₂ then c₂ else 0) * y j) =
      c₁ * y ⟨k₁, hk₁⟩ + c₂ * y ⟨k₂, hk₂⟩ := by
  have hsp : ∀ j : Fin r, (if j.val = k₁ then c₁ else if j.val = k₂ then c₂ else 0) * y j =
      (if j.val = k₁ then c₁ else 0) * y j + (if j.val = k₂ then c₂ else 0) * y j := fun j ↦ by
    by_cases h1 : j.val = k₁
    · have h2 : j.val ≠ k₂ := fun h ↦ hne (h1.symm.trans h)
      rw [ite_eq_left h1, ite_eq_left h1, ite_eq_right h2, zero_mul, add_zero]
    · by_cases h2 : j.val = k₂ <;> simp [h1, h2, hne.symm]
  rw [Finset.sum_congr rfl fun j _ ↦ hsp j, Finset.sum_add_distrib,
    sum_ite_val_mul k₁ hk₁, sum_ite_val_mul k₂ hk₂]

private lemma sum_ite_add_two_eq {n k : ℕ} (hk2 : 2 ≤ k) (hkn3 : k ≤ n - 3) (y : Fin (n - 3) → ℝ) :
    (∑ j : Fin (n - 3), (if j.val + 2 = k then (1 : ℝ) else 0) * y j) =
      y ⟨min (k - 2) (n - 4), by omega⟩ := by
  have hmin : min (k - 2) (n - 4) = k - 2 := Nat.min_eq_left (by omega)
  have hsp : ∀ j : Fin (n - 3), (if j.val + 2 = k then (1 : ℝ) else 0) * y j =
      (if j.val = min (k - 2) (n - 4) then 1 else 0) * y j := fun j ↦ by
    rw [hmin]; by_cases hj : j.val + 2 = k
    · have : j.val = k - 2 := by omega
      rw [ite_eq_left hj, ite_eq_left this]
    · have : j.val ≠ k - 2 := by omega
      rw [ite_eq_right hj, ite_eq_right this]
  rw [Finset.sum_congr rfl fun j _ ↦ hsp j, sum_ite_val_mul _ (by omega) 1 y, one_mul]

/-- Boundary-nullspace matrix `T_b ∈ ℝ^{(n+1) × (n-3)}` enforcing cantilever BCs (`4 ≤ n`). -/
def cantileverBernsteinNullMatrix (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n - 3)) ℝ :=
  Matrix.of fun i j ↦
    if n = 4 then if i.val = 2 then 1 else if i.val = 3 then 2 else if i.val = 4 then 3 else 0
    else if i.val = 0 ∨ i.val = 1 then 0
    else if i.val = n - 1 then if j.val = n - 5 then 1 else 0
    else if i.val = n then if j.val = n - 4 then 1 else 0
    else if i.val = n - 2 then if j.val = n - 5 then 2 else if j.val = n - 4 then -1 else 0
    else if i.val = n - 3 then if j.val = n - 5 then 3 else if j.val = n - 4 then -2 else 0
    else if j.val + 2 = i.val then 1 else 0

/-- Definitional expansion of `Papers.arxiv_2508_15343.cantileverBernsteinNullMatrix`. -/
theorem cantileverBernsteinNullMatrix_def (n : ℕ) :
    cantileverBernsteinNullMatrix n = Matrix.of fun i j ↦
      if n = 4 then if i.val = 2 then 1 else if i.val = 3 then 2 else if i.val = 4 then 3 else 0
      else if i.val = 0 ∨ i.val = 1 then 0
      else if i.val = n - 1 then if j.val = n - 5 then 1 else 0
      else if i.val = n then if j.val = n - 4 then 1 else 0
      else if i.val = n - 2 then if j.val = n - 5 then 2 else if j.val = n - 4 then -1 else 0
      else if i.val = n - 3 then if j.val = n - 5 then 3 else if j.val = n - 4 then -2 else 0
      else if j.val + 2 = i.val then 1 else 0 := by rfl

/-- Entrywise evaluation of `Papers.arxiv_2508_15343.cantileverBernsteinNullMatrix`. -/
@[simp]
theorem cantileverBernsteinNullMatrix_apply (n : ℕ) (i : Fin (n + 1))
    (j : Fin (n - 3)) : cantileverBernsteinNullMatrix n i j =
      if n = 4 then if i.val = 2 then 1 else if i.val = 3 then 2 else if i.val = 4 then 3 else 0
      else if i.val = 0 ∨ i.val = 1 then 0
      else if i.val = n - 1 then if j.val = n - 5 then 1 else 0
      else if i.val = n then if j.val = n - 4 then 1 else 0
      else if i.val = n - 2 then if j.val = n - 5 then 2 else if j.val = n - 4 then -1 else 0
      else if i.val = n - 3 then if j.val = n - 5 then 3 else if j.val = n - 4 then -2 else 0
      else if j.val + 2 = i.val then 1 else 0 := by rfl

private def cantPivotRow (n : ℕ) (hn : 4 ≤ n) (j : Fin (n - 3)) : Fin (n + 1) :=
  if n = 4 then ⟨2, by omega⟩ else if j.val < n - 5 then ⟨j.val + 2, by omega⟩
  else if j.val = n - 5 then ⟨n - 1, by omega⟩ else ⟨n, by omega⟩

private lemma cant_mulVec_n4 (y : Fin (4 - 3) → ℝ) (i : Fin 5) :
    (cantileverBernsteinNullMatrix 4 *ᵥ y) i =
      if i.val = 2 then y 0 else if i.val = 3 then 2 * y 0
      else if i.val = 4 then 3 * y 0 else 0 := by
  change ∑ j : Fin (4 - 3), cantileverBernsteinNullMatrix 4 i j * y j = _
  rw [Finset.sum_eq_single (0 : Fin (4 - 3)) (fun k _ hk ↦ absurd (Fin.ext (by omega)) hk)
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp only [cantileverBernsteinNullMatrix_apply, ↓reduceIte]; split_ifs <;> simp

private lemma cant_mulVec_gt4 {n : ℕ} (hn5 : 5 ≤ n) (y : Fin (n - 3) → ℝ) (i : Fin (n + 1)) :
    (cantileverBernsteinNullMatrix n *ᵥ y) i =
      if i.val = 0 ∨ i.val = 1 then 0
      else if i.val = n - 1 then y ⟨n - 5, by omega⟩
      else if i.val = n then y ⟨n - 4, by omega⟩
      else if i.val = n - 2 then 2 * y ⟨n - 5, by omega⟩ - y ⟨n - 4, by omega⟩
      else if i.val = n - 3 then 3 * y ⟨n - 5, by omega⟩ - 2 * y ⟨n - 4, by omega⟩
      else y ⟨min (i.val - 2) (n - 4), by omega⟩ := by
  change ∑ j : Fin (n - 3), cantileverBernsteinNullMatrix n i j * y j = _
  simp only [cantileverBernsteinNullMatrix_apply, ite_eq_right (by omega : n ≠ 4)]
  by_cases h01 : i.val = 0 ∨ i.val = 1
  · simp only [ite_eq_left h01, zero_mul, Finset.sum_const_zero]
  · simp only [ite_eq_right h01]; by_cases hin1 : i.val = n - 1
    · simp only [ite_eq_left hin1]; rw [sum_ite_val_mul (n - 5) (by omega) 1, one_mul]
    · simp only [ite_eq_right hin1]; by_cases hin : i.val = n
      · simp only [ite_eq_left hin]; rw [sum_ite_val_mul (n - 4) (by omega) 1, one_mul]
      · simp only [ite_eq_right hin]; by_cases hin2 : i.val = n - 2
        · simp only [ite_eq_left hin2]
          rw [sum_ite_val_two_mul (n - 5) (n - 4) (by omega) (by omega) (by omega) 2 (-1)]; ring
        · simp only [ite_eq_right hin2]; by_cases hin3 : i.val = n - 3
          · simp only [ite_eq_left hin3]
            rw [sum_ite_val_two_mul (n - 5) (n - 4) (by omega) (by omega) (by omega) 3 (-2)]; ring
          · simp only [ite_eq_right hin3]; have := i.isLt
            exact sum_ite_add_two_eq (by omega) (by omega) y

private lemma cant_mulVec_pivot {n : ℕ} (hn : 4 ≤ n) (y : Fin (n - 3) → ℝ) (j : Fin (n - 3)) :
    (cantileverBernsteinNullMatrix n *ᵥ y) (cantPivotRow n hn j) = y j := by
  by_cases h4 : n = 4
  · subst h4; have hj : j = 0 := Fin.ext (by omega)
    rw [hj, cantPivotRow, ite_eq_left rfl, cant_mulVec_n4]; simp
  · have hn5 : 5 ≤ n := by omega
    by_cases hj5 : j.val < n - 5
    · have hrow : cantPivotRow n hn j = ⟨j.val + 2, by omega⟩ := by
        simp only [cantPivotRow, ite_eq_right h4, ite_eq_left hj5]
      rw [hrow, cant_mulVec_gt4 hn5, ite_eq_right (by dsimp; omega),
        ite_eq_right (by dsimp; omega), ite_eq_right (by dsimp; omega),
        ite_eq_right (by dsimp; omega), ite_eq_right (by dsimp; omega)]
      exact congrArg y (Fin.ext (by dsimp; omega))
    · by_cases hje : j.val = n - 5
      · have hrow : cantPivotRow n hn j = ⟨n - 1, by omega⟩ := by
          simp only [cantPivotRow, ite_eq_right h4, ite_eq_right hj5, ite_eq_left hje]
        rw [hrow, cant_mulVec_gt4 hn5, ite_eq_right (by dsimp; omega), ite_eq_left rfl]
        exact congrArg y (Fin.ext hje.symm)
      · have hj_lt := j.isLt; have hj_eq : j.val = n - 4 := by omega
        have hrow : cantPivotRow n hn j = ⟨n, by omega⟩ := by
          simp only [cantPivotRow, ite_eq_right h4, ite_eq_right hj5, ite_eq_right hje]
        rw [hrow, cant_mulVec_gt4 hn5, ite_eq_right (by dsimp; omega),
          ite_eq_right (by dsimp; omega), ite_eq_left rfl]; exact congrArg y (Fin.ext hj_eq.symm)

/-- Full column rank (`Function.Injective mulVec`) of `cantileverBernsteinNullMatrix n`. -/
theorem injective_cantileverBernsteinNullMatrix_mulVec {n : ℕ} (hn : 4 ≤ n) :
    Function.Injective (cantileverBernsteinNullMatrix n).mulVec := by
  intro y₁ y₂ hy; ext j; have hrow := congrFun hy (cantPivotRow n hn j)
  rwa [cant_mulVec_pivot hn y₁ j, cant_mulVec_pivot hn y₂ j] at hrow

/-- Exact range characterization of
`Papers.arxiv_2508_15343.cantileverBernsteinNullMatrix n`. -/
theorem exists_cantileverBernsteinNullMatrix_mulVec_iff {L : ℝ} (hL : L ≠ 0) {n : ℕ}
    (hn : 4 ≤ n) (β : Fin (n + 1) → ℝ) :
    (∃ y : Fin (n - 3) → ℝ, cantileverBernsteinNullMatrix n *ᵥ y = β) ↔
      IsFixedFreeBC L
        (fun x ↦ ∑ k : Fin (n + 1), β k * (scaledBernsteinPoly L n k).eval x) := by
  rw [cantilever_scaledBernstein_iff hL hn]
  by_cases h4 : n = 4
  · subst h4; constructor
    · rintro ⟨y, rfl⟩; simp only [cant_mulVec_n4]
      exact ⟨by simp, by simp, by simp; ring, by simp; ring⟩
    · rintro ⟨h0, h1, hn2, hn3⟩; refine ⟨fun _ ↦ β ⟨2, by omega⟩, ?_⟩; ext i
      rw [cant_mulVec_n4]; fin_cases i
      · exact h0.symm
      · exact h1.symm
      · simp
      · simpa using (by linarith : 2 * β ⟨2, by omega⟩ = β ⟨3, by omega⟩)
      · simpa using (by linarith : 3 * β ⟨2, by omega⟩ = β ⟨4, by omega⟩)
  · have hn5 : 5 ≤ n := by omega
    constructor
    · rintro ⟨y, rfl⟩; simp only [cant_mulVec_gt4 hn5]; refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [true_or, ↓reduceIte]
      · simp only [or_true, ↓reduceIte]
      · simp only [ite_eq_right (by omega : ¬(n - 2 = 0 ∨ n - 2 = 1)),
          ite_eq_right (by omega : n - 2 ≠ n - 1), ite_eq_right (by omega : n - 2 ≠ n),
          ite_eq_right (by omega : ¬(n - 1 = 0 ∨ n - 1 = 1)),
          ite_eq_right (by omega : ¬(n = 0 ∨ n = 1)),
          ite_eq_right (by omega : n ≠ n - 1), ↓reduceIte]
      · simp only [ite_eq_right (by omega : ¬(n - 3 = 0 ∨ n - 3 = 1)),
          ite_eq_right (by omega : n - 3 ≠ n - 1), ite_eq_right (by omega : n - 3 ≠ n),
          ite_eq_right (by omega : n - 3 ≠ n - 2),
          ite_eq_right (by omega : ¬(n - 1 = 0 ∨ n - 1 = 1)),
          ite_eq_right (by omega : ¬(n = 0 ∨ n = 1)),
          ite_eq_right (by omega : n ≠ n - 1), ↓reduceIte]
    · rintro ⟨h0, h1, hn2, hn3⟩; let y : Fin (n - 3) → ℝ := fun j ↦ β (cantPivotRow n hn j)
      refine ⟨y, ?_⟩; ext i; have hi_lt := i.isLt
      have hlt5a : ¬(n - 5 < n - 5) := Nat.lt_irrefl _
      have hlt4a : ¬(n - 4 < n - 5) := by omega
      have hne45 : n - 4 ≠ n - 5 := by omega
      by_cases hi0 : i.val = 0
      · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0, cant_mulVec_gt4 hn5]
        simp only [true_or, ↓reduceIte]; exact h0.symm
      · by_cases hi1 : i.val = 1
        · rw [show i = ⟨1, by omega⟩ from Fin.ext hi1, cant_mulVec_gt4 hn5]
          simp only [or_true, ↓reduceIte]; exact h1.symm
        · by_cases hin2 : i.val = n - 2
          · rw [show i = ⟨n - 2, by omega⟩ from Fin.ext hin2, cant_mulVec_gt4 hn5]
            simp only [ite_eq_right (by omega : ¬(n - 2 = 0 ∨ n - 2 = 1)),
              ite_eq_right (by omega : n - 2 ≠ n - 1), ite_eq_right (by omega : n - 2 ≠ n),
              ↓reduceIte, y, cantPivotRow, ite_eq_right h4, ite_eq_right hlt5a,
              ite_eq_right hlt4a, ite_eq_right hne45]; exact hn2.symm
          · by_cases hin3 : i.val = n - 3
            · rw [show i = ⟨n - 3, by omega⟩ from Fin.ext hin3, cant_mulVec_gt4 hn5]
              simp only [ite_eq_right (by omega : ¬(n - 3 = 0 ∨ n - 3 = 1)),
                ite_eq_right (by omega : n - 3 ≠ n - 1), ite_eq_right (by omega : n - 3 ≠ n),
                ite_eq_right (by omega : n - 3 ≠ n - 2), ↓reduceIte, y, cantPivotRow,
                ite_eq_right h4, ite_eq_right hlt5a, ite_eq_right hlt4a, ite_eq_right hne45]
              exact hn3.symm
            · by_cases hin1 : i.val = n - 1
              · have hpiv : cantPivotRow n hn ⟨n - 5, by omega⟩ = i := by
                  simp only [cantPivotRow, ite_eq_right h4, ite_eq_right hlt5a, ↓reduceIte]
                  exact Fin.ext hin1.symm
                rw [← hpiv, cant_mulVec_pivot hn y _]
              · by_cases hin : i.val = n
                · have hpiv : cantPivotRow n hn ⟨n - 4, by omega⟩ = i := by
                    simp only [cantPivotRow, ite_eq_right h4, ite_eq_right hlt4a,
                      ite_eq_right hne45]; exact Fin.ext hin.symm
                  rw [← hpiv, cant_mulVec_pivot hn y _]
                · have hpiv : cantPivotRow n hn ⟨i.val - 2, by omega⟩ = i := by
                    simp only [cantPivotRow, ite_eq_right h4,
                      ite_eq_left (by omega : i.val - 2 < n - 5)]
                    exact Fin.ext (by dsimp; omega)
                  rw [← hpiv, cant_mulVec_pivot hn y _]

/-- Cantilever boundary conditions for modes parameterized by `cantileverBernsteinNullMatrix`. -/
theorem isFixedFreeBC_cantileverBernsteinNullMatrix {L : ℝ} (hL : L ≠ 0) {n : ℕ}
    (hn : 4 ≤ n) (y : Fin (n - 3) → ℝ) :
    IsFixedFreeBC L (fun x ↦ ∑ k : Fin (n + 1),
      (cantileverBernsteinNullMatrix n *ᵥ y) k * (scaledBernsteinPoly L n k).eval x) :=
  (exists_cantileverBernsteinNullMatrix_mulVec_iff hL hn _).mp ⟨y, rfl⟩

/-- Positive definiteness of the cantilever reduced Bernstein collocation Gram matrix. -/
theorem posDef_cantileverBernsteinReducedGram {L : ℝ} (hL : L ≠ 0) {n Nx : ℕ}
    (hn : 4 ≤ n) (hNx : n < Nx) {xInt : Fin Nx → ℝ} (hx : Function.Injective xInt) :
    ((cantileverBernsteinNullMatrix n)ᵀ * (bernsteinCollocationMatrix L n xInt)ᵀ *
      bernsteinCollocationMatrix L n xInt * cantileverBernsteinNullMatrix n).PosDef :=
  posDef_bernsteinReducedGram hL hNx hx (injective_cantileverBernsteinNullMatrix_mulVec hn)

end CantileverBeam

end Papers.arxiv_2508_15343
