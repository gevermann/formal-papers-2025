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

public import Papers.arxiv_2508_15343.BernsteinBasis
public import Papers.arxiv_2508_15343.GoverningOperators

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Orthogonality

/-!
# Analytical Geometry, Dispersion, and Simply Supported Beam Benchmarks for Eig-PIELM

Analytical benchmarks, cross-sectional geometry, dispersion relations, simply supported mode
shapes, $L^2$-orthogonality, complete $C^4$ spectral exhaustiveness, and boundary-nullspace
Bernstein projections for Section 4 and Section 4.1 of `arXiv:2508.15343v1`.

## Main declarations

- **Geometry & dispersion**: `Papers.arxiv_2508_15343.freqAbsError`,
  `Papers.arxiv_2508_15343.freqAbsError_def`, `Papers.arxiv_2508_15343.freqAbsError_apply`,
  `Papers.arxiv_2508_15343.freqAbsError_nonneg`,
  `Papers.arxiv_2508_15343.freqAbsError_eq_zero_iff`,
  `Papers.arxiv_2508_15343.rectBeamArea`, `Papers.arxiv_2508_15343.rectBeamArea_def`,
  `Papers.arxiv_2508_15343.rectBeamArea_apply`, `Papers.arxiv_2508_15343.rectBeamArea_pos`,
  `Papers.arxiv_2508_15343.rectBeamInertia`, `Papers.arxiv_2508_15343.rectBeamInertia_def`,
  `Papers.arxiv_2508_15343.rectBeamInertia_apply`,
  `Papers.arxiv_2508_15343.rectBeamInertia_pos`,
  `Papers.arxiv_2508_15343.rectBeamInertia_div_rectBeamArea`,
  `Papers.arxiv_2508_15343.beamEigenfreq`, `Papers.arxiv_2508_15343.beamEigenfreq_def`,
  `Papers.arxiv_2508_15343.beamEigenfreq_zero`, `Papers.arxiv_2508_15343.beamEigenfreq_pos`,
  `Papers.arxiv_2508_15343.strictMonoOn_beamEigenfreq`,
  `Papers.arxiv_2508_15343.rho_mul_beamEigenfreq_sq`.
- **Simply supported beam**: `Papers.arxiv_2508_15343.simplySupportedMode`,
  `Papers.arxiv_2508_15343.simplySupportedMode_def`,
  `Papers.arxiv_2508_15343.simplySupportedMode_apply`,
  `Papers.arxiv_2508_15343.simplySupportedFreq`,
  `Papers.arxiv_2508_15343.simplySupportedFreq_def`,
  `Papers.arxiv_2508_15343.contDiff_simplySupportedMode`,
  `Papers.arxiv_2508_15343.isSimplySupportedBC_simplySupportedMode`,
  `Papers.arxiv_2508_15343.eulerBernoulliSpatialOp_simplySupportedMode`,
  `Papers.arxiv_2508_15343.eulerBernoulliPDE_timeHarmonic_simplySupportedMode`,
  `Papers.arxiv_2508_15343.isContinuousEigenpair_simplySupportedMode`,
  `Papers.arxiv_2508_15343.isGreatest_abs_simplySupportedMode`,
  `Papers.arxiv_2508_15343.integral_simplySupportedMode_mul`,
  `Papers.arxiv_2508_15343.exists_simplySupportedMode_of_eigenpair`,
  `Papers.arxiv_2508_15343.simplySupportedBernsteinNullMatrix`,
  `Papers.arxiv_2508_15343.simplySupportedBernsteinNullMatrix_def`,
  `Papers.arxiv_2508_15343.simplySupportedBernsteinNullMatrix_apply`,
  `Papers.arxiv_2508_15343.injective_simplySupportedBernsteinNullMatrix_mulVec`,
  `Papers.arxiv_2508_15343.exists_simplySupportedBernsteinNullMatrix_mulVec_iff`,
  `Papers.arxiv_2508_15343.isSimplySupportedBC_simplySupportedBernsteinNullMatrix`,
  `Papers.arxiv_2508_15343.posDef_simplySupportedBernsteinReducedGram`.

## Source correspondence

- `\label{sec:numex}` (lines 789–809): `Papers.arxiv_2508_15343.freqAbsError`.
- `\label{sec:fixed_fixed_transverse}` (lines 995–1058): `Papers.arxiv_2508_15343.rectBeamArea`,
  `Papers.arxiv_2508_15343.rectBeamInertia`, `Papers.arxiv_2508_15343.beamEigenfreq`,
  `Papers.arxiv_2508_15343.simplySupportedMode` (written $\phi_m(x) = \sin(n\pi x / L)$ on
  line 1023), `Papers.arxiv_2508_15343.simplySupportedFreq`,
  `Papers.arxiv_2508_15343.exists_simplySupportedMode_of_eigenpair`,
  `Papers.arxiv_2508_15343.simplySupportedBernsteinNullMatrix`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_15343

open MeasureTheory Set
open scoped Matrix Real

/-! ### 1. Frequency Error, Rectangular Cross-Section Geometry, and Dispersion -/

section GeometryAndDispersion

/-- Absolute frequency discrepancy `Δω = |ωPred - ωExact|`. -/
def freqAbsError (ωPred ωExact : ℝ) : ℝ := |ωPred - ωExact|

/-- Definitional expansion of `Papers.arxiv_2508_15343.freqAbsError`. -/
theorem freqAbsError_def (ωPred ωExact : ℝ) :
    freqAbsError ωPred ωExact = |ωPred - ωExact| := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2508_15343.freqAbsError`. -/
@[simp, grind =]
theorem freqAbsError_apply (ωPred ωExact : ℝ) :
    freqAbsError ωPred ωExact = |ωPred - ωExact| := by rfl

/-- Non-negativity of `Papers.arxiv_2508_15343.freqAbsError`. -/
theorem freqAbsError_nonneg (ωPred ωExact : ℝ) : 0 ≤ freqAbsError ωPred ωExact := by
  rw [freqAbsError_apply]; exact abs_nonneg _

/-- Vanishing characterization `freqAbsError ωPred ωExact = 0 ↔ ωPred = ωExact`. -/
theorem freqAbsError_eq_zero_iff {ωPred ωExact : ℝ} :
    freqAbsError ωPred ωExact = 0 ↔ ωPred = ωExact := by simp [sub_eq_zero]

/-- Rectangular beam cross-sectional area `A = b * h`. -/
def rectBeamArea (b h : ℝ) : ℝ := b * h

/-- Definitional expansion of `Papers.arxiv_2508_15343.rectBeamArea`. -/
theorem rectBeamArea_def (b h : ℝ) : rectBeamArea b h = b * h := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2508_15343.rectBeamArea`. -/
@[simp]
theorem rectBeamArea_apply (b h : ℝ) : rectBeamArea b h = b * h := by rfl

/-- Strict positivity of `Papers.arxiv_2508_15343.rectBeamArea` for positive width and height.
-/
theorem rectBeamArea_pos {b h : ℝ} (hb : 0 < b) (hh : 0 < h) : 0 < rectBeamArea b h := by
  rw [rectBeamArea_apply]; exact mul_pos hb hh

/-- Rectangular beam second moment of area `I = b * h ^ 3 / 12`. -/
def rectBeamInertia (b h : ℝ) : ℝ := b * h ^ 3 / 12

/-- Definitional expansion of `Papers.arxiv_2508_15343.rectBeamInertia`. -/
theorem rectBeamInertia_def (b h : ℝ) : rectBeamInertia b h = b * h ^ 3 / 12 := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2508_15343.rectBeamInertia`. -/
@[simp]
theorem rectBeamInertia_apply (b h : ℝ) : rectBeamInertia b h = b * h ^ 3 / 12 := by rfl

/-- Strict positivity of `Papers.arxiv_2508_15343.rectBeamInertia` for positive width and
height. -/
theorem rectBeamInertia_pos {b h : ℝ} (hb : 0 < b) (hh : 0 < h) : 0 < rectBeamInertia b h := by
  rw [rectBeamInertia_apply]; positivity

/-- Width-independence of `I / A = h ^ 2 / 12` (`b ≠ 0`). -/
theorem rectBeamInertia_div_rectBeamArea {b h : ℝ} (hb : b ≠ 0) :
    rectBeamInertia b h / rectBeamArea b h = h ^ 2 / 12 := by
  rw [rectBeamInertia_apply, rectBeamArea_apply]; field_simp [hb]

/-- Natural angular frequency `ω = (β / L) ^ 2 * √(E I / (ρ A))` of a uniform beam. -/
def beamEigenfreq (E I ρ A L β : ℝ) : ℝ := (β / L) ^ 2 * Real.sqrt (E * I / (ρ * A))

/-- Definitional expansion of `Papers.arxiv_2508_15343.beamEigenfreq`. -/
theorem beamEigenfreq_def (E I ρ A L β : ℝ) :
    beamEigenfreq E I ρ A L β = (β / L) ^ 2 * Real.sqrt (E * I / (ρ * A)) := by rfl

/-- Zero-wavenumber vanishing `beamEigenfreq E I ρ A L 0 = 0`. -/
@[simp]
theorem beamEigenfreq_zero (E I ρ A L : ℝ) : beamEigenfreq E I ρ A L 0 = 0 := by
  simp [beamEigenfreq_def]

/-- Strict positivity of `Papers.arxiv_2508_15343.beamEigenfreq` for positive beam parameters
and wavenumber. -/
theorem beamEigenfreq_pos {E I ρ A L β : ℝ} (hE : 0 < E) (hI : 0 < I) (hρ : 0 < ρ)
    (hA : 0 < A) (hL : 0 < L) (hβ : 0 < β) : 0 < beamEigenfreq E I ρ A L β := by
  rw [beamEigenfreq_def]; positivity

/-- Strict monotonicity of `Papers.arxiv_2508_15343.beamEigenfreq` in `β` on `[0, ∞)`. -/
theorem strictMonoOn_beamEigenfreq {E I ρ A L : ℝ} (hE : 0 < E) (hI : 0 < I) (hρ : 0 < ρ)
    (hA : 0 < A) (hL : 0 < L) : StrictMonoOn (beamEigenfreq E I ρ A L) (Set.Ici 0) := by
  intro β₁ hβ₁ β₂ _ hlt; rw [beamEigenfreq_def, beamEigenfreq_def]
  exact mul_lt_mul_of_pos_right (by gcongr; exact div_nonneg hβ₁ hL.le) (by positivity)

/-- Dispersion relation `ρ A ω ^ 2 = E I (β / L) ^ 4` (`0 ≤ E * I`, `0 < ρ`, `0 < A`). -/
theorem rho_mul_beamEigenfreq_sq {E I ρ A L β : ℝ} (hEI : 0 ≤ E * I) (hρ : 0 < ρ) (hA : 0 < A) :
    ρ * A * (beamEigenfreq E I ρ A L β) ^ 2 = E * I * (β / L) ^ 4 := by
  have hρA : 0 < ρ * A := mul_pos hρ hA
  rw [beamEigenfreq_def, mul_pow, Real.sq_sqrt (div_nonneg hEI hρA.le)]; field_simp [hρA.ne']

end GeometryAndDispersion

/-! ### 2. Simply Supported Euler–Bernoulli Beam -/

section SimplySupportedBeam

private lemma contDiff_iteratedDeriv_real {m k : ℕ} {n : WithTop ℕ∞} {f : ℝ → ℝ}
    (hf : ContDiff ℝ n f) (hmk : (m + k : WithTop ℕ∞) ≤ n) : ContDiff ℝ m (iteratedDeriv k f) :=
  contDiff_iff_contDiffAt.mpr fun x ↦ by
    rw [iteratedDeriv_eq_equiv_comp]
    exact ((ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k) ℝ).symm.contDiff.contDiffAt).comp x
      (hf.contDiffAt.iteratedFDeriv_right hmk)

/-- Exact $n$-th mode shape `x ↦ sin(n π x / L)` of a simply supported beam on `[0, L]`. -/
def simplySupportedMode (L : ℝ) (n : ℕ) (x : ℝ) : ℝ := Real.sin ((n : ℝ) * π * x / L)

/-- Definitional expansion of `Papers.arxiv_2508_15343.simplySupportedMode`. -/
theorem simplySupportedMode_def (L : ℝ) (n : ℕ) (x : ℝ) :
    simplySupportedMode L n x = Real.sin ((n : ℝ) * π * x / L) := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2508_15343.simplySupportedMode`. -/
@[simp]
theorem simplySupportedMode_apply (L : ℝ) (n : ℕ) (x : ℝ) :
    simplySupportedMode L n x = Real.sin ((n : ℝ) * π * x / L) := by rfl

/-- Exact $n$-th natural angular frequency of a simply supported Euler–Bernoulli beam. -/
def simplySupportedFreq (E I ρ A L : ℝ) (n : ℕ) : ℝ := beamEigenfreq E I ρ A L ((n : ℝ) * π)

/-- Definitional expansion of `Papers.arxiv_2508_15343.simplySupportedFreq`. -/
theorem simplySupportedFreq_def (E I ρ A L : ℝ) (n : ℕ) :
    simplySupportedFreq E I ρ A L n = beamEigenfreq E I ρ A L ((n : ℝ) * π) := by rfl

/-- Smoothness (`ContDiff ℝ k`) of `Papers.arxiv_2508_15343.simplySupportedMode`. -/
theorem contDiff_simplySupportedMode (L : ℝ) (n : ℕ) (k : WithTop ℕ∞) :
    ContDiff ℝ k (simplySupportedMode L n) := by
  rw [show simplySupportedMode L n = fun x ↦ Real.sin (((n : ℝ) * π / L) * x) by
    ext x; simp only [simplySupportedMode_apply, mul_div_right_comm]]; fun_prop

private lemma iteratedDeriv_two_simplySupportedMode (L : ℝ) (n : ℕ) :
    iteratedDeriv 2 (simplySupportedMode L n) =
      fun x ↦ -(((n : ℝ) * π / L) ^ 2) * simplySupportedMode L n x := by
  rw [show simplySupportedMode L n = fun x ↦ Real.sin (((n : ℝ) * π / L) * x) by
      ext x; simp only [simplySupportedMode_apply, mul_div_right_comm],
    iteratedDeriv_comp_const_mul Real.contDiff_sin ((n : ℝ) * π / L)]
  ext x; rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, Real.deriv_sin,
    Real.deriv_cos]; ring

private lemma iteratedDeriv_four_simplySupportedMode (L : ℝ) (n : ℕ) :
    iteratedDeriv 4 (simplySupportedMode L n) =
      fun x ↦ ((n : ℝ) * π / L) ^ 4 * simplySupportedMode L n x := by
  rw [show iteratedDeriv 4 (simplySupportedMode L n) =
      iteratedDeriv 2 (iteratedDeriv 2 (simplySupportedMode L n)) by
    rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
      ← Function.iterate_add_apply], iteratedDeriv_two_simplySupportedMode]
  ext x; rw [iteratedDeriv_const_mul_field, congrFun (iteratedDeriv_two_simplySupportedMode L n) x]
  ring

/-- Homogeneous simply supported boundary satisfaction for
`Papers.arxiv_2508_15343.simplySupportedMode`. -/
theorem isSimplySupportedBC_simplySupportedMode {L : ℝ} (hL : L ≠ 0) (n : ℕ) :
    IsSimplySupportedBC L (simplySupportedMode L n) := by
  have h0 : simplySupportedMode L n 0 = 0 := by simp
  have hL0 : simplySupportedMode L n L = 0 := by
    rw [simplySupportedMode_apply, mul_div_assoc, div_self hL, mul_one]; exact Real.sin_nat_mul_pi n
  rw [isSimplySupportedBC_iff, iteratedDeriv_two_simplySupportedMode]
  exact ⟨h0, by dsimp only; rw [h0, mul_zero], hL0, by dsimp only; rw [hL0, mul_zero]⟩

/-- Spatial Euler–Bernoulli eigenvalue identity for
`Papers.arxiv_2508_15343.simplySupportedMode`. -/
theorem eulerBernoulliSpatialOp_simplySupportedMode {E I ρ A L : ℝ} (hEI : 0 ≤ E * I)
    (hρ : 0 < ρ) (hA : 0 < A) (n : ℕ) (x : ℝ) :
    eulerBernoulliSpatialOp (fun _ ↦ E * I) (simplySupportedMode L n) x =
      ρ * A * (simplySupportedFreq E I ρ A L n) ^ 2 * simplySupportedMode L n x := by
  rw [eulerBernoulliSpatialOp_const, congrFun (iteratedDeriv_four_simplySupportedMode L n) x,
    smul_eq_mul, simplySupportedFreq_def, rho_mul_beamEigenfreq_sq hEI hρ hA]; ring

/-- Time-harmonic Euler–Bernoulli PDE satisfaction for
`Papers.arxiv_2508_15343.simplySupportedMode`. -/
theorem eulerBernoulliPDE_timeHarmonic_simplySupportedMode {E I ρ A L : ℝ} (hEI : 0 ≤ E * I)
    (hρ : 0 < ρ) (hA : 0 < A) (n : ℕ) (x t : ℝ) :
    eulerBernoulliPDE (fun _ ↦ E * I) (fun _ ↦ ρ * A) (timeHarmonicBeam
      (fun y ↦ (simplySupportedMode L n y : ℂ)) (simplySupportedFreq E I ρ A L n)) x t := by
  refine (eulerBernoulliPDE_timeHarmonicBeam_ofReal_iff (x := x)).mpr ?_ t
  rw [eulerBernoulliSpatialOp_simplySupportedMode hEI hρ hA n x, sub_self]

/-- Continuous eigenpair formulation for `simplySupportedMode`. -/
theorem isContinuousEigenpair_simplySupportedMode {E I ρ A L : ℝ} (hEI : 0 ≤ E * I)
    (hρ : 0 < ρ) (hA : 0 < A) (hL : 0 < L) {n : ℕ} (hn : 1 ≤ n) :
    IsContinuousEigenpair (eulerBernoulliSpatialOp (fun _ ↦ E * I))
      (fun v x ↦ v x ^ 2 + iteratedDeriv 2 v x ^ 2) (Set.Ioo 0 L) {0, L}
      (ρ * A * (simplySupportedFreq E I ρ A L n) ^ 2) (simplySupportedMode L n) := by
  have hbc := (isSimplySupportedBC_iff).mp (isSimplySupportedBC_simplySupportedMode hL.ne' n)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine (isContinuousEigenpair_iff).mpr ⟨⟨L / (2 * (n : ℝ)),
    ⟨by positivity, (div_lt_iff₀ (by positivity)).mpr (by nlinarith)⟩, ?_⟩, fun x _ ↦ ?_,
    fun x hx ↦ ?_⟩
  · rw [simplySupportedMode_apply,
      show (n : ℝ) * π * (L / (2 * (n : ℝ))) / L = π / 2 by field_simp [hL.ne', hne],
      Real.sin_pi_div_two]; exact one_ne_zero
  · rw [smul_eq_mul, eulerBernoulliSpatialOp_simplySupportedMode hEI hρ hA n x]
  · rcases hx with rfl | rfl <;> [rw [hbc.1, hbc.2.1]; rw [hbc.2.2.1, hbc.2.2.2]] <;> norm_num

/-- Peak-amplitude normalization `max_{x ∈ [0, L]} |simplySupportedMode L n x| = 1`. -/
theorem isGreatest_abs_simplySupportedMode {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 1 ≤ n) :
    IsGreatest ((fun x ↦ |simplySupportedMode L n x|) '' Set.Icc 0 L) 1 := by
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  refine ⟨⟨L / (2 * (n : ℝ)), ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by nlinarith)⟩,
    ?_⟩, fun _ ⟨_, _, hx⟩ ↦ hx ▸ Real.abs_sin_le_one _⟩
  dsimp only; rw [simplySupportedMode_apply,
    show (n : ℝ) * π * (L / (2 * (n : ℝ))) / L = π / 2 by field_simp [hL.ne', hne],
    Real.sin_pi_div_two, abs_one]

/-- Exact `L²(0, L)` inner product and orthogonality of `simplySupportedMode L` (`1 ≤ m, n`). -/
theorem integral_simplySupportedMode_mul (L : ℝ) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ∫ x in (0 : ℝ)..L, simplySupportedMode L m x * simplySupportedMode L n x =
      if m = n then L / 2 else 0 := by
  by_cases hL : L = 0
  · subst hL; simp
  · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    let g : ℝ → ℝ := fun θ ↦ Real.sin (((m' : ℝ) + 1) * θ) * Real.sin (((n' : ℝ) + 1) * θ)
    have hrew : (fun x ↦ simplySupportedMode L (m' + 1) x * simplySupportedMode L (n' + 1) x) =
        fun x ↦ g ((π / L) * x) := by
      ext x; simp only [simplySupportedMode_apply, g, Nat.cast_succ]; congr 2 <;> ring
    rw [hrew, intervalIntegral.integral_comp_mul_left g (div_ne_zero Real.pi_ne_zero hL),
      mul_zero, show π / L * L = π by field_simp [hL],
      TauCeti.integral_sin_succ_mul_sin_succ m' n', smul_eq_mul]
    by_cases hmn : m' = n'
    · subst hmn; simp only [↓reduceIte]; field_simp [Real.pi_ne_zero]
    · simp [hmn]

private lemma deriv_sum_sq_eq_zero_of_ode {f : ℝ → ℝ} {β L : ℝ} (hf : ContDiff ℝ 2 f)
    (hf0 : f 0 = 0) (hd0 : deriv f 0 = 0)
    (hode : ∀ x ∈ Set.Icc 0 L, iteratedDeriv 2 f x + β ^ 2 * f x = 0) :
    ∀ x ∈ Set.Icc 0 L, f x = 0 := by
  let E : ℝ → ℝ := fun x ↦ deriv f x ^ 2 + β ^ 2 * f x ^ 2
  have hf1 := hf.differentiable (by norm_num)
  have hf2 : Differentiable ℝ (deriv f) := by
    rw [← iteratedDeriv_one]
    exact (contDiff_iteratedDeriv_real (m := 1) (k := 1) hf
      (by norm_num)).differentiable one_ne_zero
  have hE_zero : ∀ x ∈ Set.Icc 0 L, E x = 0 := fun x hx ↦ by
    have hconst : E x = E 0 := constant_of_has_deriv_right_zero
      ((hf2.continuous.pow 2).add (continuous_const.mul (hf1.continuous.pow 2))).continuousOn
      (fun y hy ↦ HasDerivAt.hasDerivWithinAt <| by
        have h1 := ((hf2 y).hasDerivAt.pow 2).add (((hf1 y).hasDerivAt.pow 2).const_mul (β ^ 2))
        have hd2 : deriv (deriv f) y = iteratedDeriv 2 f y := by
          rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
        convert h1 using 1; rw [hd2]; norm_num
        have hval : (2 : ℕ) * deriv f y * iteratedDeriv 2 f y + β ^ 2 * (2 * f y * deriv f y) =
            0 := by linear_combination (2 * deriv f y) * (hode y (Ico_subset_Icc_self hy))
        exact hval.symm) x hx
    rw [hconst]; simp [E, hf0, hd0]
  intro x hx; have h2 : β ^ 2 * f x ^ 2 = 0 := by nlinarith [sq_nonneg (deriv f x), hE_zero x hx]
  rcases ne_or_eq β 0 with hβne | rfl
  · exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h2).resolve_left (pow_ne_zero 2 hβne))
  · have hd_zero : ∀ y ∈ Set.Icc 0 L, deriv f y = 0 := fun y hy ↦
      sq_eq_zero_iff.mp (by nlinarith [hE_zero y hy, sq_nonneg (deriv f y)])
    rw [constant_of_has_deriv_right_zero hf1.continuous.continuousOn (fun y hy ↦ by
      rw [← hd_zero y (Ico_subset_Icc_self hy)]
      exact (hf1 y).hasDerivAt.hasDerivWithinAt) x hx, hf0]

private lemma eq_zero_of_ibp_robin {v : ℝ → ℝ} {β L : ℝ} (hL : 0 < L) (hβ : 0 < β)
    (hv : ContDiff ℝ 2 v) (hv0 : v 0 = 0) (hvL : v L = 0)
    (hode : ∀ x ∈ Set.Icc 0 L, iteratedDeriv 2 v x = β ^ 2 * v x) :
    ∀ x ∈ Set.Icc 0 L, v x = 0 := by
  have hv1 := hv.differentiable (by norm_num)
  have hdv1 : Differentiable ℝ (deriv v) := by
    rw [← iteratedDeriv_one]
    exact (contDiff_iteratedDeriv_real (m := 1) (k := 1) hv
      (by norm_num)).differentiable one_ne_zero
  have hcd2 : Continuous (deriv (deriv v)) := by
    rw [show deriv (deriv v) = iteratedDeriv 2 v by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]]
    exact (contDiff_iteratedDeriv_real (m := 0) (k := 2) hv (by norm_num)).continuous
  have hibp : ∫ x in (0 : ℝ)..L, (deriv v x ^ 2 + β ^ 2 * v x ^ 2) = 0 := by
    have hint := ((hcd2.mul hv1.continuous).add
      (hdv1.continuous.mul hdv1.continuous)).intervalIntegrable (μ := volume) 0 L
    have hprod := intervalIntegral.integral_eq_sub_of_hasDerivAt (E := ℝ)
      (fun x _ ↦ (hdv1 x).hasDerivAt.mul (hv1 x).hasDerivAt) hint
    change ∫ y in (0 : ℝ)..L, (deriv (deriv v) y * v y + deriv v y * deriv v y) =
      deriv v L * v L - deriv v 0 * v 0 at hprod
    rw [hv0, hvL, mul_zero, mul_zero, sub_zero] at hprod
    refine (intervalIntegral.integral_congr fun x hx ↦ ?_).trans hprod
    rw [Set.uIcc_of_le hL.le] at hx
    rw [show deriv (deriv v) x = iteratedDeriv 2 v x by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one], hode x hx]; ring
  have hcont : ContinuousOn (fun x ↦ deriv v x ^ 2 + β ^ 2 * v x ^ 2) (Set.Icc 0 L) :=
    ((hdv1.continuous.pow 2).add (continuous_const.mul (hv1.continuous.pow 2))).continuousOn
  intro x hx; by_contra hne
  have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hL
    continuousOn_const hcont
    (fun _ _ ↦ add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
    ⟨x, hx, by positivity⟩
  have h0int : (0 : ℝ) = ∫ _ in (0 : ℝ)..L, (0 : ℝ) := intervalIntegral.integral_zero.symm
  rw [← h0int] at hlt; linarith

/-- **Complete spectral exhaustiveness for the simply supported Euler–Bernoulli beam.** -/
theorem exists_simplySupportedMode_of_eigenpair {E I ρ A L ω : ℝ} (hE : 0 < E) (hI : 0 < I)
    (hρ : 0 < ρ) (hA : 0 < A) (hL : 0 < L) (hω : 0 < ω) {w : ℝ → ℝ} (hw : ContDiff ℝ 4 w)
    (hbc : IsSimplySupportedBC L w) (hnz : ∃ x ∈ Set.Icc 0 L, w x ≠ 0)
    (heig : ∀ x ∈ Set.Icc 0 L,
      eulerBernoulliSpatialOp (fun _ ↦ E * I) w x = ρ * A * ω ^ 2 * w x) :
    ∃! n : ℕ, 1 ≤ n ∧ ω = simplySupportedFreq E I ρ A L n ∧
      ∃ c : ℝ, c ≠ 0 ∧ ∀ x ∈ Set.Icc 0 L, w x = c * simplySupportedMode L n x := by
  let β : ℝ := Real.sqrt (ω * Real.sqrt (ρ * A / (E * I)))
  have hEI : 0 < E * I := mul_pos hE hI; have hρA : 0 < ρ * A := mul_pos hρ hA
  have hβ_pos : 0 < β := Real.sqrt_pos.mpr (mul_pos hω (Real.sqrt_pos.mpr (div_pos hρA hEI)))
  have hβ4 : β ^ 4 = ρ * A * ω ^ 2 / (E * I) := by
    dsimp only [β]; rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (by positivity),
      mul_pow, Real.sq_sqrt (by positivity)]; ring
  let v : ℝ → ℝ := fun x ↦ iteratedDeriv 2 w x + β ^ 2 * w x
  have hv_d2 : ∀ x ∈ Set.Icc 0 L, iteratedDeriv 2 v x = β ^ 2 * v x := fun x hx ↦ by
    have hvd2 : iteratedDeriv 2 v x =
        iteratedDeriv 2 (iteratedDeriv 2 w) x + β ^ 2 * iteratedDeriv 2 w x := by
      change iteratedDeriv 2 (iteratedDeriv 2 w + fun y ↦ β ^ 2 * w y) x = _
      rw [iteratedDeriv_add (contDiff_iteratedDeriv_real (m := 2) (k := 2) hw (by norm_num)
          |>.contDiffAt) ((contDiff_const.mul (hw.of_le (by norm_num))).contDiffAt),
        iteratedDeriv_const_mul_field]
    have h4 : iteratedDeriv 2 (iteratedDeriv 2 w) x = iteratedDeriv 4 w x := by
      rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
        ← Function.iterate_add_apply]
    have hw4 := heig x hx; rw [eulerBernoulliSpatialOp_const, smul_eq_mul] at hw4
    have hw4' : iteratedDeriv 4 w x = β ^ 4 * w x := by
      rw [hβ4, div_mul_eq_mul_div, eq_div_iff hEI.ne']; linarith
    rw [hvd2, h4, hw4']; dsimp only [v]; ring
  rw [isSimplySupportedBC_iff] at hbc
  have hv_zero := eq_zero_of_ibp_robin hL hβ_pos
    ((contDiff_iteratedDeriv_real (m := 2) (k := 2) hw (by norm_num)).add
      (contDiff_const.mul (hw.of_le (by norm_num))))
    (by rw [hbc.1, hbc.2.1]; ring) (by rw [hbc.2.2.1, hbc.2.2.2]; ring) hv_d2
  let c : ℝ := deriv w 0 / β; let g : ℝ → ℝ := fun x ↦ w x - c * Real.sin (β * x)
  have hgd0 : deriv g 0 = 0 := by
    have hdsin : HasDerivAt (fun x ↦ c * Real.sin (β * x)) (c * (Real.cos (β * 0) * β)) 0 := by
      simpa using (((hasDerivAt_id' (0 : ℝ)).const_mul β).sin).const_mul c
    change deriv (w - fun x ↦ c * Real.sin (β * x)) 0 = _
    rw [deriv_sub ((hw.differentiable (by norm_num)) 0) hdsin.differentiableAt, hdsin.deriv,
      mul_zero, Real.cos_zero]; dsimp only [c]; field_simp [hβ_pos.ne']; ring
  have hg_ode : ∀ x ∈ Set.Icc 0 L, iteratedDeriv 2 g x + β ^ 2 * g x = 0 := fun x hx ↦ by
    have hd2_sin : iteratedDeriv 2 (fun y ↦ c * Real.sin (β * y)) x =
        -(β ^ 2) * (c * Real.sin (β * x)) := by
      rw [iteratedDeriv_const_mul_field,
        congrFun (iteratedDeriv_comp_const_mul Real.contDiff_sin β) x,
        show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, Real.deriv_sin,
        Real.deriv_cos]; ring
    have hsin_cd : ContDiff ℝ 2 (fun y : ℝ ↦ c * Real.sin (β * y)) :=
      contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
    have hgd2 : iteratedDeriv 2 g x = iteratedDeriv 2 w x - -(β ^ 2) * (c * Real.sin (β * x)) := by
      have hsub := iteratedDeriv_sub (𝕜 := ℝ) (n := 2) (x := x)
        ((hw.of_le (by norm_num)).contDiffAt) hsin_cd.contDiffAt
      change iteratedDeriv 2 (w - fun y ↦ c * Real.sin (β * y)) x = _; rw [hsub, hd2_sin]
    have hvx := hv_zero x hx; change iteratedDeriv 2 w x + β ^ 2 * w x = 0 at hvx
    change iteratedDeriv 2 g x + β ^ 2 * (w x - c * Real.sin (β * x)) = 0; rw [hgd2]
    linear_combination hvx
  have hw_eq_sin : ∀ x ∈ Set.Icc 0 L, w x = c * Real.sin (β * x) := fun x hx ↦
    sub_eq_zero.mp (deriv_sum_sq_eq_zero_of_ode ((hw.of_le (by norm_num)).sub
      (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))))
      (by dsimp [g]; rw [hbc.1]; simp) hgd0 hg_ode x hx)
  have hc_ne : c ≠ 0 := fun hc0 ↦ by
    obtain ⟨x₀, hx₀, hwx₀⟩ := hnz; exact hwx₀ (by rw [hw_eq_sin x₀ hx₀, hc0, zero_mul])
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp
    ((mul_eq_zero.mp ((hbc.2.2.1 ▸ hw_eq_sin L ⟨hL.le, le_rfl⟩).symm)).resolve_left hc_ne)
  have hk_pos : 0 < k :=
    Int.cast_pos.mp (pos_of_mul_pos_left (hk.symm ▸ mul_pos hβ_pos hL) Real.pi_pos.le)
  obtain ⟨n, hnk⟩ : ∃ n : ℕ, k = n := ⟨k.toNat, (Int.toNat_of_nonneg hk_pos.le).symm⟩
  have hn_pos : 1 ≤ n := by omega
  have hβ_eq : β = (n : ℝ) * π / L := by
    rw [eq_div_iff hL.ne']; calc β * L = (k : ℝ) * π := hk.symm
      _ = (n : ℝ) * π := by rw [hnk]; rfl
  have hω_eq : ω = simplySupportedFreq E I ρ A L n := by
    have h1 : E * I * β ^ 4 = ρ * A * ω ^ 2 := by rw [hβ4]; field_simp [hEI.ne']
    have hsq1 : ρ * A * ω ^ 2 = ρ * A * simplySupportedFreq E I ρ A L n ^ 2 := by
      rw [simplySupportedFreq_def, rho_mul_beamEigenfreq_sq hEI.le hρ hA, ← hβ_eq, ← h1]
    exact (sq_eq_sq₀ hω.le (by rw [simplySupportedFreq_def, beamEigenfreq_def]; positivity)).mp
      (mul_left_cancel₀ hρA.ne' hsq1)
  refine ⟨n, ⟨hn_pos, hω_eq, c, hc_ne, fun x hx ↦ ?_⟩, ?_⟩
  · rw [hw_eq_sin x hx, simplySupportedMode_apply, hβ_eq]; congr 2; ring
  · rintro m ⟨_, hωm, _⟩
    have hpi_eq := (strictMonoOn_beamEigenfreq hE hI hρ hA hL).injOn
      (Set.mem_Ici.mpr (by positivity)) (Set.mem_Ici.mpr (by positivity)) (hωm.symm.trans hω_eq)
    exact Nat.cast_injective (mul_right_cancel₀ Real.pi_ne_zero hpi_eq)

private lemma sum_ite_val_mul {r : ℕ} (k : ℕ) (hk : k < r) (c : ℝ) (y : Fin r → ℝ) :
    (∑ j : Fin r, (if j.val = k then c else 0) * y j) = c * y ⟨k, hk⟩ := by
  rw [Finset.sum_eq_single ⟨k, hk⟩ (fun j _ hj ↦ by
    simp [show j.val ≠ k from fun h ↦ hj (Fin.ext h)]) (fun h ↦ absurd (Finset.mem_univ _) h)]; simp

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

/-- Boundary-nullspace matrix `T_b ∈ ℝ^{(n+1) × (n-3)}` enforcing simply supported BCs. -/
def simplySupportedBernsteinNullMatrix (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n - 3)) ℝ :=
  Matrix.of fun i j ↦
    if n = 4 then if i.val = 1 ∨ i.val = 3 then 1 else if i.val = 2 then 2 else 0
    else if i.val = 1 then if j.val = 0 then 1 else 0
    else if i.val = 2 then if j.val = 0 then 2 else 0
    else if i.val = n - 1 then if j.val = n - 4 then 1 else 0
    else if i.val = n - 2 then if j.val = n - 4 then 2 else 0
    else if i.val = 0 ∨ i.val = n then 0 else if j.val + 2 = i.val then 1 else 0

/-- Definitional expansion of `Papers.arxiv_2508_15343.simplySupportedBernsteinNullMatrix`. -/
theorem simplySupportedBernsteinNullMatrix_def (n : ℕ) :
    simplySupportedBernsteinNullMatrix n = Matrix.of fun i j ↦
      if n = 4 then if i.val = 1 ∨ i.val = 3 then 1 else if i.val = 2 then 2 else 0
      else if i.val = 1 then if j.val = 0 then 1 else 0
      else if i.val = 2 then if j.val = 0 then 2 else 0
      else if i.val = n - 1 then if j.val = n - 4 then 1 else 0
      else if i.val = n - 2 then if j.val = n - 4 then 2 else 0
      else if i.val = 0 ∨ i.val = n then 0 else if j.val + 2 = i.val then 1 else 0 := by rfl

/-- Entrywise evaluation of `Papers.arxiv_2508_15343.simplySupportedBernsteinNullMatrix`. -/
@[simp]
theorem simplySupportedBernsteinNullMatrix_apply (n : ℕ) (i : Fin (n + 1))
    (j : Fin (n - 3)) : simplySupportedBernsteinNullMatrix n i j =
      if n = 4 then if i.val = 1 ∨ i.val = 3 then 1 else if i.val = 2 then 2 else 0
      else if i.val = 1 then if j.val = 0 then 1 else 0
      else if i.val = 2 then if j.val = 0 then 2 else 0
      else if i.val = n - 1 then if j.val = n - 4 then 1 else 0
      else if i.val = n - 2 then if j.val = n - 4 then 2 else 0
      else if i.val = 0 ∨ i.val = n then 0 else if j.val + 2 = i.val then 1 else 0 := by rfl

private def ssPivotRow (n : ℕ) (hn : 4 ≤ n) (j : Fin (n - 3)) : Fin (n + 1) :=
  if n = 4 then ⟨1, by omega⟩ else if j.val = 0 then ⟨1, by omega⟩
  else if j.val = n - 4 then ⟨n - 1, by omega⟩ else ⟨j.val + 2, by omega⟩

private lemma ss_mulVec_n4 (y : Fin (4 - 3) → ℝ) (i : Fin 5) :
    (simplySupportedBernsteinNullMatrix 4 *ᵥ y) i =
      if i.val = 1 ∨ i.val = 3 then y 0 else if i.val = 2 then 2 * y 0 else 0 := by
  change ∑ j : Fin (4 - 3), simplySupportedBernsteinNullMatrix 4 i j * y j = _
  rw [Finset.sum_eq_single (0 : Fin (4 - 3)) (fun k _ hk ↦ absurd (Fin.ext (by omega)) hk)
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp only [simplySupportedBernsteinNullMatrix_apply, ↓reduceIte]; split_ifs <;> simp

private lemma ss_mulVec_gt4 {n : ℕ} (hn5 : 5 ≤ n) (y : Fin (n - 3) → ℝ) (i : Fin (n + 1)) :
    (simplySupportedBernsteinNullMatrix n *ᵥ y) i =
      if i.val = 1 then y ⟨0, by omega⟩ else if i.val = 2 then 2 * y ⟨0, by omega⟩
      else if i.val = n - 1 then y ⟨n - 4, by omega⟩
      else if i.val = n - 2 then 2 * y ⟨n - 4, by omega⟩
      else if i.val = 0 ∨ i.val = n then 0
      else y ⟨min (i.val - 2) (n - 4), by omega⟩ := by
  change ∑ j : Fin (n - 3), simplySupportedBernsteinNullMatrix n i j * y j = _
  simp only [simplySupportedBernsteinNullMatrix_apply, ite_eq_right (by omega : n ≠ 4)]
  by_cases hi1 : i.val = 1
  · simp only [ite_eq_left hi1]; rw [sum_ite_val_mul 0 (by omega) 1, one_mul]
  · simp only [ite_eq_right hi1]; by_cases hi2 : i.val = 2
    · simp only [ite_eq_left hi2]; exact sum_ite_val_mul 0 (by omega) 2 y
    · simp only [ite_eq_right hi2]; by_cases hin1 : i.val = n - 1
      · simp only [ite_eq_left hin1]; rw [sum_ite_val_mul (n - 4) (by omega) 1, one_mul]
      · simp only [ite_eq_right hin1]; by_cases hin2 : i.val = n - 2
        · simp only [ite_eq_left hin2]; exact sum_ite_val_mul (n - 4) (by omega) 2 y
        · simp only [ite_eq_right hin2]; by_cases h0n : i.val = 0 ∨ i.val = n
          · simp only [ite_eq_left h0n, zero_mul, Finset.sum_const_zero]
          · simp only [ite_eq_right h0n]; have := i.isLt
            exact sum_ite_add_two_eq (by omega) (by omega) y

private lemma ss_mulVec_pivot {n : ℕ} (hn : 4 ≤ n) (y : Fin (n - 3) → ℝ) (j : Fin (n - 3)) :
    (simplySupportedBernsteinNullMatrix n *ᵥ y) (ssPivotRow n hn j) = y j := by
  by_cases h4 : n = 4
  · subst h4; have hj : j = 0 := Fin.ext (by omega)
    rw [hj, ssPivotRow, ite_eq_left rfl, ss_mulVec_n4]; simp
  · have hn5 : 5 ≤ n := by omega
    by_cases hj0 : j.val = 0
    · have hrow : ssPivotRow n hn j = ⟨1, by omega⟩ := by
        simp only [ssPivotRow, ite_eq_right h4, ite_eq_left hj0]
      rw [hrow, ss_mulVec_gt4 hn5, ite_eq_left rfl]; exact congrArg y (Fin.ext hj0.symm)
    · by_cases hjn : j.val = n - 4
      · have hrow : ssPivotRow n hn j = ⟨n - 1, by omega⟩ := by
          simp only [ssPivotRow, ite_eq_right h4, ite_eq_right hj0, ite_eq_left hjn]
        rw [hrow, ss_mulVec_gt4 hn5, ite_eq_right (by dsimp; omega),
          ite_eq_right (by dsimp; omega), ite_eq_left rfl]; exact congrArg y (Fin.ext hjn.symm)
      · have hj_lt := j.isLt
        have hrow : ssPivotRow n hn j = ⟨j.val + 2, by omega⟩ := by
          simp only [ssPivotRow, ite_eq_right h4, ite_eq_right hj0, ite_eq_right hjn]
        rw [hrow, ss_mulVec_gt4 hn5, ite_eq_right (by dsimp; omega),
          ite_eq_right (by dsimp; omega), ite_eq_right (by dsimp; omega),
          ite_eq_right (by dsimp; omega), ite_eq_right (by dsimp; omega)]
        exact congrArg y (Fin.ext (by dsimp; omega))

/-- Full column rank (`Function.Injective mulVec`) of `simplySupportedBernsteinNullMatrix n`. -/
theorem injective_simplySupportedBernsteinNullMatrix_mulVec {n : ℕ} (hn : 4 ≤ n) :
    Function.Injective (simplySupportedBernsteinNullMatrix n).mulVec := by
  intro y₁ y₂ hy; ext j; have hrow := congrFun hy (ssPivotRow n hn j)
  rwa [ss_mulVec_pivot hn y₁ j, ss_mulVec_pivot hn y₂ j] at hrow

/-- Exact range characterization of
`Papers.arxiv_2508_15343.simplySupportedBernsteinNullMatrix n`. -/
theorem exists_simplySupportedBernsteinNullMatrix_mulVec_iff {L : ℝ} (hL : L ≠ 0) {n : ℕ}
    (hn : 4 ≤ n) (β : Fin (n + 1) → ℝ) :
    (∃ y : Fin (n - 3) → ℝ, simplySupportedBernsteinNullMatrix n *ᵥ y = β) ↔
      IsSimplySupportedBC L
        (fun x ↦ ∑ k : Fin (n + 1), β k * (scaledBernsteinPoly L n k).eval x) := by
  rw [isSimplySupportedBC_iff, simplySupported_scaledBernstein_iff hL hn]
  by_cases h4 : n = 4
  · subst h4; constructor
    · rintro ⟨y, rfl⟩; simp only [ss_mulVec_n4]; exact ⟨by simp, by simp, by simp, by simp⟩
    · rintro ⟨h0, h2, hn2, hn0⟩; refine ⟨fun _ ↦ β ⟨1, by omega⟩, ?_⟩; ext i
      rw [ss_mulVec_n4]; fin_cases i
      · exact h0.symm
      · simp
      · exact h2.symm
      · simpa using (by linarith : β ⟨1, by omega⟩ = β ⟨3, by omega⟩)
      · exact hn0.symm
  · have hn5 : 5 ≤ n := by omega
    constructor
    · rintro ⟨y, rfl⟩; simp only [ss_mulVec_gt4 hn5]; refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [ite_eq_right (by omega : (0 : ℕ) ≠ 1), ite_eq_right (by omega : (0 : ℕ) ≠ 2),
          ite_eq_right (by omega : (0 : ℕ) ≠ n - 1), ite_eq_right (by omega : (0 : ℕ) ≠ n - 2),
          true_or, ↓reduceIte]
      · simp only [ite_eq_right (by omega : (2 : ℕ) ≠ 1), ↓reduceIte]
      · simp only [ite_eq_right (by omega : n - 2 ≠ 1), ite_eq_right (by omega : n - 2 ≠ 2),
          ite_eq_right (by omega : n - 2 ≠ n - 1), ite_eq_right (by omega : n - 1 ≠ 1),
          ite_eq_right (by omega : n - 1 ≠ 2), ↓reduceIte]
      · simp only [ite_eq_right (by omega : n ≠ 1), ite_eq_right (by omega : n ≠ 2),
          ite_eq_right (by omega : n ≠ n - 1), ite_eq_right (by omega : n ≠ n - 2),
          or_true, ↓reduceIte]
    · rintro ⟨h0, h2, hn2, hn0⟩; let y : Fin (n - 3) → ℝ := fun j ↦ β (ssPivotRow n hn j)
      refine ⟨y, ?_⟩; ext i; have hi_lt := i.isLt; have hne40 : n - 4 ≠ 0 := by omega
      by_cases hi0 : i.val = 0
      · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0, ss_mulVec_gt4 hn5]
        simp only [ite_eq_right (by decide : (0 : ℕ) ≠ 1), ite_eq_right (by decide : (0 : ℕ) ≠ 2),
          ite_eq_right (by omega : (0 : ℕ) ≠ n - 1), ite_eq_right (by omega : (0 : ℕ) ≠ n - 2),
          true_or, ↓reduceIte]; exact h0.symm
      · by_cases hin : i.val = n
        · rw [show i = ⟨n, by omega⟩ from Fin.ext hin, ss_mulVec_gt4 hn5]
          simp only [ite_eq_right (by omega : n ≠ 1), ite_eq_right (by omega : n ≠ 2),
            ite_eq_right (by omega : n ≠ n - 1), ite_eq_right (by omega : n ≠ n - 2),
            or_true, ↓reduceIte]; exact hn0.symm
        · by_cases hi2 : i.val = 2
          · rw [show i = ⟨2, by omega⟩ from Fin.ext hi2, ss_mulVec_gt4 hn5]
            simp only [ite_eq_right (by decide : (2 : ℕ) ≠ 1), ↓reduceIte, y, ssPivotRow,
              ite_eq_right h4]; exact h2.symm
          · by_cases hin2 : i.val = n - 2
            · rw [show i = ⟨n - 2, by omega⟩ from Fin.ext hin2, ss_mulVec_gt4 hn5]
              simp only [ite_eq_right (by omega : n - 2 ≠ 1), ite_eq_right (by omega : n - 2 ≠ 2),
                ite_eq_right (by omega : n - 2 ≠ n - 1), ↓reduceIte, y, ssPivotRow,
                ite_eq_right h4, ite_eq_right hne40]; exact hn2.symm
            · by_cases hi1 : i.val = 1
              · have hpiv : ssPivotRow n hn ⟨0, by omega⟩ = i := by
                  simp only [ssPivotRow, ite_eq_right h4, ↓reduceIte]; exact Fin.ext hi1.symm
                rw [← hpiv, ss_mulVec_pivot hn y _]
              · by_cases hin1 : i.val = n - 1
                · have hpiv : ssPivotRow n hn ⟨n - 4, by omega⟩ = i := by
                    simp only [ssPivotRow, ite_eq_right h4, ite_eq_right hne40, ↓reduceIte]
                    exact Fin.ext hin1.symm
                  rw [← hpiv, ss_mulVec_pivot hn y _]
                · have hpiv : ssPivotRow n hn ⟨i.val - 2, by omega⟩ = i := by
                    simp only [ssPivotRow, ite_eq_right h4, ite_eq_right (by omega : i.val - 2 ≠ 0),
                      ite_eq_right (by omega : i.val - 2 ≠ n - 4)]
                    exact Fin.ext (by dsimp; omega)
                  rw [← hpiv, ss_mulVec_pivot hn y _]

/-- Simply supported boundary satisfaction for modes parameterized by
`simplySupportedBernsteinNullMatrix n`. -/
theorem isSimplySupportedBC_simplySupportedBernsteinNullMatrix {L : ℝ} (hL : L ≠ 0) {n : ℕ}
    (hn : 4 ≤ n) (y : Fin (n - 3) → ℝ) :
    IsSimplySupportedBC L (fun x ↦ ∑ k : Fin (n + 1),
      (simplySupportedBernsteinNullMatrix n *ᵥ y) k * (scaledBernsteinPoly L n k).eval x) :=
  (exists_simplySupportedBernsteinNullMatrix_mulVec_iff hL hn _).mp ⟨y, rfl⟩

/-- Positive definiteness of the simply-supported reduced Bernstein collocation Gram matrix. -/
theorem posDef_simplySupportedBernsteinReducedGram {L : ℝ} (hL : L ≠ 0) {n Nx : ℕ}
    (hn : 4 ≤ n) (hNx : n < Nx) {xInt : Fin Nx → ℝ} (hx : Function.Injective xInt) :
    ((simplySupportedBernsteinNullMatrix n)ᵀ * (bernsteinCollocationMatrix L n xInt)ᵀ *
      bernsteinCollocationMatrix L n xInt * simplySupportedBernsteinNullMatrix n).PosDef :=
  posDef_bernsteinReducedGram hL hNx hx (injective_simplySupportedBernsteinNullMatrix_mulVec hn)

end SimplySupportedBeam

end Papers.arxiv_2508_15343
