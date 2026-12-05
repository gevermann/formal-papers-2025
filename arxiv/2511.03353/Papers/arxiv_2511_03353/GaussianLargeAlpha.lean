module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Thomas Leblé,
"The hexagonal lattice is universally locally optimal", arXiv:2511.03353 (v1),
https://arxiv.org/abs/2511.03353. Original paper copyright (c) 2025 Thomas Leblé,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2511_03353.PeriodicDesign
public import Papers.arxiv_2511_03353.LatticeSumLargeAlpha
public import Papers.arxiv_2511_03353.GaussianMixture

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Large-`α` Gaussian Local Optimality Bounds (Lemma 3.2)

Formalization of Section 3.1 of `arXiv:2511.03353v1`
(`localopt_with_CM_all.tex`, Lemma 3.2 `lem:largealpha`):
- Gaussian Hessian quadratic form `hessGaussian` (`nab2pa`) and second-order Taylor integral
  representation `integral_gaussianFn_sub_eq_taylor` (`TaylorIntegral`).
- Lattice-series representation `gaussianEnergy_sub_hexSubmodule_eq_tsum` (`EaADPPEaAD`).
- First-shell large-`α` coercivity `firstShell_large_alpha_lb` (Claim 3.4
  `claim:AlphaLargeFirstShell`).
- Rough Hessian and Taylor-integral lower bounds `rough_hessian_lb` and
  `integral_gaussianFn_sub_ge_rough` (Claim 3.5 `RoughLBx`).
- Quantitative large-`α` lower bounds `exists_large_alpha_bounds` (Lemma 3.2 `lem:largealpha`,
  `quantitativealphaL1` and `quantitativealphaL2`).

All proofs use standard Lean axioms.

## Source correspondence

Corresponds to `localopt_with_CM_all.tex` (`arXiv:2511.03353v1`):
- `EaADPPEaAD`: `summable_integral_gaussianFn_sub`, `gaussianEnergy_sub_hexSubmodule_eq_tsum`.
- `TaylorIntegral`, `nab2pa`: `hessGaussian`, `hessGaussian_eq_sum_entry`,
  `integral_gaussianFn_sub_eq_taylor`.
- Claim 3.4 (`claim:AlphaLargeFirstShell`, `AlphaLargeFirstShell`): `firstShell_large_alpha_lb`.
- Claim 3.5 (`RoughLBx`): `rough_hessian_lb`, `integral_gaussianFn_sub_ge_rough`.
- Lemma 3.2 (`lem:largealpha`, `quantitativealphaL1`, `quantitativealphaL2`):
  `exists_large_alpha_bounds`.
-/

public section

namespace Papers.arxiv_2511_03353

open MeasureTheory Filter Topology
open scoped InnerProductSpace NNReal ENNReal

/-! ### Section 1: Gaussian Hessian and second-order Taylor integral (`TaylorIntegral`) -/

section HessianAndTaylor

/-- Quadratic form `∇² G_α(z)(u, u)` of the Hessian of the planar Gaussian `G_α` (`nab2pa`). -/
noncomputable def hessGaussian (α : ℝ) (z u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  2 * Real.pi * α * (2 * Real.pi * α * ⟪z, u⟫_ℝ ^ 2 - ‖u‖ ^ 2) *
    Real.exp (-Real.pi * α * ‖z‖ ^ 2)

theorem hessGaussian_def (α : ℝ) (z u : EuclideanSpace ℝ (Fin 2)) :
    hessGaussian α z u =
      2 * Real.pi * α * (2 * Real.pi * α * ⟪z, u⟫_ℝ ^ 2 - ‖u‖ ^ 2) *
        Real.exp (-Real.pi * α * ‖z‖ ^ 2) := by rfl

/-- Identification of `hessGaussian α z u` with the coordinate double sum
`∑_{a, b} ∂²_{ab} G_α(z) u_a u_b`. -/
theorem hessGaussian_eq_sum_entry (α : ℝ) (z u : EuclideanSpace ℝ (Fin 2)) :
    hessGaussian α z u =
      ∑ a : Fin 2, ∑ b : Fin 2, hessGaussianEntry α a b z * u a * u b := by
  rw [sum_hessGaussianEntry_mul, hessGaussian_def, gaussianFn_def]

private lemma norm_sq_add_smul (x u : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    ‖x + t • u‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, u⟫_ℝ * t + ‖u‖ ^ 2 * t ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

private lemma inner_add_smul_right (x u : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    ⟪x + t • u, u⟫_ℝ = ⟪x, u⟫_ℝ + t * ‖u‖ ^ 2 := by
  rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]

private lemma continuous_hessGaussian_line (α : ℝ) (x u : EuclideanSpace ℝ (Fin 2)) :
    Continuous fun t : ℝ ↦ hessGaussian α (x + t • u) u := by
  simp_rw [hessGaussian_def, inner_add_smul_right, norm_sq_add_smul]
  fun_prop

private lemma gaussianFn_sub_eq_taylor_pointwise (α : ℝ) (x u : EuclideanSpace ℝ (Fin 2)) :
    gaussianFn α (x + u) - gaussianFn α x =
      (-2 * Real.pi * α * gaussianFn α x) * ⟪x, u⟫_ℝ +
        ∫ t in (0 : ℝ)..1, (1 - t) * hessGaussian α (x + t • u) u := by
  let g : ℝ → ℝ := fun t ↦ Real.exp (-Real.pi * α * ‖x + t • u‖ ^ 2)
  let g' : ℝ → ℝ := fun t ↦ -2 * Real.pi * α * ⟪x + t • u, u⟫_ℝ * g t
  let F : ℝ → ℝ := fun t ↦ g t + (1 - t) * g' t
  have hlin : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ ⟪x + s • u, u⟫_ℝ) (‖u‖ ^ 2) t := fun t ↦ by
    have hfun : (fun s : ℝ ↦ ⟪x + s • u, u⟫_ℝ) = fun s : ℝ ↦ ⟪x, u⟫_ℝ + s * ‖u‖ ^ 2 :=
      funext (inner_add_smul_right x u)
    rw [hfun]
    exact (((hasDerivAt_id t).mul_const (‖u‖ ^ 2)).const_add ⟪x, u⟫_ℝ).congr_deriv (by ring)
  have hg : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t ↦ by
    have hq : HasDerivAt (fun s : ℝ ↦ -Real.pi * α * ‖x + s • u‖ ^ 2)
        (-2 * Real.pi * α * ⟪x + t • u, u⟫_ℝ) t := by
      have hfun : (fun s : ℝ ↦ -Real.pi * α * ‖x + s • u‖ ^ 2) =
          fun s : ℝ ↦ -Real.pi * α * (‖x‖ ^ 2 + 2 * ⟪x, u⟫_ℝ * s + ‖u‖ ^ 2 * s ^ 2) :=
        funext fun s ↦ by rw [norm_sq_add_smul]
      rw [hfun]
      have h1 := ((hasDerivAt_id t).const_mul (2 * ⟪x, u⟫_ℝ)).const_add (‖x‖ ^ 2)
      have h2 := (hasDerivAt_pow 2 t).const_mul (‖u‖ ^ 2)
      refine ((h1.add h2).const_mul (-Real.pi * α)).congr_deriv ?_
      rw [inner_add_smul_right]; ring
    exact hq.exp.congr_deriv (by dsimp only [g', g]; ring)
  have hg' : ∀ t : ℝ, HasDerivAt g' (hessGaussian α (x + t • u) u) t := fun t ↦ by
    have h1 := ((hlin t).const_mul (-2 * Real.pi * α)).mul (hg t)
    refine h1.congr_deriv ?_
    rw [hessGaussian_def]
    dsimp only [g', g]
    ring
  have hF : ∀ t : ℝ, HasDerivAt F ((1 - t) * hessGaussian α (x + t • u) u) t := fun t ↦ by
    have h1mt : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := (hasDerivAt_id t).const_sub 1
    exact ((hg t).add (h1mt.mul (hg' t))).congr_deriv (by ring)
  have hint : IntervalIntegrable (fun t : ℝ ↦ (1 - t) * hessGaussian α (x + t • u) u)
      volume 0 1 :=
    ((continuous_const.sub continuous_id).mul
      (continuous_hessGaussian_line α x u)).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hF t) hint
  have hF1 : F 1 = gaussianFn α (x + u) := by
    dsimp only [F, g]
    rw [gaussianFn_def, sub_self, zero_mul, add_zero, one_smul]
  have hF0 : F 0 = gaussianFn α x + (-2 * Real.pi * α * gaussianFn α x) * ⟪x, u⟫_ℝ := by
    dsimp only [F, g, g']
    rw [gaussianFn_def, sub_zero, one_mul, zero_smul, add_zero]
    ring
  rw [hF1, hF0] at hftc
  linarith

private lemma continuous_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun t : ℝ ↦ ∑ i ∈ s, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_integral_hessGaussian_line (α : ℝ) (N : ℕ)
    (p : hexSubmodule → EuclideanSpace ℝ (Fin 2)) (x : hexSubmodule) :
    Continuous fun t : ℝ ↦
      ∫ u, hessGaussian α ((x : EuclideanSpace ℝ (Fin 2)) + t • u) u
        ∂(relDispMeasure N p x) := by
  simp_rw [integral_relDispMeasure, smul_eq_mul]
  exact continuous_const.mul (continuous_finset_sum_real _ _ fun x' _ ↦
    continuous_hessGaussian_line α (x : EuclideanSpace ℝ (Fin 2)) (p (x' + x) - p x'))

private lemma integral_one_sub_zero_one : ∫ t in (0 : ℝ)..1, (1 - t) = 1 / 2 := by
  have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ s - s ^ 2 / 2) (1 - t) t := fun t ↦
    ((hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).div_const 2)).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
    ((continuous_const.sub continuous_id).intervalIntegrable 0 1)]
  norm_num

private lemma intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (a b : ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t : ℝ ↦ ∑ i ∈ s, f i t) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x t hxt ih =>
    simp_rw [Finset.sum_insert hxt]
    exact (hf x (Finset.mem_insert_self x t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (a b : ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ t in a..b, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x t hxt ih =>
    simp_rw [Finset.sum_insert hxt]
    rw [intervalIntegral.integral_add (hf x (Finset.mem_insert_self x t))
      (intervalIntegrable_finset_sum t f a b fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Second-order Taylor integral identity (`TaylorIntegral`) for the `Q_x`-average of
`G_α(x + u) - G_α(x)`, using centeredness of `relDispMeasure` (`rem:alwayscentered`). -/
theorem integral_gaussianFn_sub_eq_taylor (α : ℝ) {N : ℕ} (hN : 0 < N)
    {p : hexSubmodule → EuclideanSpace ℝ (Fin 2)} (hp : IsLatticePeriodic N p)
    (x : hexSubmodule) :
    ∫ u, (gaussianFn α ((x : EuclideanSpace ℝ (Fin 2)) + u) -
        gaussianFn α (x : EuclideanSpace ℝ (Fin 2))) ∂(relDispMeasure N p x) =
      ∫ t in (0 : ℝ)..1, (1 - t) *
        ∫ u, hessGaussian α ((x : EuclideanSpace ℝ (Fin 2)) + t • u) u
          ∂(relDispMeasure N p x) := by
  rw [integral_relDispMeasure, smul_eq_mul]
  rw [Finset.sum_congr rfl fun x' _ ↦
    gaussianFn_sub_eq_taylor_pointwise α (x : EuclideanSpace ℝ (Fin 2)) (p (x' + x) - p x')]
  rw [Finset.sum_add_distrib]
  have hlin0 : ∑ x' ∈ periodFundDomain N,
      (-2 * Real.pi * α * gaussianFn α (x : EuclideanSpace ℝ (Fin 2))) *
        ⟪(x : EuclideanSpace ℝ (Fin 2)), p (x' + x) - p x'⟫_ℝ = 0 := by
    rw [← Finset.mul_sum, ← inner_sum, sum_periodFundDomain_sub_eq_zero hN hp x, inner_zero_right,
      mul_zero]
  rw [hlin0, zero_add]
  have hint : ∀ x' ∈ periodFundDomain N,
      IntervalIntegrable
        (fun t : ℝ ↦ (1 - t) * hessGaussian α ((x : EuclideanSpace ℝ (Fin 2)) +
          t • (p (x' + x) - p x')) (p (x' + x) - p x'))
        volume 0 1 := fun x' _ ↦
    ((continuous_const.sub continuous_id).mul
      (continuous_hessGaussian_line α (x : EuclideanSpace ℝ (Fin 2))
        (p (x' + x) - p x'))).intervalIntegrable 0 1
  rw [← intervalIntegral_finset_sum _ _ 0 1 hint, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [integral_relDispMeasure, smul_eq_mul, ← Finset.mul_sum]
  ring

end HessianAndTaylor

/-! ### Section 2: Lattice-series difference identity (`EaADPPEaAD`) -/

section EnergyDifferenceSeries

private lemma integral_gaussianFn_sub_eq_sub (α : ℝ) {N : ℕ} (hN : 0 < N)
    (p : hexSubmodule → EuclideanSpace ℝ (Fin 2)) (x : hexSubmodule) :
    ∫ u, (gaussianFn α ((x : EuclideanSpace ℝ (Fin 2)) + u) -
        gaussianFn α (x : EuclideanSpace ℝ (Fin 2))) ∂(relDispMeasure N p x) =
      (∫ u, gaussianPot α ‖(x : EuclideanSpace ℝ (Fin 2)) + u‖ ∂(relDispMeasure N p x)) -
        gaussianPot α ‖(x : EuclideanSpace ℝ (Fin 2))‖ := by
  have hN2 : (N : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hN.ne')
  simp_rw [gaussianFn_eq_gaussianPot]
  rw [integral_relDispMeasure, integral_relDispMeasure, smul_eq_mul, smul_eq_mul,
    Finset.sum_sub_distrib, Finset.sum_const, card_periodFundDomain, nsmul_eq_mul, Nat.cast_pow,
    mul_sub, inv_mul_cancel_left₀ hN2]

private lemma gaussianPot_antitoneOn {α : ℝ} (hα : 0 < α) :
    AntitoneOn (gaussianPot α) (Set.Ioi 0) := fun r₁ hr₁ r₂ hr₂ hle ↦ by
  rw [gaussianPot_def, gaussianPot_def]
  exact Real.exp_le_exp.mpr (by
    have hsq : r₁ ^ 2 ≤ r₂ ^ 2 :=
      sq_le_sq' (by linarith [Set.mem_Ioi.mp hr₁, Set.mem_Ioi.mp hr₂]) hle
    have hpa : 0 < Real.pi * α := mul_pos Real.pi_pos hα
    nlinarith)

/-- Summability of the per-vector Gaussian energy differences over `A₂ \ {0}`. -/
theorem summable_integral_gaussianFn_sub {α : ℝ} (hα : 0 < α) {N : ℕ} (hN : 0 < N)
    {p : hexSubmodule → EuclideanSpace ℝ (Fin 2)} {M : ℝ} (hM : M < rStar / 2)
    (hp : ∀ x : hexSubmodule, ‖p x‖ ≤ M) :
    Summable fun x : {x : hexSubmodule // x ≠ 0} ↦
      ∫ u, (gaussianFn α ((x.1 : EuclideanSpace ℝ (Fin 2)) + u) -
        gaussianFn α (x.1 : EuclideanSpace ℝ (Fin 2))) ∂(relDispMeasure N p x.1) := by
  have hc_pos : 0 < 1 - 2 * M / rStar := by rw [sub_pos, div_lt_one rStar_pos]; linarith
  have hsum_p := summable_integral_relDispMeasure_of_periodic hN hM hp
    (fun _ _ ↦ by rw [gaussianPot_def]; positivity) (gaussianPot_antitoneOn hα)
    ((summable_gaussianPot_hexSubmodule hα hc_pos).subtype (fun x : hexSubmodule ↦ x ≠ 0))
  have hsum_0 : Summable fun x : {x : hexSubmodule // x ≠ 0} ↦
      gaussianPot α ‖(x.1 : EuclideanSpace ℝ (Fin 2))‖ :=
    ((summable_gaussianPot_hexSubmodule hα one_pos).subtype (fun x : hexSubmodule ↦ x ≠ 0)).congr
      fun x ↦ by simp [one_mul]
  refine (hsum_p.sub hsum_0).congr fun x ↦ ?_
  exact (integral_gaussianFn_sub_eq_sub α hN p x.1).symm

/-- Energy-difference series identity (`EaADPPEaAD`):
`E_α(A₂ + p) - E_α(A₂) = ∑'_{x ∈ A₂ \ {0}} ∫ (G_α(x + u) - G_α(x)) dQ_x(u)`. -/
theorem gaussianEnergy_sub_hexSubmodule_eq_tsum {α : ℝ} (hα : 0 < α) {N : ℕ} (hN : 0 < N)
    {p : hexSubmodule → EuclideanSpace ℝ (Fin 2)} (hp_per : IsLatticePeriodic N p)
    {M : ℝ} (hM : M < rStar / 2) (hp : ∀ x : hexSubmodule, ‖p x‖ ≤ M) :
    (gaussianEnergy α (perturbedLattice p)).toReal -
        (gaussianEnergy α (hexSubmodule : Set (EuclideanSpace ℝ (Fin 2)))).toReal =
      ∑' x : {x : hexSubmodule // x ≠ 0},
        ∫ u, (gaussianFn α ((x.1 : EuclideanSpace ℝ (Fin 2)) + u) -
          gaussianFn α (x.1 : EuclideanSpace ℝ (Fin 2))) ∂(relDispMeasure N p x.1) := by
  have hc_pos : 0 < 1 - 2 * M / rStar := by rw [sub_pos, div_lt_one rStar_pos]; linarith
  have hsum_p := summable_integral_relDispMeasure_of_periodic hN hM hp
    (fun _ _ ↦ by rw [gaussianPot_def]; positivity) (gaussianPot_antitoneOn hα)
    ((summable_gaussianPot_hexSubmodule hα hc_pos).subtype (fun x : hexSubmodule ↦ x ≠ 0))
  have hsum_0 : Summable fun x : {x : hexSubmodule // x ≠ 0} ↦
      gaussianPot α ‖(x.1 : EuclideanSpace ℝ (Fin 2))‖ :=
    ((summable_gaussianPot_hexSubmodule hα one_pos).subtype (fun x : hexSubmodule ↦ x ≠ 0)).congr
      fun x ↦ by simp [one_mul]
  rw [gaussianEnergy_perturbedLattice_of_periodic hα hN hp_per hM hp,
    gaussianEnergy_hexSubmodule hα, EReal.toReal_coe, EReal.toReal_coe,
    ← hsum_p.tsum_sub hsum_0]
  exact tsum_congr fun x ↦ (integral_gaussianFn_sub_eq_sub α hN p x.1).symm

end EnergyDifferenceSeries

/-! ### Section 3: First-shell lower bound (Claim 3.4) and rough Hessian bound (Claim 3.5) -/

section FirstShellAndRoughBounds

/-- Claim 3.4 (`claim:AlphaLargeFirstShell`): coercivity of the first-shell Taylor integrand
for sufficiently large `α`. -/
theorem firstShell_large_alpha_lb (C : ℝ) :
    ∃ c > 0, ∃ α₀ ≥ (1 : ℝ), ∀ α ≥ α₀, ∀ {N : ℕ}, 0 < N →
      ∀ {p : hexSubmodule → EuclideanSpace ℝ (Fin 2)}, IsLatticePeriodic N p →
        c * α * Real.exp (-Real.pi * α * rStar ^ 2) * firstShellSize N p ≤
          ∑ s ∈ firstShellSubmodule, ∫ u,
            (Real.pi * α * ⟪(s : EuclideanSpace ℝ (Fin 2)), u⟫_ℝ ^ 2 *
                Real.exp (-Real.pi * α * ‖(s : EuclideanSpace ℝ (Fin 2))‖ ^ 2 -
                  C * ‖(s : EuclideanSpace ℝ (Fin 2))‖ - C) -
              (C + 1) * ‖u‖ ^ 2 *
                Real.exp (-Real.pi * α * ‖(s : EuclideanSpace ℝ (Fin 2))‖ ^ 2 +
                  C * ‖(s : EuclideanSpace ℝ (Fin 2))‖))
            ∂(relDispMeasure N p s) := by
  let c₀ : ℝ := (Real.pi / 4) * rStar ^ 2 * Real.exp (-C * rStar - C)
  have hc₀_pos : 0 < c₀ := by positivity [Real.pi_pos, rStar_pos]
  let α₀ : ℝ := max 1 (2 * (C + 1) * Real.exp (C * rStar) / c₀)
  refine ⟨c₀ / 2, half_pos hc₀_pos, α₀, le_max_left _ _, fun α hα N hN p hp ↦ ?_⟩
  have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hα)
  have h2design := periodic_two_design_integral_ineq
    ⟨hexSigma, mem_hexSubmodule_iff.mpr ⟨![1, 0], by simp⟩⟩ hN hp
  rw [← firstShellSubmodule_def, ← firstShellSize_def] at h2design
  change (1 / 4 : ℝ) * ‖hexSigma‖ ^ 2 * firstShellSize N p ≤ _ at h2design
  rw [norm_hexSigma] at h2design
  have hsum_split :
      ∑ s ∈ firstShellSubmodule, ∫ u,
        (Real.pi * α * ⟪(s : EuclideanSpace ℝ (Fin 2)), u⟫_ℝ ^ 2 *
            Real.exp (-Real.pi * α * ‖(s : EuclideanSpace ℝ (Fin 2))‖ ^ 2 -
              C * ‖(s : EuclideanSpace ℝ (Fin 2))‖ - C) -
          (C + 1) * ‖u‖ ^ 2 *
            Real.exp (-Real.pi * α * ‖(s : EuclideanSpace ℝ (Fin 2))‖ ^ 2 +
              C * ‖(s : EuclideanSpace ℝ (Fin 2))‖))
        ∂(relDispMeasure N p s) =
      (Real.pi * α * Real.exp (-Real.pi * α * rStar ^ 2 - C * rStar - C)) *
          (∑ s ∈ firstShellSubmodule,
            ∫ u, ⟪(s : EuclideanSpace ℝ (Fin 2)), u⟫_ℝ ^ 2 ∂(relDispMeasure N p s)) -
        ((C + 1) * Real.exp (-Real.pi * α * rStar ^ 2 + C * rStar)) * firstShellSize N p := by
    rw [firstShellSize_def, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hns : ‖(s : EuclideanSpace ℝ (Fin 2))‖ = rStar :=
      (mem_firstHexShell_iff.mp (mem_firstShellSubmodule_iff.mp hs)).2
    simp_rw [hns, integral_relDispMeasure, smul_eq_mul]
    rw [Finset.sum_sub_distrib, mul_sub]
    congr 1
    · rw [mul_left_comm]; congr 1
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x' _ ↦ by ring
    · rw [mul_left_comm]; congr 1
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x' _ ↦ by ring
  rw [hsum_split]
  have hterm1 :
      c₀ * α * Real.exp (-Real.pi * α * rStar ^ 2) * firstShellSize N p ≤
        (Real.pi * α * Real.exp (-Real.pi * α * rStar ^ 2 - C * rStar - C)) *
          (∑ s ∈ firstShellSubmodule,
            ∫ u, ⟪(s : EuclideanSpace ℝ (Fin 2)), u⟫_ℝ ^ 2 ∂(relDispMeasure N p s)) := by
    have hmul := mul_le_mul_of_nonneg_left h2design
      (by positivity [Real.pi_pos, hα_pos] :
        0 ≤ Real.pi * α * Real.exp (-Real.pi * α * rStar ^ 2 - C * rStar - C))
    refine le_trans ?_ hmul
    have hexp : Real.exp (-Real.pi * α * rStar ^ 2 - C * rStar - C) =
        Real.exp (-Real.pi * α * rStar ^ 2) * Real.exp (-C * rStar - C) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]; dsimp only [c₀]; linarith
  have hexp2 : Real.exp (-Real.pi * α * rStar ^ 2 + C * rStar) =
      Real.exp (-Real.pi * α * rStar ^ 2) * Real.exp (C * rStar) := Real.exp_add _ _
  have hα_ge : 2 * (C + 1) * Real.exp (C * rStar) / c₀ ≤ α := (le_max_right _ _).trans hα
  have hlin : (C + 1) * Real.exp (C * rStar) ≤ (c₀ / 2) * α := by
    have h1 := (div_le_iff₀ hc₀_pos).mp hα_ge
    linarith
  have hterm2 :
      ((C + 1) * Real.exp (-Real.pi * α * rStar ^ 2 + C * rStar)) * firstShellSize N p ≤
        (c₀ / 2) * α * Real.exp (-Real.pi * α * rStar ^ 2) * firstShellSize N p := by
    rw [hexp2]
    have hnn : 0 ≤ Real.exp (-Real.pi * α * rStar ^ 2) * firstShellSize N p :=
      mul_nonneg (Real.exp_pos _).le (firstShellSize_nonneg N p)
    nlinarith [mul_le_mul_of_nonneg_right hlin hnn]
  linarith

/-- Claim 3.5 (`RoughLBx`): rough pointwise lower bound on the integrated Hessian kernel
when `relDispMeasure N p x` is supported on the closed ball of radius `ε`. -/
theorem rough_hessian_lb {α : ℝ} (hα : 0 < α) {N : ℕ}
    {p : hexSubmodule → EuclideanSpace ℝ (Fin 2)} (x : hexSubmodule)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hsupp : ∀ x' : hexSubmodule, ‖p (x' + x) - p x'‖ ≤ ε) :
    -(Real.exp (-Real.pi * α * ‖(x : EuclideanSpace ℝ (Fin 2))‖ ^ 2 +
        2 * Real.pi * α * ‖(x : EuclideanSpace ℝ (Fin 2))‖ * ε) *
        ∫ u, ‖u‖ ^ 2 ∂(relDispMeasure N p x)) ≤
      ∫ u, (2 * Real.pi * α * ⟪(x : EuclideanSpace ℝ (Fin 2)) + t • u, u⟫_ℝ ^ 2 - ‖u‖ ^ 2) *
        Real.exp (-Real.pi * α * ‖(x : EuclideanSpace ℝ (Fin 2)) + t • u‖ ^ 2)
        ∂(relDispMeasure N p x) := by
  let xv : EuclideanSpace ℝ (Fin 2) := (x : EuclideanSpace ℝ (Fin 2))
  simp_rw [integral_relDispMeasure, smul_eq_mul]
  rw [← neg_mul, mul_left_comm, Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x' _ ↦ ?_)
    (inv_nonneg.mpr (sq_nonneg (N : ℝ)))
  let u := p (x' + x) - p x'
  have hu : ‖u‖ ≤ ε := hsupp x'
  have hcs : -(‖xv‖ * ε) ≤ ⟪xv, u⟫_ℝ := by
    have h1 := (abs_le.mp (abs_real_inner_le_norm xv u)).1
    nlinarith [norm_nonneg xv]
  have hnorm_ge : ‖xv‖ ^ 2 - 2 * ‖xv‖ * ε ≤ ‖xv + t • u‖ ^ 2 := by
    rw [norm_sq_add_smul]
    have htu : -(‖xv‖ * ε) ≤ t * ⟪xv, u⟫_ℝ := by
      have h1 : t * (-(‖xv‖ * ε)) ≤ t * ⟪xv, u⟫_ℝ := mul_le_mul_of_nonneg_left hcs ht.1
      have h2 : t * (‖xv‖ * ε) ≤ 1 * (‖xv‖ * ε) :=
        mul_le_mul_of_nonneg_right ht.2 (mul_nonneg (norm_nonneg xv) hε)
      linarith
    nlinarith [sq_nonneg (t * ‖u‖)]
  have hexp_le : Real.exp (-Real.pi * α * ‖xv + t • u‖ ^ 2) ≤
      Real.exp (-Real.pi * α * ‖xv‖ ^ 2 + 2 * Real.pi * α * ‖xv‖ * ε) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_pos Real.pi_pos hα])
  have hpos_term : 0 ≤ 2 * Real.pi * α * ⟪xv + t • u, u⟫_ℝ ^ 2 *
      Real.exp (-Real.pi * α * ‖xv + t • u‖ ^ 2) := by positivity [Real.pi_pos, hα]
  have hneg_term : -(Real.exp (-Real.pi * α * ‖xv‖ ^ 2 + 2 * Real.pi * α * ‖xv‖ * ε) * ‖u‖ ^ 2) ≤
      -(‖u‖ ^ 2 * Real.exp (-Real.pi * α * ‖xv + t • u‖ ^ 2)) := by
    nlinarith [mul_le_mul_of_nonneg_right hexp_le (sq_nonneg ‖u‖)]
  change -(Real.exp (-Real.pi * α * ‖xv‖ ^ 2 + 2 * Real.pi * α * ‖xv‖ * ε)) * ‖u‖ ^ 2 ≤
    (2 * Real.pi * α * ⟪xv + t • u, u⟫_ℝ ^ 2 - ‖u‖ ^ 2) *
      Real.exp (-Real.pi * α * ‖xv + t • u‖ ^ 2)
  linarith

/-- Integrated form of Claim 3.5 (`RoughLBx`): integrating `rough_hessian_lb` against
`2 * π * α * (1 - t)` over `t ∈ [0, 1]` yields a lower bound on
`∫ (G_α(x + u) - G_α(x)) dQ_x(u)`. -/
theorem integral_gaussianFn_sub_ge_rough {α : ℝ} (hα : 0 < α) {N : ℕ} (hN : 0 < N)
    {p : hexSubmodule → EuclideanSpace ℝ (Fin 2)} (hp : IsLatticePeriodic N p)
    (x : hexSubmodule) {ε : ℝ} (hε : 0 ≤ ε)
    (hsupp : ∀ x' : hexSubmodule, ‖p (x' + x) - p x'‖ ≤ ε) :
    -(Real.pi * α * Real.exp (-Real.pi * α * ‖(x : EuclideanSpace ℝ (Fin 2))‖ ^ 2 +
        2 * Real.pi * α * ‖(x : EuclideanSpace ℝ (Fin 2))‖ * ε) *
        ∫ u, ‖u‖ ^ 2 ∂(relDispMeasure N p x)) ≤
      ∫ u, (gaussianFn α ((x : EuclideanSpace ℝ (Fin 2)) + u) -
        gaussianFn α (x : EuclideanSpace ℝ (Fin 2))) ∂(relDispMeasure N p x) := by
  let xv : EuclideanSpace ℝ (Fin 2) := (x : EuclideanSpace ℝ (Fin 2))
  let B : ℝ := Real.exp (-Real.pi * α * ‖xv‖ ^ 2 + 2 * Real.pi * α * ‖xv‖ * ε) *
    ∫ u, ‖u‖ ^ 2 ∂(relDispMeasure N p x)
  rw [integral_gaussianFn_sub_eq_taylor α hN hp x]
  have hint_lhs : IntervalIntegrable (fun t : ℝ ↦ (1 - t) * (-(2 * Real.pi * α * B))) volume 0 1 :=
    ((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 1
  have hint_rhs : IntervalIntegrable
      (fun t : ℝ ↦ (1 - t) * ∫ u, hessGaussian α (xv + t • u) u ∂(relDispMeasure N p x))
      volume 0 1 :=
    ((continuous_const.sub continuous_id).mul
      (continuous_integral_hessGaussian_line α N p x)).intervalIntegrable 0 1
  have hmono : ∫ t in (0 : ℝ)..1, (1 - t) * (-(2 * Real.pi * α * B)) ≤
      ∫ t in (0 : ℝ)..1, (1 - t) *
        ∫ u, hessGaussian α (xv + t • u) u ∂(relDispMeasure N p x) := by
    refine intervalIntegral.integral_mono_on zero_le_one hint_lhs hint_rhs fun t ht ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr ht.2)
    have hrough := rough_hessian_lb (N := N) hα x ht hε hsupp
    have hpull : ∫ u, hessGaussian α (xv + t • u) u ∂(relDispMeasure N p x) =
        2 * Real.pi * α * ∫ u,
          (2 * Real.pi * α * ⟪xv + t • u, u⟫_ℝ ^ 2 - ‖u‖ ^ 2) *
            Real.exp (-Real.pi * α * ‖xv + t • u‖ ^ 2) ∂(relDispMeasure N p x) := by
      simp_rw [hessGaussian_def, integral_relDispMeasure, smul_eq_mul, mul_assoc,
        ← Finset.mul_sum]
      ring
    rw [hpull]
    have hmul := mul_le_mul_of_nonneg_left hrough (by positivity [Real.pi_pos, hα] :
      0 ≤ 2 * Real.pi * α)
    dsimp only [B]; linarith
  rw [intervalIntegral.integral_mul_const, integral_one_sub_zero_one] at hmono
  dsimp only [B] at hmono
  linarith

end FirstShellAndRoughBounds

/-! ### Section 4: Second-shell gap, pointwise Taylor bound, and Lemma 3.2 -/

section LargeAlphaMain

private lemma best_worst_hessian_pointwise {α : ℝ} (hα : 1 ≤ α)
    (x u : EuclideanSpace ℝ (Fin 2)) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hu : ‖u‖ ≤ 2 / α) :
    Real.pi * α * ⟪x, u⟫_ℝ ^ 2 *
        Real.exp (-Real.pi * α * ‖x‖ ^ 2 - (16 * Real.pi) * ‖x‖ - 16 * Real.pi) -
      (16 * Real.pi + 1) * ‖u‖ ^ 2 *
        Real.exp (-Real.pi * α * ‖x‖ ^ 2 + (16 * Real.pi) * ‖x‖) ≤
      (2 * Real.pi * α * ⟪x + t • u, u⟫_ℝ ^ 2 - ‖u‖ ^ 2) *
        Real.exp (-Real.pi * α * ‖x + t • u‖ ^ 2) := by
  have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one hα
  have hαu2 : α * ‖u‖ ^ 2 ≤ 4 := by
    have hsq : ‖u‖ ^ 2 ≤ (2 / α) ^ 2 := pow_le_pow_left₀ (norm_nonneg u) hu 2
    have hmul := mul_le_mul_of_nonneg_left hsq hα_pos.le
    have hrew : α * (2 / α) ^ 2 = 4 / α := by field_simp [hα_pos.ne']; ring
    rw [hrew] at hmul
    exact hmul.trans (by rw [div_le_iff₀ hα_pos]; linarith)
  have hfactor : Real.pi * α * ⟪x, u⟫_ℝ ^ 2 - (16 * Real.pi + 1) * ‖u‖ ^ 2 ≤
      2 * Real.pi * α * ⟪x + t • u, u⟫_ℝ ^ 2 - ‖u‖ ^ 2 := by
    have hinner : ⟪x + t • u, u⟫_ℝ ^ 2 ≥ ⟪x, u⟫_ℝ ^ 2 - 2 * |⟪x, u⟫_ℝ| * ‖u‖ ^ 2 := by
      rw [inner_add_smul_right]
      have h1 : -|⟪x, u⟫_ℝ| ≤ t * ⟪x, u⟫_ℝ := by
        have hneg : -|⟪x, u⟫_ℝ| ≤ ⟪x, u⟫_ℝ := neg_abs_le _
        have hm := mul_le_mul_of_nonneg_left hneg ht.1
        nlinarith [ht.2, abs_nonneg ⟪x, u⟫_ℝ]
      nlinarith [sq_nonneg (t * ‖u‖ ^ 2), sq_nonneg ‖u‖]
    have hyoung : 4 * |⟪x, u⟫_ℝ| * ‖u‖ ^ 2 ≤ ⟪x, u⟫_ℝ ^ 2 + 4 * ‖u‖ ^ 4 := by
      have hsq : 0 ≤ (|⟪x, u⟫_ℝ| - 2 * ‖u‖ ^ 2) ^ 2 := sq_nonneg _
      have hexp : (|⟪x, u⟫_ℝ| - 2 * ‖u‖ ^ 2) ^ 2 =
          ⟪x, u⟫_ℝ ^ 2 - 4 * |⟪x, u⟫_ℝ| * ‖u‖ ^ 2 + 4 * ‖u‖ ^ 4 := by
        rw [sub_sq, sq_abs]; ring
      linarith
    have hu4 : 4 * Real.pi * α * ‖u‖ ^ 4 ≤ 16 * Real.pi * ‖u‖ ^ 2 := by
      calc 4 * Real.pi * α * ‖u‖ ^ 4
          = (4 * Real.pi * ‖u‖ ^ 2) * (α * ‖u‖ ^ 2) := by ring
        _ ≤ (4 * Real.pi * ‖u‖ ^ 2) * 4 :=
            mul_le_mul_of_nonneg_left hαu2 (by positivity [Real.pi_pos])
        _ = 16 * Real.pi * ‖u‖ ^ 2 := by ring
    have hpa : 0 < Real.pi * α := mul_pos Real.pi_pos hα_pos
    nlinarith
  have hexp_lo :
      -Real.pi * α * ‖x‖ ^ 2 - (16 * Real.pi) * ‖x‖ - 16 * Real.pi ≤
        -Real.pi * α * ‖x + t • u‖ ^ 2 := by
    rw [norm_sq_add_smul]
    have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
    have h1 : ‖u‖ ^ 2 * t ^ 2 ≤ ‖u‖ ^ 2 := by nlinarith [sq_nonneg ‖u‖]
    have h2 : Real.pi * α * (‖u‖ ^ 2 * t ^ 2) ≤ 4 * Real.pi := by
      have hm := mul_le_mul_of_nonneg_left h1 hα_pos.le
      nlinarith [Real.pi_pos, hαu2]
    have h3 : 2 * Real.pi * α * t * ⟪x, u⟫_ℝ ≤ 4 * Real.pi * ‖x‖ := by
      have hcs : ⟪x, u⟫_ℝ ≤ ‖x‖ * ‖u‖ := real_inner_le_norm x u
      have hαu : α * ‖u‖ ≤ 2 := by
        have hm := mul_le_mul_of_nonneg_left hu hα_pos.le
        rwa [mul_div_cancel₀ _ hα_pos.ne'] at hm
      have hxu : α * ⟪x, u⟫_ℝ ≤ 2 * ‖x‖ := by
        nlinarith [mul_le_mul_of_nonneg_left hcs hα_pos.le, norm_nonneg x]
      have ht1 : t * (α * ⟪x, u⟫_ℝ) ≤ 2 * ‖x‖ := by
        nlinarith [mul_le_mul_of_nonneg_left hxu ht.1, ht.2, norm_nonneg x]
      nlinarith [Real.pi_pos]
    nlinarith [Real.pi_pos, norm_nonneg x]
  have hexp_hi :
      -Real.pi * α * ‖x + t • u‖ ^ 2 ≤
        -Real.pi * α * ‖x‖ ^ 2 + (16 * Real.pi) * ‖x‖ := by
    rw [norm_sq_add_smul]
    have hαu : α * ‖u‖ ≤ 2 := by
      have hm := mul_le_mul_of_nonneg_left hu hα_pos.le
      rwa [mul_div_cancel₀ _ hα_pos.ne'] at hm
    have hcs : -(‖x‖ * ‖u‖) ≤ ⟪x, u⟫_ℝ := (abs_le.mp (abs_real_inner_le_norm x u)).1
    have hxu : -(2 * ‖x‖) ≤ α * ⟪x, u⟫_ℝ := by
      nlinarith [mul_le_mul_of_nonneg_left hcs hα_pos.le, norm_nonneg x]
    have ht1 : -(2 * ‖x‖) ≤ t * (α * ⟪x, u⟫_ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_left hxu ht.1, ht.2, norm_nonneg x]
    have hpi_t : -(4 * Real.pi * ‖x‖) ≤ 2 * Real.pi * (t * (α * ⟪x, u⟫_ℝ)) := by
      nlinarith [Real.pi_pos]
    have hu2t2 : 0 ≤ Real.pi * α * (‖u‖ ^ 2 * t ^ 2) := by positivity [Real.pi_pos, hα_pos]
    nlinarith [Real.pi_pos, norm_nonneg x]
  have he_lo := Real.exp_le_exp.mpr hexp_lo
  have he_hi := Real.exp_le_exp.mpr hexp_hi
  have h1 := mul_le_mul_of_nonneg_right hfactor (Real.exp_pos (-Real.pi * α * ‖x + t • u‖ ^ 2)).le
  rw [sub_mul] at h1
  have h2 := mul_le_mul_of_nonneg_left he_lo
    (by positivity [Real.pi_pos, hα_pos] : 0 ≤ Real.pi * α * ⟪x, u⟫_ℝ ^ 2)
  have h3 := mul_le_mul_of_nonneg_left he_hi
    (by positivity [Real.pi_pos] : 0 ≤ (16 * Real.pi + 1) * ‖u‖ ^ 2)
  linarith

private lemma three_rStar_sq_le_of_not_mem_firstShell {x : hexSubmodule} (hx0 : x ≠ 0)
    (hx1 : x ∉ firstShellSubmodule) :
    3 * rStar ^ 2 ≤ ‖(x : EuclideanSpace ℝ (Fin 2))‖ ^ 2 := by
  obtain ⟨⟨a, b⟩, rfl⟩ := hexPoint_surjective x
  have hnorm_sq : ‖(hexPoint a b : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
      rStar ^ 2 * (((a ^ 2 + a * b + b ^ 2 : ℤ) : ℝ)) := by
    rw [hexPoint_def]; dsimp only
    rw [← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ, norm_sq_hex_combo]
    push_cast; ring
  let q : ℤ := a ^ 2 + a * b + b ^ 2
  have h4q : 4 * q = (2 * a + b) ^ 2 + 3 * b ^ 2 := by dsimp only [q]; ring
  have hq_nn : 0 ≤ q := by nlinarith [sq_nonneg (2 * a + b), sq_nonneg b]
  have hq_ne0 : q ≠ 0 := fun h0 ↦ by
    have hb0 : b = 0 := by nlinarith [sq_nonneg (2 * a + b)]
    have ha0 : a = 0 := by nlinarith
    exact hx0 (by dsimp only; rw [ha0, hb0, hexPoint_zero_zero])
  have hq_ne1 : q ≠ 1 := fun h1 ↦ by
    apply hx1
    rw [mem_firstShellSubmodule_iff, mem_firstHexShell_iff]
    refine ⟨(hexPoint a b).2, ?_⟩
    have hsq : ‖(hexPoint a b : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = rStar ^ 2 := by
      rw [hnorm_sq, show (a ^ 2 + a * b + b ^ 2 : ℤ) = 1 from h1]; simp
    nlinarith [norm_nonneg (hexPoint a b : EuclideanSpace ℝ (Fin 2)), rStar_pos]
  have hq_ne2 : q ≠ 2 := fun h2 ↦ by
    have h8 : (2 * a + b) ^ 2 + 3 * b ^ 2 = 8 := by linarith
    have hsq3 : ∀ k : ℤ, k ^ 2 % 3 = 0 ∨ k ^ 2 % 3 = 1 := fun k ↦ by
      have : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
      rcases this with h | h | h <;> rw [sq, Int.mul_emod, h] <;> norm_num
    rcases hsq3 (2 * a + b) with h | h <;> omega
  have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : (3 : ℤ) ≤ q)
  rw [hnorm_sq]
  nlinarith [sq_nonneg rStar]

private lemma summable_exp_neg_norm_sq :
    Summable fun x : hexSubmodule ↦ Real.exp (-‖(x : EuclideanSpace ℝ (Fin 2))‖ ^ 2) := by
  have h := summable_gaussianPot_hexSubmodule (α := Real.pi⁻¹) (inv_pos.mpr Real.pi_pos) one_pos
  refine h.congr fun x ↦ ?_
  rw [gaussianPot_def, one_mul]
  congr 1; field_simp [Real.pi_ne_zero]

private lemma tsum_exp_neg_norm_sq_pos :
    0 < ∑' x : hexSubmodule, Real.exp (-‖(x : EuclideanSpace ℝ (Fin 2))‖ ^ 2) := by
  have h0 := summable_exp_neg_norm_sq.le_tsum (0 : hexSubmodule) (fun _ _ ↦ (Real.exp_pos _).le)
  have h1 : Real.exp 0 ≤ ∑' x : hexSubmodule, Real.exp (-‖(x : EuclideanSpace ℝ (Fin 2))‖ ^ 2) := by
    simpa using h0
  exact lt_of_lt_of_le (Real.exp_pos 0) h1

private lemma tsum_subtype_le_tsum_hexSubmodule {P : hexSubmodule → Prop}
    {f : {x : hexSubmodule // P x} → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf_nn : ∀ x, 0 ≤ f x)
    (hf_le : ∀ x, f x ≤ C * Real.exp (-‖(x.1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2)) :
    Summable f ∧
      ∑' x, f x ≤ C * ∑' x : hexSubmodule, Real.exp (-‖(x : EuclideanSpace ℝ (Fin 2))‖ ^ 2) := by
  have hdom : Summable fun x : {x : hexSubmodule // P x} ↦
      C * Real.exp (-‖(x.1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2) :=
    (summable_exp_neg_norm_sq.subtype P).mul_left C
  have hf_sum : Summable f := Summable.of_nonneg_of_le hf_nn hf_le hdom
  refine ⟨hf_sum, ?_⟩
  have hsub : ∑' x : {x : hexSubmodule // P x},
        Real.exp (-‖(x.1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2) ≤
      ∑' x : hexSubmodule, Real.exp (-‖(x : EuclideanSpace ℝ (Fin 2))‖ ^ 2) :=
    Summable.tsum_le_tsum_of_inj Subtype.val Subtype.val_injective
      (fun _ _ ↦ (Real.exp_pos _).le) (fun _ ↦ le_rfl)
      (summable_exp_neg_norm_sq.subtype P) summable_exp_neg_norm_sq
  calc ∑' x, f x
      ≤ ∑' x : {x : hexSubmodule // P x},
          C * Real.exp (-‖(x.1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2) :=
        hf_sum.tsum_le_tsum hf_le hdom
    _ = C * ∑' x : {x : hexSubmodule // P x},
          Real.exp (-‖(x.1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2) := tsum_mul_left
    _ ≤ C * ∑' x : hexSubmodule, Real.exp (-‖(x : EuclideanSpace ℝ (Fin 2))‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsub hC

private lemma exp_neg_le_inv_of_pos {y : ℝ} (hy : 0 < y) : Real.exp (-y) ≤ y⁻¹ := by
  rw [Real.exp_neg]
  exact inv_anti₀ hy (by linarith [Real.add_one_le_exp y])

private noncomputable def latticeExpSum : ℝ :=
  ∑' x : hexSubmodule, Real.exp (-‖(x : EuclideanSpace ℝ (Fin 2))‖ ^ 2)

private lemma large_alpha_bound_small_pert {c₁ α : ℝ} (hc₁_pos : 0 < c₁) (hα_ge1 : 1 ≤ α)
    (hM_lt : α⁻¹ < rStar / 2) (hα_tail : 4 / rStar + 2 / Real.pi ≤ α)
    (hα_dom : (rStar ^ 2)⁻¹ * latticeExpSum * Real.exp (12 * Real.pi * rStar + 6 * rStar ^ 2) /
      (Real.pi * rStar ^ 2 * c₁) ≤ α)
    {N : ℕ} (hN : 0 < N) {p : hexSubmodule → EuclideanSpace ℝ (Fin 2)}
    (hp_per : IsLatticePeriodic N p) (hp_bd : ∀ x : hexSubmodule, ‖p x‖ ≤ α⁻¹)
    (hfirst : c₁ * α * Real.exp (-Real.pi * α * rStar ^ 2) * firstShellSize N p ≤
      ∑ s ∈ firstShellSubmodule, ∫ u,
        (Real.pi * α * ⟪(s : EuclideanSpace ℝ (Fin 2)), u⟫_ℝ ^ 2 *
            Real.exp (-Real.pi * α * ‖(s : EuclideanSpace ℝ (Fin 2))‖ ^ 2 -
              (16 * Real.pi) * ‖(s : EuclideanSpace ℝ (Fin 2))‖ - 16 * Real.pi) -
          (16 * Real.pi + 1) * ‖u‖ ^ 2 *
            Real.exp (-Real.pi * α * ‖(s : EuclideanSpace ℝ (Fin 2))‖ ^ 2 +
              (16 * Real.pi) * ‖(s : EuclideanSpace ℝ (Fin 2))‖))
        ∂(relDispMeasure N p s)) :
    (Real.pi * c₁ / 2) * Real.exp (-Real.pi * α * rStar ^ 2) * firstShellSize N p ≤
      (gaussianEnergy α (perturbedLattice p)).toReal -
        (gaussianEnergy α (hexSubmodule : Set (EuclideanSpace ℝ (Fin 2)))).toReal := by
  have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one hα_ge1
  have hK_pos : 0 < latticeExpSum := tsum_exp_neg_norm_sq_pos
  let B₁ : ℝ := (rStar ^ 2)⁻¹ * latticeExpSum * Real.exp (12 * Real.pi * rStar + 6 * rStar ^ 2)
  have hB₁_pos : 0 < B₁ := by positivity [rStar_pos, hK_pos]
  rw [gaussianEnergy_sub_hexSubmodule_eq_tsum hα_pos hN hp_per hM_lt hp_bd]
  let f : {x : hexSubmodule // x ≠ 0} → ℝ := fun x ↦
    ∫ u, (gaussianFn α ((x.1 : EuclideanSpace ℝ (Fin 2)) + u) -
      gaussianFn α (x.1 : EuclideanSpace ℝ (Fin 2))) ∂(relDispMeasure N p x.1)
  have hf_sum : Summable f := summable_integral_gaussianFn_sub hα_pos hN hM_lt hp_bd
  let S₁ : Finset {x : hexSubmodule // x ≠ 0} :=
    firstShellSubmodule.attach.map
      ⟨fun s ↦ ⟨s.1, fun h0 ↦ by
          have hn := (mem_firstHexShell_iff.mp (mem_firstShellSubmodule_iff.mp s.2)).2
          rw [h0, Submodule.coe_zero, norm_zero] at hn
          exact rStar_ne_zero hn.symm⟩,
        fun s₁ s₂ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)⟩
  have hmem_S₁ : ∀ x : {x : hexSubmodule // x ≠ 0}, x ∈ S₁ ↔ x.1 ∈ firstShellSubmodule := by
    intro x
    simp only [S₁, Finset.mem_map, Finset.mem_attach, true_and]
    exact ⟨fun ⟨⟨s, hs⟩, hEq⟩ ↦ (congrArg Subtype.val hEq) ▸ hs,
      fun hx ↦ ⟨⟨x.1, hx⟩, Subtype.ext rfl⟩⟩
  have hsplit : ∑' x, f x = (∑ x ∈ S₁, f x) + ∑' x : {x // x ∉ S₁}, f x.1 :=
    (hf_sum.sum_add_tsum_compl (s := S₁)).symm
  rw [hsplit]
  have hS₁_eq : ∑ x ∈ S₁, f x =
      ∑ s ∈ firstShellSubmodule,
        ∫ u, (gaussianFn α ((s : EuclideanSpace ℝ (Fin 2)) + u) -
          gaussianFn α (s : EuclideanSpace ℝ (Fin 2))) ∂(relDispMeasure N p s) := by
    rw [Finset.sum_map]
    exact Finset.sum_attach firstShellSubmodule fun s ↦
      ∫ u, (gaussianFn α ((s : EuclideanSpace ℝ (Fin 2)) + u) -
        gaussianFn α (s : EuclideanSpace ℝ (Fin 2))) ∂(relDispMeasure N p s)
  have hfirst_lb :
      Real.pi * α * (c₁ * α * Real.exp (-Real.pi * α * rStar ^ 2) * firstShellSize N p) ≤
        ∑ x ∈ S₁, f x := by
    rw [hS₁_eq]
    simp_rw [integral_gaussianFn_sub_eq_taylor α hN hp_per]
    have hint_s : ∀ s ∈ firstShellSubmodule, IntervalIntegrable
        (fun t : ℝ ↦ (1 - t) *
          ∫ u, hessGaussian α ((s : EuclideanSpace ℝ (Fin 2)) + t • u) u
            ∂(relDispMeasure N p s)) volume 0 1 := fun s _ ↦
      ((continuous_const.sub continuous_id).mul
        (continuous_integral_hessGaussian_line α N p s)).intervalIntegrable 0 1
    rw [← intervalIntegral_finset_sum _ _ 0 1 hint_s]
    let L := c₁ * α * Real.exp (-Real.pi * α * rStar ^ 2) * firstShellSize N p
    have hmono : ∫ t in (0 : ℝ)..1, (1 - t) * (2 * Real.pi * α * L) ≤
        ∫ t in (0 : ℝ)..1, ∑ s ∈ firstShellSubmodule,
          (1 - t) * ∫ u, hessGaussian α ((s : EuclideanSpace ℝ (Fin 2)) + t • u) u
            ∂(relDispMeasure N p s) := by
      refine intervalIntegral.integral_mono_on zero_le_one
        (((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 1)
        (intervalIntegrable_finset_sum _ _ 0 1 hint_s) fun t ht ↦ ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr ht.2)
      have hpull : ∑ s ∈ firstShellSubmodule,
            ∫ u, hessGaussian α ((s : EuclideanSpace ℝ (Fin 2)) + t • u) u
              ∂(relDispMeasure N p s) =
          2 * Real.pi * α * ∑ s ∈ firstShellSubmodule, ∫ u,
            (2 * Real.pi * α * ⟪(s : EuclideanSpace ℝ (Fin 2)) + t • u, u⟫_ℝ ^ 2 - ‖u‖ ^ 2) *
              Real.exp (-Real.pi * α * ‖(s : EuclideanSpace ℝ (Fin 2)) + t • u‖ ^ 2)
            ∂(relDispMeasure N p s) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        simp_rw [hessGaussian_def, integral_relDispMeasure, smul_eq_mul, mul_assoc,
          ← Finset.mul_sum]
        ring
      rw [hpull]
      refine mul_le_mul_of_nonneg_left (hfirst.trans ?_) (by positivity [Real.pi_pos, hα_pos])
      refine Finset.sum_le_sum fun s _ ↦ ?_
      simp_rw [integral_relDispMeasure, smul_eq_mul]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x' _ ↦ ?_)
        (inv_nonneg.mpr (sq_nonneg (N : ℝ)))
      have hu : ‖p (x' + s) - p x'‖ ≤ 2 / α := by
        have htri := norm_sub_le (p (x' + s)) (p x')
        have h1 := hp_bd (x' + s); have h2 := hp_bd x'
        rw [div_eq_mul_inv]; linarith
      exact best_worst_hessian_pointwise hα_ge1 (s : EuclideanSpace ℝ (Fin 2))
        (p (x' + s) - p x') ht hu
    rw [intervalIntegral.integral_mul_const, integral_one_sub_zero_one] at hmono
    dsimp only [L] at hmono
    linarith
  let g : {x : {x : hexSubmodule // x ≠ 0} // x ∉ S₁} → ℝ := fun x ↦
    Real.pi * α * (rStar ^ 2)⁻¹ * firstShellSize N p *
      (‖(x.1.1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 *
        Real.exp (-Real.pi * α * ‖(x.1.1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 +
          4 * Real.pi * ‖(x.1.1 : EuclideanSpace ℝ (Fin 2))‖))
  have hcoeff_nn : 0 ≤ Real.pi * α * (rStar ^ 2)⁻¹ * firstShellSize N p :=
    mul_nonneg (by positivity [Real.pi_pos, hα_pos, rStar_pos]) (firstShellSize_nonneg N p)
  have htail_pt : ∀ x : {x : {x : hexSubmodule // x ≠ 0} // x ∉ S₁}, -g x ≤ f x.1 := fun x ↦ by
    have hsupp : ∀ x' : hexSubmodule, ‖p (x' + x.1.1) - p x'‖ ≤ 2 * α⁻¹ := fun x' ↦ by
      linarith [norm_sub_le (p (x' + x.1.1)) (p x'), hp_bd (x' + x.1.1), hp_bd x']
    have hrough := integral_gaussianFn_sub_ge_rough hα_pos hN hp_per x.1.1
      (by positivity [hα_pos] : 0 ≤ 2 * α⁻¹) hsupp
    have hfs := integral_norm_sq_relDispMeasure_le_firstShellSize hN hp_per x.1.1
    have hexp_eq : -Real.pi * α * ‖(x.1.1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 +
        2 * Real.pi * α * ‖(x.1.1 : EuclideanSpace ℝ (Fin 2))‖ * (2 * α⁻¹) =
        -Real.pi * α * ‖(x.1.1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 +
          4 * Real.pi * ‖(x.1.1 : EuclideanSpace ℝ (Fin 2))‖ := by
      field_simp [hα_pos.ne']; ring
    rw [hexp_eq] at hrough
    have hmul := mul_le_mul_of_nonneg_left hfs
      (by positivity [Real.pi_pos, hα_pos] :
        0 ≤ Real.pi * α * Real.exp (-Real.pi * α * ‖(x.1.1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 +
          4 * Real.pi * ‖(x.1.1 : EuclideanSpace ℝ (Fin 2))‖))
    dsimp only [g, f]
    rw [div_pow] at hmul
    have hrew : Real.pi * α * Real.exp (-Real.pi * α * ‖(x.1.1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 +
          4 * Real.pi * ‖(x.1.1 : EuclideanSpace ℝ (Fin 2))‖) *
        (‖(x.1.1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 / rStar ^ 2 * firstShellSize N p) =
      Real.pi * α * (rStar ^ 2)⁻¹ * firstShellSize N p *
        (‖(x.1.1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 *
          Real.exp (-Real.pi * α * ‖(x.1.1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 +
            4 * Real.pi * ‖(x.1.1 : EuclideanSpace ℝ (Fin 2))‖)) := by ring
    linarith only [hrough, hmul, hrew]
  have hcoeff_exp_ge : 0 ≤ Real.pi * α - 4 * Real.pi / rStar - 2 := by
    have hmul := mul_le_mul_of_nonneg_left hα_tail Real.pi_pos.le
    have hrew : Real.pi * (4 / rStar + 2 / Real.pi) = 4 * Real.pi / rStar + 2 := by
      field_simp [Real.pi_ne_zero, rStar_ne_zero]
    linarith only [hmul, hrew]
  have hg_bound : ∀ x : {x : {x : hexSubmodule // x ≠ 0} // x ∉ S₁},
      g x ≤ (Real.pi * α * (rStar ^ 2)⁻¹ * firstShellSize N p *
        Real.exp (-3 * Real.pi * α * rStar ^ 2 + 12 * Real.pi * rStar + 6 * rStar ^ 2)) *
        Real.exp (-‖(x.1.1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2) := fun x ↦ by
    have hx_not1 : x.1.1 ∉ firstShellSubmodule := fun h ↦ x.2 ((hmem_S₁ x.1).mpr h)
    have h3r := three_rStar_sq_le_of_not_mem_firstShell x.1.2 hx_not1
    have hr_le : rStar ≤ ‖(x.1.1 : EuclideanSpace ℝ (Fin 2))‖ :=
      rStar_le_norm_of_mem_hexSubmodule x.1.1.2 (fun h ↦ x.1.2 (Subtype.ext h))
    have h4pi : 4 * Real.pi * ‖(x.1.1 : EuclideanSpace ℝ (Fin 2))‖ ≤
        (4 * Real.pi / rStar) * ‖(x.1.1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ rStar_pos]
      have h1 : ‖(x.1.1 : EuclideanSpace ℝ (Fin 2))‖ * rStar ≤
          ‖(x.1.1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 := by
        nlinarith only [hr_le, norm_nonneg (x.1.1 : EuclideanSpace ℝ (Fin 2))]
      nlinarith only [h1, Real.pi_pos]
    have hsq_exp : ‖(x.1.1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 ≤
        Real.exp (‖(x.1.1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2) := by
      linarith [Real.add_one_le_exp (‖(x.1.1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2)]
    have hprod : ‖(x.1.1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 *
        Real.exp (-Real.pi * α * ‖(x.1.1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 +
          4 * Real.pi * ‖(x.1.1 : EuclideanSpace ℝ (Fin 2))‖) ≤
        Real.exp (-3 * Real.pi * α * rStar ^ 2 + 12 * Real.pi * rStar + 6 * rStar ^ 2) *
          Real.exp (-‖(x.1.1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2) := by
      calc ‖(x.1.1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 *
            Real.exp (-Real.pi * α * ‖(x.1.1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 +
              4 * Real.pi * ‖(x.1.1 : EuclideanSpace ℝ (Fin 2))‖)
          ≤ Real.exp (‖(x.1.1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2) *
            Real.exp (-Real.pi * α * ‖(x.1.1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 +
              4 * Real.pi * ‖(x.1.1 : EuclideanSpace ℝ (Fin 2))‖) :=
            mul_le_mul_of_nonneg_right hsq_exp (Real.exp_pos _).le
        _ = Real.exp (-(Real.pi * α - 4 * Real.pi / rStar - 2) *
              ‖(x.1.1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 +
              (4 * Real.pi * ‖(x.1.1 : EuclideanSpace ℝ (Fin 2))‖ -
                (4 * Real.pi / rStar) * ‖(x.1.1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2) -
              ‖(x.1.1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-(Real.pi * α - 4 * Real.pi / rStar - 2) * (3 * rStar ^ 2) -
              ‖(x.1.1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2) :=
            Real.exp_le_exp.mpr (by nlinarith only [hcoeff_exp_ge, h3r, h4pi])
        _ = Real.exp (-3 * Real.pi * α * rStar ^ 2 + 12 * Real.pi * rStar + 6 * rStar ^ 2) *
              Real.exp (-‖(x.1.1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2) := by
            rw [← Real.exp_add]; congr 1
            have hdiv : 4 * Real.pi / rStar * (3 * rStar ^ 2) = 12 * Real.pi * rStar := by
              field_simp [rStar_ne_zero]; ring
            linarith only [hdiv]
    dsimp only [g]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hprod hcoeff_nn
  let eTail : {x : {x : hexSubmodule // x ≠ 0} // x ∉ S₁} ≃
      {x : hexSubmodule // x ≠ 0 ∧ x ∉ firstShellSubmodule} :=
    { toFun := fun x ↦ ⟨x.1.1, x.1.2, fun h ↦ x.2 ((hmem_S₁ x.1).mpr h)⟩
      invFun := fun y ↦ ⟨⟨y.1, y.2.1⟩, fun h ↦ y.2.2 ((hmem_S₁ ⟨y.1, y.2.1⟩).mp h)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have ⟨hg_sum_e, hg_tsum_e⟩ := tsum_subtype_le_tsum_hexSubmodule
    (P := fun x : hexSubmodule ↦ x ≠ 0 ∧ x ∉ firstShellSubmodule)
    (f := g ∘ eTail.symm)
    (C := Real.pi * α * (rStar ^ 2)⁻¹ * firstShellSize N p *
      Real.exp (-3 * Real.pi * α * rStar ^ 2 + 12 * Real.pi * rStar + 6 * rStar ^ 2))
    (mul_nonneg hcoeff_nn (Real.exp_pos _).le)
    (fun y ↦ mul_nonneg hcoeff_nn (by positivity))
    (fun y ↦ hg_bound (eTail.symm y))
  have hg_sum : Summable g := by
    have h := hg_sum_e.comp_injective eTail.injective
    simpa [Function.comp_def] using h
  have hg_tsum : ∑' x, g x ≤
      Real.pi * α * (B₁ * Real.exp (-3 * Real.pi * α * rStar ^ 2)) * firstShellSize N p := by
    rw [← eTail.symm.tsum_eq g]
    refine hg_tsum_e.trans (le_of_eq ?_)
    have hexp : Real.exp (-3 * Real.pi * α * rStar ^ 2 + 12 * Real.pi * rStar + 6 * rStar ^ 2) =
        Real.exp (-3 * Real.pi * α * rStar ^ 2) *
          Real.exp (12 * Real.pi * rStar + 6 * rStar ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]; dsimp only [B₁, latticeExpSum]; ring
  have hcomp_lb : -(∑' x, g x) ≤ ∑' x : {x // x ∉ S₁}, f x.1 := by
    rw [← tsum_neg]
    exact hg_sum.neg.tsum_le_tsum htail_pt (hf_sum.subtype _)
  have hdom_exp : B₁ * Real.exp (-3 * Real.pi * α * rStar ^ 2) ≤
      (c₁ / 2) * Real.exp (-Real.pi * α * rStar ^ 2) := by
    have hexp : Real.exp (-3 * Real.pi * α * rStar ^ 2) =
        Real.exp (-(2 * Real.pi * α * rStar ^ 2)) * Real.exp (-Real.pi * α * rStar ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have hinv := exp_neg_le_inv_of_pos
      (by positivity [Real.pi_pos, hα_pos, rStar_pos] : 0 < 2 * Real.pi * α * rStar ^ 2)
    have h1 : B₁ * (2 * Real.pi * α * rStar ^ 2)⁻¹ ≤ c₁ / 2 := by
      have hden : 0 < Real.pi * rStar ^ 2 * c₁ := by positivity [Real.pi_pos, rStar_pos, hc₁_pos]
      have hB := (div_le_iff₀ hden).mp hα_dom
      rw [mul_inv_le_iff₀ (by positivity [Real.pi_pos, hα_pos, rStar_pos])]
      dsimp only [B₁] at hB ⊢; linarith only [hB]
    exact (mul_le_mul_of_nonneg_left hinv hB₁_pos.le).trans h1
  have hfs_nn := firstShellSize_nonneg N p
  have hstep : Real.pi * α * (B₁ * Real.exp (-3 * Real.pi * α * rStar ^ 2)) * firstShellSize N p ≤
      Real.pi * α * ((c₁ / 2) * Real.exp (-Real.pi * α * rStar ^ 2)) * firstShellSize N p :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hdom_exp (by positivity [Real.pi_pos, hα_pos])) hfs_nn
  have hα_ge_c : (c₁ / 2) * Real.exp (-Real.pi * α * rStar ^ 2) +
      (c₁ / 2) * Real.exp (-Real.pi * α * rStar ^ 2) ≤
      c₁ * α * Real.exp (-Real.pi * α * rStar ^ 2) := by
    have h1 : c₁ ≤ c₁ * α := by nlinarith only [hc₁_pos, hα_ge1]
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-Real.pi * α * rStar ^ 2)).le
    linarith only [h2]
  have hstep2 :
      Real.pi * α * ((c₁ / 2) * Real.exp (-Real.pi * α * rStar ^ 2)) * firstShellSize N p +
        Real.pi * α * ((c₁ / 2) * Real.exp (-Real.pi * α * rStar ^ 2)) * firstShellSize N p ≤
      Real.pi * α * (c₁ * α * Real.exp (-Real.pi * α * rStar ^ 2) * firstShellSize N p) := by
    have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (a := Real.pi * α) hα_ge_c (by positivity [Real.pi_pos, hα_pos]))
      hfs_nn
    linarith only [hm]
  have hpa : (Real.pi * c₁ / 2) * Real.exp (-Real.pi * α * rStar ^ 2) * firstShellSize N p ≤
      Real.pi * α * ((c₁ / 2) * Real.exp (-Real.pi * α * rStar ^ 2)) * firstShellSize N p := by
    have hnn : 0 ≤ (c₁ / 2) * Real.exp (-Real.pi * α * rStar ^ 2) * firstShellSize N p :=
      mul_nonneg (by positivity [hc₁_pos]) hfs_nn
    have h1 : Real.pi ≤ Real.pi * α := by nlinarith only [Real.pi_pos, hα_ge1]
    have hm := mul_le_mul_of_nonneg_right h1 hnn
    linarith only [hm]
  linarith only [hfirst_lb, hcomp_lb, hg_tsum, hstep, hstep2, hpa]

private lemma large_alpha_bound_general_pert {α : ℝ} (hα_ge1 : 1 ≤ α) {N : ℕ} (hN : 0 < N)
    {p : hexSubmodule → EuclideanSpace ℝ (Fin 2)} (hp_per : IsLatticePeriodic N p)
    (hp_bd : ∀ x : hexSubmodule, ‖p x‖ ≤ rStar / 20) :
    -(Real.pi * (rStar ^ 2)⁻¹ * latticeExpSum * Real.exp (2 * rStar ^ 2) *
        ((3 / 10 : ℝ) * Real.pi * rStar ^ 2)⁻¹ *
        Real.exp (-(Real.pi * α / 2) * rStar ^ 2) * firstShellSize N p) ≤
      (gaussianEnergy α (perturbedLattice p)).toReal -
        (gaussianEnergy α (hexSubmodule : Set (EuclideanSpace ℝ (Fin 2)))).toReal := by
  have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one hα_ge1
  have hK_pos : 0 < latticeExpSum := tsum_exp_neg_norm_sq_pos
  let a : ℝ := (3 / 10 : ℝ) * Real.pi * rStar ^ 2
  have ha_pos : 0 < a := by positivity [Real.pi_pos, rStar_pos]
  have hM_lt : rStar / 20 < rStar / 2 := by linarith [rStar_pos]
  rw [gaussianEnergy_sub_hexSubmodule_eq_tsum hα_pos hN hp_per hM_lt hp_bd]
  let f : {x : hexSubmodule // x ≠ 0} → ℝ := fun x ↦
    ∫ u, (gaussianFn α ((x.1 : EuclideanSpace ℝ (Fin 2)) + u) -
      gaussianFn α (x.1 : EuclideanSpace ℝ (Fin 2))) ∂(relDispMeasure N p x.1)
  have hf_sum : Summable f := summable_integral_gaussianFn_sub hα_pos hN hM_lt hp_bd
  let g : {x : hexSubmodule // x ≠ 0} → ℝ := fun x ↦
    Real.pi * α * (rStar ^ 2)⁻¹ * firstShellSize N p *
      (‖(x.1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 *
        Real.exp (-(4 / 5 : ℝ) * Real.pi * α * ‖(x.1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2))
  have hcoeff_nn : 0 ≤ Real.pi * α * (rStar ^ 2)⁻¹ * firstShellSize N p :=
    mul_nonneg (by positivity [Real.pi_pos, hα_pos, rStar_pos]) (firstShellSize_nonneg N p)
  have hpt : ∀ x : {x : hexSubmodule // x ≠ 0}, -g x ≤ f x := fun x ↦ by
    have hsupp : ∀ x' : hexSubmodule, ‖p (x' + x.1) - p x'‖ ≤ rStar / 10 := fun x' ↦ by
      linarith only [norm_sub_le (p (x' + x.1)) (p x'), hp_bd (x' + x.1), hp_bd x']
    have hrough := integral_gaussianFn_sub_ge_rough hα_pos hN hp_per x.1
      (by positivity [rStar_pos] : 0 ≤ rStar / 10) hsupp
    have hfs := integral_norm_sq_relDispMeasure_le_firstShellSize hN hp_per x.1
    have hr_le : rStar ≤ ‖(x.1 : EuclideanSpace ℝ (Fin 2))‖ :=
      rStar_le_norm_of_mem_hexSubmodule x.1.2 (fun h ↦ x.2 (Subtype.ext h))
    have hexp_le :
        Real.exp (-Real.pi * α * ‖(x.1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 +
          2 * Real.pi * α * ‖(x.1 : EuclideanSpace ℝ (Fin 2))‖ * (rStar / 10)) ≤
        Real.exp (-(4 / 5 : ℝ) * Real.pi * α * ‖(x.1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2) := by
      refine Real.exp_le_exp.mpr ?_
      have hxr : ‖(x.1 : EuclideanSpace ℝ (Fin 2))‖ * rStar ≤
          ‖(x.1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 := by
        nlinarith only [hr_le, norm_nonneg (x.1 : EuclideanSpace ℝ (Fin 2))]
      nlinarith only [hxr, mul_pos Real.pi_pos hα_pos]
    have hmul1 := mul_le_mul_of_nonneg_left hexp_le
      (by positivity [Real.pi_pos, hα_pos] : 0 ≤ Real.pi * α)
    have hmul2 := mul_le_mul hmul1 hfs (integral_nonneg fun u ↦ sq_nonneg ‖u‖)
      (by positivity [Real.pi_pos, hα_pos])
    dsimp only [g, f]
    rw [div_pow] at hmul2
    have hrew : Real.pi * α *
          Real.exp (-(4 / 5 : ℝ) * Real.pi * α * ‖(x.1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2) *
        (‖(x.1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 / rStar ^ 2 * firstShellSize N p) =
      Real.pi * α * (rStar ^ 2)⁻¹ * firstShellSize N p *
        (‖(x.1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 *
          Real.exp (-(4 / 5 : ℝ) * Real.pi * α * ‖(x.1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2)) := by
      ring
    linarith only [hrough, hmul2, hrew]
  have h45_ge : 0 ≤ (4 / 5 : ℝ) * Real.pi * α - 2 := by
    nlinarith only [Real.pi_gt_three, hα_ge1]
  have hg_bound : ∀ x : {x : hexSubmodule // x ≠ 0},
      g x ≤ (Real.pi * α * (rStar ^ 2)⁻¹ * firstShellSize N p *
        Real.exp (-(4 / 5 : ℝ) * Real.pi * α * rStar ^ 2 + 2 * rStar ^ 2)) *
        Real.exp (-‖(x.1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2) := fun x ↦ by
    have hr_le : rStar ≤ ‖(x.1 : EuclideanSpace ℝ (Fin 2))‖ :=
      rStar_le_norm_of_mem_hexSubmodule x.1.2 (fun h ↦ x.2 (Subtype.ext h))
    have hr2_le : rStar ^ 2 ≤ ‖(x.1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 :=
      pow_le_pow_left₀ rStar_pos.le hr_le 2
    have hsq_exp : ‖(x.1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 ≤
        Real.exp (‖(x.1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2) := by
      linarith [Real.add_one_le_exp (‖(x.1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2)]
    have hprod : ‖(x.1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 *
        Real.exp (-(4 / 5 : ℝ) * Real.pi * α * ‖(x.1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2) ≤
        Real.exp (-(4 / 5 : ℝ) * Real.pi * α * rStar ^ 2 + 2 * rStar ^ 2) *
          Real.exp (-‖(x.1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2) := by
      calc ‖(x.1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 *
            Real.exp (-(4 / 5 : ℝ) * Real.pi * α * ‖(x.1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2)
          ≤ Real.exp (‖(x.1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2) *
            Real.exp (-(4 / 5 : ℝ) * Real.pi * α * ‖(x.1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hsq_exp (Real.exp_pos _).le
        _ = Real.exp (-((4 / 5 : ℝ) * Real.pi * α - 2) *
              ‖(x.1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 -
              ‖(x.1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-((4 / 5 : ℝ) * Real.pi * α - 2) * rStar ^ 2 -
              ‖(x.1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2) :=
            Real.exp_le_exp.mpr (by nlinarith only [h45_ge, hr2_le])
        _ = Real.exp (-(4 / 5 : ℝ) * Real.pi * α * rStar ^ 2 + 2 * rStar ^ 2) *
              Real.exp (-‖(x.1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2) := by
            rw [← Real.exp_add]; congr 1; ring
    dsimp only [g]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hprod hcoeff_nn
  have ⟨hg_sum, hg_tsum⟩ := tsum_subtype_le_tsum_hexSubmodule
    (P := fun x : hexSubmodule ↦ x ≠ 0) (f := g)
    (C := Real.pi * α * (rStar ^ 2)⁻¹ * firstShellSize N p *
      Real.exp (-(4 / 5 : ℝ) * Real.pi * α * rStar ^ 2 + 2 * rStar ^ 2))
    (mul_nonneg hcoeff_nn (Real.exp_pos _).le)
    (fun x ↦ mul_nonneg hcoeff_nn (by positivity)) hg_bound
  have htsum_ge : -(∑' x, g x) ≤ ∑' x, f x := by
    rw [← tsum_neg]
    exact hg_sum.neg.tsum_le_tsum hpt hf_sum
  have hα_exp : α * Real.exp (-(4 / 5 : ℝ) * Real.pi * α * rStar ^ 2) ≤
      a⁻¹ * Real.exp (-(Real.pi * α / 2) * rStar ^ 2) := by
    have hexp : Real.exp (-(4 / 5 : ℝ) * Real.pi * α * rStar ^ 2) =
        Real.exp (-(a * α)) * Real.exp (-(Real.pi * α / 2) * rStar ^ 2) := by
      rw [← Real.exp_add]; congr 1; dsimp only [a]; ring
    rw [hexp, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have hinv := exp_neg_le_inv_of_pos (mul_pos ha_pos hα_pos)
    calc α * Real.exp (-(a * α))
        ≤ α * (a * α)⁻¹ := mul_le_mul_of_nonneg_left hinv hα_pos.le
      _ = a⁻¹ := by field_simp [ha_pos.ne', hα_pos.ne']
  have hfinal : ∑' x, g x ≤
      Real.pi * (rStar ^ 2)⁻¹ * latticeExpSum * Real.exp (2 * rStar ^ 2) * a⁻¹ *
        Real.exp (-(Real.pi * α / 2) * rStar ^ 2) * firstShellSize N p := by
    refine hg_tsum.trans ?_
    have hexp2 : Real.exp (-(4 / 5 : ℝ) * Real.pi * α * rStar ^ 2 + 2 * rStar ^ 2) =
        Real.exp (-(4 / 5 : ℝ) * Real.pi * α * rStar ^ 2) * Real.exp (2 * rStar ^ 2) :=
      Real.exp_add _ _
    rw [hexp2]
    have hfactor_nn : 0 ≤ Real.pi * (rStar ^ 2)⁻¹ * latticeExpSum * Real.exp (2 * rStar ^ 2) *
        firstShellSize N p :=
      mul_nonneg (by positivity [Real.pi_pos, rStar_pos, hK_pos]) (firstShellSize_nonneg N p)
    have hm := mul_le_mul_of_nonneg_left hα_exp hfactor_nn
    dsimp only [latticeExpSum] at hm ⊢
    linarith only [hm]
  dsimp only [a] at hfinal
  linarith only [htsum_ge, hfinal]

/-- Lemma 3.2 (`lem:largealpha`, `quantitativealphaL1` and `quantitativealphaL2`):
for sufficiently large `α ≥ αL`, every `N A₂`-periodic perturbation satisfies a positive
coercive lower bound when `‖p‖ ≤ α⁻¹` and a negative-exponentially small lower bound under the
general assumption `‖p‖ ≤ r_* / 20`. -/
theorem exists_large_alpha_bounds :
    ∃ αL ≥ (1 : ℝ), ∃ c > 0, ∃ C > 0,
      αL⁻¹ ≤ rStar / 20 ∧
      ∀ α ≥ αL, ∀ {N : ℕ}, 0 < N →
        ∀ {p : hexSubmodule → EuclideanSpace ℝ (Fin 2)}, IsLatticePeriodic N p →
          ((∀ x : hexSubmodule, ‖p x‖ ≤ α⁻¹) →
            c * Real.exp (-Real.pi * α * rStar ^ 2) * firstShellSize N p ≤
              (gaussianEnergy α (perturbedLattice p)).toReal -
                (gaussianEnergy α (hexSubmodule : Set (EuclideanSpace ℝ (Fin 2)))).toReal) ∧
          ((∀ x : hexSubmodule, ‖p x‖ ≤ rStar / 20) →
            -(C * Real.exp (-(Real.pi * α / 2) * rStar ^ 2) * firstShellSize N p) ≤
              (gaussianEnergy α (perturbedLattice p)).toReal -
                (gaussianEnergy α (hexSubmodule : Set (EuclideanSpace ℝ (Fin 2)))).toReal) := by
  obtain ⟨c₁, hc₁_pos, α₁, hα₁_ge, hfirst⟩ := firstShell_large_alpha_lb (16 * Real.pi)
  have hK_pos : 0 < latticeExpSum := tsum_exp_neg_norm_sq_pos
  let B₁ : ℝ := (rStar ^ 2)⁻¹ * latticeExpSum * Real.exp (12 * Real.pi * rStar + 6 * rStar ^ 2)
  let C : ℝ := Real.pi * (rStar ^ 2)⁻¹ * latticeExpSum * Real.exp (2 * rStar ^ 2) *
    ((3 / 10 : ℝ) * Real.pi * rStar ^ 2)⁻¹
  let αL : ℝ := max (max α₁ (20 / rStar))
    (max (4 / rStar + 2 / Real.pi) (B₁ / (Real.pi * rStar ^ 2 * c₁)))
  have hαL_ge1 : 1 ≤ αL := hα₁_ge.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hαL_inv : αL⁻¹ ≤ rStar / 20 := by
    have h20 : 20 / rStar ≤ αL := (le_max_right _ _).trans (le_max_left _ _)
    have hαL_pos : 0 < αL := lt_of_lt_of_le zero_lt_one hαL_ge1
    rw [inv_le_iff_one_le_mul₀ hαL_pos]
    have hmul := mul_le_mul_of_nonneg_right h20 (by positivity [rStar_pos] : 0 ≤ rStar / 20)
    rw [show 20 / rStar * (rStar / 20) = 1 by field_simp [rStar_ne_zero], mul_comm] at hmul
    exact hmul
  refine ⟨αL, hαL_ge1, Real.pi * c₁ / 2, by positivity [Real.pi_pos, hc₁_pos], C,
    by positivity [Real.pi_pos, rStar_pos, hK_pos], hαL_inv, fun α hα N hN p hp_per ↦ ?_⟩
  have hα_ge1 : 1 ≤ α := hαL_ge1.trans hα
  have hM_lt : α⁻¹ < rStar / 2 :=
    ((inv_anti₀ (lt_of_lt_of_le zero_lt_one hαL_ge1) hα).trans hαL_inv).trans_lt
      (by linarith [rStar_pos])
  refine ⟨fun hp_bd ↦ large_alpha_bound_small_pert hc₁_pos hα_ge1 hM_lt
      (((le_max_left _ _).trans (le_max_right _ _)).trans hα)
      (((le_max_right _ _).trans (le_max_right _ _)).trans hα)
      hN hp_per hp_bd (hfirst α (((le_max_left _ _).trans (le_max_left _ _)).trans hα) hN hp_per),
    fun hp_bd ↦ large_alpha_bound_general_pert hα_ge1 hN hp_per hp_bd⟩

end LargeAlphaMain

end Papers.arxiv_2511_03353
