module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandra Celletti, Christoph Lhotka,
   Giuseppe Pucacco, "The dynamics around the collinear points of the elliptic three-body
   problem: A normal form approach", arXiv:2510.21937, https://arxiv.org/abs/2510.21937v1, DOI:
   https://doi.org/10.1016/j.physd.2024.134302. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_21937.RotatingPulsating
public import Papers.arxiv_2510_21937.ComplexNormalForm
public import PaperLib.Analysis.OrthogonalPolynomials.Legendre
public import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerClassical

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Collinear Equilibrium Points and Legendre Multipole Expansion (ERTBP)

This module formalizes Section 2.2 of Celletti, Lhotka, and Pucacco, *The dynamics around the
collinear points of the elliptic three-body problem: a normal form approach*
(`arXiv:2510.21937v1`), under standard Lean axioms.

## Main declarations

- `CollinearPoint`, `eulerQuintic₁`, `eulerQuintic₂`, `eulerQuintic₃`, `eulerQuintic`,
  `existsUnique_eulerQuintic₁_root`, `existsUnique_eulerQuintic₂_root`,
  `existsUnique_eulerQuintic₃_root`, `collinearDist`, `ertbpPotentialGrad_collinear_eq_zero_iff`:
  Euler's fifth-order equations, unique positive roots `γ_j ∈ (0, 1)` for `0 < μ < 1`, and
  characterization of collinear critical points of `Ω` along `Y = Z = 0`.
- `collinearShiftA`, `collinearSign`, `collinearPos`, `collinearPos_mem_collisionless`,
  `ertbpPotentialGrad_collinearPos`, `localToSynodic`, `localToSynodicPhase`,
  `effectivePotentialW_collinearPos_L₁`, `effectivePotentialW_collinearPos_L₂`,
  `effectivePotentialW_collinearPos_L₃`: local synodic transformation and circular energy offsets.
- `collinearCoeff`, `one_lt_collinearCoeff_two`, `exists_mu_collinearCoeff_L₂_eq_nine_fourths`,
  `exists_mu_collinearCoeff_L₁_eq_twentyfive_fourths`: multipole coefficients `c_n(μ)`, universal
  inequality `1 < c₂(μ)`, and resonance witnesses in `(0, 1 / 2)` for `ω_z = 3 / 2` and `5 / 2`.
- `legendreT`, `legendreT_add_two`, `gegenbauerPoly_half_eq_map_legendre`,
  `abs_aeval_legendre_le_one`, `hasSum_legendre_generating`, `collinearConvRadius`,
  `hasSum_gravPotential_collinear`, `hasSum_effectivePotentialW_collinear`,
  `multipole_display_false_at_zero`, `localCollinearHamiltonian`,
  `ertbpHamiltonian_localToSynodicPhase`: homogeneous Legendre polynomials `T_n`, generating
  function, convergent multipole series, and local rescaled ERTBP Hamiltonian.

## Source correspondence

- `\label{sec:copo}`, `\label{ham1}` (`E_HALO_v15_C.tex`, lines 289–370).

## Formalization Notes

- Lines 331–335 omit the constant additive offset `-(1 / 2) * μ * (1 - μ)` from `\label{omegarp}`
  (`effectivePotentialW_collinearPos_L₁`, `ertbpHamiltonian_zero_ecc_localToSynodicPhase`).
- The unnumbered display on lines 353–354 has the opposite sign, omits the `γ_j ^ 2` rescaling,
  and omits the `n = 0` constant and `n = 1` dipole terms (`multipole_display_false_at_zero`);
  the repaired series are proved in `hasSum_gravPotential_collinear` and
  `hasSum_effectivePotentialW_collinear`.
-/

public section

namespace Polynomial
export PaperLib.Polynomial (legendre)
end Polynomial

namespace Papers.arxiv_2510_21937

open Set Polynomial

/-! ### Part 1: Collinear index and Euler quintic equations -/

/-- Index labelling the three collinear equilibrium points `L₁`, `L₂`, `L₃` of the ERTBP. -/
inductive CollinearPoint where
  | L₁ | L₂ | L₃
  deriving DecidableEq, Repr

export CollinearPoint (L₁ L₂ L₃)

/-- Euler's fifth-order polynomial for the distance `γ₁` of `L₁` from the smaller primary `P₂`. -/
def eulerQuintic₁ (μ γ : ℝ) : ℝ :=
  γ ^ 5 - (3 - μ) * γ ^ 4 + (3 - 2 * μ) * γ ^ 3 - μ * γ ^ 2 + 2 * μ * γ - μ

theorem eulerQuintic₁_def : eulerQuintic₁ = fun μ γ : ℝ ↦
    γ ^ 5 - (3 - μ) * γ ^ 4 + (3 - 2 * μ) * γ ^ 3 - μ * γ ^ 2 + 2 * μ * γ - μ := by rfl

@[simp] theorem eulerQuintic₁_apply (μ γ : ℝ) : eulerQuintic₁ μ γ =
    γ ^ 5 - (3 - μ) * γ ^ 4 + (3 - 2 * μ) * γ ^ 3 - μ * γ ^ 2 + 2 * μ * γ - μ := by rfl

/-- Euler's fifth-order polynomial for the distance `γ₂` of `L₂` from the smaller primary `P₂`. -/
def eulerQuintic₂ (μ γ : ℝ) : ℝ :=
  γ ^ 5 + (3 - μ) * γ ^ 4 + (3 - 2 * μ) * γ ^ 3 - μ * γ ^ 2 - 2 * μ * γ - μ

theorem eulerQuintic₂_def : eulerQuintic₂ = fun μ γ : ℝ ↦
    γ ^ 5 + (3 - μ) * γ ^ 4 + (3 - 2 * μ) * γ ^ 3 - μ * γ ^ 2 - 2 * μ * γ - μ := by rfl

@[simp] theorem eulerQuintic₂_apply (μ γ : ℝ) : eulerQuintic₂ μ γ =
    γ ^ 5 + (3 - μ) * γ ^ 4 + (3 - 2 * μ) * γ ^ 3 - μ * γ ^ 2 - 2 * μ * γ - μ := by rfl

/-- Euler's fifth-order polynomial for the distance `γ₃` of `L₃` from the larger primary `P₁`. -/
def eulerQuintic₃ (μ γ : ℝ) : ℝ :=
  γ ^ 5 + (2 + μ) * γ ^ 4 + (1 + 2 * μ) * γ ^ 3 - (1 - μ) * γ ^ 2 - 2 * (1 - μ) * γ - (1 - μ)

theorem eulerQuintic₃_def : eulerQuintic₃ = fun μ γ : ℝ ↦
    γ ^ 5 + (2 + μ) * γ ^ 4 + (1 + 2 * μ) * γ ^ 3 - (1 - μ) * γ ^ 2 -
      2 * (1 - μ) * γ - (1 - μ) := by rfl

@[simp] theorem eulerQuintic₃_apply (μ γ : ℝ) : eulerQuintic₃ μ γ =
    γ ^ 5 + (2 + μ) * γ ^ 4 + (1 + 2 * μ) * γ ^ 3 - (1 - μ) * γ ^ 2 -
      2 * (1 - μ) * γ - (1 - μ) := by rfl

/-- Unified Euler quintic polynomial indexed by `j : CollinearPoint`. -/
def eulerQuintic (j : CollinearPoint) (μ γ : ℝ) : ℝ :=
  match j with | .L₁ => eulerQuintic₁ μ γ | .L₂ => eulerQuintic₂ μ γ | .L₃ => eulerQuintic₃ μ γ

theorem eulerQuintic_def : eulerQuintic = fun j μ γ ↦
    match j with
    | .L₁ => eulerQuintic₁ μ γ | .L₂ => eulerQuintic₂ μ γ | .L₃ => eulerQuintic₃ μ γ := by rfl

@[simp] theorem eulerQuintic_apply (j : CollinearPoint) (μ γ : ℝ) : eulerQuintic j μ γ =
    match j with
    | .L₁ => eulerQuintic₁ μ γ | .L₂ => eulerQuintic₂ μ γ | .L₃ => eulerQuintic₃ μ γ := by rfl

/-- Primary-swap symmetry `eulerQuintic₃ μ γ = eulerQuintic₂ (1 - μ) γ`. -/
theorem eulerQuintic₃_eq_eulerQuintic₂_one_sub (μ γ : ℝ) :
    eulerQuintic₃ μ γ = eulerQuintic₂ (1 - μ) γ := by
  simp only [eulerQuintic₃_apply, eulerQuintic₂_apply]; ring

/-- Rational-force factorization of `eulerQuintic₁ μ γ` for `γ ≠ 0` and `γ ≠ 1`. -/
theorem eulerQuintic₁_eq_mul_force (μ : ℝ) {γ : ℝ} (hγ0 : γ ≠ 0) (hγ1 : γ ≠ 1) :
    eulerQuintic₁ μ γ =
      γ ^ 2 * (1 - γ) ^ 2 * ((μ - 1 + γ) + (1 - μ) / (1 - γ) ^ 2 - μ / γ ^ 2) := by
  rw [eulerQuintic₁_apply]; field_simp [hγ0, sub_ne_zero.mpr hγ1.symm]; ring

/-- Rational-force factorization of `eulerQuintic₂ μ γ` for `γ ≠ 0` and `1 + γ ≠ 0`. -/
theorem eulerQuintic₂_eq_mul_force (μ : ℝ) {γ : ℝ} (hγ0 : γ ≠ 0) (hγ1 : 1 + γ ≠ 0) :
    eulerQuintic₂ μ γ =
      γ ^ 2 * (1 + γ) ^ 2 * ((1 - μ + γ) - (1 - μ) / (1 + γ) ^ 2 - μ / γ ^ 2) := by
  rw [eulerQuintic₂_apply]; field_simp [hγ0, hγ1]; ring

/-- Rational-force factorization of `eulerQuintic₃ μ γ` for `γ ≠ 0` and `1 + γ ≠ 0`. -/
theorem eulerQuintic₃_eq_mul_force (μ : ℝ) {γ : ℝ} (hγ0 : γ ≠ 0) (hγ1 : 1 + γ ≠ 0) :
    eulerQuintic₃ μ γ =
      γ ^ 2 * (1 + γ) ^ 2 * ((μ + γ) - (1 - μ) / γ ^ 2 - μ / (1 + γ) ^ 2) := by
  rw [eulerQuintic₃_apply]; field_simp [hγ0, hγ1]; ring

private theorem inv_sq_strictAntiOn : StrictAntiOn (fun x : ℝ ↦ 1 / x ^ 2) (Set.Ioi 0) := by
  intro a ha b hb hab
  simp only [mem_Ioi] at ha hb
  exact one_div_lt_one_div_of_lt (sq_pos_of_pos ha) (by nlinarith)

private theorem force₁_strictMonoOn {μ : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ < 1) :
    StrictMonoOn (fun γ : ℝ ↦ (μ - 1 + γ) + (1 - μ) / (1 - γ) ^ 2 - μ / γ ^ 2) (Set.Ioo 0 1) := by
  intro a ha b hb hab
  have hm1 := mul_lt_mul_of_pos_left
    (inv_sq_strictAntiOn (sub_pos.mpr hb.2) (sub_pos.mpr ha.2) (by linarith)) (sub_pos.mpr hμ₁)
  have hm2 := mul_lt_mul_of_pos_left (inv_sq_strictAntiOn ha.1 hb.1 hab) hμ₀
  simp only [mul_one_div] at hm1 hm2; linarith

private theorem force₂_strictMonoOn {μ : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ < 1) :
    StrictMonoOn (fun γ : ℝ ↦ (1 - μ + γ) - (1 - μ) / (1 + γ) ^ 2 - μ / γ ^ 2) (Set.Ioi 0) := by
  intro a ha b hb hab
  simp only [mem_Ioi] at ha hb
  have hm1 := mul_lt_mul_of_pos_left
    (inv_sq_strictAntiOn (show (0 : ℝ) < 1 + a by linarith) (show (0 : ℝ) < 1 + b by linarith)
      (by linarith)) (sub_pos.mpr hμ₁)
  have hm2 := mul_lt_mul_of_pos_left (inv_sq_strictAntiOn ha hb hab) hμ₀
  simp only [mul_one_div] at hm1 hm2; linarith

private theorem force₃_strictMonoOn {μ : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ < 1) :
    StrictMonoOn (fun γ : ℝ ↦ (μ + γ) - (1 - μ) / γ ^ 2 - μ / (1 + γ) ^ 2) (Set.Ioi 0) := by
  intro a ha b hb hab
  simp only [mem_Ioi] at ha hb
  have hm1 := mul_lt_mul_of_pos_left (inv_sq_strictAntiOn ha hb hab) (sub_pos.mpr hμ₁)
  have hm2 := mul_lt_mul_of_pos_left
    (inv_sq_strictAntiOn (show (0 : ℝ) < 1 + a by linarith) (show (0 : ℝ) < 1 + b by linarith)
      (by linarith)) hμ₀
  simp only [mul_one_div] at hm1 hm2; linarith

/-- For `0 < μ < 1`, `eulerQuintic₁ μ` has a unique root `γ ∈ (0, 1)`. -/
theorem existsUnique_eulerQuintic₁_root {μ : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ < 1) :
    ∃! γ : ℝ, γ ∈ Set.Ioo 0 1 ∧ eulerQuintic₁ μ γ = 0 := by
  have hcont : Continuous (eulerQuintic₁ μ) := by rw [eulerQuintic₁_def]; fun_prop
  have h0 : eulerQuintic₁ μ 0 = -μ := by simp [eulerQuintic₁_apply]
  have h1 : eulerQuintic₁ μ 1 = 1 - μ := by simp [eulerQuintic₁_apply]; ring
  obtain ⟨γ, hγIcc, hγ0⟩ := intermediate_value_Icc zero_le_one hcont.continuousOn
    ⟨(by linarith : eulerQuintic₁ μ 0 ≤ 0), (by linarith : 0 ≤ eulerQuintic₁ μ 1)⟩
  have hγIoo : γ ∈ Set.Ioo 0 1 := ⟨lt_of_le_of_ne hγIcc.1 (by rintro rfl; linarith),
    lt_of_le_of_ne hγIcc.2 (by rintro rfl; linarith)⟩
  have hzero : ∀ {x : ℝ}, x ∈ Set.Ioo (0 : ℝ) 1 → eulerQuintic₁ μ x = 0 →
      (μ - 1 + x) + (1 - μ) / (1 - x) ^ 2 - μ / x ^ 2 = 0 := fun hx hx0 ↦ by
    rw [eulerQuintic₁_eq_mul_force μ hx.1.ne' hx.2.ne] at hx0
    exact (mul_eq_zero.mp hx0).resolve_left
      (mul_pos (sq_pos_of_pos hx.1) (sq_pos_of_pos (sub_pos.mpr hx.2))).ne'
  exact ⟨γ, ⟨hγIoo, hγ0⟩, fun γ' ⟨hγ'Ioo, hγ'0⟩ ↦
    (force₁_strictMonoOn hμ₀ hμ₁).injOn hγ'Ioo hγIoo
      ((hzero hγ'Ioo hγ'0).trans (hzero hγIoo hγ0).symm)⟩

private theorem exists_eulerQuintic₂_root_Ioo {μ : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ < 1) :
    ∃ γ ∈ Set.Ioo (0 : ℝ) 1, eulerQuintic₂ μ γ = 0 := by
  have hcont : Continuous (eulerQuintic₂ μ) := by rw [eulerQuintic₂_def]; fun_prop
  have h0 : eulerQuintic₂ μ 0 = -μ := by simp [eulerQuintic₂_apply]
  have h1 : eulerQuintic₂ μ 1 = 7 * (1 - μ) := by simp [eulerQuintic₂_apply]; ring
  obtain ⟨γ, hγIcc, hγ0⟩ := intermediate_value_Icc zero_le_one hcont.continuousOn
    ⟨(by linarith : eulerQuintic₂ μ 0 ≤ 0), (by linarith : 0 ≤ eulerQuintic₂ μ 1)⟩
  exact ⟨γ, ⟨lt_of_le_of_ne hγIcc.1 (by rintro rfl; linarith),
    lt_of_le_of_ne hγIcc.2 (by rintro rfl; linarith)⟩, hγ0⟩

/-- For `0 < μ < 1`, `eulerQuintic₂ μ` has a unique strictly positive root `γ > 0`. -/
theorem existsUnique_eulerQuintic₂_root {μ : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ < 1) :
    ∃! γ : ℝ, 0 < γ ∧ eulerQuintic₂ μ γ = 0 := by
  obtain ⟨γ, hγIoo, hγ0⟩ := exists_eulerQuintic₂_root_Ioo hμ₀ hμ₁
  have hzero : ∀ {x : ℝ}, 0 < x → eulerQuintic₂ μ x = 0 →
      (1 - μ + x) - (1 - μ) / (1 + x) ^ 2 - μ / x ^ 2 = 0 := fun hx hx0 ↦ by
    rw [eulerQuintic₂_eq_mul_force μ hx.ne' (by linarith)] at hx0
    exact (mul_eq_zero.mp hx0).resolve_left
      (mul_pos (sq_pos_of_pos hx) (sq_pos_of_pos (by linarith))).ne'
  exact ⟨γ, ⟨hγIoo.1, hγ0⟩, fun γ' ⟨hγ'pos, hγ'0⟩ ↦
    (force₂_strictMonoOn hμ₀ hμ₁).injOn hγ'pos hγIoo.1
      ((hzero hγ'pos hγ'0).trans (hzero hγIoo.1 hγ0).symm)⟩

private theorem exists_eulerQuintic₃_root_Ioo {μ : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ < 1) :
    ∃ γ ∈ Set.Ioo (0 : ℝ) 1, eulerQuintic₃ μ γ = 0 := by
  obtain ⟨γ, hγIoo, hγ0⟩ := exists_eulerQuintic₂_root_Ioo (sub_pos.mpr hμ₁) (by linarith)
  exact ⟨γ, hγIoo, by rw [eulerQuintic₃_eq_eulerQuintic₂_one_sub]; exact hγ0⟩

/-- For `0 < μ < 1`, `eulerQuintic₃ μ` has a unique strictly positive root `γ > 0`. -/
theorem existsUnique_eulerQuintic₃_root {μ : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ < 1) :
    ∃! γ : ℝ, 0 < γ ∧ eulerQuintic₃ μ γ = 0 := by
  obtain ⟨γ, hγIoo, hγ0⟩ := exists_eulerQuintic₃_root_Ioo hμ₀ hμ₁
  have hzero : ∀ {x : ℝ}, 0 < x → eulerQuintic₃ μ x = 0 →
      (μ + x) - (1 - μ) / x ^ 2 - μ / (1 + x) ^ 2 = 0 := fun hx hx0 ↦ by
    rw [eulerQuintic₃_eq_mul_force μ hx.ne' (by linarith)] at hx0
    exact (mul_eq_zero.mp hx0).resolve_left
      (mul_pos (sq_pos_of_pos hx) (sq_pos_of_pos (by linarith))).ne'
  exact ⟨γ, ⟨hγIoo.1, hγ0⟩, fun γ' ⟨hγ'pos, hγ'0⟩ ↦
    (force₃_strictMonoOn hμ₀ hμ₁).injOn hγ'pos hγIoo.1
      ((hzero hγ'pos hγ'0).trans (hzero hγIoo.1 hγ0).symm)⟩

/-- Distance `γ_j(μ)` from `L_j` to its closest primary for `0 < μ < 1` (and `0` otherwise). -/
noncomputable def collinearDist (j : CollinearPoint) (μ : ℝ) : ℝ :=
  if h : 0 < μ ∧ μ < 1 then
    match j with
    | .L₁ => (existsUnique_eulerQuintic₁_root h.1 h.2).choose
    | .L₂ => (existsUnique_eulerQuintic₂_root h.1 h.2).choose
    | .L₃ => (existsUnique_eulerQuintic₃_root h.1 h.2).choose
  else 0

theorem collinearDist_def : collinearDist = fun j μ ↦
    if h : 0 < μ ∧ μ < 1 then
      match j with
      | .L₁ => (existsUnique_eulerQuintic₁_root h.1 h.2).choose
      | .L₂ => (existsUnique_eulerQuintic₂_root h.1 h.2).choose
      | .L₃ => (existsUnique_eulerQuintic₃_root h.1 h.2).choose
    else 0 := by rfl

private theorem collinearDist_of_mem_Ioo {μ : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ < 1)
    (j : CollinearPoint) :
    collinearDist j μ = match j with
      | .L₁ => (existsUnique_eulerQuintic₁_root hμ₀ hμ₁).choose
      | .L₂ => (existsUnique_eulerQuintic₂_root hμ₀ hμ₁).choose
      | .L₃ => (existsUnique_eulerQuintic₃_root hμ₀ hμ₁).choose := by
  have hμ : 0 < μ ∧ μ < 1 := ⟨hμ₀, hμ₁⟩
  rw [collinearDist_def]; dsimp only; rw [dite_eq_left_of_eq_true (eq_true hμ)]; rfl

/-- For `0 < μ < 1`, `collinearDist j μ ∈ (0, 1)` for every `j ∈ {L₁, L₂, L₃}`. -/
theorem collinearDist_mem_Ioo {μ : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ < 1) (j : CollinearPoint) :
    collinearDist j μ ∈ Set.Ioo 0 1 := by
  rw [collinearDist_of_mem_Ioo hμ₀ hμ₁]
  cases j with
  | L₁ => exact (existsUnique_eulerQuintic₁_root hμ₀ hμ₁).choose_spec.1.1
  | L₂ =>
    obtain ⟨γ, hγIoo, hγ0⟩ := exists_eulerQuintic₂_root_Ioo hμ₀ hμ₁
    rwa [← (existsUnique_eulerQuintic₂_root hμ₀ hμ₁).choose_spec.2 γ ⟨hγIoo.1, hγ0⟩]
  | L₃ =>
    obtain ⟨γ, hγIoo, hγ0⟩ := exists_eulerQuintic₃_root_Ioo hμ₀ hμ₁
    rwa [← (existsUnique_eulerQuintic₃_root hμ₀ hμ₁).choose_spec.2 γ ⟨hγIoo.1, hγ0⟩]

/-- Strict positivity `0 < collinearDist j μ` for `0 < μ < 1`. -/
theorem collinearDist_pos {μ : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ < 1) (j : CollinearPoint) :
    0 < collinearDist j μ := (collinearDist_mem_Ioo hμ₀ hμ₁ j).1

/-- Strict upper bound `collinearDist j μ < 1` for `0 < μ < 1`. -/
theorem collinearDist_lt_one {μ : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ < 1) (j : CollinearPoint) :
    collinearDist j μ < 1 := (collinearDist_mem_Ioo hμ₀ hμ₁ j).2

/-- `collinearDist j μ` solves `eulerQuintic j μ (collinearDist j μ) = 0` for `0 < μ < 1`. -/
theorem eulerQuintic_collinearDist {μ : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ < 1) (j : CollinearPoint) :
    eulerQuintic j μ (collinearDist j μ) = 0 := by
  rw [collinearDist_of_mem_Ioo hμ₀ hμ₁]
  cases j
  · exact (existsUnique_eulerQuintic₁_root hμ₀ hμ₁).choose_spec.1.2
  · exact (existsUnique_eulerQuintic₂_root hμ₀ hμ₁).choose_spec.1.2
  · exact (existsUnique_eulerQuintic₃_root hμ₀ hμ₁).choose_spec.1.2

/-- `collinearDist L₁ μ` solves `eulerQuintic₁ μ (collinearDist L₁ μ) = 0` for `0 < μ < 1`. -/
theorem eulerQuintic₁_collinearDist {μ : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ < 1) :
    eulerQuintic₁ μ (collinearDist .L₁ μ) = 0 := eulerQuintic_collinearDist hμ₀ hμ₁ .L₁

/-- `collinearDist L₂ μ` solves `eulerQuintic₂ μ (collinearDist L₂ μ) = 0` for `0 < μ < 1`. -/
theorem eulerQuintic₂_collinearDist {μ : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ < 1) :
    eulerQuintic₂ μ (collinearDist .L₂ μ) = 0 := eulerQuintic_collinearDist hμ₀ hμ₁ .L₂

/-- `collinearDist L₃ μ` solves `eulerQuintic₃ μ (collinearDist L₃ μ) = 0` for `0 < μ < 1`. -/
theorem eulerQuintic₃_collinearDist {μ : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ < 1) :
    eulerQuintic₃ μ (collinearDist .L₃ μ) = 0 := eulerQuintic_collinearDist hμ₀ hμ₁ .L₃

/-- Uniqueness characterization of `collinearDist L₁ μ` on `(0, 1)` for `0 < μ < 1`. -/
theorem collinearDist_L₁_eq_iff {μ γ : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ < 1) :
    collinearDist .L₁ μ = γ ↔ γ ∈ Set.Ioo 0 1 ∧ eulerQuintic₁ μ γ = 0 := by
  refine ⟨by rintro rfl; exact ⟨collinearDist_mem_Ioo hμ₀ hμ₁ .L₁,
    eulerQuintic₁_collinearDist hμ₀ hμ₁⟩, fun hγ ↦ ?_⟩
  rw [collinearDist_of_mem_Ioo hμ₀ hμ₁]
  exact ((existsUnique_eulerQuintic₁_root hμ₀ hμ₁).choose_spec.2 γ hγ).symm

/-- Uniqueness characterization of `collinearDist L₂ μ` on `(0, ∞)` for `0 < μ < 1`. -/
theorem collinearDist_L₂_eq_iff {μ γ : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ < 1) :
    collinearDist .L₂ μ = γ ↔ 0 < γ ∧ eulerQuintic₂ μ γ = 0 := by
  refine ⟨by rintro rfl; exact ⟨collinearDist_pos hμ₀ hμ₁ .L₂,
    eulerQuintic₂_collinearDist hμ₀ hμ₁⟩, fun hγ ↦ ?_⟩
  rw [collinearDist_of_mem_Ioo hμ₀ hμ₁]
  exact ((existsUnique_eulerQuintic₂_root hμ₀ hμ₁).choose_spec.2 γ hγ).symm

/-- Uniqueness characterization of `collinearDist L₃ μ` on `(0, ∞)` for `0 < μ < 1`. -/
theorem collinearDist_L₃_eq_iff {μ γ : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ < 1) :
    collinearDist .L₃ μ = γ ↔ 0 < γ ∧ eulerQuintic₃ μ γ = 0 := by
  refine ⟨by rintro rfl; exact ⟨collinearDist_pos hμ₀ hμ₁ .L₃,
    eulerQuintic₃_collinearDist hμ₀ hμ₁⟩, fun hγ ↦ ?_⟩
  rw [collinearDist_of_mem_Ioo hμ₀ hμ₁]
  exact ((existsUnique_eulerQuintic₃_root hμ₀ hμ₁).choose_spec.2 γ hγ).symm

/-- Primary-swap duality `collinearDist L₃ μ = collinearDist L₂ (1 - μ)` for `0 < μ < 1`. -/
theorem collinearDist_L₃_eq_collinearDist_L₂_one_sub {μ : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ < 1) :
    collinearDist .L₃ μ = collinearDist .L₂ (1 - μ) := by
  rw [collinearDist_L₃_eq_iff hμ₀ hμ₁, eulerQuintic₃_eq_eulerQuintic₂_one_sub]
  exact ⟨collinearDist_pos (sub_pos.mpr hμ₁) (by linarith) .L₂,
    eulerQuintic₂_collinearDist (sub_pos.mpr hμ₁) (by linarith)⟩

/-- Strict root-bracketing enclosure for `collinearDist L₁ μ` on `(0, 1)` from sign changes of
`eulerQuintic₁ μ`. -/
theorem collinearDist_L₁_mem_Ioo_of_lt_pos {μ a b : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ < 1)
    (ha₀ : 0 < a) (ha₁ : a < 1) (hb₀ : 0 < b) (hb₁ : b < 1)
    (ha : eulerQuintic₁ μ a < 0) (hb : 0 < eulerQuintic₁ μ b) :
    collinearDist .L₁ μ ∈ Set.Ioo a b := by
  have hγ := collinearDist_mem_Ioo hμ₀ hμ₁ .L₁
  have hγ0 := eulerQuintic₁_collinearDist hμ₀ hμ₁
  let F : ℝ → ℝ := fun x ↦ (μ - 1 + x) + (1 - μ) / (1 - x) ^ 2 - μ / x ^ 2
  have hmono := force₁_strictMonoOn hμ₀ hμ₁
  have hFγ : F (collinearDist .L₁ μ) = 0 := by
    rw [eulerQuintic₁_eq_mul_force μ hγ.1.ne' hγ.2.ne] at hγ0
    exact (mul_eq_zero.mp hγ0).resolve_left
      (mul_pos (sq_pos_of_pos hγ.1) (sq_pos_of_pos (sub_pos.mpr hγ.2))).ne'
  have hFa : F a < 0 := by
    rw [eulerQuintic₁_eq_mul_force μ ha₀.ne' ha₁.ne] at ha
    exact neg_of_mul_neg_right ha (mul_pos (sq_pos_of_pos ha₀) (sq_pos_of_pos (sub_pos.mpr ha₁))).le
  have hFb : 0 < F b := by
    rw [eulerQuintic₁_eq_mul_force μ hb₀.ne' hb₁.ne] at hb
    exact pos_of_mul_pos_right hb (mul_pos (sq_pos_of_pos hb₀) (sq_pos_of_pos (sub_pos.mpr hb₁))).le
  refine ⟨?_, ?_⟩
  · by_contra! hle
    rcases eq_or_lt_of_le hle with h | hlt
    · rw [h] at hFγ; linarith
    · linarith [hmono hγ ⟨ha₀, ha₁⟩ hlt]
  · by_contra! hle
    rcases eq_or_lt_of_le hle with h | hlt
    · rw [← h] at hFγ; linarith
    · linarith [hmono ⟨hb₀, hb₁⟩ hγ hlt]

private theorem dist_axis_eq_abs (X c : ℝ) :
    dist (!₂[X, 0, 0] : V3) !₂[c, 0, 0] = |X - c| := by
  have hsq : dist (!₂[X, 0, 0] : V3) !₂[c, 0, 0] ^ 2 = (X - c) ^ 2 := by
    rw [dist_eq_norm, v3_norm_sq]; simp
  rw [← Real.sqrt_sq dist_nonneg, hsq, Real.sqrt_sq_eq_abs]

private theorem effectivePotentialGrad_axis_eq_zero_iff (μ X : ℝ) :
    effectivePotentialGrad μ !₂[X, 0, 0] = 0 ↔
      X - ((1 - μ) / |X - μ| ^ 3) * (X - μ) - (μ / |X + 1 - μ| ^ 3) * (X + 1 - μ) = 0 := by
  rw [v3_ext_iff]
  simp only [effectivePotentialGrad_apply, dist_axis_eq_abs, PiLp.sub_apply, PiLp.smul_apply,
    PiLp.zero_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, sub_self, mul_zero, and_true]
  rw [show X - (-1 + μ) = X + 1 - μ by ring]

/-- A collisionless point `(X, 0, 0)` on the primary axis (`X ≠ μ`, `X ≠ -1 + μ`) is a critical
point of `ertbpPotential e μ · f` (`ertbpPotentialGrad e μ !₂[X, 0, 0] f = 0`, for `0 < μ < 1` and
`1 + e cos f ≠ 0`) if and only if `X` is one of `μ - 1 + γ₁`, `μ - 1 - γ₂`, or `μ + γ₃`. -/
theorem ertbpPotentialGrad_collinear_eq_zero_iff {e μ X f : ℝ}
    (hμ₀ : 0 < μ) (hμ₁ : μ < 1) (hc : 1 + e * Real.cos f ≠ 0)
    (hX₁ : X ≠ μ) (hX₂ : X ≠ -1 + μ) :
    ertbpPotentialGrad e μ !₂[X, 0, 0] f = 0 ↔
      X = μ - 1 + collinearDist .L₁ μ ∨
        X = μ - 1 - collinearDist .L₂ μ ∨
        X = μ + collinearDist .L₃ μ := by
  have hhead : ertbpPotentialGrad e μ !₂[X, 0, 0] f =
      (1 + e * Real.cos f)⁻¹ • effectivePotentialGrad μ !₂[X, 0, 0] := by
    rw [ertbpPotentialGrad_def]
  rw [hhead, smul_eq_zero_iff_right (inv_ne_zero hc), effectivePotentialGrad_axis_eq_zero_iff]
  rcases lt_trichotomy X (-1 + μ) with hlt | rfl | hgt
  · set γ := -1 + μ - X
    have hγpos : 0 < γ := by dsimp [γ]; linarith
    have hforce : X - ((1 - μ) / |X - μ| ^ 3) * (X - μ) - (μ / |X + 1 - μ| ^ 3) * (X + 1 - μ) =
        -eulerQuintic₂ μ γ / (γ ^ 2 * (1 + γ) ^ 2) := by
      rw [show |X - μ| = 1 + γ by rw [abs_of_neg (by linarith)]; dsimp [γ]; ring,
        show |X + 1 - μ| = γ by rw [abs_of_neg (by linarith)]; dsimp [γ]; ring,
        eulerQuintic₂_eq_mul_force μ hγpos.ne' (by linarith), show X = μ - 1 - γ by dsimp [γ]; ring]
      field_simp [hγpos.ne', (by linarith : 1 + γ ≠ 0)]; ring
    rw [hforce, div_eq_zero_iff, neg_eq_zero,
      or_iff_left (mul_ne_zero (pow_ne_zero 2 hγpos.ne') (pow_ne_zero 2 (by linarith)))]
    refine ⟨fun h0 ↦ Or.inr (Or.inl ?_), ?_⟩
    · rw [(collinearDist_L₂_eq_iff hμ₀ hμ₁).mpr ⟨hγpos, h0⟩]; dsimp [γ]; ring
    · rintro (h1 | h2 | h3)
      · linarith [collinearDist_pos hμ₀ hμ₁ .L₁]
      · rw [show γ = collinearDist .L₂ μ by dsimp [γ]; linarith]
        exact eulerQuintic₂_collinearDist hμ₀ hμ₁
      · linarith [collinearDist_pos hμ₀ hμ₁ .L₃]
  · exact (hX₂ rfl).elim
  · rcases lt_trichotomy X μ with hmid | rfl | hright
    · set γ := X + 1 - μ
      have hγ₀ : 0 < γ := by dsimp [γ]; linarith
      have hγ₁ : γ < 1 := by dsimp [γ]; linarith
      have hforce : X - ((1 - μ) / |X - μ| ^ 3) * (X - μ) - (μ / |X + 1 - μ| ^ 3) * (X + 1 - μ) =
          eulerQuintic₁ μ γ / (γ ^ 2 * (1 - γ) ^ 2) := by
        rw [show |X - μ| = 1 - γ by rw [abs_of_neg (by linarith)]; dsimp [γ]; ring,
          show |X + 1 - μ| = γ from abs_of_pos hγ₀, eulerQuintic₁_eq_mul_force μ hγ₀.ne' hγ₁.ne,
          show X = μ - 1 + γ by dsimp [γ]; ring]
        field_simp [hγ₀.ne', (sub_pos.mpr hγ₁).ne']; ring
      rw [hforce, div_eq_zero_iff,
        or_iff_left (mul_ne_zero (pow_ne_zero 2 hγ₀.ne') (pow_ne_zero 2 (sub_pos.mpr hγ₁).ne'))]
      refine ⟨fun h0 ↦ Or.inl ?_, ?_⟩
      · rw [(collinearDist_L₁_eq_iff hμ₀ hμ₁).mpr ⟨⟨hγ₀, hγ₁⟩, h0⟩]; dsimp [γ]; ring
      · rintro (h1 | h2 | h3)
        · rw [show γ = collinearDist .L₁ μ by dsimp [γ]; linarith]
          exact eulerQuintic₁_collinearDist hμ₀ hμ₁
        · linarith [collinearDist_pos hμ₀ hμ₁ .L₂]
        · linarith [collinearDist_pos hμ₀ hμ₁ .L₃]
    · exact (hX₁ rfl).elim
    · set γ := X - μ
      have hγpos : 0 < γ := sub_pos.mpr hright
      have hforce : X - ((1 - μ) / |X - μ| ^ 3) * (X - μ) - (μ / |X + 1 - μ| ^ 3) * (X + 1 - μ) =
          eulerQuintic₃ μ γ / (γ ^ 2 * (1 + γ) ^ 2) := by
        rw [show |X - μ| = γ from abs_of_pos hγpos,
          show |X + 1 - μ| = 1 + γ by rw [abs_of_pos (by linarith)]; dsimp [γ]; ring,
          eulerQuintic₃_eq_mul_force μ hγpos.ne' (by linarith), show X = μ + γ by dsimp [γ]; ring]
        field_simp [hγpos.ne', (by linarith : 1 + γ ≠ 0)]; ring
      rw [hforce, div_eq_zero_iff,
        or_iff_left (mul_ne_zero (pow_ne_zero 2 hγpos.ne') (pow_ne_zero 2 (by linarith)))]
      refine ⟨fun h0 ↦ Or.inr (Or.inr ?_), ?_⟩
      · rw [(collinearDist_L₃_eq_iff hμ₀ hμ₁).mpr ⟨hγpos, h0⟩]; dsimp [γ]; ring
      · rintro (h1 | h2 | h3)
        · linarith [collinearDist_lt_one hμ₀ hμ₁ .L₁]
        · linarith [collinearDist_pos hμ₀ hμ₁ .L₂]
        · rw [show γ = collinearDist .L₃ μ by dsimp [γ]; linarith]
          exact eulerQuintic₃_collinearDist hμ₀ hμ₁

/-! ### Part 2: Local coordinate and energy transformations -/

/-- Shift parameter `a_j(μ)` (`-1 + γ₁`, `-1 - γ₂`, `γ₃`) placing `L_j` at `X = μ + a_j`. -/
noncomputable def collinearShiftA (j : CollinearPoint) (μ : ℝ) : ℝ :=
  match j with
  | .L₁ => -1 + collinearDist .L₁ μ | .L₂ => -1 - collinearDist .L₂ μ | .L₃ => collinearDist .L₃ μ

theorem collinearShiftA_def : collinearShiftA = fun j μ ↦
    match j with
    | .L₁ => -1 + collinearDist .L₁ μ | .L₂ => -1 - collinearDist .L₂ μ
    | .L₃ => collinearDist .L₃ μ := by rfl

@[simp] theorem collinearShiftA_apply (j : CollinearPoint) (μ : ℝ) : collinearShiftA j μ =
    match j with
    | .L₁ => -1 + collinearDist .L₁ μ | .L₂ => -1 - collinearDist .L₂ μ
    | .L₃ => collinearDist .L₃ μ := by rfl

/-- Orientation sign `∓1` in the local coordinate map (`-1` for `L₁, L₂` and `+1` for `L₃`). -/
def collinearSign (j : CollinearPoint) : ℝ :=
  match j with | .L₁ => -1 | .L₂ => -1 | .L₃ => 1

theorem collinearSign_def : collinearSign = fun j : CollinearPoint ↦
    match j with | .L₁ => -1 | .L₂ => -1 | .L₃ => 1 := by rfl

@[simp] theorem collinearSign_apply (j : CollinearPoint) :
    collinearSign j = match j with | .L₁ => -1 | .L₂ => -1 | .L₃ => 1 := by rfl

/-- `collinearSign j ^ 2 = 1` for every collinear point `j`. -/
theorem collinearSign_sq (j : CollinearPoint) : collinearSign j ^ 2 = 1 := by
  cases j <;> norm_num

/-- Position `(μ + a_j, 0, 0)` of `L_j` in the rotating-pulsating barycentric frame. -/
noncomputable def collinearPos (j : CollinearPoint) (μ : ℝ) : V3 :=
  !₂[μ + collinearShiftA j μ, 0, 0]

theorem collinearPos_def : collinearPos = fun j μ ↦ (!₂[μ + collinearShiftA j μ, 0, 0] : V3) := by
  rfl

@[simp] theorem collinearPos_apply (j : CollinearPoint) (μ : ℝ) :
    collinearPos j μ = !₂[μ + collinearShiftA j μ, 0, 0] := by rfl

/-- Exact distance `r₁(L_j)` from `collinearPos j μ` to the larger primary `P₁` for `0 < μ < 1`. -/
theorem distPrimary₁_collinearPos {μ : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ < 1) (j : CollinearPoint) :
    distPrimary₁ μ (collinearPos j μ) =
      match j with
      | .L₁ => 1 - collinearDist .L₁ μ | .L₂ => 1 + collinearDist .L₂ μ
      | .L₃ => collinearDist .L₃ μ := by
  rw [distPrimary₁_apply, collinearPos_apply, dist_axis_eq_abs]
  cases j with
  | L₁ =>
    have h := collinearDist_lt_one hμ₀ hμ₁ .L₁
    simp only [collinearShiftA_apply, add_sub_cancel_left]; rw [abs_of_neg (by linarith)]; ring
  | L₂ =>
    have h := collinearDist_pos hμ₀ hμ₁ .L₂
    simp only [collinearShiftA_apply, add_sub_cancel_left]; rw [abs_of_neg (by linarith)]; ring
  | L₃ =>
    simp only [collinearShiftA_apply, add_sub_cancel_left,
      abs_of_pos (collinearDist_pos hμ₀ hμ₁ .L₃)]

/-- Exact distance `r₂(L_j)` from `collinearPos j μ` to the smaller primary `P₂` for `0 < μ < 1`. -/
theorem distPrimary₂_collinearPos {μ : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ < 1) (j : CollinearPoint) :
    distPrimary₂ μ (collinearPos j μ) =
      match j with
      | .L₁ => collinearDist .L₁ μ | .L₂ => collinearDist .L₂ μ
      | .L₃ => 1 + collinearDist .L₃ μ := by
  rw [distPrimary₂_apply, collinearPos_apply, dist_axis_eq_abs]
  cases j with
  | L₁ =>
    simp only [collinearShiftA_apply]
    rw [show μ + (-1 + collinearDist .L₁ μ) - (-1 + μ) = collinearDist .L₁ μ by ring,
      abs_of_pos (collinearDist_pos hμ₀ hμ₁ .L₁)]
  | L₂ =>
    simp only [collinearShiftA_apply]
    rw [show μ + (-1 - collinearDist .L₂ μ) - (-1 + μ) = -collinearDist .L₂ μ by ring,
      abs_neg, abs_of_pos (collinearDist_pos hμ₀ hμ₁ .L₂)]
  | L₃ =>
    have h := collinearDist_pos hμ₀ hμ₁ .L₃
    simp only [collinearShiftA_apply]
    rw [show μ + collinearDist .L₃ μ - (-1 + μ) = 1 + collinearDist .L₃ μ by ring,
      abs_of_pos (by linarith)]

/-- Every collinear equilibrium position `collinearPos j μ` (`0 < μ < 1`) avoids both primaries. -/
theorem collinearPos_mem_collisionless {μ : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ < 1) (j : CollinearPoint) :
    distPrimary₁ μ (collinearPos j μ) ≠ 0 ∧ distPrimary₂ μ (collinearPos j μ) ≠ 0 := by
  rw [distPrimary₁_collinearPos hμ₀ hμ₁ j, distPrimary₂_collinearPos hμ₀ hμ₁ j]
  cases j with
  | L₁ => exact ⟨(sub_pos.mpr (collinearDist_lt_one hμ₀ hμ₁ .L₁)).ne',
      (collinearDist_pos hμ₀ hμ₁ .L₁).ne'⟩
  | L₂ => have h := collinearDist_pos hμ₀ hμ₁ .L₂; exact ⟨by linarith, h.ne'⟩
  | L₃ => have h := collinearDist_pos hμ₀ hμ₁ .L₃; exact ⟨h.ne', by linarith⟩

/-- For `0 < μ < 1`, `effectivePotentialGrad μ (collinearPos j μ) = 0`. -/
theorem effectivePotentialGrad_collinearPos {μ : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ < 1)
    (j : CollinearPoint) : effectivePotentialGrad μ (collinearPos j μ) = 0 := by
  have hcol := collinearPos_mem_collisionless hμ₀ hμ₁ j
  have hX₁ : μ + collinearShiftA j μ ≠ μ := fun heq ↦ by
    apply (distPrimary₁_ne_zero_iff μ (collinearPos j μ)).mp hcol.1
    rw [collinearPos_apply, heq, primaryPos₁_apply]
  have hX₂ : μ + collinearShiftA j μ ≠ -1 + μ := fun heq ↦ by
    apply (distPrimary₂_ne_zero_iff μ (collinearPos j μ)).mp hcol.2
    rw [collinearPos_apply, heq, primaryPos₂_apply]
  have hiff := ertbpPotentialGrad_collinear_eq_zero_iff (e := 0) (f := 0) hμ₀ hμ₁
    (by norm_num) hX₁ hX₂
  have h0 : ertbpPotentialGrad 0 μ !₂[μ + collinearShiftA j μ, 0, 0] 0 =
      effectivePotentialGrad μ (collinearPos j μ) := by
    rw [ertbpPotentialGrad_def, collinearPos_apply]; dsimp only
    rw [zero_mul, add_zero, inv_one, one_smul]
  rw [← h0, hiff]
  cases j
  · left; simp only [collinearShiftA_apply]; ring
  · right; left; simp only [collinearShiftA_apply]; ring
  · right; right; simp only [collinearShiftA_apply]

/-- For `0 < μ < 1`, `ertbpPotentialGrad` vanishes at `collinearPos j μ` for all `e` and `f`. -/
theorem ertbpPotentialGrad_collinearPos {μ : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ < 1)
    (j : CollinearPoint) (e f : ℝ) : ertbpPotentialGrad e μ (collinearPos j μ) f = 0 := by
  rw [ertbpPotentialGrad_def]; dsimp only
  rw [effectivePotentialGrad_collinearPos hμ₀ hμ₁ j, smul_zero]

/-- Local-to-synodic spatial coordinate map `(x, y, z) ↦ (∓ γ_j x + μ + a_j, ∓ γ_j y, γ_j z)`
centered at `collinearPos j μ`. -/
noncomputable def localToSynodic (j : CollinearPoint) (μ : ℝ) (q : V3) : V3 :=
  !₂[collinearSign j * collinearDist j μ * q 0 + μ + collinearShiftA j μ,
    collinearSign j * collinearDist j μ * q 1, collinearDist j μ * q 2]

theorem localToSynodic_def : localToSynodic = fun j μ q ↦
    (!₂[collinearSign j * collinearDist j μ * q 0 + μ + collinearShiftA j μ,
      collinearSign j * collinearDist j μ * q 1, collinearDist j μ * q 2] : V3) := by rfl

@[simp] theorem localToSynodic_apply (j : CollinearPoint) (μ : ℝ) (q : V3) :
    localToSynodic j μ q =
      !₂[collinearSign j * collinearDist j μ * q 0 + μ + collinearShiftA j μ,
        collinearSign j * collinearDist j μ * q 1, collinearDist j μ * q 2] := by rfl

/-- At the local origin `q = 0`, `localToSynodic j μ 0 = collinearPos j μ`. -/
theorem localToSynodic_zero (j : CollinearPoint) (μ : ℝ) :
    localToSynodic j μ 0 = collinearPos j μ := by rw [v3_ext_iff]; simp

/-- Phase-space lift of `localToSynodic` mapping local coordinates and conjugate momenta `(q, p)`
(`p_x = x' - y`, `p_y = y' + x`, `p_z = z'`) to synodic phase-space coordinates `(Q, P)`
(`p_X = ∓ γ_j p_x`, `p_Y = ∓ γ_j p_y + μ + a_j`, `p_Z = γ_j p_z`). -/
noncomputable def localToSynodicPhase (j : CollinearPoint) (μ : ℝ) (z : PhaseSpace3) :
    PhaseSpace3 :=
  (localToSynodic j μ z.1,
    !₂[collinearSign j * collinearDist j μ * z.2 0,
      collinearSign j * collinearDist j μ * z.2 1 + μ + collinearShiftA j μ,
      collinearDist j μ * z.2 2])

theorem localToSynodicPhase_def : localToSynodicPhase = fun j μ z ↦
    (localToSynodic j μ z.1,
      !₂[collinearSign j * collinearDist j μ * z.2 0,
        collinearSign j * collinearDist j μ * z.2 1 + μ + collinearShiftA j μ,
        collinearDist j μ * z.2 2]) := by rfl

@[simp] theorem localToSynodicPhase_apply (j : CollinearPoint) (μ : ℝ) (z : PhaseSpace3) :
    localToSynodicPhase j μ z =
      (localToSynodic j μ z.1,
        !₂[collinearSign j * collinearDist j μ * z.2 0,
          collinearSign j * collinearDist j μ * z.2 1 + μ + collinearShiftA j μ,
          collinearDist j μ * z.2 2]) := by rfl

/-- Exact kinetic-Coriolis-centrifugal rescaling under `localToSynodicPhase`. -/
theorem ertbpHamiltonian_localToSynodicPhase_closed (j : CollinearPoint) (e μ f : ℝ) (q p : V3) :
    ertbpHamiltonian e μ f (localToSynodicPhase j μ (q, p)) =
      collinearDist j μ ^ 2 *
          ((1 / 2) * ‖p‖ ^ 2 + q 1 * p 0 - q 0 * p 1 + (1 / 2) * ‖q‖ ^ 2) -
        ertbpPotential e μ (localToSynodic j μ q) f := by
  have hs : collinearSign j ^ 2 = 1 := collinearSign_sq j
  rw [ertbpHamiltonian_def]; dsimp only
  simp only [localToSynodicPhase_apply, localToSynodic_apply, v3_norm_sq, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  linear_combination
    (collinearDist j μ ^ 2 * ((1 / 2) * p 0 ^ 2 + (1 / 2) * p 1 ^ 2 + q 1 * p 0 - q 0 * p 1 +
      (1 / 2) * q 0 ^ 2 + (1 / 2) * q 1 ^ 2)) * hs

/-- Closed-form effective potential `W` at `L₁` (`0 < μ < 1`), matching Section 2.2 up to
`(1 / 2) * μ * (1 - μ)`. -/
theorem effectivePotentialW_collinearPos_L₁ {μ : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ < 1) :
    effectivePotentialW μ (collinearPos .L₁ μ) =
      (1 / 2) * (1 - collinearDist .L₁ μ - μ) ^ 2 + μ / collinearDist .L₁ μ +
        (1 - μ) / (1 - collinearDist .L₁ μ) + (1 / 2) * μ * (1 - μ) := by
  rw [effectivePotentialW_def]; dsimp only
  rw [distPrimary₁_collinearPos hμ₀ hμ₁ .L₁, distPrimary₂_collinearPos hμ₀ hμ₁ .L₁,
    collinearPos_apply, v3_norm_sq]
  simp only [collinearShiftA_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]; ring

/-- Closed-form effective potential `W` at `L₂` (`0 < μ < 1`), matching Section 2.2 up to
`(1 / 2) * μ * (1 - μ)`. -/
theorem effectivePotentialW_collinearPos_L₂ {μ : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ < 1) :
    effectivePotentialW μ (collinearPos .L₂ μ) =
      (1 / 2) * (1 + collinearDist .L₂ μ - μ) ^ 2 + μ / collinearDist .L₂ μ +
        (1 - μ) / (1 + collinearDist .L₂ μ) + (1 / 2) * μ * (1 - μ) := by
  rw [effectivePotentialW_def]; dsimp only
  rw [distPrimary₁_collinearPos hμ₀ hμ₁ .L₂, distPrimary₂_collinearPos hμ₀ hμ₁ .L₂,
    collinearPos_apply, v3_norm_sq]
  simp only [collinearShiftA_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]; ring

/-- Closed-form effective potential `W` at `L₃` (`0 < μ < 1`), matching Section 2.2 up to
`(1 / 2) * μ * (1 - μ)`. -/
theorem effectivePotentialW_collinearPos_L₃ {μ : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ < 1) :
    effectivePotentialW μ (collinearPos .L₃ μ) =
      (1 / 2) * (collinearDist .L₃ μ + μ) ^ 2 + (1 - μ) / collinearDist .L₃ μ +
        μ / (1 + collinearDist .L₃ μ) + (1 / 2) * μ * (1 - μ) := by
  rw [effectivePotentialW_def]; dsimp only
  rw [distPrimary₁_collinearPos hμ₀ hμ₁ .L₃, distPrimary₂_collinearPos hμ₀ hμ₁ .L₃,
    collinearPos_apply, v3_norm_sq]
  simp only [collinearShiftA_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]; ring

/-! ### Part 3: Multipole coefficients `c_n(μ)`, `1 < c₂(μ)`, and resonance witnesses -/

/-- Collinear multipole coefficient `c_n(μ)` around `L_j` (`n : ℕ`). -/
noncomputable def collinearCoeff (j : CollinearPoint) (μ : ℝ) (n : ℕ) : ℝ :=
  let γ := collinearDist j μ
  match j with
  | .L₁ => (1 / γ ^ 3) * (μ + (-1) ^ n * ((1 - μ) * γ ^ (n + 1) / (1 - γ) ^ (n + 1)))
  | .L₂ => ((-1) ^ n / γ ^ 3) * (μ + (1 - μ) * γ ^ (n + 1) / (1 + γ) ^ (n + 1))
  | .L₃ => ((-1) ^ n / γ ^ 3) * (1 - μ + μ * γ ^ (n + 1) / (1 + γ) ^ (n + 1))

theorem collinearCoeff_def : collinearCoeff = fun j μ n ↦
    let γ := collinearDist j μ
    match j with
    | .L₁ => (1 / γ ^ 3) * (μ + (-1) ^ n * ((1 - μ) * γ ^ (n + 1) / (1 - γ) ^ (n + 1)))
    | .L₂ => ((-1) ^ n / γ ^ 3) * (μ + (1 - μ) * γ ^ (n + 1) / (1 + γ) ^ (n + 1))
    | .L₃ => ((-1) ^ n / γ ^ 3) * (1 - μ + μ * γ ^ (n + 1) / (1 + γ) ^ (n + 1)) := by rfl

@[simp] theorem collinearCoeff_apply (j : CollinearPoint) (μ : ℝ) (n : ℕ) :
    collinearCoeff j μ n =
      (let γ := collinearDist j μ
      match j with
      | .L₁ => (1 / γ ^ 3) * (μ + (-1) ^ n * ((1 - μ) * γ ^ (n + 1) / (1 - γ) ^ (n + 1)))
      | .L₂ => ((-1) ^ n / γ ^ 3) * (μ + (1 - μ) * γ ^ (n + 1) / (1 + γ) ^ (n + 1))
      | .L₃ => ((-1) ^ n / γ ^ 3) * (1 - μ + μ * γ ^ (n + 1) / (1 + γ) ^ (n + 1))) := by rfl

/-- Primary-swap duality `collinearCoeff L₃ μ n = collinearCoeff L₂ (1 - μ) n` for `0 < μ < 1`. -/
theorem collinearCoeff_L₃_eq_collinearCoeff_L₂_one_sub {μ : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ < 1)
    (n : ℕ) : collinearCoeff .L₃ μ n = collinearCoeff .L₂ (1 - μ) n := by
  simp only [collinearCoeff_apply, collinearDist_L₃_eq_collinearDist_L₂_one_sub hμ₀ hμ₁,
    sub_sub_cancel]

private noncomputable def muParamL₁ (γ : ℝ) : ℝ :=
  γ ^ 3 * (3 - 3 * γ + γ ^ 2) / ((1 - γ) ^ 2 + γ ^ 3 * (2 - γ))

private noncomputable def c₂ParamL₁ (γ : ℝ) : ℝ :=
  (4 - 2 * γ + 2 * γ ^ 2) / ((1 - γ) ^ 2 + γ ^ 3 * (2 - γ))

private theorem denomL₁_pos {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    0 < (1 - γ) ^ 2 + γ ^ 3 * (2 - γ) := by
  have h1 : 0 < 1 - γ := sub_pos.mpr hγ₁
  have h2 : 0 < 2 - γ := by linarith
  positivity

private theorem muParamL₁_mem_Ioo {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    muParamL₁ γ ∈ Set.Ioo 0 1 := by
  have hden := denomL₁_pos hγ₀ hγ₁
  have hq : 0 < 3 - 3 * γ + γ ^ 2 := by nlinarith
  have hnum : 0 < γ ^ 3 * (3 - 3 * γ + γ ^ 2) := by positivity
  have hdiff : ((1 - γ) ^ 2 + γ ^ 3 * (2 - γ)) - γ ^ 3 * (3 - 3 * γ + γ ^ 2) =
      (1 - γ) ^ 3 * (1 + γ + γ ^ 2) := by ring
  have h1 : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hcomp : 0 < (1 - γ) ^ 3 * (1 + γ + γ ^ 2) := by positivity
  exact ⟨div_pos hnum hden, (div_lt_one hden).mpr (by linarith)⟩

private theorem eulerQuintic₁_muParamL₁ {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    eulerQuintic₁ (muParamL₁ γ) γ = 0 := by
  rw [eulerQuintic₁_apply, muParamL₁]; field_simp [(denomL₁_pos hγ₀ hγ₁).ne']; ring

private theorem collinearCoeff_two_L₁_eq_c₂ParamL₁ {μ : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ < 1) :
    collinearCoeff .L₁ μ 2 = c₂ParamL₁ (collinearDist .L₁ μ) := by
  have hγ := collinearDist_mem_Ioo hμ₀ hμ₁ .L₁
  have h0 := eulerQuintic₁_collinearDist hμ₀ hμ₁
  rw [collinearCoeff_apply]; dsimp only
  generalize collinearDist .L₁ μ = γ at hγ h0 ⊢
  have hden := (denomL₁_pos hγ.1 hγ.2).ne'
  have hμeq : μ = muParamL₁ γ := by
    rw [muParamL₁, eq_div_iff hden]; rw [eulerQuintic₁_apply] at h0; linear_combination -h0
  rw [hμeq, muParamL₁, c₂ParamL₁]
  field_simp [hden, hγ.1.ne', (sub_pos.mpr hγ.2).ne']
  ring

private noncomputable def muParamL₂ (γ : ℝ) : ℝ :=
  γ ^ 3 * (3 + 3 * γ + γ ^ 2) / ((1 + γ) ^ 2 + γ ^ 3 * (2 + γ))

private noncomputable def c₂ParamL₂ (γ : ℝ) : ℝ :=
  (4 + 6 * γ + 4 * γ ^ 2) / ((1 + γ) * ((1 + γ) ^ 2 + γ ^ 3 * (2 + γ)))

private theorem denomL₂_pos {γ : ℝ} (hγ₀ : 0 ≤ γ) :
    0 < (1 + γ) ^ 2 + γ ^ 3 * (2 + γ) := by positivity

private theorem muParamL₂_mem_Ioo {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    muParamL₂ γ ∈ Set.Ioo 0 1 := by
  have hden := denomL₂_pos hγ₀.le
  have hnum : 0 < γ ^ 3 * (3 + 3 * γ + γ ^ 2) := by positivity
  have hdiff : ((1 + γ) ^ 2 + γ ^ 3 * (2 + γ)) - γ ^ 3 * (3 + 3 * γ + γ ^ 2) =
      (1 + γ) ^ 2 * (1 - γ) * (1 + γ + γ ^ 2) := by ring
  have h1 : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hcomp : 0 < (1 + γ) ^ 2 * (1 - γ) * (1 + γ + γ ^ 2) := by positivity
  exact ⟨div_pos hnum hden, (div_lt_one hden).mpr (by linarith)⟩

private theorem eulerQuintic₂_muParamL₂ {γ : ℝ} (hγ₀ : 0 ≤ γ) :
    eulerQuintic₂ (muParamL₂ γ) γ = 0 := by
  rw [eulerQuintic₂_apply, muParamL₂]; field_simp [(denomL₂_pos hγ₀).ne']; ring

private theorem collinearCoeff_two_L₂_eq_c₂ParamL₂ {μ : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ < 1) :
    collinearCoeff .L₂ μ 2 = c₂ParamL₂ (collinearDist .L₂ μ) := by
  have hγ := collinearDist_mem_Ioo hμ₀ hμ₁ .L₂
  have h0 := eulerQuintic₂_collinearDist hμ₀ hμ₁
  rw [collinearCoeff_apply]; dsimp only
  generalize collinearDist .L₂ μ = γ at hγ h0 ⊢
  have hden := (denomL₂_pos hγ.1.le).ne'
  have hμeq : μ = muParamL₂ γ := by
    rw [muParamL₂, eq_div_iff hden]; rw [eulerQuintic₂_apply] at h0; linear_combination -h0
  rw [hμeq, muParamL₂, c₂ParamL₂]
  field_simp [hden, hγ.1.ne', (by linarith [hγ.1] : 1 + γ ≠ 0)]
  ring

/-- Universal saddle-center stability inequality `1 < c₂(μ)` for all `0 < μ < 1` and all three
collinear equilibrium points `L₁, L₂, L₃`. -/
theorem one_lt_collinearCoeff_two {μ : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ < 1) (j : CollinearPoint) :
    1 < collinearCoeff j μ 2 := by
  have hL₂_case : ∀ {ν : ℝ}, 0 < ν → ν < 1 → 1 < collinearCoeff .L₂ ν 2 := by
    intro ν hν₀ hν₁
    rw [collinearCoeff_two_L₂_eq_c₂ParamL₂ hν₀ hν₁, c₂ParamL₂]
    set γ := collinearDist .L₂ ν
    have hγ := collinearDist_mem_Ioo hν₀ hν₁ .L₂
    have hγ0 : 0 < γ := hγ.1
    have h1 : 0 < 1 - γ := sub_pos.mpr hγ.2
    rw [one_lt_div (mul_pos (by linarith) (denomL₂_pos hγ0.le))]
    have hdiff : (4 + 6 * γ + 4 * γ ^ 2) - (1 + γ) * ((1 + γ) ^ 2 + γ ^ 3 * (2 + γ)) =
        (3 + 3 * γ + γ ^ 2) * (1 - γ) * (1 + γ + γ ^ 2) := by ring
    have hpos : 0 < (3 + 3 * γ + γ ^ 2) * (1 - γ) * (1 + γ + γ ^ 2) := by positivity
    linarith
  cases j with
  | L₁ =>
    rw [collinearCoeff_two_L₁_eq_c₂ParamL₁ hμ₀ hμ₁, c₂ParamL₁]
    set γ := collinearDist .L₁ μ
    have hγ := collinearDist_mem_Ioo hμ₀ hμ₁ .L₁
    rw [one_lt_div (denomL₁_pos hγ.1 hγ.2)]
    have hdiff : (4 - 2 * γ + 2 * γ ^ 2) - ((1 - γ) ^ 2 + γ ^ 3 * (2 - γ)) =
        3 + γ ^ 2 * (1 - γ) ^ 2 := by ring
    have hpos : 0 < 3 + γ ^ 2 * (1 - γ) ^ 2 := by positivity
    linarith
  | L₂ => exact hL₂_case hμ₀ hμ₁
  | L₃ =>
    rw [collinearCoeff_L₃_eq_collinearCoeff_L₂_one_sub hμ₀ hμ₁ 2]
    exact hL₂_case (sub_pos.mpr hμ₁) (by linarith)

/-- Existence of a physical mass ratio `μ ∈ (0, 1 / 2)` at which `collinearCoeff L₂ μ 2 = 9 / 4`
(realizing the third-order vertical parametric resonance `ω_z = 3 / 2`, `2 ω_z = 3`). -/
theorem exists_mu_collinearCoeff_L₂_eq_nine_fourths :
    ∃ μ ∈ Set.Ioo (0 : ℝ) (1 / 2), collinearCoeff .L₂ μ 2 = 9 / 4 := by
  have hcont : ContinuousOn c₂ParamL₂ (Set.Icc (1 / 4 : ℝ) (1 / 2)) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun γ hγ ↦
      (mul_pos (by linarith [hγ.1]) (denomL₂_pos (by linarith [hγ.1]))).ne'
  obtain ⟨γ, hγIcc, hγval⟩ :=
    intermediate_value_Icc' (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2) hcont
      ⟨(by norm_num [c₂ParamL₂] : c₂ParamL₂ (1 / 2) ≤ 9 / 4),
        (by norm_num [c₂ParamL₂] : (9 / 4 : ℝ) ≤ c₂ParamL₂ (1 / 4))⟩
  have hγ₀ : 0 < γ := by linarith [hγIcc.1]
  have hγ₁ : γ < 1 := by linarith [hγIcc.2]
  set μ := muParamL₂ γ
  have hμIoo := muParamL₂_mem_Ioo hγ₀ hγ₁
  have hμ_lt_half : μ < 1 / 2 := by
    dsimp only [μ, muParamL₂]; rw [div_lt_iff₀ (denomL₂_pos hγ₀.le)]
    have hpow3 : γ ^ 3 ≤ 1 / 8 := by nlinarith [hγIcc.1, hγIcc.2, sq_nonneg γ]
    have hpow4 : γ ^ 4 ≤ 1 / 16 := by nlinarith [hγIcc.1, hγIcc.2, hpow3]
    have hpow5 : γ ^ 5 ≤ 1 / 32 := by nlinarith [hγIcc.1, hγIcc.2, hpow4]
    nlinarith [hγIcc.1, hγIcc.2]
  have hdist : collinearDist .L₂ μ = γ :=
    (collinearDist_L₂_eq_iff hμIoo.1 hμIoo.2).mpr ⟨hγ₀, eulerQuintic₂_muParamL₂ hγ₀.le⟩
  exact ⟨μ, ⟨hμIoo.1, hμ_lt_half⟩, by
    rw [collinearCoeff_two_L₂_eq_c₂ParamL₂ hμIoo.1 hμIoo.2, hdist, hγval]⟩

/-- Existence of a physical mass ratio `μ ∈ (0, 1 / 2)` at which `collinearCoeff L₁ μ 2 = 25 / 4`
(realizing the vertical parametric resonance `ω_z = 5 / 2`, `2 ω_z = 5`). -/
theorem exists_mu_collinearCoeff_L₁_eq_twentyfive_fourths :
    ∃ μ ∈ Set.Ioo (0 : ℝ) (1 / 2), collinearCoeff .L₁ μ 2 = 25 / 4 := by
  have hcont : ContinuousOn c₂ParamL₁ (Set.Icc (1 / 4 : ℝ) (1 / 2)) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun γ hγ ↦
      (denomL₁_pos (by linarith [hγ.1]) (by linarith [hγ.2])).ne'
  obtain ⟨γ, hγIcc, hγval⟩ :=
    intermediate_value_Icc (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2) hcont
      ⟨(by norm_num [c₂ParamL₁] : c₂ParamL₁ (1 / 4) ≤ 25 / 4),
        (by norm_num [c₂ParamL₁] : (25 / 4 : ℝ) ≤ c₂ParamL₁ (1 / 2))⟩
  have hγ_half : γ < 1 / 2 :=
    lt_of_le_of_ne hγIcc.2 (by rintro rfl; norm_num [c₂ParamL₁] at hγval)
  have hγ₀ : 0 < γ := by linarith [hγIcc.1]
  have hγ₁ : γ < 1 := by linarith
  set μ := muParamL₁ γ
  have hμIoo := muParamL₁_mem_Ioo hγ₀ hγ₁
  have hμ_lt_half : μ < 1 / 2 := by
    dsimp only [μ, muParamL₁]; rw [div_lt_iff₀ (denomL₁_pos hγ₀ hγ₁)]
    have hdiff : ((1 - γ) ^ 2 + γ ^ 3 * (2 - γ)) - 2 * (γ ^ 3 * (3 - 3 * γ + γ ^ 2)) =
        (1 - 2 * γ) * (1 + γ ^ 2 * (1 - γ) ^ 2) := by ring
    have hpos : 0 < (1 - 2 * γ) * (1 + γ ^ 2 * (1 - γ) ^ 2) := mul_pos (by linarith) (by positivity)
    linarith
  have hdist : collinearDist .L₁ μ = γ :=
    (collinearDist_L₁_eq_iff hμIoo.1 hμIoo.2).mpr ⟨⟨hγ₀, hγ₁⟩, eulerQuintic₁_muParamL₁ hγ₀ hγ₁⟩
  exact ⟨μ, ⟨hμIoo.1, hμ_lt_half⟩, by
    rw [collinearCoeff_two_L₁_eq_c₂ParamL₁ hμIoo.1 hμIoo.2, hdist, hγval]⟩

/-! ### Part 4: Legendre homogeneous polynomials `T_n` and multipole expansion -/

/-- Homogeneous 3D Legendre polynomial `T_n(x, y, z) = ‖q‖^n P_n(x / ‖q‖)` (with `T_0(0) = 1` and
`T_n(0) = 0` for `n ≥ 1`). -/
noncomputable def legendreT (n : ℕ) (q : V3) : ℝ :=
  if ‖q‖ = 0 then (if n = 0 then 1 else 0)
  else ‖q‖ ^ n * Polynomial.aeval (q 0 / ‖q‖) (Polynomial.legendre n)

theorem legendreT_def : legendreT = fun n q ↦
    if ‖q‖ = 0 then (if n = 0 then 1 else 0)
    else ‖q‖ ^ n * Polynomial.aeval (q 0 / ‖q‖) (Polynomial.legendre n) := by rfl

@[simp] theorem legendreT_apply (n : ℕ) (q : V3) : legendreT n q =
    if q = 0 then (if n = 0 then 1 else 0)
    else ‖q‖ ^ n * Polynomial.aeval (q 0 / ‖q‖) (Polynomial.legendre n) := by
  rw [legendreT_def]; dsimp only; simp only [norm_eq_zero]

/-- Degree-zero homogeneous Legendre polynomial `T_0(q) = 1`. -/
theorem legendreT_zero (q : V3) : legendreT 0 q = 1 := by
  by_cases hq : q = 0 <;> simp [hq]

/-- Degree-one homogeneous Legendre polynomial `T_1(q) = x`. -/
theorem legendreT_one (q : V3) : legendreT 1 q = q 0 := by
  by_cases hq : q = 0
  · simp [hq]
  · simp [hq, mul_div_cancel₀ (q 0) (norm_ne_zero_iff.mpr hq)]

/-- Three-term recurrence `T_{n+2} = ((2n + 3)/(n + 2)) x T_{n+1} - ((n + 1)/(n + 2)) ‖q‖² T_n`. -/
theorem legendreT_add_two (n : ℕ) (q : V3) :
    legendreT (n + 2) q =
      ((2 * (n : ℝ) + 3) / ((n : ℝ) + 2)) * q 0 * legendreT (n + 1) q -
        (((n : ℝ) + 1) / ((n : ℝ) + 2)) * ‖q‖ ^ 2 * legendreT n q := by
  by_cases hq : q = 0
  · simp [hq]
  · have hn : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq
    simp only [legendreT_apply, hq, ↓reduceIte]
    rw [PaperLib.Polynomial.aeval_legendre_add_two_div n (q 0 / ‖q‖)]
    have hpow1 : ‖q‖ ^ (n + 2) * (q 0 / ‖q‖) = q 0 * ‖q‖ ^ (n + 1) := by
      rw [pow_succ ‖q‖ (n + 1), mul_assoc, mul_div_cancel₀ _ hn, mul_comm]
    have hpow2 : ‖q‖ ^ (n + 2) = ‖q‖ ^ 2 * ‖q‖ ^ n := by ring
    linear_combination
      ((2 * (n : ℝ) + 3) / ((n : ℝ) + 2)) *
        Polynomial.aeval (q 0 / ‖q‖) (Polynomial.legendre (n + 1)) * hpow1 -
      (((n : ℝ) + 1) / ((n : ℝ) + 2)) *
        Polynomial.aeval (q 0 / ‖q‖) (Polynomial.legendre n) * hpow2

/-- Compatibility of `legendreT 2 q` with `ComplexNormalForm.legendreT₂` and
`x² - (1/2) y² - (1/2) z²`. -/
theorem legendreT_two_eq_legendreT₂ (q : V3) :
    legendreT 2 q = legendreT₂ q.ofLp ∧
      legendreT 2 q = q 0 ^ 2 - (1 / 2) * q 1 ^ 2 - (1 / 2) * q 2 ^ 2 := by
  have h := legendreT_add_two 0 q
  rw [legendreT_one, legendreT_zero, v3_norm_sq] at h
  simp only [Nat.cast_zero, mul_zero, zero_add] at h
  exact ⟨by rw [h, legendreT₂_apply]; ring, by rw [h]; ring⟩

/-- Identification `C_n^{1/2}(X) = P_n(X)` in `ℝ[X]` between Gegenbauer and Legendre polynomials. -/
theorem gegenbauerPoly_half_eq_map_legendre (n : ℕ) :
    Polynomial.gegenbauerPoly ℝ (1 / 2) n = (Polynomial.legendre n).map (algebraMap ℚ ℝ) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 =>
      rw [Polynomial.gegenbauerPoly_one, PaperLib.Polynomial.legendre_one, Polynomial.map_X]
      norm_num
    | k + 2 =>
      rw [Polynomial.gegenbauerPoly_add_two, PaperLib.Polynomial.map_legendre_add_two_div,
        ih (k + 1) (by omega), ih k (by omega),
        show 2 * ((k : ℝ) + 1 + 1 / 2) = 2 * (k : ℝ) + 3 by ring,
        show (k : ℝ) + 2 * (1 / 2 : ℝ) = (k : ℝ) + 1 by ring]

/-- Uniform bound `|P_n(t)| ≤ 1` for all `t ∈ [-1, 1]` and `n : ℕ`. -/
theorem abs_aeval_legendre_le_one {t : ℝ} (ht : t ∈ Set.Icc (-1) 1) (n : ℕ) :
    |Polynomial.aeval t (Polynomial.legendre n)| ≤ 1 := by
  have hev : Polynomial.aeval t (Polynomial.legendre n) =
      (Polynomial.gegenbauerPoly ℝ (1 / 2) n).eval t := by
    rw [gegenbauerPoly_half_eq_map_legendre, Polynomial.eval_map_algebraMap]
  have hev1 : (Polynomial.gegenbauerPoly ℝ (1 / 2) n).eval 1 = 1 := by
    rw [gegenbauerPoly_half_eq_map_legendre, Polynomial.eval_map_algebraMap,
      PaperLib.Polynomial.aeval_one_legendre]
  rw [hev]
  exact (Polynomial.abs_gegenbauerPoly_eval_le_eval_one (by norm_num : (0 : ℝ) < 1 / 2) n
    ht).trans_eq hev1

private theorem div_norm_mem_Icc {q : V3} (hq : q ≠ 0) : q 0 / ‖q‖ ∈ Set.Icc (-1 : ℝ) 1 := by
  have hn : 0 < ‖q‖ := norm_pos_iff.mpr hq
  have hsq : q 0 ^ 2 ≤ ‖q‖ ^ 2 := by rw [v3_norm_sq]; linarith [sq_nonneg (q 1), sq_nonneg (q 2)]
  have habs := abs_le_of_sq_le_sq' hsq hn.le
  exact ⟨(le_div_iff₀ hn).mpr (by linarith), (div_le_iff₀ hn).mpr (by linarith)⟩

/-- Homogeneous norm bound `|T_n(q)| ≤ ‖q‖^n` for all `n : ℕ` and `q ∈ ℝ³`. -/
theorem abs_legendreT_le (n : ℕ) (q : V3) : |legendreT n q| ≤ ‖q‖ ^ n := by
  by_cases hq : q = 0
  · rcases n with _ | n <;> simp [hq]
  · simp only [legendreT_apply, hq, ↓reduceIte, abs_mul, abs_pow, abs_norm]
    exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg q) n)
      (abs_aeval_legendre_le_one (div_norm_mem_Icc hq) n)

private theorem legendre_ode_partial_sum (t y : ℝ) (N : ℕ) :
    let a : ℕ → ℝ := fun n ↦ Polynomial.aeval t (Polynomial.legendre n)
    (1 - 2 * t * y + y ^ 2) * (∑ k ∈ Finset.range N, ((k : ℝ) + 1) * a (k + 1) * y ^ k) -
        (t - y) * (∑ k ∈ Finset.range N, a k * y ^ k) =
      (t * a N - ((N : ℝ) + 1) * a (N + 1)) * y ^ N + (N : ℝ) * a N * y ^ (N + 1) := by
  intro a
  induction N with
  | zero => simp [a]
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hbonnet : ((N : ℝ) + 2) * a (N + 2) =
        (2 * (N : ℝ) + 3) * t * a (N + 1) - ((N : ℝ) + 1) * a N :=
      PaperLib.Polynomial.aeval_legendre_mul_add_two N t
    push_cast; linear_combination ih + y ^ (N + 1) * hbonnet

/-- Generating function `∑_{n=0}^∞ P_n(t) r^n = 1 / √(1 - 2 t r + r²)` for `t ∈ [-1, 1]` and
`|r| < 1`. -/
theorem hasSum_legendre_generating {t r : ℝ} (ht : t ∈ Set.Icc (-1) 1) (hr : |r| < 1) :
    HasSum (fun n : ℕ ↦ Polynomial.aeval t (Polynomial.legendre n) * r ^ n)
      (1 / Real.sqrt (1 - 2 * t * r + r ^ 2)) := by
  let a : ℕ → ℝ := fun n ↦ Polynomial.aeval t (Polynomial.legendre n)
  have ha_le : ∀ n, |a n| ≤ 1 := abs_aeval_legendre_le_one ht
  have ht_abs : |t| ≤ 1 := abs_le.mpr ht
  set R : ℝ := (|r| + 1) / 2
  have hR₀ : 0 < R := by dsimp [R]; linarith [abs_nonneg r]
  have hR₁ : R < 1 := by dsimp [R]; linarith
  set U : Set ℝ := Set.Ioo (-R) R
  have hrU : r ∈ U := abs_lt.mp (by dsimp [R]; linarith)
  have h0U : (0 : ℝ) ∈ U := ⟨by linarith, hR₀⟩
  let g : ℕ → ℝ → ℝ := fun n y ↦ a n * y ^ n
  let g' : ℕ → ℝ → ℝ := fun n y ↦ a n * ((n : ℝ) * y ^ (n - 1))
  let u : ℕ → ℝ := fun n ↦ (n : ℝ) * R ^ (n - 1)
  have hgeom : Summable fun n : ℕ ↦ (n : ℝ) ^ 1 * R ^ n :=
    summable_pow_mul_geometric_of_norm_lt_one 1 (by rw [Real.norm_of_nonneg hR₀.le]; exact hR₁)
  have hu : Summable u := (hgeom.mul_left R⁻¹).congr fun n ↦ by
    rcases n with _ | k
    · simp [u]
    · simp only [u, Nat.add_sub_cancel, pow_succ']; field_simp [hR₀.ne']
  have hg'_bound : ∀ n y, y ∈ U → ‖g' n y‖ ≤ u n := fun n y hy ↦ by
    have hyR : |y| ≤ R := (abs_lt.mpr hy).le
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    simp only [g', u, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hn0]
    calc |a n| * ((n : ℝ) * |y| ^ (n - 1))
        ≤ 1 * ((n : ℝ) * R ^ (n - 1)) := mul_le_mul (ha_le n)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg y) hyR (n - 1)) hn0)
          (by positivity) zero_le_one
      _ = (n : ℝ) * R ^ (n - 1) := one_mul _
  have hg0 : Summable fun n ↦ g n 0 :=
    (hasSum_ite_eq 0 (a 0)).summable.congr fun n ↦ by rcases n with _ | n <;> simp [g]
  let s : ℝ → ℝ := fun y ↦ ∑' n, g n y
  have hs_sum : ∀ y ∈ U, Summable fun n ↦ g n y := fun y hy ↦
    .of_norm_bounded (summable_geometric_of_lt_one (abs_nonneg y) ((abs_lt.mpr hy).trans hR₁))
      fun n ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_pow]
        exact mul_le_of_le_one_left (pow_nonneg (abs_nonneg y) n) (ha_le n)
  have hs_deriv : ∀ y ∈ U, HasDerivAt s (∑' n, g' n y) y := fun y hy ↦
    hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
      (fun n z _ ↦ (hasDerivAt_pow n z).const_mul (a n)) hg'_bound h0U hg0 hy
  have hquad_pos : ∀ y ∈ U, 0 < 1 - 2 * t * y + y ^ 2 := fun y hy ↦ by
    have hy1 : |y| < 1 := (abs_lt.mpr hy).trans hR₁
    have hty : t * y < 1 := (le_abs_self _).trans_lt <| by
      rw [abs_mul]; linarith [mul_le_mul_of_nonneg_right ht_abs (abs_nonneg y)]
    linarith [sq_pos_of_pos (show 0 < 1 - t * y by linarith),
      mul_nonneg (by nlinarith [ht.1, ht.2] : 0 ≤ 1 - t ^ 2) (sq_nonneg y),
      show 1 - 2 * t * y + y ^ 2 = (1 - t * y) ^ 2 + (1 - t ^ 2) * y ^ 2 by ring]
  have hode : ∀ y ∈ U, (1 - 2 * t * y + y ^ 2) * (∑' n, g' n y) - (t - y) * s y = 0 := by
    intro y hy
    have hyR : |y| ≤ R := (abs_lt.mpr hy).le
    have hgs : Summable fun n ↦ g' n y := .of_norm_bounded hu fun n ↦ hg'_bound n y hy
    have ht1 : Filter.Tendsto (fun N ↦ ∑ k ∈ Finset.range N, ((k : ℝ) + 1) * a (k + 1) * y ^ k)
        Filter.atTop (nhds (∑' n, g' n y)) :=
      (hgs.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)).congr fun N ↦ by
        dsimp only [Function.comp_apply]; rw [Finset.sum_range_succ']
        simp only [g', Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.add_sub_cancel,
          Nat.cast_add, Nat.cast_one]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
    have ht_lhs := (ht1.const_mul (1 - 2 * t * y + y ^ 2)).sub
      ((hs_sum y hy).hasSum.tendsto_sum_nat.const_mul (t - y))
    have hmaj : Filter.Tendsto
        (fun N : ℕ ↦ 2 * R ^ N + (1 + R) * ((N : ℝ) ^ 1 * R ^ N)) Filter.atTop (nhds 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hR₀.le hR₁).const_mul 2).add
        (hgeom.tendsto_atTop_zero.const_mul (1 + R))
    have ht_rhs : Filter.Tendsto (fun N : ℕ ↦
        (t * a N - ((N : ℝ) + 1) * a (N + 1)) * y ^ N + (N : ℝ) * a N * y ^ (N + 1))
        Filter.atTop (nhds 0) :=
      squeeze_zero_norm (fun N ↦ by
        have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
        rw [Real.norm_eq_abs]
        have hb1 : |t * a N - ((N : ℝ) + 1) * a (N + 1)| ≤ 2 + (N : ℝ) := by
          have hta : |t * a N| ≤ 1 := by
            rw [abs_mul]; linarith [mul_le_mul ht_abs (ha_le N) (abs_nonneg _) zero_le_one]
          have hNa : |((N : ℝ) + 1) * a (N + 1)| ≤ (N : ℝ) + 1 := by
            rw [abs_mul, abs_of_nonneg (by positivity)]
            exact mul_le_of_le_one_right (by positivity) (ha_le (N + 1))
          linarith [abs_sub (t * a N) (((N : ℝ) + 1) * a (N + 1))]
        have hb2 : |(N : ℝ) * a N| ≤ (N : ℝ) := by
          rw [abs_mul, abs_of_nonneg hN0]
          exact mul_le_of_le_one_right hN0 (ha_le N)
        have hyN : |y| ^ N ≤ R ^ N := pow_le_pow_left₀ (abs_nonneg y) hyR N
        have hyN1 : |y| ^ (N + 1) ≤ R ^ N * R := by
          rw [pow_succ]; exact mul_le_mul hyN hyR (abs_nonneg y) (by positivity)
        calc |(t * a N - ((N : ℝ) + 1) * a (N + 1)) * y ^ N + (N : ℝ) * a N * y ^ (N + 1)|
            ≤ |t * a N - ((N : ℝ) + 1) * a (N + 1)| * |y| ^ N +
                |(N : ℝ) * a N| * |y| ^ (N + 1) := by
              simpa only [abs_mul, abs_pow] using abs_add_le
                ((t * a N - ((N : ℝ) + 1) * a (N + 1)) * y ^ N) ((N : ℝ) * a N * y ^ (N + 1))
          _ ≤ (2 + (N : ℝ)) * R ^ N + (N : ℝ) * (R ^ N * R) :=
              add_le_add (mul_le_mul hb1 hyN (by positivity) (by positivity))
                (mul_le_mul hb2 hyN1 (by positivity) hN0)
          _ = 2 * R ^ N + (1 + R) * ((N : ℝ) ^ 1 * R ^ N) := by ring) hmaj
    exact tendsto_nhds_unique (ht_lhs.congr fun N ↦ legendre_ode_partial_sum t y N) ht_rhs
  let Φ : ℝ → ℝ := fun y ↦ s y * Real.sqrt (1 - 2 * t * y + y ^ 2)
  have hΦ_deriv : ∀ y ∈ U, HasDerivAt Φ 0 y := fun y hy ↦ by
    have hq := hquad_pos y hy
    have hpoly : HasDerivAt (fun z ↦ 1 - 2 * t * z + z ^ 2) (-2 * t + 2 * y) y := by
      refine (((hasDerivAt_const y (1 : ℝ)).sub
        ((hasDerivAt_id y).const_mul (2 * t))).add (hasDerivAt_pow 2 y)).congr_of_eventuallyEq
        (.of_forall fun z ↦ by simp) |>.congr_deriv ?_
      ring
    refine ((hs_deriv y hy).mul (hpoly.sqrt hq.ne')).congr_deriv ?_
    have hrt_ne : Real.sqrt (1 - 2 * t * y + y ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
    field_simp [hrt_ne]; rw [Real.sq_sqrt hq.le]; linear_combination hode y hy
  have hΦ_eq : Φ r = Φ 0 := IsOpen.is_const_of_deriv_eq_zero isOpen_Ioo isPreconnected_Ioo
    (fun y hy ↦ (hΦ_deriv y hy).differentiableAt.differentiableWithinAt)
    (fun y hy ↦ (hΦ_deriv y hy).deriv) hrU h0U
  have hs0 : s 0 = 1 := by
    have hfun : (fun n ↦ g n 0) = fun n ↦ if n = 0 then a 0 else 0 := by ext (_ | n) <;> simp [g]
    change (∑' n, g n 0) = 1; rw [hfun, (hasSum_ite_eq 0 (a 0)).tsum_eq]; simp [a]
  have hrt_r : Real.sqrt (1 - 2 * t * r + r ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (hquad_pos r hrU)).ne'
  have hsr : s r = 1 / Real.sqrt (1 - 2 * t * r + r ^ 2) :=
    (eq_div_iff hrt_r).mpr (hΦ_eq.trans (by simp [Φ, hs0]))
  rw [← hsr]; exact (hs_sum r hrU).hasSum

/-- Homogeneous 3D Legendre generating function:
`∑_{n=0}^∞ α^n T_n(q) = 1 / √(1 - 2 α q_0 + α² ‖q‖²)` whenever `|α| * ‖q‖ < 1`. -/
theorem hasSum_legendreT_generating {α : ℝ} {q : V3} (hαq : |α| * ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ α ^ n * legendreT n q)
      (1 / Real.sqrt (1 - 2 * α * q 0 + α ^ 2 * ‖q‖ ^ 2)) := by
  by_cases hq : q = 0
  · subst hq
    have hfun : (fun n : ℕ ↦ α ^ n * legendreT n 0) = fun n ↦ if n = 0 then 1 else 0 := by
      ext (_ | n) <;> simp
    rw [hfun]; simpa using hasSum_ite_eq (0 : ℕ) (1 : ℝ)
  · have hn : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq
    have hgen := hasSum_legendre_generating (div_norm_mem_Icc hq)
      (by rwa [abs_mul, abs_norm] : |α * ‖q‖| < 1)
    have hfun : (fun n : ℕ ↦ Polynomial.aeval (q 0 / ‖q‖) (Polynomial.legendre n) *
          (α * ‖q‖) ^ n) = fun n ↦ α ^ n * legendreT n q := by
      ext n; simp only [legendreT_apply, hq, ↓reduceIte, mul_pow]; ring
    have harg : 1 - 2 * (q 0 / ‖q‖) * (α * ‖q‖) + (α * ‖q‖) ^ 2 =
        1 - 2 * α * q 0 + α ^ 2 * ‖q‖ ^ 2 := by field_simp [hn]
    rwa [hfun, harg] at hgen

/-- Convergence radius in local coordinates `q` of the collinear multipole expansion around `L_j`
(`min 1 ((1 - γ₁) / γ₁)` for `L₁`, and `1` for `L₂, L₃`). -/
noncomputable def collinearConvRadius (j : CollinearPoint) (μ : ℝ) : ℝ :=
  match j with
  | .L₁ => min 1 ((1 - collinearDist .L₁ μ) / collinearDist .L₁ μ) | .L₂ => 1 | .L₃ => 1

theorem collinearConvRadius_def : collinearConvRadius = fun j μ ↦
    match j with
    | .L₁ => min 1 ((1 - collinearDist .L₁ μ) / collinearDist .L₁ μ) | .L₂ => 1 | .L₃ => 1 := by
  rfl

@[simp] theorem collinearConvRadius_apply (j : CollinearPoint) (μ : ℝ) :
    collinearConvRadius j μ =
      match j with
      | .L₁ => min 1 ((1 - collinearDist .L₁ μ) / collinearDist .L₁ μ) | .L₂ => 1 | .L₃ => 1 := by
  rfl

/-- Strict positivity `0 < collinearConvRadius j μ` for `0 < μ < 1`. -/
theorem collinearConvRadius_pos {μ : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ < 1) (j : CollinearPoint) :
    0 < collinearConvRadius j μ := by
  cases j with
  | L₁ =>
    exact lt_min zero_lt_one
      (div_pos (sub_pos.mpr (collinearDist_lt_one hμ₀ hμ₁ .L₁)) (collinearDist_pos hμ₀ hμ₁ .L₁))
  | L₂ => norm_num
  | L₃ => norm_num

private theorem hasSum_mul_inv_of_sq {m d α r : ℝ} {q : V3} (hd : 0 < d) (hr : 0 ≤ r)
    (hα : |α| * ‖q‖ < 1) (hsq : r ^ 2 = d ^ 2 * (1 - 2 * α * q 0 + α ^ 2 * ‖q‖ ^ 2)) :
    HasSum (fun n : ℕ ↦ (m / d) * (α ^ n * legendreT n q)) (m / r) := by
  have hr_eq : r = d * Real.sqrt (1 - 2 * α * q 0 + α ^ 2 * ‖q‖ ^ 2) := by
    rw [← Real.sqrt_sq hr, hsq, Real.sqrt_mul (sq_nonneg d), Real.sqrt_sq hd.le]
  have hval : (m / d) * (1 / Real.sqrt (1 - 2 * α * q 0 + α ^ 2 * ‖q‖ ^ 2)) = m / r := by
    rw [hr_eq]; field_simp [hd.ne']
  simpa only [hval] using (hasSum_legendreT_generating hα).mul_left (m / d)

private theorem distPrimary₁_nonneg (μ : ℝ) (Q : V3) : 0 ≤ distPrimary₁ μ Q := by
  rw [distPrimary₁_apply]; exact dist_nonneg

private theorem distPrimary₂_nonneg (μ : ℝ) (Q : V3) : 0 ≤ distPrimary₂ μ Q := by
  rw [distPrimary₂_apply]; exact dist_nonneg

private theorem distPrimary₁_sq_local (j : CollinearPoint) (μ : ℝ) (q : V3) :
    distPrimary₁ μ (localToSynodic j μ q) ^ 2 =
      (collinearSign j * collinearDist j μ * q 0 + collinearShiftA j μ) ^ 2 +
        collinearDist j μ ^ 2 * (q 1 ^ 2 + q 2 ^ 2) := by
  rw [distPrimary₁_sq]; simp only [localToSynodic_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  linear_combination (collinearDist j μ ^ 2 * q 1 ^ 2) * collinearSign_sq j

private theorem distPrimary₂_sq_local (j : CollinearPoint) (μ : ℝ) (q : V3) :
    distPrimary₂ μ (localToSynodic j μ q) ^ 2 =
      (collinearSign j * collinearDist j μ * q 0 + 1 + collinearShiftA j μ) ^ 2 +
        collinearDist j μ ^ 2 * (q 1 ^ 2 + q 2 ^ 2) := by
  rw [distPrimary₂_sq]; simp only [localToSynodic_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  linear_combination (collinearDist j μ ^ 2 * q 1 ^ 2) * collinearSign_sq j

private theorem neg_div_pow_eq (a b : ℝ) (n : ℕ) :
    (-a / b) ^ n = (-1) ^ n * a ^ n / b ^ n := by
  rw [neg_div, ← neg_one_mul, mul_pow, div_pow]; ring

/-- Full (`n ≥ 0`) convergent multipole series of the gravitational potential `(1 - μ)/r₁ + μ/r₂`
around `collinearPos j μ` for `0 < μ < 1` and `‖q‖ < collinearConvRadius j μ`. -/
theorem hasSum_gravPotential_collinear {μ : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ < 1)
    (j : CollinearPoint) {q : V3} (hq : ‖q‖ < collinearConvRadius j μ) :
    HasSum (fun n : ℕ ↦ collinearDist j μ ^ 2 * collinearCoeff j μ n * legendreT n q)
      ((1 - μ) / distPrimary₁ μ (localToSynodic j μ q) +
        μ / distPrimary₂ μ (localToSynodic j μ q)) := by
  cases j with
  | L₁ =>
    have hγ := collinearDist_mem_Ioo hμ₀ hμ₁ .L₁
    have h1γ : 0 < 1 - collinearDist .L₁ μ := sub_pos.mpr hγ.2
    simp only [collinearConvRadius_apply, lt_min_iff] at hq
    have hα₁ : |-collinearDist .L₁ μ / (1 - collinearDist .L₁ μ)| * ‖q‖ < 1 := by
      rw [abs_div, abs_neg, abs_of_pos hγ.1, abs_of_pos h1γ, div_mul_eq_mul_div, div_lt_one h1γ]
      linarith [(lt_div_iff₀ hγ.1).mp hq.2]
    have hs₁ := hasSum_mul_inv_of_sq (m := 1 - μ) h1γ
      (distPrimary₁_nonneg μ (localToSynodic .L₁ μ q)) hα₁
      (by rw [distPrimary₁_sq_local, v3_norm_sq, collinearSign_apply, collinearShiftA_apply]
          field_simp [h1γ.ne']; ring)
    have hs₂ := hasSum_mul_inv_of_sq (m := μ) hγ.1
      (distPrimary₂_nonneg μ (localToSynodic .L₁ μ q))
      (by simpa using hq.1 : |(1 : ℝ)| * ‖q‖ < 1)
      (by rw [distPrimary₂_sq_local, v3_norm_sq, collinearSign_apply, collinearShiftA_apply]; ring)
    refine (hs₁.add hs₂).congr_fun fun n ↦ ?_
    simp only [collinearCoeff_apply, neg_div_pow_eq, one_pow]
    rw [pow_succ (collinearDist .L₁ μ) n, pow_succ (1 - collinearDist .L₁ μ) n]
    field_simp [hγ.1.ne', h1γ.ne']; ring
  | L₂ =>
    have hγ := collinearDist_mem_Ioo hμ₀ hμ₁ .L₂
    have h1γ : 0 < 1 + collinearDist .L₂ μ := by linarith [hγ.1]
    simp only [collinearConvRadius_apply] at hq
    have hα₁ : |-collinearDist .L₂ μ / (1 + collinearDist .L₂ μ)| * ‖q‖ < 1 := by
      rw [abs_div, abs_neg, abs_of_pos hγ.1, abs_of_pos h1γ]
      nlinarith [(div_lt_one h1γ).mpr (by linarith : collinearDist .L₂ μ < 1 + collinearDist .L₂ μ),
        norm_nonneg q]
    have hs₁ := hasSum_mul_inv_of_sq (m := 1 - μ) h1γ
      (distPrimary₁_nonneg μ (localToSynodic .L₂ μ q)) hα₁
      (by rw [distPrimary₁_sq_local, v3_norm_sq, collinearSign_apply, collinearShiftA_apply]
          field_simp [h1γ.ne']; ring)
    have hs₂ := hasSum_mul_inv_of_sq (m := μ) hγ.1
      (distPrimary₂_nonneg μ (localToSynodic .L₂ μ q))
      (by simpa using hq : |(-1 : ℝ)| * ‖q‖ < 1)
      (by rw [distPrimary₂_sq_local, v3_norm_sq, collinearSign_apply, collinearShiftA_apply]; ring)
    refine (hs₁.add hs₂).congr_fun fun n ↦ ?_
    simp only [collinearCoeff_apply, neg_div_pow_eq]
    rw [pow_succ (collinearDist .L₂ μ) n, pow_succ (1 + collinearDist .L₂ μ) n]
    field_simp [hγ.1.ne', h1γ.ne']; ring
  | L₃ =>
    have hγ := collinearDist_mem_Ioo hμ₀ hμ₁ .L₃
    have h1γ : 0 < 1 + collinearDist .L₃ μ := by linarith [hγ.1]
    simp only [collinearConvRadius_apply] at hq
    have hα₂ : |-collinearDist .L₃ μ / (1 + collinearDist .L₃ μ)| * ‖q‖ < 1 := by
      rw [abs_div, abs_neg, abs_of_pos hγ.1, abs_of_pos h1γ]
      nlinarith [(div_lt_one h1γ).mpr (by linarith : collinearDist .L₃ μ < 1 + collinearDist .L₃ μ),
        norm_nonneg q]
    have hs₁ := hasSum_mul_inv_of_sq (m := 1 - μ) hγ.1
      (distPrimary₁_nonneg μ (localToSynodic .L₃ μ q))
      (by simpa using hq : |(-1 : ℝ)| * ‖q‖ < 1)
      (by rw [distPrimary₁_sq_local, v3_norm_sq, collinearSign_apply, collinearShiftA_apply]; ring)
    have hs₂ := hasSum_mul_inv_of_sq (m := μ) h1γ
      (distPrimary₂_nonneg μ (localToSynodic .L₃ μ q)) hα₂
      (by rw [distPrimary₂_sq_local, v3_norm_sq, collinearSign_apply, collinearShiftA_apply]
          field_simp [h1γ.ne']; ring)
    refine (hs₁.add hs₂).congr_fun fun n ↦ ?_
    simp only [collinearCoeff_apply, neg_div_pow_eq]
    rw [pow_succ (collinearDist .L₃ μ) n, pow_succ (1 + collinearDist .L₃ μ) n]
    field_simp [hγ.1.ne', h1γ.ne']

/-- Exact `n ≥ 2` multipole expansion of `effectivePotentialW` around `collinearPos j μ` for
`0 < μ < 1` and `‖q‖ < collinearConvRadius j μ`. -/
theorem hasSum_effectivePotentialW_collinear {μ : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ < 1)
    (j : CollinearPoint) {q : V3} (hq : ‖q‖ < collinearConvRadius j μ) :
    HasSum (fun n : ℕ ↦ collinearCoeff j μ (n + 2) * legendreT (n + 2) q)
      ((effectivePotentialW μ (localToSynodic j μ q) -
          effectivePotentialW μ (collinearPos j μ)) / collinearDist j μ ^ 2 -
        (1 / 2) * ‖q‖ ^ 2) := by
  have hγ := collinearDist_mem_Ioo hμ₀ hμ₁ j
  have hgrav : HasSum (fun n : ℕ ↦ collinearCoeff j μ n * legendreT n q)
      ((1 / collinearDist j μ ^ 2) *
        ((1 - μ) / distPrimary₁ μ (localToSynodic j μ q) +
          μ / distPrimary₂ μ (localToSynodic j μ q))) :=
    ((hasSum_gravPotential_collinear hμ₀ hμ₁ j hq).mul_left (1 / collinearDist j μ ^ 2)).congr_fun
      fun n ↦ by field_simp [hγ.1.ne']
  have hshift := (hasSum_nat_add_iff' 2).mpr hgrav
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hshift
  rw [legendreT_zero, legendreT_one, mul_one] at hshift
  have hnorm_diff : ‖localToSynodic j μ q‖ ^ 2 / 2 - ‖collinearPos j μ‖ ^ 2 / 2 =
      collinearSign j * collinearDist j μ * (μ + collinearShiftA j μ) * q 0 +
        (1 / 2) * collinearDist j μ ^ 2 * ‖q‖ ^ 2 := by
    rw [v3_norm_sq, v3_norm_sq, v3_norm_sq]
    simp only [localToSynodic_apply, collinearPos_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    linear_combination ((1 / 2) * collinearDist j μ ^ 2 * (q 0 ^ 2 + q 1 ^ 2)) * collinearSign_sq j
  have hc0 : collinearCoeff j μ 0 =
      ((1 - μ) / distPrimary₁ μ (collinearPos j μ) +
        μ / distPrimary₂ μ (collinearPos j μ)) / collinearDist j μ ^ 2 := by
    rw [distPrimary₁_collinearPos hμ₀ hμ₁ j, distPrimary₂_collinearPos hμ₀ hμ₁ j]
    cases j with
    | L₁ =>
      simp only [collinearCoeff_apply, pow_zero]
      field_simp [hγ.1.ne', (sub_pos.mpr hγ.2).ne']; ring
    | L₂ =>
      simp only [collinearCoeff_apply, pow_zero]
      field_simp [hγ.1.ne', (by linarith [hγ.1] : 1 + collinearDist .L₂ μ ≠ 0)]; ring
    | L₃ =>
      simp only [collinearCoeff_apply, pow_zero]
      field_simp [hγ.1.ne', (by linarith [hγ.1] : 1 + collinearDist .L₃ μ ≠ 0)]; ring
  have hc1 : collinearSign j * (μ + collinearShiftA j μ) +
      collinearDist j μ * collinearCoeff j μ 1 = 0 := by
    cases j with
    | L₁ =>
      have h0 := eulerQuintic₁_collinearDist hμ₀ hμ₁
      rw [eulerQuintic₁_apply] at h0
      simp only [collinearSign_apply, collinearShiftA_apply, collinearCoeff_apply]
      field_simp [hγ.1.ne', (sub_pos.mpr hγ.2).ne']; linear_combination -h0
    | L₂ =>
      have h0 := eulerQuintic₂_collinearDist hμ₀ hμ₁
      rw [eulerQuintic₂_apply] at h0
      simp only [collinearSign_apply, collinearShiftA_apply, collinearCoeff_apply]
      field_simp [hγ.1.ne', (by linarith [hγ.1] : 1 + collinearDist .L₂ μ ≠ 0)]
      linear_combination h0
    | L₃ =>
      have h0 := eulerQuintic₃_collinearDist hμ₀ hμ₁
      rw [eulerQuintic₃_apply] at h0
      simp only [collinearSign_apply, collinearShiftA_apply, collinearCoeff_apply]
      field_simp [hγ.1.ne', (by linarith [hγ.1] : 1 + collinearDist .L₃ μ ≠ 0)]
      linear_combination h0
  have hW_diff : effectivePotentialW μ (localToSynodic j μ q) -
      effectivePotentialW μ (collinearPos j μ) =
      (‖localToSynodic j μ q‖ ^ 2 / 2 - ‖collinearPos j μ‖ ^ 2 / 2) +
        ((1 - μ) / distPrimary₁ μ (localToSynodic j μ q) +
          μ / distPrimary₂ μ (localToSynodic j μ q)) -
        ((1 - μ) / distPrimary₁ μ (collinearPos j μ) +
          μ / distPrimary₂ μ (collinearPos j μ)) := by
    rw [effectivePotentialW_def]; dsimp only; ring
  have hc1' : collinearSign j * collinearDist j μ * (μ + collinearShiftA j μ) =
      -collinearDist j μ ^ 2 * collinearCoeff j μ 1 := by
    linear_combination collinearDist j μ * hc1
  have hval : (1 / collinearDist j μ ^ 2) *
        ((1 - μ) / distPrimary₁ μ (localToSynodic j μ q) +
          μ / distPrimary₂ μ (localToSynodic j μ q)) -
        (collinearCoeff j μ 0 + collinearCoeff j μ 1 * q 0) =
      (effectivePotentialW μ (localToSynodic j μ q) -
          effectivePotentialW μ (collinearPos j μ)) / collinearDist j μ ^ 2 -
        (1 / 2) * ‖q‖ ^ 2 := by
    rw [hW_diff, hnorm_diff, hc1', hc0]; field_simp [hγ.1.ne']; ring
  rwa [hval] at hshift

/-- Counterexample at `q = 0` to the literal unnumbered multipole display in Section 2.2:
for `0 < μ < 1`, `∑' n, c_{n+2}(μ) T_{n+2}(0) = 0`, whereas
`-(1 - μ) / r₁(L_j) - μ / r₂(L_j) < 0`. -/
theorem multipole_display_false_at_zero {μ : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ < 1)
    (j : CollinearPoint) :
    (∑' n : ℕ, collinearCoeff j μ (n + 2) * legendreT (n + 2) 0) = 0 ∧
      -(1 - μ) / distPrimary₁ μ (localToSynodic j μ 0) -
          μ / distPrimary₂ μ (localToSynodic j μ 0) < 0 ∧
      -(1 - μ) / distPrimary₁ μ (localToSynodic j μ 0) -
          μ / distPrimary₂ μ (localToSynodic j μ 0) ≠
        ∑' n : ℕ, collinearCoeff j μ (n + 2) * legendreT (n + 2) 0 := by
  have hrhs : (∑' n : ℕ, collinearCoeff j μ (n + 2) * legendreT (n + 2) 0) = 0 := by
    simp [legendreT_apply]
  have hr₁_pos : 0 < distPrimary₁ μ (collinearPos j μ) :=
    lt_of_le_of_ne (by rw [distPrimary₁_apply]; exact dist_nonneg)
      (collinearPos_mem_collisionless hμ₀ hμ₁ j).1.symm
  have hr₂_pos : 0 < distPrimary₂ μ (collinearPos j μ) :=
    lt_of_le_of_ne (by rw [distPrimary₂_apply]; exact dist_nonneg)
      (collinearPos_mem_collisionless hμ₀ hμ₁ j).2.symm
  have hlhs : -(1 - μ) / distPrimary₁ μ (localToSynodic j μ 0) -
      μ / distPrimary₂ μ (localToSynodic j μ 0) < 0 := by
    rw [localToSynodic_zero, neg_div]
    linarith [div_pos (sub_pos.mpr hμ₁) hr₁_pos, div_pos hμ₀ hr₂_pos]
  exact ⟨hrhs, hlhs, by rw [hrhs]; exact hlhs.ne⟩

/-- Local non-autonomous 3D ERTBP Hamiltonian around `L_j` in rescaled coordinates `(q, p)`. -/
noncomputable def localCollinearHamiltonian (j : CollinearPoint) (e μ f : ℝ) (q p : V3) : ℝ :=
  (1 / 2) * ‖p‖ ^ 2 + q 1 * p 0 - q 0 * p 1 +
    (1 / 2) * (1 - 1 / (1 + e * Real.cos f)) * ‖q‖ ^ 2 -
    (1 / (1 + e * Real.cos f)) * ∑' n : ℕ, collinearCoeff j μ (n + 2) * legendreT (n + 2) q

theorem localCollinearHamiltonian_def : localCollinearHamiltonian = fun j e μ f q p ↦
    (1 / 2) * ‖p‖ ^ 2 + q 1 * p 0 - q 0 * p 1 +
      (1 / 2) * (1 - 1 / (1 + e * Real.cos f)) * ‖q‖ ^ 2 -
      (1 / (1 + e * Real.cos f)) *
        ∑' n : ℕ, collinearCoeff j μ (n + 2) * legendreT (n + 2) q := by rfl

@[simp] theorem localCollinearHamiltonian_apply (j : CollinearPoint) (e μ f : ℝ) (q p : V3) :
    localCollinearHamiltonian j e μ f q p =
      (1 / 2) * ‖p‖ ^ 2 + q 1 * p 0 - q 0 * p 1 +
        (1 / 2) * (1 - 1 / (1 + e * Real.cos f)) * ‖q‖ ^ 2 -
        (1 / (1 + e * Real.cos f)) *
          ∑' n : ℕ, collinearCoeff j μ (n + 2) * legendreT (n + 2) q := by rfl

/-- Keplerian `r(f) / h²` form of `localCollinearHamiltonian` when `h ≠ 0`. -/
theorem localCollinearHamiltonian_eq_orbitalRadius (j : CollinearPoint) {h : ℝ} (hh : h ≠ 0)
    (e μ f : ℝ) (q p : V3) :
    localCollinearHamiltonian j e μ f q p =
      (1 / 2) * ‖p‖ ^ 2 + q 1 * p 0 - q 0 * p 1 +
        (1 / 2) * (1 - orbitalRadius h e f / h ^ 2) * ‖q‖ ^ 2 -
        (orbitalRadius h e f / h ^ 2) *
          ∑' n : ℕ, collinearCoeff j μ (n + 2) * legendreT (n + 2) q := by
  have hrad : orbitalRadius h e f / h ^ 2 = 1 / (1 + e * Real.cos f) := by
    rw [orbitalRadius_apply, div_right_comm, div_self (pow_ne_zero 2 hh)]
  rw [localCollinearHamiltonian_apply, hrad]

/-- Decomposition of `localCollinearHamiltonian` on the convergence ball into
`eccentricQuadHamiltonian (collinearCoeff j μ 2)` minus the `n ≥ 3` multipole tail. -/
theorem localCollinearHamiltonian_eq_eccentricQuadHamiltonian {μ : ℝ} (hμ₀ : 0 < μ)
    (hμ₁ : μ < 1) (j : CollinearPoint) (e f : ℝ) {q : V3}
    (hq : ‖q‖ < collinearConvRadius j μ) (p : V3) :
    localCollinearHamiltonian j e μ f q p =
      eccentricQuadHamiltonian (collinearCoeff j μ 2) e f q p -
        (1 / (1 + e * Real.cos f)) *
          ∑' n : ℕ, collinearCoeff j μ (n + 3) * legendreT (n + 3) q := by
  have hs := (hasSum_effectivePotentialW_collinear hμ₀ hμ₁ j hq).summable
  rw [localCollinearHamiltonian_apply, hs.tsum_eq_zero_add, zero_add,
    (legendreT_two_eq_legendreT₂ q).1, eccentricQuadHamiltonian_apply]; ring

/-- Exact Hamiltonian scaling identity on the multipole convergence ball (`0 < μ < 1`,
`‖q‖ < collinearConvRadius j μ`). -/
theorem ertbpHamiltonian_localToSynodicPhase {μ : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ < 1)
    (j : CollinearPoint) (e f : ℝ) {q : V3} (hq : ‖q‖ < collinearConvRadius j μ) (p : V3) :
    ertbpHamiltonian e μ f (localToSynodicPhase j μ (q, p)) =
      collinearDist j μ ^ 2 * localCollinearHamiltonian j e μ f q p -
        ertbpPotential e μ (collinearPos j μ) f := by
  have htsum := (hasSum_effectivePotentialW_collinear hμ₀ hμ₁ j hq).tsum_eq
  have hγ2 : collinearDist j μ ^ 2 ≠ 0 := pow_ne_zero 2 (collinearDist_pos hμ₀ hμ₁ j).ne'
  have hW : effectivePotentialW μ (localToSynodic j μ q) =
      effectivePotentialW μ (collinearPos j μ) +
        collinearDist j μ ^ 2 *
          ((1 / 2) * ‖q‖ ^ 2 + ∑' n : ℕ, collinearCoeff j μ (n + 2) * legendreT (n + 2) q) := by
    have hmul := congrArg (collinearDist j μ ^ 2 * ·) htsum
    rw [mul_sub, mul_div_cancel₀ _ hγ2] at hmul; linarith
  rw [ertbpHamiltonian_localToSynodicPhase_closed, ertbpPotential_eq_one_div_mul,
    ertbpPotential_eq_one_div_mul, hW, localCollinearHamiltonian_apply]; ring

/-- Circular-case (`e = 0`) energy scaling identity on the convergence ball (`0 < μ < 1`,
`‖q‖ < collinearConvRadius j μ`). -/
theorem ertbpHamiltonian_zero_ecc_localToSynodicPhase {μ : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ < 1)
    (j : CollinearPoint) (f : ℝ) {q : V3} (hq : ‖q‖ < collinearConvRadius j μ) (p : V3) :
    ertbpHamiltonian 0 μ f (localToSynodicPhase j μ (q, p)) =
      collinearDist j μ ^ 2 * localCollinearHamiltonian j 0 μ f q p -
        effectivePotentialW μ (collinearPos j μ) := by
  rw [ertbpHamiltonian_localToSynodicPhase hμ₀ hμ₁ j 0 f hq p, ertbpPotential_def]
  dsimp only; rw [zero_mul, add_zero, div_one]

end Papers.arxiv_2510_21937
