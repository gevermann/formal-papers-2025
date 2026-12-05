/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Bayon, P. Fortuny Ayuso, P. J.
   Garcia-Nieto, J. A. Otero, P. M. Suarez, C. Tasis, "Mid-term bio-economic optimization of
   multi-species fisheries", arXiv:2501.09452, https://arxiv.org/abs/2501.09452v1, DOI:
   https://doi.org/10.1016/j.apm.2018.09.032. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Caratheodory
public import PaperLib.Optimization.Control.MaximumPrinciple.Basic
public import Papers.arxiv_2501_09452.CyclicCoordinateAscent
public import Papers.arxiv_2501_09452.NumericalShooting

import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval

/-!
# Unidimensional Fishery Control, Coordination Function, and Co-state ODE

Formalizes the unidimensional optimal control formulation, coordination function, co-state
differential equation, and Pontryagin Hamiltonian maximization trichotomy of Section 3.2
(`Step 2: The Unidimensional Problem`) of L. Bayón, P. Fortuny Ayuso, P. J. García-Nieto,
J. A. Otero, P. M. Suárez, and C. Tasis, *Mid-term bio-economic optimization of multi-species
fisheries* (`arXiv:2501.09452`, *Applied Mathematical Modelling* 66 (2019), 548–561), under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2501_09452.unidimDrift`, `Papers.arxiv_2501_09452.unidimRHS`,
  `Papers.arxiv_2501_09452.unidimHamiltonian`,
  `Papers.arxiv_2501_09452.fisheryUnidimHamiltonian`,
  `Papers.arxiv_2501_09452.unidimHamiltonian_eq_neg_pontryaginHamiltonian`.
- `Papers.arxiv_2501_09452.hasDerivAt_literalUnidimIntegrand_control`,
  `Papers.arxiv_2501_09452.hasDerivAt_literalUnidimIntegrand_state`,
  `Papers.arxiv_2501_09452.hasDerivAt_unidimRHS_control`,
  `Papers.arxiv_2501_09452.hasDerivAt_unidimRHS_state`,
  `Papers.arxiv_2501_09452.continuousOn_unidimDrift`,
  `Papers.arxiv_2501_09452.continuousOn_deriv_unidimDrift`.
- `Papers.arxiv_2501_09452.coordinationFun`,
  `Papers.arxiv_2501_09452.unidimCoordinationFun`,
  `Papers.arxiv_2501_09452.fisheryCoordinationFun`,
  `Papers.arxiv_2501_09452.literalUnidimCoordinationFun`,
  `Papers.arxiv_2501_09452.literalFisheryCoordinationFun`,
  `Papers.arxiv_2501_09452.literalUnidimCoordinationFun_eq_of_autonomous`.
- `Papers.arxiv_2501_09452.costateFromConst`,
  `Papers.arxiv_2501_09452.hasDerivAt_costateFromConst`,
  `Papers.arxiv_2501_09452.hasDerivWithinAt_costateFromConst_Icc`,
  `Papers.arxiv_2501_09452.eq_costateFromConst_of_hasDerivAt`,
  `Papers.arxiv_2501_09452.coordinationFun_sub_eq_mul_exp`,
  `Papers.arxiv_2501_09452.trichotomy_of_hamiltonian_max`.

## Source correspondence

- `20180904-AMM-pesca.tex` (`arXiv:2501.09452`), Section 3.2:
  - `\label{Pr Pont}` and Hamiltonian Eq. (32): `unidimDrift`, `unidimRHS`, `unidimHamiltonian`,
    `fisheryUnidimHamiltonian`.
  - Definition 2: `coordinationFun`, `unidimCoordinationFun`,
    `fisheryCoordinationFun`, `literalUnidimCoordinationFun`, `literalFisheryCoordinationFun`,
    `literalUnidimCoordinationFun_eq_of_autonomous`.
  - `\label{lambda p}`, `\label{T1}`–`\label{T3}`:
    `costateFromConst`, `hasDerivAt_costateFromConst`, `eq_costateFromConst_of_hasDerivAt`,
    `coordinationFun_sub_eq_mul_exp`, `trichotomy_of_hamiltonian_max`.
-/

@[expose] public section

namespace Papers.arxiv_2501_09452

open Dynamics MeasureTheory Set Filter
open scoped Topology

/-! ### Unidimensional fishery dynamics, Hamiltonian, and partial derivatives -/

section UnidimensionalProblem

/-- Unidimensional net growth drift `f_{l,i}(x_i) - g_i(s_{-i}(t), x_i)` for species `i`. -/
noncomputable def unidimDrift {n : ℕ} (P : FisheryProblem n)
    (s : ℝ → EuclideanSpace ℝ (Fin n)) (i : Fin n) (t x_i : ℝ) : ℝ :=
  logisticGrowth (P.bio.r i) (P.bio.k i) x_i -
    speciesCoupling P.bio (coordUpdate s i (fun _ ↦ x_i) t).ofLp i

lemma unidimDrift_def {n : ℕ} (P : FisheryProblem n)
    (s : ℝ → EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    unidimDrift P s i = fun t x_i ↦ logisticGrowth (P.bio.r i) (P.bio.k i) x_i -
      speciesCoupling P.bio (coordUpdate s i (fun _ ↦ x_i) t).ofLp i := rfl

@[simp, grind =] lemma unidimDrift_apply {n : ℕ} (P : FisheryProblem n)
    (s : ℝ → EuclideanSpace ℝ (Fin n)) (i : Fin n) (t x_i : ℝ) :
    unidimDrift P s i t x_i = logisticGrowth (P.bio.r i) (P.bio.k i) x_i -
      speciesCoupling P.bio (coordUpdate s i (fun _ ↦ x_i) t).ofLp i := rfl

/-- Unidimensional controlled state right-hand side `f_i(t, x_i, u_i) = drift_i(t, x_i) - u_i`. -/
noncomputable def unidimRHS {n : ℕ} (P : FisheryProblem n)
    (s : ℝ → EuclideanSpace ℝ (Fin n)) (i : Fin n) (t x_i u_i : ℝ) : ℝ :=
  unidimDrift P s i t x_i - u_i

lemma unidimRHS_def {n : ℕ} (P : FisheryProblem n) (s : ℝ → EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    unidimRHS P s i = fun t x_i u_i ↦ unidimDrift P s i t x_i - u_i := rfl

@[simp, grind =] lemma unidimRHS_apply {n : ℕ} (P : FisheryProblem n)
    (s : ℝ → EuclideanSpace ℝ (Fin n)) (i : Fin n) (t x_i u_i : ℝ) :
    unidimRHS P s i t x_i u_i = unidimDrift P s i t x_i - u_i := rfl

/-- Bridge from `unidimRHS` to the `i`-th coordinate of `speciesGrowthRHS`. -/
theorem unidimRHS_eq_speciesGrowthRHS {n : ℕ} (P : FisheryProblem n)
    (s h : ℝ → EuclideanSpace ℝ (Fin n)) (i : Fin n) (t x_i u_i : ℝ) :
    unidimRHS P s i t x_i u_i = speciesGrowthRHS P.bio
      (coordUpdate s i (fun _ ↦ x_i) t) (coordUpdate h i (fun _ ↦ u_i) t) i := by
  simp [unidimRHS_apply, unidimDrift_apply, speciesGrowthRHS_apply]

/-- Bridge from `inverseHarvestRate` on `coordUpdate s i z` to `unidimDrift`. -/
theorem inverseHarvestRate_coordUpdate_eq_unidimDrift_sub {n : ℕ} (P : FisheryProblem n)
    (s : ℝ → EuclideanSpace ℝ (Fin n)) (i : Fin n) (z : ℝ → ℝ) (t dx : ℝ) :
    inverseHarvestRate P.bio (coordUpdate s i z t) dx i = unidimDrift P s i t (z t) - dx := by
  have hupd : coordUpdate s i z t = coordUpdate s i (fun _ ↦ z t) t := by
    ext j; by_cases hj : j = i <;> simp [hj]
  simp [inverseHarvestRate_apply, unidimDrift_apply, hupd]

/-- Equivalence between `u_i = inverseHarvestRate` and `dx = unidimRHS` along `coordUpdate`. -/
theorem eq_inverseHarvestRate_coordUpdate_iff {n : ℕ} (P : FisheryProblem n)
    (s : ℝ → EuclideanSpace ℝ (Fin n)) (i : Fin n) (z : ℝ → ℝ) (t dx u_i : ℝ) :
    u_i = inverseHarvestRate P.bio (coordUpdate s i z t) dx i ↔
      dx = unidimRHS P s i t (z t) u_i := by
  rw [inverseHarvestRate_coordUpdate_eq_unidimDrift_sub, unidimRHS_apply]
  constructor <;> intro h <;> linarith

/-- Maximization Hamiltonian `H(t, x_i, u_i, λ) = F_i(t, x_i, u_i) + λ * f_i(t, x_i, u_i)`. -/
def unidimHamiltonian (F_i f_i : ℝ → ℝ → ℝ → ℝ) (t x_i u_i lam : ℝ) : ℝ :=
  F_i t x_i u_i + lam * f_i t x_i u_i

lemma unidimHamiltonian_def (F_i f_i : ℝ → ℝ → ℝ → ℝ) :
    unidimHamiltonian F_i f_i = fun t x_i u_i lam ↦ F_i t x_i u_i + lam * f_i t x_i u_i := rfl

@[simp, grind =] lemma unidimHamiltonian_apply (F_i f_i : ℝ → ℝ → ℝ → ℝ) (t x_i u_i lam : ℝ) :
    unidimHamiltonian F_i f_i t x_i u_i lam = F_i t x_i u_i + lam * f_i t x_i u_i := rfl

/-- Exact duality bridge between `unidimHamiltonian` and `Dynamics.pontryaginHamiltonian`. -/
theorem unidimHamiltonian_eq_neg_pontryaginHamiltonian
    (F_i f_i : ℝ → ℝ → ℝ → ℝ) (t x_i u_i lam : ℝ) :
    unidimHamiltonian F_i f_i t x_i u_i lam =
      -Dynamics.pontryaginHamiltonian f_i (fun τ y v ↦ -F_i τ y v) t x_i (-lam) u_i := by
  simp only [unidimHamiltonian_apply, pontryaginHamiltonian_apply, RCLike.inner_apply,
    RCLike.conj_to_real]; ring

/-- Fishery unidimensional maximization Hamiltonian pairing `literalUnidimIntegrand` with
`unidimRHS`. -/
noncomputable def fisheryUnidimHamiltonian {n : ℕ} (P : FisheryProblem n)
    (s : ℝ → EuclideanSpace ℝ (Fin n)) (i : Fin n) (t x_i u_i lam : ℝ) : ℝ :=
  unidimHamiltonian (literalUnidimIntegrand P s i) (unidimRHS P s i) t x_i u_i lam

lemma fisheryUnidimHamiltonian_def {n : ℕ} (P : FisheryProblem n)
    (s : ℝ → EuclideanSpace ℝ (Fin n)) (i : Fin n) : fisheryUnidimHamiltonian P s i =
      unidimHamiltonian (literalUnidimIntegrand P s i) (unidimRHS P s i) := rfl

@[simp, grind =] lemma fisheryUnidimHamiltonian_apply {n : ℕ} (P : FisheryProblem n)
    (s : ℝ → EuclideanSpace ℝ (Fin n)) (i : Fin n) (t x_i u_i lam : ℝ) :
    fisheryUnidimHamiltonian P s i t x_i u_i lam =
      literalUnidimIntegrand P s i t x_i u_i + lam * unidimRHS P s i t x_i u_i := rfl

/-- Splits `literalUnidimIntegrand` into species `i` revenue plus the other-species remainder. -/
theorem literalUnidimIntegrand_split {n : ℕ} (P : FisheryProblem n)
    (s : ℝ → EuclideanSpace ℝ (Fin n)) (i : Fin n) (t x_i u_i : ℝ) :
    literalUnidimIntegrand P s i t x_i u_i =
      speciesRevenue (P.econ.p₀ i) (P.econ.p₁ i) (P.econ.c i) (P.econ.α i) x_i u_i *
        Real.exp (-P.δ * t) + (∑ j ∈ Finset.univ.erase i,
          speciesRevenue (P.econ.p₀ j) (P.econ.p₁ j) (P.econ.c j) (P.econ.α j) (s t j)
            (stateInducedHarvest P s t j)) * Real.exp (-P.δ * t) := by
  rw [literalUnidimIntegrand_apply, discountedRevenue_apply,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i), coordUpdate_apply_same,
    coordUpdate_apply_same, add_mul]
  congr 2; refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hne : j ≠ i := Finset.ne_of_mem_erase hj
  rw [coordUpdate_apply_ne _ _ _ _ hne, coordUpdate_apply_ne _ _ _ _ hne]

/-- Partial derivative of `literalUnidimIntegrand P s i t x_i` with respect to control `u_i`. -/
theorem hasDerivAt_literalUnidimIntegrand_control {n : ℕ} (P : FisheryProblem n)
    (s : ℝ → EuclideanSpace ℝ (Fin n)) (i : Fin n) (t x_i u_i : ℝ)
    (hu : u_i ≠ 0 ∨ 1 ≤ P.econ.α i) :
    HasDerivAt (fun v ↦ literalUnidimIntegrand P s i t x_i v)
      (marginalHarvestRevenue (P.econ.p₀ i) (P.econ.p₁ i) (P.econ.c i) (P.econ.α i) x_i u_i *
        Real.exp (-P.δ * t)) u_i :=
  (((hasDerivAt_speciesRevenue_marginalHarvestRevenue (P.econ.p₀ i) (P.econ.p₁ i)
    (P.econ.c i) (P.econ.α i) x_i u_i hu).mul_const (Real.exp (-P.δ * t))).add_const
    ((∑ j ∈ Finset.univ.erase i, speciesRevenue (P.econ.p₀ j) (P.econ.p₁ j) (P.econ.c j)
      (P.econ.α j) (s t j) (stateInducedHarvest P s t j)) *
      Real.exp (-P.δ * t))).congr_of_eventuallyEq
    (Eventually.of_forall fun v ↦ literalUnidimIntegrand_split P s i t x_i v)

/-- Partial derivative of `literalUnidimIntegrand P s i t · u_i` with respect to stock `x_i ≠ 0`. -/
theorem hasDerivAt_literalUnidimIntegrand_state {n : ℕ} (P : FisheryProblem n)
    (s : ℝ → EuclideanSpace ℝ (Fin n)) (i : Fin n) (t : ℝ) {x_i : ℝ} (hx : x_i ≠ 0) (u_i : ℝ) :
    HasDerivAt (fun y ↦ literalUnidimIntegrand P s i t y u_i)
      ((P.econ.c i * u_i ^ P.econ.α i / x_i ^ 2) * Real.exp (-P.δ * t)) x_i :=
  (((hasDerivAt_speciesRevenue_stock (P.econ.p₀ i) (P.econ.p₁ i) (P.econ.c i)
    (P.econ.α i) hx u_i).mul_const (Real.exp (-P.δ * t))).add_const
    ((∑ j ∈ Finset.univ.erase i, speciesRevenue (P.econ.p₀ j) (P.econ.p₁ j) (P.econ.c j)
      (P.econ.α j) (s t j) (stateInducedHarvest P s t j)) *
      Real.exp (-P.δ * t))).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ literalUnidimIntegrand_split P s i t y u_i)

/-- Partial derivative of `unidimRHS P s i t x_i` with respect to control `u_i` is `-1`. -/
theorem hasDerivAt_unidimRHS_control {n : ℕ} (P : FisheryProblem n)
    (s : ℝ → EuclideanSpace ℝ (Fin n)) (i : Fin n) (t x_i u_i : ℝ) :
    HasDerivAt (fun v ↦ unidimRHS P s i t x_i v) (-1) u_i := by
  simpa only [unidimRHS_def, zero_sub] using
    (hasDerivAt_const u_i (unidimDrift P s i t x_i)).fun_sub (hasDerivAt_id' u_i)

/-- Diagonal partial derivative expression `∂g_i/∂x_i` of `speciesCoupling`. -/
noncomputable def derivSpeciesCouplingDiag {n : ℕ} (M : MultiSpeciesParams n)
    (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  (∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i),
    M.c₂ i j * (M.β₂ i j * (x i) ^ (M.β₂ i j - 1)) * (x j) ^ (M.γ₂ i j)) +
  ∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k ↦ j < k ∧ j ≠ i ∧ k ≠ i),
    M.c₃ i j k * (M.β₃ i j k * (x i) ^ (M.β₃ i j k - 1)) *
      (x j) ^ (M.γ₃ i j k) * (x k) ^ (M.γ₃ i k j)

lemma derivSpeciesCouplingDiag_def {n : ℕ} (M : MultiSpeciesParams n) :
    derivSpeciesCouplingDiag M = fun x i ↦
      (∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i),
        M.c₂ i j * (M.β₂ i j * (x i) ^ (M.β₂ i j - 1)) * (x j) ^ (M.γ₂ i j)) +
      ∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k ↦ j < k ∧ j ≠ i ∧ k ≠ i),
        M.c₃ i j k * (M.β₃ i j k * (x i) ^ (M.β₃ i j k - 1)) *
          (x j) ^ (M.γ₃ i j k) * (x k) ^ (M.γ₃ i k j) := rfl

@[simp, grind =] lemma derivSpeciesCouplingDiag_apply {n : ℕ} (M : MultiSpeciesParams n)
    (x : Fin n → ℝ) (i : Fin n) :
    derivSpeciesCouplingDiag M x i =
      (∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i),
        M.c₂ i j * (M.β₂ i j * (x i) ^ (M.β₂ i j - 1)) * (x j) ^ (M.γ₂ i j)) +
      ∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k ↦ j < k ∧ j ≠ i ∧ k ≠ i),
        M.c₃ i j k * (M.β₃ i j k * (x i) ^ (M.β₃ i j k - 1)) *
          (x j) ^ (M.γ₃ i j k) * (x k) ^ (M.γ₃ i k j) := rfl

private lemma speciesCoupling_coordUpdate_eq {n : ℕ} (M : MultiSpeciesParams n)
    (s : ℝ → EuclideanSpace ℝ (Fin n)) (i : Fin n) (t y : ℝ) :
    speciesCoupling M (coordUpdate s i (fun _ ↦ y) t).ofLp i =
      (∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i),
        M.c₂ i j * y ^ (M.β₂ i j) * (s t j) ^ (M.γ₂ i j)) +
      ∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k ↦ j < k ∧ j ≠ i ∧ k ≠ i),
        M.c₃ i j k * y ^ (M.β₃ i j k) * (s t j) ^ (M.γ₃ i j k) * (s t k) ^ (M.γ₃ i k j) := by
  rw [speciesCoupling_apply]; congr 1
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp [coordUpdate_apply_same, coordUpdate_apply_ne _ _ _ _ (Finset.mem_filter.mp hj).2]
  · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨-, hj_ne, hk_ne⟩ := (Finset.mem_filter.mp hk).2
    simp [coordUpdate_apply_same, coordUpdate_apply_ne _ _ _ _ hj_ne,
      coordUpdate_apply_ne _ _ _ _ hk_ne]

/-- Partial derivative of `unidimDrift P s i t` at `x_i ≠ 0` when `P.bio.k i ≠ 0`. -/
theorem hasDerivAt_unidimDrift_state {n : ℕ} (P : FisheryProblem n)
    (s : ℝ → EuclideanSpace ℝ (Fin n)) (i : Fin n) (hk : P.bio.k i ≠ 0) (t : ℝ)
    {x_i : ℝ} (hx : x_i ≠ 0) :
    HasDerivAt (unidimDrift P s i t) (P.bio.r i * (1 - 2 * x_i / P.bio.k i) -
      derivSpeciesCouplingDiag P.bio (coordUpdate s i (fun _ ↦ x_i) t).ofLp i) x_i := by
  have hcoup : HasDerivAt (fun y ↦ speciesCoupling P.bio (coordUpdate s i (fun _ ↦ y) t).ofLp i)
      (derivSpeciesCouplingDiag P.bio (coordUpdate s i (fun _ ↦ x_i) t).ofLp i) x_i := by
    have hsum₂ := HasDerivAt.fun_sum (u := Finset.univ.filter (fun j ↦ j ≠ i)) fun j _ ↦
      ((Real.hasDerivAt_rpow_const (Or.inl hx) (p := P.bio.β₂ i j)).const_mul
        (P.bio.c₂ i j)).mul_const ((s t j) ^ P.bio.γ₂ i j)
    have hsum₃ := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin n))) fun j _ ↦
      HasDerivAt.fun_sum (u := Finset.univ.filter (fun k ↦ j < k ∧ j ≠ i ∧ k ≠ i)) fun k _ ↦
        (((Real.hasDerivAt_rpow_const (Or.inl hx) (p := P.bio.β₃ i j k)).const_mul
          (P.bio.c₃ i j k)).mul_const ((s t j) ^ P.bio.γ₃ i j k)).mul_const
          ((s t k) ^ P.bio.γ₃ i k j)
    convert (hsum₂.fun_add hsum₃).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ speciesCoupling_coordUpdate_eq P.bio s i t y) using 1
    simp only [derivSpeciesCouplingDiag]; congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp [coordUpdate_apply_same, coordUpdate_apply_ne _ _ _ _ (Finset.mem_filter.mp hj).2]
    · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k hk ↦ ?_
      obtain ⟨-, hj_ne, hk_ne⟩ := (Finset.mem_filter.mp hk).2
      simp [coordUpdate_apply_same, coordUpdate_apply_ne _ _ _ _ hj_ne,
        coordUpdate_apply_ne _ _ _ _ hk_ne]
  simpa only [unidimDrift_def] using (hasDerivAt_logisticGrowth (P.bio.r i) hk x_i).fun_sub hcoup

/-- Partial derivative of `unidimRHS P s i t · u_i` with respect to stock `x_i ≠ 0`. -/
theorem hasDerivAt_unidimRHS_state {n : ℕ} (P : FisheryProblem n)
    (s : ℝ → EuclideanSpace ℝ (Fin n)) (i : Fin n) (hk : P.bio.k i ≠ 0) (t : ℝ)
    {x_i : ℝ} (hx : x_i ≠ 0) (u_i : ℝ) :
    HasDerivAt (fun y ↦ unidimRHS P s i t y u_i) (P.bio.r i * (1 - 2 * x_i / P.bio.k i) -
      derivSpeciesCouplingDiag P.bio (coordUpdate s i (fun _ ↦ x_i) t).ofLp i) x_i := by
  simpa only [unidimRHS_apply] using (hasDerivAt_unidimDrift_state P s i hk t hx).sub_const u_i

/-- Joint continuity of `unidimDrift P s i` on `Icc 0 P.horizon ×ˢ Ioi 0`. -/
theorem continuousOn_unidimDrift {n : ℕ} (P : FisheryProblem n)
    {s : ℝ → EuclideanSpace ℝ (Fin n)} (i : Fin n) (hs : ContinuousOn s (Icc 0 P.horizon))
    (hs_nz : ∀ t ∈ Icc 0 P.horizon, ∀ j ≠ i, s t j ≠ 0) :
    ContinuousOn (fun q : ℝ × ℝ ↦ unidimDrift P s i q.1 q.2)
      (Icc 0 P.horizon ×ˢ Ioi (0 : ℝ)) := by
  let S := Icc 0 P.horizon ×ˢ Ioi (0 : ℝ)
  have hs_coord : ∀ j : Fin n, ContinuousOn (fun q : ℝ × ℝ ↦ s q.1 j) S := fun j ↦
    (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j).continuousOn.comp
      (hs.comp continuousOn_fst fun q hq ↦ hq.1) (mapsTo_univ _ _)
  have hy_rpow : ∀ p : ℝ, ContinuousOn (fun q : ℝ × ℝ ↦ q.2 ^ p) S := fun p ↦
    continuousOn_snd.rpow_const fun q hq ↦ Or.inl hq.2.ne'
  have hs_rpow : ∀ (j : Fin n), j ≠ i → ∀ p : ℝ, ContinuousOn (fun q : ℝ × ℝ ↦ (s q.1 j) ^ p) S :=
    fun j hj p ↦ (hs_coord j).rpow_const fun q hq ↦ Or.inl (hs_nz q.1 hq.1 j hj)
  have hcoup : ContinuousOn
      (fun q : ℝ × ℝ ↦ speciesCoupling P.bio (coordUpdate s i (fun _ ↦ q.2) q.1).ofLp i) S :=
    ((continuousOn_finsetSum _ fun j hj ↦ ((continuousOn_const.mul (hy_rpow _)).mul
      (hs_rpow j (Finset.mem_filter.mp hj).2 _))).add (continuousOn_finsetSum _ fun j _ ↦
      continuousOn_finsetSum _ fun k hk ↦ (((continuousOn_const.mul (hy_rpow _)).mul
      (hs_rpow j (Finset.mem_filter.mp hk).2.2.1 _)).mul
      (hs_rpow k (Finset.mem_filter.mp hk).2.2.2 _)))).congr fun q _ ↦
        speciesCoupling_coordUpdate_eq P.bio s i q.1 q.2
  exact ((contDiff_logisticGrowth (P.bio.r i) (P.bio.k i)).continuous.comp_continuousOn
    continuousOn_snd).sub hcoup

/-- Joint continuity of `(t, x_i) ↦ deriv (unidimDrift P s i t) x_i` on `Icc 0 P.horizon ×ˢ Ioi 0`.
-/
theorem continuousOn_deriv_unidimDrift {n : ℕ} (P : FisheryProblem n)
    {s : ℝ → EuclideanSpace ℝ (Fin n)} (i : Fin n) (hk : P.bio.k i ≠ 0)
    (hs : ContinuousOn s (Icc 0 P.horizon))
    (hs_nz : ∀ t ∈ Icc 0 P.horizon, ∀ j ≠ i, s t j ≠ 0) :
    ContinuousOn (fun q : ℝ × ℝ ↦ deriv (unidimDrift P s i q.1) q.2)
      (Icc 0 P.horizon ×ˢ Ioi (0 : ℝ)) := by
  let S := Icc 0 P.horizon ×ˢ Ioi (0 : ℝ)
  have hs_coord : ∀ j : Fin n, ContinuousOn (fun q : ℝ × ℝ ↦ s q.1 j) S := fun j ↦
    (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j).continuousOn.comp
      (hs.comp continuousOn_fst fun q hq ↦ hq.1) (mapsTo_univ _ _)
  have hy_rpow : ∀ p : ℝ, ContinuousOn (fun q : ℝ × ℝ ↦ q.2 ^ p) S := fun p ↦
    continuousOn_snd.rpow_const fun q hq ↦ Or.inl hq.2.ne'
  have hs_rpow : ∀ (j : Fin n), j ≠ i → ∀ p : ℝ, ContinuousOn (fun q : ℝ × ℝ ↦ (s q.1 j) ^ p) S :=
    fun j hj p ↦ (hs_coord j).rpow_const fun q hq ↦ Or.inl (hs_nz q.1 hq.1 j hj)
  have hcoup' : ContinuousOn (fun q : ℝ × ℝ ↦
      (∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i),
        P.bio.c₂ i j * (P.bio.β₂ i j * q.2 ^ (P.bio.β₂ i j - 1)) * (s q.1 j) ^ (P.bio.γ₂ i j)) +
      ∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k ↦ j < k ∧ j ≠ i ∧ k ≠ i),
        P.bio.c₃ i j k * (P.bio.β₃ i j k * q.2 ^ (P.bio.β₃ i j k - 1)) *
          (s q.1 j) ^ (P.bio.γ₃ i j k) * (s q.1 k) ^ (P.bio.γ₃ i k j)) S :=
    (continuousOn_finsetSum _ fun j hj ↦ ((continuousOn_const.mul (continuousOn_const.mul
      (hy_rpow _))).mul (hs_rpow j (Finset.mem_filter.mp hj).2 _))).add
      (continuousOn_finsetSum _ fun j _ ↦ continuousOn_finsetSum _ fun k hk ↦
      (((continuousOn_const.mul (continuousOn_const.mul (hy_rpow _))).mul
        (hs_rpow j (Finset.mem_filter.mp hk).2.2.1 _)).mul
        (hs_rpow k (Finset.mem_filter.mp hk).2.2.2 _)))
  have hlin : ContinuousOn (fun q : ℝ × ℝ ↦ P.bio.r i * (1 - 2 * q.2 / P.bio.k i)) S :=
    (continuousOn_const (c := P.bio.r i)).mul ((continuousOn_const (c := (1 : ℝ))).sub
      (((continuousOn_const (c := (2 : ℝ))).mul continuousOn_snd).div_const (P.bio.k i)))
  refine (hlin.sub hcoup').congr fun q hq ↦ ?_
  rw [(hasDerivAt_unidimDrift_state P s i hk q.1 hq.2.ne').deriv]
  simp only [derivSpeciesCouplingDiag]; congr 2
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp [coordUpdate_apply_same, coordUpdate_apply_ne _ _ _ _ (Finset.mem_filter.mp hj).2]
  · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨-, hj_ne, hk_ne⟩ := (Finset.mem_filter.mp hk).2
    simp [coordUpdate_apply_same, coordUpdate_apply_ne _ _ _ _ hj_ne,
      coordUpdate_apply_ne _ _ _ _ hk_ne]

end UnidimensionalProblem

/-! ### Coordination function, co-state ODE, and Hamiltonian maximization trichotomy -/

section CoordinationAndCostate

/-- Coordination function along partial-derivative profiles `(dF_u, dF_x, df_x)`. -/
noncomputable def coordinationFun (dF_u dF_x df_x : ℝ → ℝ) (t : ℝ) : ℝ :=
  dF_u t * Real.exp (∫ v in (0 : ℝ)..t, df_x v) +
    ∫ v in (0 : ℝ)..t, dF_x v * Real.exp (∫ z in (0 : ℝ)..v, df_x z)

lemma coordinationFun_def (dF_u dF_x df_x : ℝ → ℝ) :
    coordinationFun dF_u dF_x df_x = fun t ↦ dF_u t * Real.exp (∫ v in (0 : ℝ)..t, df_x v) +
      ∫ v in (0 : ℝ)..t, dF_x v * Real.exp (∫ z in (0 : ℝ)..v, df_x z) := rfl

@[simp, grind =] lemma coordinationFun_apply (dF_u dF_x df_x : ℝ → ℝ) (t : ℝ) :
    coordinationFun dF_u dF_x df_x t = dF_u t * Real.exp (∫ v in (0 : ℝ)..t, df_x v) +
      ∫ v in (0 : ℝ)..t, dF_x v * Real.exp (∫ z in (0 : ℝ)..v, df_x z) := rfl

lemma coordinationFun_zero (dF_u dF_x df_x : ℝ → ℝ) :
    coordinationFun dF_u dF_x df_x 0 = dF_u 0 := by simp [coordinationFun_apply]

/-- Repaired unidimensional coordination function evaluating partial derivatives at the running
time arguments `v` and `z` inside the integrals. -/
noncomputable def unidimCoordinationFun (F_i f_i : ℝ → ℝ → ℝ → ℝ) (x_i u_i : ℝ → ℝ) (t : ℝ) : ℝ :=
  coordinationFun (fun τ ↦ deriv (fun w ↦ F_i τ (x_i τ) w) (u_i τ))
    (fun v ↦ deriv (fun y ↦ F_i v y (u_i v)) (x_i v))
    (fun z ↦ deriv (fun y ↦ f_i z y (u_i z)) (x_i z)) t

lemma unidimCoordinationFun_def (F_i f_i : ℝ → ℝ → ℝ → ℝ) (x_i u_i : ℝ → ℝ) :
    unidimCoordinationFun F_i f_i x_i u_i = coordinationFun
      (fun τ ↦ deriv (fun w ↦ F_i τ (x_i τ) w) (u_i τ))
      (fun v ↦ deriv (fun y ↦ F_i v y (u_i v)) (x_i v))
      (fun z ↦ deriv (fun y ↦ f_i z y (u_i z)) (x_i z)) := rfl

@[simp, grind =] lemma unidimCoordinationFun_apply (F_i f_i : ℝ → ℝ → ℝ → ℝ)
    (x_i u_i : ℝ → ℝ) (t : ℝ) :
    unidimCoordinationFun F_i f_i x_i u_i t = coordinationFun
      (fun τ ↦ deriv (fun w ↦ F_i τ (x_i τ) w) (u_i τ))
      (fun v ↦ deriv (fun y ↦ F_i v y (u_i v)) (x_i v))
      (fun z ↦ deriv (fun y ↦ f_i z y (u_i z)) (x_i z)) t := rfl

/-- Repaired fishery coordination function for species `i` along reference trajectory `s`. -/
noncomputable def fisheryCoordinationFun {n : ℕ} (P : FisheryProblem n)
    (s : ℝ → EuclideanSpace ℝ (Fin n)) (i : Fin n) (x_i u_i : ℝ → ℝ) (t : ℝ) : ℝ :=
  unidimCoordinationFun (literalUnidimIntegrand P s i) (unidimRHS P s i) x_i u_i t

lemma fisheryCoordinationFun_def {n : ℕ} (P : FisheryProblem n)
    (s : ℝ → EuclideanSpace ℝ (Fin n)) (i : Fin n) (x_i u_i : ℝ → ℝ) :
    fisheryCoordinationFun P s i x_i u_i =
      unidimCoordinationFun (literalUnidimIntegrand P s i) (unidimRHS P s i) x_i u_i := rfl

@[simp, grind =] lemma fisheryCoordinationFun_apply {n : ℕ} (P : FisheryProblem n)
    (s : ℝ → EuclideanSpace ℝ (Fin n)) (i : Fin n) (x_i u_i : ℝ → ℝ) (t : ℝ) :
    fisheryCoordinationFun P s i x_i u_i t =
      unidimCoordinationFun (literalUnidimIntegrand P s i) (unidimRHS P s i) x_i u_i t := rfl

/-- Literal frozen-time coordination function in which the explicit time argument of `F_i` and
`f_i` inside the `dv` and `dz` integrals is held fixed at the outer evaluation time `t`. -/
noncomputable def literalUnidimCoordinationFun (F_i f_i : ℝ → ℝ → ℝ → ℝ)
    (x_i u_i : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (fun w ↦ F_i t (x_i t) w) (u_i t) *
      Real.exp (∫ v in (0 : ℝ)..t, deriv (fun y ↦ f_i t y (u_i v)) (x_i v)) +
    ∫ v in (0 : ℝ)..t, deriv (fun y ↦ F_i t y (u_i v)) (x_i v) *
      Real.exp (∫ z in (0 : ℝ)..v, deriv (fun y ↦ f_i t y (u_i z)) (x_i z))

lemma literalUnidimCoordinationFun_def (F_i f_i : ℝ → ℝ → ℝ → ℝ) (x_i u_i : ℝ → ℝ) :
    literalUnidimCoordinationFun F_i f_i x_i u_i = fun t ↦
      deriv (fun w ↦ F_i t (x_i t) w) (u_i t) *
          Real.exp (∫ v in (0 : ℝ)..t, deriv (fun y ↦ f_i t y (u_i v)) (x_i v)) +
        ∫ v in (0 : ℝ)..t, deriv (fun y ↦ F_i t y (u_i v)) (x_i v) *
          Real.exp (∫ z in (0 : ℝ)..v, deriv (fun y ↦ f_i t y (u_i z)) (x_i z)) := rfl

@[simp, grind =] lemma literalUnidimCoordinationFun_apply (F_i f_i : ℝ → ℝ → ℝ → ℝ)
    (x_i u_i : ℝ → ℝ) (t : ℝ) :
    literalUnidimCoordinationFun F_i f_i x_i u_i t =
      deriv (fun w ↦ F_i t (x_i t) w) (u_i t) *
          Real.exp (∫ v in (0 : ℝ)..t, deriv (fun y ↦ f_i t y (u_i v)) (x_i v)) +
        ∫ v in (0 : ℝ)..t, deriv (fun y ↦ F_i t y (u_i v)) (x_i v) *
          Real.exp (∫ z in (0 : ℝ)..v, deriv (fun y ↦ f_i t y (u_i z)) (x_i z)) := rfl

/-- Literal frozen-time fishery coordination function for species `i`. -/
noncomputable def literalFisheryCoordinationFun {n : ℕ} (P : FisheryProblem n)
    (s : ℝ → EuclideanSpace ℝ (Fin n)) (i : Fin n) (x_i u_i : ℝ → ℝ) (t : ℝ) : ℝ :=
  literalUnidimCoordinationFun (literalUnidimIntegrand P s i) (unidimRHS P s i) x_i u_i t

lemma literalFisheryCoordinationFun_def {n : ℕ} (P : FisheryProblem n)
    (s : ℝ → EuclideanSpace ℝ (Fin n)) (i : Fin n) (x_i u_i : ℝ → ℝ) :
    literalFisheryCoordinationFun P s i x_i u_i =
      literalUnidimCoordinationFun (literalUnidimIntegrand P s i) (unidimRHS P s i) x_i u_i := rfl

@[simp, grind =] lemma literalFisheryCoordinationFun_apply {n : ℕ} (P : FisheryProblem n)
    (s : ℝ → EuclideanSpace ℝ (Fin n)) (i : Fin n) (x_i u_i : ℝ → ℝ) (t : ℝ) :
    literalFisheryCoordinationFun P s i x_i u_i t =
      literalUnidimCoordinationFun (literalUnidimIntegrand P s i) (unidimRHS P s i) x_i u_i t :=
  rfl

/-- Autonomous coincidence of `literalUnidimCoordinationFun` and `unidimCoordinationFun`. -/
theorem literalUnidimCoordinationFun_eq_of_autonomous {F_i f_i : ℝ → ℝ → ℝ → ℝ}
    (hF : ∀ t₁ t₂ y w, F_i t₁ y w = F_i t₂ y w)
    (hf : ∀ t₁ t₂ y w, f_i t₁ y w = f_i t₂ y w) (x_i u_i : ℝ → ℝ) :
    literalUnidimCoordinationFun F_i f_i x_i u_i = unidimCoordinationFun F_i f_i x_i u_i := by
  ext t; simp only [literalUnidimCoordinationFun_apply, unidimCoordinationFun_apply,
    coordinationFun_apply]
  have hf_eq : ∀ v, (fun y ↦ f_i t y (u_i v)) = fun y ↦ f_i v y (u_i v) :=
    fun v ↦ funext fun y ↦ hf t v y (u_i v)
  have hF_eq : ∀ v, (fun y ↦ F_i t y (u_i v)) = fun y ↦ F_i v y (u_i v) :=
    fun v ↦ funext fun y ↦ hF t v y (u_i v)
  simp_rw [hf_eq, hF_eq]

/-- Closed-form co-state solution parameterized by initial multiplier `K = λ(0)`. -/
noncomputable def costateFromConst (dF_x df_x : ℝ → ℝ) (K t : ℝ) : ℝ :=
  (K - ∫ v in (0 : ℝ)..t, dF_x v * Real.exp (∫ z in (0 : ℝ)..v, df_x z)) *
    Real.exp (-(∫ v in (0 : ℝ)..t, df_x v))

lemma costateFromConst_def (dF_x df_x : ℝ → ℝ) (K : ℝ) : costateFromConst dF_x df_x K = fun t ↦
    (K - ∫ v in (0 : ℝ)..t, dF_x v * Real.exp (∫ z in (0 : ℝ)..v, df_x z)) *
      Real.exp (-(∫ v in (0 : ℝ)..t, df_x v)) := rfl

@[simp, grind =] lemma costateFromConst_apply (dF_x df_x : ℝ → ℝ) (K t : ℝ) :
    costateFromConst dF_x df_x K t =
      (K - ∫ v in (0 : ℝ)..t, dF_x v * Real.exp (∫ z in (0 : ℝ)..v, df_x z)) *
        Real.exp (-(∫ v in (0 : ℝ)..t, df_x v)) := rfl

lemma costateFromConst_zero (dF_x df_x : ℝ → ℝ) (K : ℝ) :
    costateFromConst dF_x df_x K 0 = K := by simp [costateFromConst_apply]

/-- Continuity of `t ↦ Real.exp (∫ z in 0..t, df_x z)` on `[0, T]` when `df_x` is continuous. -/
lemma continuousOn_exp_integral {df_x : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hdf : ContinuousOn df_x (Icc 0 T)) :
    ContinuousOn (fun t ↦ Real.exp (∫ z in (0 : ℝ)..t, df_x z)) (Icc 0 T) :=
  Real.continuous_exp.comp_continuousOn
    (uIcc_of_le hT ▸ intervalIntegral.continuousOn_primitive_interval (uIcc_of_le hT ▸
      hdf.integrableOn_Icc))

/-- Right-endpoint FTC derivative of `u ↦ ∫ x in 0..u, g x` on an open subset `S ⊆ Ioo 0 T`. -/
lemma hasDerivAt_integral_of_open {g : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hg_int : IntervalIntegrable g volume 0 T) {S : Set ℝ} (hS : IsOpen S) (hS_sub : S ⊆ Ioo 0 T)
    (hg_cont : ContinuousOn g S) {t : ℝ} (ht : t ∈ S) :
    HasDerivAt (fun u ↦ ∫ x in (0 : ℝ)..u, g x) (g t) t :=
  intervalIntegral.integral_hasDerivAt_right (hg_int.mono_set (uIcc_subset_uIcc
    (uIcc_of_le hT ▸ left_mem_Icc.mpr hT) (uIcc_of_le hT ▸ Ioo_subset_Icc_self (hS_sub ht))))
    ⟨S, hS.mem_nhds ht, hg_cont.aestronglyMeasurable hS.measurableSet⟩
    (hg_cont.continuousAt (hS.mem_nhds ht))

/-- Right-endpoint FTC derivative of `u ↦ ∫ x in 0..u, g x` on `Ioo 0 T \ F` for finite `F`. -/
lemma hasDerivAt_integral_Ioo {g : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hg_int : IntervalIntegrable g volume 0 T) {F : Finset ℝ}
    (hg_cont : ContinuousOn g (Ioo 0 T \ (F : Set ℝ))) {t : ℝ}
    (ht : t ∈ Ioo 0 T \ (F : Set ℝ)) :
    HasDerivAt (fun u ↦ ∫ x in (0 : ℝ)..u, g x) (g t) t :=
  hasDerivAt_integral_of_open hT hg_int (isOpen_Ioo.sdiff F.finite_toSet.isClosed)
    sdiff_subset hg_cont ht

/-- Differential equation satisfied by `costateFromConst`: `λ'(t) = -dF_x(t) - λ(t) * df_x(t)`. -/
theorem hasDerivAt_costateFromConst {dF_x df_x : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hdf : ContinuousOn df_x (Icc 0 T)) (hdF_int : IntervalIntegrable dF_x volume 0 T)
    {F : Finset ℝ} (hdF_cont : ContinuousOn dF_x (Ioo 0 T \ (F : Set ℝ))) (K : ℝ)
    {t : ℝ} (ht : t ∈ Ioo 0 T \ (F : Set ℝ)) :
    HasDerivAt (costateFromConst dF_x df_x K)
      (-dF_x t - costateFromConst dF_x df_x K t * df_x t) t := by
  have hd_df := hasDerivAt_integral_of_open hT (uIcc_of_le hT ▸ hdf).intervalIntegrable
    isOpen_Ioo Subset.rfl (hdf.mono Ioo_subset_Icc_self) ht.1
  have hexp_c := continuousOn_exp_integral hT hdf
  have hd_dF := hasDerivAt_integral_Ioo hT (hdF_int.mul_continuousOn (uIcc_of_le hT ▸ hexp_c))
    (hdF_cont.mul (hexp_c.mono (sdiff_subset.trans Ioo_subset_Icc_self))) ht
  have hd_left : HasDerivAt (fun u ↦ K - ∫ v in (0 : ℝ)..u, dF_x v *
      Real.exp (∫ z in (0 : ℝ)..v, df_x z))
      (-(dF_x t * Real.exp (∫ z in (0 : ℝ)..t, df_x z))) t := by
    simpa only [zero_sub] using (hasDerivAt_const t K).fun_sub hd_dF
  have hd_right : HasDerivAt (fun u ↦ Real.exp (-(∫ z in (0 : ℝ)..u, df_x z)))
      (Real.exp (-(∫ z in (0 : ℝ)..t, df_x z)) * (-df_x t)) t := by
    convert hd_df.neg.exp using 1
  have hcancel : Real.exp (∫ z in (0 : ℝ)..t, df_x z) *
      Real.exp (-(∫ z in (0 : ℝ)..t, df_x z)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [costateFromConst_apply, costateFromConst_def]
  convert hd_left.fun_mul hd_right using 1; linear_combination dF_x t * hcancel

/-- Closed-interval `HasDerivWithinAt` form of `hasDerivAt_costateFromConst`. -/
theorem hasDerivWithinAt_costateFromConst_Icc {dF_x df_x : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hdF : ContinuousOn dF_x (Icc 0 T)) (hdf : ContinuousOn df_x (Icc 0 T)) (K : ℝ)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (costateFromConst dF_x df_x K)
      (-dF_x t - costateFromConst dF_x df_x K t * df_x t) (Icc 0 T) t := by
  have hexp_pos := continuousOn_exp_integral hT hdf
  have hexp_neg : ContinuousOn (fun u ↦ Real.exp (-(∫ z in (0 : ℝ)..u, df_x z))) (Icc 0 T) :=
    Real.continuous_exp.comp_continuousOn (uIcc_of_le hT ▸
      intervalIntegral.continuousOn_primitive_interval (uIcc_of_le hT ▸ hdf.integrableOn_Icc)).neg
  have hlam_cont : ContinuousOn (costateFromConst dF_x df_x K) (Icc 0 T) :=
    (continuousOn_const.sub (uIcc_of_le hT ▸ intervalIntegral.continuousOn_primitive_interval
      (uIcc_of_le hT ▸ (hdF.mul hexp_pos).integrableOn_Icc))).mul hexp_neg
  exact TauCeti.hasDerivWithinAt_Icc_of_continuousOn hlam_cont (hdF.neg.sub (hlam_cont.mul hdf))
    (fun u hu ↦ hasDerivAt_costateFromConst hT hdf (uIcc_of_le hT ▸ hdF).intervalIntegrable
      (F := ∅) (hdF.mono (sdiff_subset.trans Ioo_subset_Icc_self)) K ⟨hu, by simp⟩) ht

/-- Uniqueness of the co-state ODE solution on `Icc 0 T`. -/
theorem eq_costateFromConst_of_hasDerivAt {dF_x df_x lam : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hdf : ContinuousOn df_x (Icc 0 T)) (hdF_int : IntervalIntegrable dF_x volume 0 T)
    {F : Finset ℝ} (hdF_cont : ContinuousOn dF_x (Ioo 0 T \ (F : Set ℝ)))
    (hlam_cont : ContinuousOn lam (Icc 0 T))
    (hlam_ode : ∀ t ∈ Ioo 0 T \ (F : Set ℝ), HasDerivAt lam (-dF_x t - lam t * df_x t) t) :
    ∀ t ∈ Icc 0 T, lam t = costateFromConst dF_x df_x (lam 0) t := by
  intro t ht; let μ : ℝ → ℝ := fun u ↦ Real.exp (∫ z in (0 : ℝ)..u, df_x z)
  let I_fn : ℝ → ℝ := fun u ↦ ∫ v in (0 : ℝ)..u, dF_x v * μ v
  let G : ℝ → ℝ := fun u ↦ lam u * μ u + I_fn u
  have hμ_cont := continuousOn_exp_integral hT hdf
  have hprod_int := hdF_int.mul_continuousOn (uIcc_of_le hT ▸ hμ_cont)
  have hI_cont : ContinuousOn I_fn (Icc 0 T) :=
    uIcc_of_le hT ▸ intervalIntegral.continuousOn_primitive_interval' hprod_int left_mem_uIcc
  have hG_cont : ContinuousOn G (uIcc 0 t) := by
    rw [uIcc_of_le ht.1]
    exact ((hlam_cont.mul hμ_cont).add hI_cont).mono (Icc_subset_Icc_right ht.2)
  have hG_deriv : ∀ u ∈ Ioo (min 0 t) (max 0 t) \ (F : Set ℝ), HasDerivAt G 0 u := fun u hu ↦ by
    rw [min_eq_left ht.1, max_eq_right ht.1] at hu
    have hu_T : u ∈ Ioo 0 T \ (F : Set ℝ) := ⟨⟨hu.1.1, hu.1.2.trans_le ht.2⟩, hu.2⟩
    have hd_df := hasDerivAt_integral_of_open hT (uIcc_of_le hT ▸ hdf).intervalIntegrable
      isOpen_Ioo Subset.rfl (hdf.mono Ioo_subset_Icc_self) hu_T.1
    have hd_I := hasDerivAt_integral_Ioo hT hprod_int
      (hdF_cont.mul (hμ_cont.mono (sdiff_subset.trans Ioo_subset_Icc_self))) hu_T
    convert (((hlam_ode u hu_T).fun_mul (by convert hd_df.exp using 1)).fun_add hd_I) using 1
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset hG_cont hG_deriv
    intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hftc
  have hG0 : G 0 = lam 0 := by simp [G, μ, I_fn]
  have hlam_eq : lam t * μ t = lam 0 - I_fn t := by
    linarith [show G t = lam t * μ t + I_fn t from rfl]
  calc lam t = (lam t * μ t) * Real.exp (-(∫ z in (0 : ℝ)..t, df_x z)) := by
        dsimp only [μ]; rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ = costateFromConst dF_x df_x (lam 0) t := by rw [hlam_eq, costateFromConst_apply]

/-- Exact algebraic identity linking `(dF_u t - λ(t)) * exp(∫₀ᵗ df_x)` to `coordinationFun - K`.
-/
theorem coordinationFun_sub_eq_mul_exp (dF_u dF_x df_x : ℝ → ℝ) (K t : ℝ) :
    (dF_u t - costateFromConst dF_x df_x K t) * Real.exp (∫ v in (0 : ℝ)..t, df_x v) =
      coordinationFun dF_u dF_x df_x t - K := by
  simp only [costateFromConst_apply, coordinationFun_apply]
  have hcancel : Real.exp (-(∫ v in (0 : ℝ)..t, df_x v)) *
      Real.exp (∫ v in (0 : ℝ)..t, df_x v) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  linear_combination
    -(K - ∫ v in (0 : ℝ)..t, dF_x v * Real.exp (∫ z in (0 : ℝ)..v, df_x z)) * hcancel

/-- Pointwise Hamiltonian maximization trichotomy for `coordinationFun`. -/
theorem trichotomy_of_hamiltonian_max {F_i : ℝ → ℝ → ℝ → ℝ} {drift : ℝ → ℝ → ℝ}
    {dF_u dF_x df_x x_star u_star : ℝ → ℝ} {hMin hMax K t : ℝ} (hbounds : hMin < hMax)
    (hu_mem : u_star t ∈ Icc hMin hMax)
    (hdF_u : HasDerivAt (fun u ↦ F_i t (x_star t) u) (dF_u t) (u_star t))
    (hmax : ∀ u ∈ Icc hMin hMax,
      unidimHamiltonian F_i (fun τ y v ↦ drift τ y - v) t (x_star t) u
        (costateFromConst dF_x df_x K t) ≤
      unidimHamiltonian F_i (fun τ y v ↦ drift τ y - v) t (x_star t) (u_star t)
        (costateFromConst dF_x df_x K t)) :
    ((hMin < u_star t ∧ u_star t < hMax) → coordinationFun dF_u dF_x df_x t = K) ∧
      (u_star t = hMin → coordinationFun dF_u dF_x df_x t ≤ K) ∧
      (u_star t = hMax → K ≤ coordinationFun dF_u dF_x df_x t) := by
  let lam := costateFromConst dF_x df_x K t
  let H : ℝ → ℝ := fun u ↦ unidimHamiltonian F_i (fun τ y v ↦ drift τ y - v) t (x_star t) u lam
  have hdH : HasDerivAt H (dF_u t - lam) (u_star t) := by
    have hlin : HasDerivAt (fun u ↦ lam * (drift t (x_star t) - u)) (-lam) (u_star t) := by
      have hs : HasDerivAt (fun u ↦ drift t (x_star t) - u) (-1) (u_star t) := by
        simpa only [zero_sub] using (hasDerivAt_const (u_star t) _).fun_sub (hasDerivAt_id' _)
      convert hs.const_mul lam using 1; ring
    simpa only [H, unidimHamiltonian_apply, sub_eq_add_neg] using hdF_u.fun_add hlin
  have hslope := hasDerivAt_iff_tendsto_slope.mp hdH
  have hden : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
  have h_le : u_star t < hMax → coordinationFun dF_u dF_x df_x t ≤ K := fun hlt ↦ by
    let seq : ℕ → ℝ := fun n ↦ u_star t + (hMax - u_star t) / ((n : ℝ) + 1)
    have hseq_lim : Tendsto seq atTop (𝓝 (u_star t)) := by
      simpa only [seq, add_zero] using (tendsto_const_nhds (x := u_star t)).add
        ((tendsto_const_nhds (x := hMax - u_star t)).div_atTop hden)
    have hseq_ne : ∀ n : ℕ, seq n ≠ u_star t := fun n ↦ by
      simp only [seq]
      linarith [div_pos (sub_pos.mpr hlt) (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    have hseq_t : Tendsto seq atTop (𝓝[≠] (u_star t)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hseq_lim, Eventually.of_forall hseq_ne⟩
    have hd_np : dF_u t - lam ≤ 0 := le_of_tendsto (hslope.comp hseq_t) <|
      Eventually.of_forall fun n ↦ by
        have hpos : 0 < seq n - u_star t := by
          simp only [seq, add_sub_cancel_left]; exact div_pos (sub_pos.mpr hlt) (by positivity)
        have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hmem : seq n ∈ Icc hMin hMax := ⟨hu_mem.1.trans (by linarith), by
          have hdiv := div_le_self (sub_pos.mpr hlt).le hn
          linarith [show seq n = u_star t + (hMax - u_star t) / ((n : ℝ) + 1) from rfl]⟩
        rw [Function.comp_apply, slope_def_field]
        exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hmax (seq n) hmem)) hpos.le
    linarith [coordinationFun_sub_eq_mul_exp dF_u dF_x df_x K t,
      mul_nonpos_of_nonpos_of_nonneg hd_np (Real.exp_pos (∫ v in (0 : ℝ)..t, df_x v)).le]
  have h_ge : hMin < u_star t → K ≤ coordinationFun dF_u dF_x df_x t := fun hgt ↦ by
    let seq : ℕ → ℝ := fun n ↦ u_star t - (u_star t - hMin) / ((n : ℝ) + 1)
    have hseq_lim : Tendsto seq atTop (𝓝 (u_star t)) := by
      simpa only [seq, sub_zero] using (tendsto_const_nhds (x := u_star t)).sub
        ((tendsto_const_nhds (x := u_star t - hMin)).div_atTop hden)
    have hseq_ne : ∀ n : ℕ, seq n ≠ u_star t := fun n ↦ by
      simp only [seq]
      linarith [div_pos (sub_pos.mpr hgt) (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    have hseq_t : Tendsto seq atTop (𝓝[≠] (u_star t)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hseq_lim, Eventually.of_forall hseq_ne⟩
    have hd_nn : 0 ≤ dF_u t - lam := ge_of_tendsto (hslope.comp hseq_t) <|
      Eventually.of_forall fun n ↦ by
        have hneg : seq n - u_star t < 0 := by
          have hpos := div_pos (sub_pos.mpr hgt) (by positivity : (0 : ℝ) < (n : ℝ) + 1)
          linarith [show seq n = u_star t - (u_star t - hMin) / ((n : ℝ) + 1) from rfl]
        have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hmem : seq n ∈ Icc hMin hMax := by
          have hdiv := div_le_self (sub_pos.mpr hgt).le hn
          exact ⟨by linarith [show seq n = u_star t - (u_star t - hMin) / ((n : ℝ) + 1) from rfl],
            (by linarith : seq n ≤ u_star t).trans hu_mem.2⟩
        rw [Function.comp_apply, slope_def_field]
        exact div_nonneg_of_nonpos (sub_nonpos.mpr (hmax (seq n) hmem)) hneg.le
    linarith [coordinationFun_sub_eq_mul_exp dF_u dF_x df_x K t,
      mul_nonneg hd_nn (Real.exp_pos (∫ v in (0 : ℝ)..t, df_x v)).le]
  exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm (h_le h2) (h_ge h1),
    fun h ↦ h_le (h ▸ hbounds), fun h ↦ h_ge (h.symm ▸ hbounds)⟩

end CoordinationAndCostate

end Papers.arxiv_2501_09452
