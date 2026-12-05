module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yeganeh Alimohammadi, Kiana Asgari,
   "Mallows Model with Learned Distance Metrics: Sampling and Maximum Likelihood Estimation",
   arXiv:2507.08108, https://arxiv.org/abs/2507.08108. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Title: Mallows Model with Learned Distance Metrics: Sampling and Maximum Likelihood Estimation
Authors: Yeganeh Alimohammadi, Kiana Asgari
Source: arXiv:2507.08108 (v1), https://arxiv.org/abs/2507.08108
Copyright: Copyright © 2025 Yeganeh Alimohammadi, Kiana Asgari
License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
  https://creativecommons.org/licenses/by/4.0/legalcode)
Disclaimer of warranties: Provided as-is without warranties (see CC BY 4.0 Section 5).
Adaptation notice: This Lean 4 module is an AI-generated formalization adapted from the source.
Non-endorsement notice: Neither the authors nor the licensor endorse this adaptation.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.Probability.ProbabilityMassFunction.Integrals

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Foundations of the $L_\alpha$-Mallows Ranking Model (`arXiv:2507.08108v1`)

This module formalizes the foundational objects of the $L_\alpha$-Mallows model on rankings
$\pi, \sigma \in S_n$ represented directly via `Equiv.Perm (Fin n)` under standard Lean axioms:

1. **$L_\alpha$ ranking distance and $\alpha$-derivative**: coordinate absolute rank differences
   `coordAbsDiff`, coordinate powers `mallowsCoordDist`, the $L_\alpha$ distance
   $$d_\alpha(\pi, \sigma) = \sum_{i \in \mathrm{Fin}\, n} |\pi(i) - \sigma(i)|^\alpha$$
   (`mallowsDist`) with right-invariance, inversion symmetry, reversal-conjugation invariance,
   positivity, and its partial derivative $\dot{d}_\alpha(\pi, \sigma)$ with respect to $\alpha > 0$
   (`mallowsDerivCoordDist`, `mallowsDerivDist`, `hasDerivAt_mallowsDist`).
2. **Mallows weights, partition function, weight matrix permanent, probability measure, score
   identities, and marginals**: exponential weights `mallowsWeight`, partition function
   $Z_n(\alpha, \beta)$ (`mallowsPartition`), invariance of $Z_n(\alpha, \beta)$ with respect to the
   central ranking $\sigma$ (`mallowsPartition_eq_of_perm`, `mallowsPartition_eq_one`), the weight
   matrix $A_n[i, j] = \exp(-\beta |i - j|^\alpha)$ (`mallowsMatrix`) whose matrix permanent equals
   $Z_n(\alpha, \beta, 1)$ (`permanent_mallowsMatrix`), the probability mass function `mallowsPMF`
   and probability measure `mallowsMeasure`, Bochner expectations (`integral_mallowsMeasure`),
   log-partition first-order score identities (`hasDerivAt_log_mallowsPartition_beta`,
   `hasDerivAt_log_mallowsPartition_alpha`), and marginal rank probabilities `mallowsMarginal` with
   reversal-transpose symmetry (`mallowsMarginal_symm`).

## Main declarations

* `Papers.arxiv_2507_08108.coordAbsDiff`,
  `Papers.arxiv_2507_08108.mallowsCoordDist`,
  `Papers.arxiv_2507_08108.mallowsDist`,
  `Papers.arxiv_2507_08108.mallowsDerivCoordDist`,
  `Papers.arxiv_2507_08108.mallowsDerivDist`,
  `Papers.arxiv_2507_08108.hasDerivAt_mallowsDist`.
* `Papers.arxiv_2507_08108.mallowsWeight`,
  `Papers.arxiv_2507_08108.mallowsPartition`,
  `Papers.arxiv_2507_08108.mallowsPartition_eq_of_perm`,
  `Papers.arxiv_2507_08108.mallowsMatrix`,
  `Papers.arxiv_2507_08108.permanent_mallowsMatrix`,
  `Papers.arxiv_2507_08108.mallowsPMF`,
  `Papers.arxiv_2507_08108.mallowsMeasure`,
  `Papers.arxiv_2507_08108.integral_mallowsMeasure`,
  `Papers.arxiv_2507_08108.hasDerivAt_log_mallowsPartition_beta`,
  `Papers.arxiv_2507_08108.hasDerivAt_log_mallowsPartition_alpha`,
  `Papers.arxiv_2507_08108.mallowsMarginal`,
  `Papers.arxiv_2507_08108.mallowsMarginal_symm`.

## Source correspondence

Corresponds to `arXiv:2507.08108v1`:

* `main.tex` (Abstract, line 118) & `text/mle.tex` (lines 6–10, 73, 85–86): $L_\alpha$ ranking
  distance, Mallows distribution, partition function, $\alpha$-derivative, and log-partition partial
  derivatives.
* `text/sampling.tex` (lines 17–20): weight matrix $A_n[i, j] = \exp(-\beta |i - j|^\alpha)$ with
  $\mathrm{per}(A_n) = Z_n(\alpha, \beta)$.
* `text/appendix.tex` (`\label{lem:Zn-indep-sigma}`, lines 106–139; marginal symmetry in
  `\label{proof: marginal}`, lines 790–792).
-/

@[expose] public section

namespace Papers.arxiv_2507_08108

open scoped BigOperators ENNReal Matrix
open Finset MeasureTheory

/-! ### 1. $L_\alpha$ Ranking Distance and $\alpha$-Derivative -/

/-- Absolute rank difference $|\pi(i) - \sigma(i)|$ between two positions `a, b : Fin n`. -/
def coordAbsDiff {n : ℕ} (a b : Fin n) : ℝ :=
  |(a : ℝ) - (b : ℝ)|

/-- Definitional unfolding of `coordAbsDiff`. -/
theorem coordAbsDiff_def {n : ℕ} (a b : Fin n) :
    coordAbsDiff a b = |(a : ℝ) - (b : ℝ)| :=
  rfl

@[simp]
theorem coordAbsDiff_self {n : ℕ} (a : Fin n) : coordAbsDiff a a = 0 := by
  simp [coordAbsDiff]

/-- Symmetry of coordinate absolute rank difference. -/
theorem coordAbsDiff_comm {n : ℕ} (a b : Fin n) : coordAbsDiff a b = coordAbsDiff b a :=
  abs_sub_comm (a : ℝ) (b : ℝ)

@[simp]
theorem coordAbsDiff_nonneg {n : ℕ} (a b : Fin n) : 0 ≤ coordAbsDiff a b :=
  abs_nonneg _

@[simp, grind =]
theorem coordAbsDiff_eq_zero_iff {n : ℕ} (a b : Fin n) : coordAbsDiff a b = 0 ↔ a = b := by
  simp [coordAbsDiff, sub_eq_zero, Fin.ext_iff]

@[simp, grind =]
theorem coordAbsDiff_pos_iff {n : ℕ} (a b : Fin n) : 0 < coordAbsDiff a b ↔ a ≠ b := by
  simp [coordAbsDiff, sub_ne_zero, Fin.ext_iff]

/-- Upper bound `coordAbsDiff a b ≤ n` for `a, b : Fin n`. -/
theorem coordAbsDiff_le_nat {n : ℕ} (a b : Fin n) : coordAbsDiff a b ≤ n := by
  rw [coordAbsDiff_def, abs_sub_le_iff]
  have ha : (a : ℝ) < n := by exact_mod_cast a.isLt
  have hb : (b : ℝ) < n := by exact_mod_cast b.isLt
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a.val
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b.val
  exact ⟨by linarith, by linarith⟩

/-- Invariance of coordinate absolute rank difference under order reversal `Fin.rev`. -/
@[simp, grind =]
theorem coordAbsDiff_revPerm {n : ℕ} (a b : Fin n) :
    coordAbsDiff (Fin.rev a) (Fin.rev b) = coordAbsDiff a b := by
  rw [coordAbsDiff_def, coordAbsDiff_def, Fin.val_rev, Fin.val_rev]
  have ha : ((n - (a.val).succ : ℕ) : ℝ) = (n : ℝ) - ((a.val : ℝ) + 1) := by
    rw [Nat.cast_sub (Nat.succ_le_of_lt a.isLt), Nat.cast_succ]
  have hb : ((n - (b.val).succ : ℕ) : ℝ) = (n : ℝ) - ((b.val : ℝ) + 1) := by
    rw [Nat.cast_sub (Nat.succ_le_of_lt b.isLt), Nat.cast_succ]
  rw [ha, hb, show (n : ℝ) - ((a.val : ℝ) + 1) - ((n : ℝ) - ((b.val : ℝ) + 1)) =
    -((a : ℝ) - (b : ℝ)) by ring, abs_neg]

/-- For distinct `a, b : Fin n`, `1 ≤ coordAbsDiff a b`, and otherwise `coordAbsDiff a b = 0`. -/
theorem coordAbsDiff_eq_zero_or_one_le {n : ℕ} (a b : Fin n) :
    coordAbsDiff a b = 0 ∨ 1 ≤ coordAbsDiff a b := by
  by_cases hab : a = b
  · exact Or.inl (hab ▸ coordAbsDiff_self a)
  · right
    rw [coordAbsDiff_def]
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hlt
    · have h1 : (a.val : ℝ) + 1 ≤ (b.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      rw [abs_of_neg (by linarith)]
      linarith
    · have h1 : (b.val : ℝ) + 1 ≤ (a.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      rw [abs_of_nonneg (by linarith)]
      linarith

/-- Coordinate $L_\alpha$ contribution $|a - b|^\alpha$ for `a, b : Fin n`. -/
noncomputable def mallowsCoordDist {n : ℕ} (α : ℝ) (a b : Fin n) : ℝ :=
  (coordAbsDiff a b) ^ α

/-- Definitional unfolding of `mallowsCoordDist`. -/
theorem mallowsCoordDist_def {n : ℕ} (α : ℝ) (a b : Fin n) :
    mallowsCoordDist α a b = (coordAbsDiff a b) ^ α :=
  rfl

@[simp, grind =]
theorem mallowsCoordDist_self {n : ℕ} {α : ℝ} (hα : 0 < α) (a : Fin n) :
    mallowsCoordDist α a a = 0 := by
  rw [mallowsCoordDist_def, coordAbsDiff_self, Real.zero_rpow hα.ne']

/-- Symmetry of `mallowsCoordDist` in `a` and `b`. -/
theorem mallowsCoordDist_comm {n : ℕ} (α : ℝ) (a b : Fin n) :
    mallowsCoordDist α a b = mallowsCoordDist α b a := by
  rw [mallowsCoordDist_def, mallowsCoordDist_def, coordAbsDiff_comm]

@[simp]
theorem mallowsCoordDist_nonneg {n : ℕ} (α : ℝ) (a b : Fin n) :
    0 ≤ mallowsCoordDist α a b :=
  Real.rpow_nonneg (coordAbsDiff_nonneg a b) α

@[simp, grind =]
theorem mallowsCoordDist_pos_iff {n : ℕ} {α : ℝ} (hα : 0 < α) (a b : Fin n) :
    0 < mallowsCoordDist α a b ↔ a ≠ b := by
  rw [mallowsCoordDist_def]
  constructor
  · intro h hab
    subst hab
    simp [Real.zero_rpow hα.ne'] at h
  · intro hab
    exact Real.rpow_pos_of_pos ((coordAbsDiff_pos_iff a b).mpr hab) α

@[simp, grind =]
theorem mallowsCoordDist_revPerm {n : ℕ} (α : ℝ) (a b : Fin n) :
    mallowsCoordDist α (Fin.rev a) (Fin.rev b) = mallowsCoordDist α a b := by
  rw [mallowsCoordDist_def, mallowsCoordDist_def, coordAbsDiff_revPerm]

@[simp]
theorem mallowsCoordDist_one {n : ℕ} (a b : Fin n) :
    mallowsCoordDist 1 a b = coordAbsDiff a b := by
  rw [mallowsCoordDist_def, Real.rpow_one]

/-- The $L_\alpha$ ranking distance
$d_\alpha(\pi, \sigma) = \sum_{i \in \mathrm{Fin}\, n} |\pi(i) - \sigma(i)|^\alpha$. -/
noncomputable def mallowsDist {n : ℕ} (α : ℝ) (π σ : Equiv.Perm (Fin n)) : ℝ :=
  ∑ i : Fin n, mallowsCoordDist α (π i) (σ i)

/-- Definitional unfolding of `mallowsDist`. -/
theorem mallowsDist_def {n : ℕ} (α : ℝ) (π σ : Equiv.Perm (Fin n)) :
    mallowsDist α π σ = ∑ i : Fin n, mallowsCoordDist α (π i) (σ i) :=
  rfl

@[simp]
theorem mallowsDist_nonneg {n : ℕ} (α : ℝ) (π σ : Equiv.Perm (Fin n)) :
    0 ≤ mallowsDist α π σ :=
  Finset.sum_nonneg fun i _ ↦ mallowsCoordDist_nonneg α (π i) (σ i)

@[simp, grind =]
theorem mallowsDist_self {n : ℕ} {α : ℝ} (hα : 0 < α) (π : Equiv.Perm (Fin n)) :
    mallowsDist α π π = 0 := by
  simp [mallowsDist_def, mallowsCoordDist_self hα]

/-- Symmetry of the $L_\alpha$ ranking distance: $d_\alpha(\pi, \sigma) = d_\alpha(\sigma, \pi)$. -/
theorem mallowsDist_comm {n : ℕ} (α : ℝ) (π σ : Equiv.Perm (Fin n)) :
    mallowsDist α π σ = mallowsDist α σ π :=
  Finset.sum_congr rfl fun i _ ↦ mallowsCoordDist_comm α (π i) (σ i)

@[simp]
theorem mallowsDist_mul_right {n : ℕ} (α : ℝ) (π σ τ : Equiv.Perm (Fin n)) :
    mallowsDist α (π * τ) (σ * τ) = mallowsDist α π σ := by
  simp only [mallowsDist_def, Equiv.Perm.mul_apply]
  exact Equiv.sum_comp τ fun j ↦ mallowsCoordDist α (π j) (σ j)

@[simp]
theorem mallowsDist_inv_one {n : ℕ} (α : ℝ) (π : Equiv.Perm (Fin n)) :
    mallowsDist α π⁻¹ 1 = mallowsDist α π 1 := by
  rw [← mallowsDist_mul_right α π⁻¹ 1 π, inv_mul_cancel, one_mul, mallowsDist_comm]

/-- Invariance of $d_\alpha(\pi, 1)$ under conjugation by order reversal `Fin.revPerm`. -/
@[simp]
theorem mallowsDist_conj_revPerm_one {n : ℕ} (α : ℝ) (π : Equiv.Perm (Fin n)) :
    mallowsDist α (Fin.revPerm * π * Fin.revPerm) 1 = mallowsDist α π 1 := by
  simp only [mallowsDist_def, Equiv.Perm.mul_apply, Equiv.Perm.one_apply, Fin.revPerm_apply]
  have hcongr : ∀ i : Fin n,
      mallowsCoordDist α (Fin.rev (π (Fin.rev i))) i =
        mallowsCoordDist α (π (Fin.rev i)) (Fin.rev i) := by
    intro i
    simpa [Fin.rev_rev] using mallowsCoordDist_revPerm α (π (Fin.rev i)) (Fin.rev i)
  rw [Finset.sum_congr rfl fun i _ ↦ hcongr i]
  exact Equiv.sum_comp Fin.revPerm fun j ↦ mallowsCoordDist α (π j) j

@[simp, grind =]
theorem mallowsDist_pos_iff {n : ℕ} {α : ℝ} (hα : 0 < α) (π σ : Equiv.Perm (Fin n)) :
    0 < mallowsDist α π σ ↔ π ≠ σ := by
  constructor
  · intro h hpi
    subst hpi
    simp [mallowsDist_self hα] at h
  · intro hne
    obtain ⟨i, hi⟩ := DFunLike.ne_iff.mp hne
    exact Finset.sum_pos' (fun j _ ↦ mallowsCoordDist_nonneg α (π j) (σ j))
      ⟨i, Finset.mem_univ i, (mallowsCoordDist_pos_iff hα (π i) (σ i)).mpr hi⟩

/-- For $\alpha > 0$ and distinct permutations $\pi \ne \sigma$, $d_\alpha(\pi, \sigma) > 0$. -/
theorem mallowsDist_pos_of_ne {n : ℕ} {α : ℝ} (hα : 0 < α) {π σ : Equiv.Perm (Fin n)}
    (hne : π ≠ σ) : 0 < mallowsDist α π σ :=
  (mallowsDist_pos_iff hα π σ).mpr hne

/-- Global upper bound $d_\alpha(\pi, \sigma) \le n^{\alpha + 1}$ for $\alpha \ge 0$. -/
theorem mallowsDist_le_rpow_add_one {n : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (π σ : Equiv.Perm (Fin n)) :
    mallowsDist α π σ ≤ (n : ℝ) ^ (α + 1) := by
  rcases eq_or_ne n 0 with rfl | hn
  · have hpos : 0 < α + 1 := by linarith
    simp [mallowsDist_def, Real.zero_rpow hpos.ne']
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    calc
      mallowsDist α π σ ≤ ∑ _i : Fin n, (n : ℝ) ^ α := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact Real.rpow_le_rpow (coordAbsDiff_nonneg (π i) (σ i))
          (coordAbsDiff_le_nat (π i) (σ i)) hα
      _ = (n : ℝ) * (n : ℝ) ^ α := by simp
      _ = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ α := by rw [Real.rpow_one]
      _ = (n : ℝ) ^ (α + 1) := by rw [← Real.rpow_add hn_pos, add_comm]

/-- For $n \ge 2$ and $\alpha > 0$, there exists a permutation at strictly positive $L_\alpha$
distance from any reference ranking $\sigma$. -/
theorem exists_mallowsDist_pos {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα : 0 < α)
    (σ : Equiv.Perm (Fin n)) : ∃ π : Equiv.Perm (Fin n), 0 < mallowsDist α π σ := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  refine ⟨Equiv.swap i₀ i₁ * σ, mallowsDist_pos_of_ne hα fun h ↦ ?_⟩
  have h1 : (Equiv.swap i₀ i₁ * σ) (σ⁻¹ i₀) = σ (σ⁻¹ i₀) := congrArg (· (σ⁻¹ i₀)) h
  have h2 : σ (σ⁻¹ i₀) = i₀ := σ.apply_symm_apply i₀
  rw [Equiv.Perm.mul_apply, h2, Equiv.swap_apply_left] at h1
  exact hi h1.symm

/-- Coordinate $\alpha$-derivative $|a - b|^\alpha \log |a - b|$ (with $0^\alpha \log 0 = 0$). -/
noncomputable def mallowsDerivCoordDist {n : ℕ} (α : ℝ) (a b : Fin n) : ℝ :=
  (coordAbsDiff a b) ^ α * Real.log (coordAbsDiff a b)

/-- Definitional unfolding of `mallowsDerivCoordDist`. -/
theorem mallowsDerivCoordDist_def {n : ℕ} (α : ℝ) (a b : Fin n) :
    mallowsDerivCoordDist α a b = (coordAbsDiff a b) ^ α * Real.log (coordAbsDiff a b) :=
  rfl

@[simp, grind =]
theorem mallowsDerivCoordDist_self {n : ℕ} (α : ℝ) (a : Fin n) :
    mallowsDerivCoordDist α a a = 0 := by
  simp [mallowsDerivCoordDist_def]

/-- When $|a - b| = 1$, the coordinate $\alpha$-derivative vanishes since $\log 1 = 0$. -/
theorem mallowsDerivCoordDist_eq_zero_of_absDiff_eq_one {n : ℕ} (α : ℝ) {a b : Fin n}
    (h : coordAbsDiff a b = 1) : mallowsDerivCoordDist α a b = 0 := by
  simp [mallowsDerivCoordDist_def, h]

/-- Symmetry of `mallowsDerivCoordDist` in `a` and `b`. -/
theorem mallowsDerivCoordDist_comm {n : ℕ} (α : ℝ) (a b : Fin n) :
    mallowsDerivCoordDist α a b = mallowsDerivCoordDist α b a := by
  rw [mallowsDerivCoordDist_def, mallowsDerivCoordDist_def, coordAbsDiff_comm]

@[simp]
theorem mallowsDerivCoordDist_nonneg {n : ℕ} (α : ℝ) (a b : Fin n) :
    0 ≤ mallowsDerivCoordDist α a b := by
  rcases coordAbsDiff_eq_zero_or_one_le a b with h0 | h1
  · simp [mallowsDerivCoordDist_def, h0]
  · exact mul_nonneg (Real.rpow_nonneg (coordAbsDiff_nonneg a b) α) (Real.log_nonneg h1)

@[simp, grind =]
theorem mallowsDerivCoordDist_revPerm {n : ℕ} (α : ℝ) (a b : Fin n) :
    mallowsDerivCoordDist α (Fin.rev a) (Fin.rev b) = mallowsDerivCoordDist α a b := by
  rw [mallowsDerivCoordDist_def, mallowsDerivCoordDist_def, coordAbsDiff_revPerm]

/-- Partial derivative $\dot{d}_\alpha(\pi, \sigma) =
\sum_{i \in \mathrm{Fin}\, n} |\pi(i) - \sigma(i)|^\alpha \log |\pi(i) - \sigma(i)|$
of the $L_\alpha$ ranking distance with respect to $\alpha$. -/
noncomputable def mallowsDerivDist {n : ℕ} (α : ℝ) (π σ : Equiv.Perm (Fin n)) : ℝ :=
  ∑ i : Fin n, mallowsDerivCoordDist α (π i) (σ i)

/-- Definitional unfolding of `mallowsDerivDist`. -/
theorem mallowsDerivDist_def {n : ℕ} (α : ℝ) (π σ : Equiv.Perm (Fin n)) :
    mallowsDerivDist α π σ = ∑ i : Fin n, mallowsDerivCoordDist α (π i) (σ i) :=
  rfl

@[simp, grind =]
theorem mallowsDerivDist_self {n : ℕ} (α : ℝ) (π : Equiv.Perm (Fin n)) :
    mallowsDerivDist α π π = 0 := by
  simp [mallowsDerivDist_def]

/-- Symmetry of $\dot{d}_\alpha(\pi, \sigma)$ in its two permutation arguments. -/
theorem mallowsDerivDist_comm {n : ℕ} (α : ℝ) (π σ : Equiv.Perm (Fin n)) :
    mallowsDerivDist α π σ = mallowsDerivDist α σ π :=
  Finset.sum_congr rfl fun i _ ↦ mallowsDerivCoordDist_comm α (π i) (σ i)

@[simp]
theorem mallowsDerivDist_nonneg {n : ℕ} (α : ℝ) (π σ : Equiv.Perm (Fin n)) :
    0 ≤ mallowsDerivDist α π σ :=
  Finset.sum_nonneg fun i _ ↦ mallowsDerivCoordDist_nonneg α (π i) (σ i)

@[simp]
theorem mallowsDerivDist_mul_right {n : ℕ} (α : ℝ) (π σ τ : Equiv.Perm (Fin n)) :
    mallowsDerivDist α (π * τ) (σ * τ) = mallowsDerivDist α π σ := by
  simp only [mallowsDerivDist_def, Equiv.Perm.mul_apply]
  exact Equiv.sum_comp τ fun j ↦ mallowsDerivCoordDist α (π j) (σ j)

/-- For $\alpha > 0$, the coordinate power $a \mapsto |u - v|^a$ has derivative
$|u - v|^\alpha \log |u - v|$ at $\alpha$ (including when $u = v$). -/
theorem hasDerivAt_mallowsCoordDist {n : ℕ} {α : ℝ} (hα : 0 < α) (a b : Fin n) :
    HasDerivAt (fun x ↦ mallowsCoordDist x a b) (mallowsDerivCoordDist α a b) α := by
  by_cases hab : a = b
  · subst hab
    rw [mallowsDerivCoordDist_self]
    refine (hasDerivAt_const α (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hα] with x hx
    exact mallowsCoordDist_self hx a
  · have hpos : 0 < coordAbsDiff a b := (coordAbsDiff_pos_iff a b).mpr hab
    simpa [mallowsCoordDist_def, mallowsDerivCoordDist_def] using
      (Real.hasStrictDerivAt_const_rpow hpos α).hasDerivAt

/-- For $\alpha > 0$, the $L_\alpha$ distance $a \mapsto d_a(\pi, \sigma)$ has derivative
$\dot{d}_\alpha(\pi, \sigma)$ at $\alpha$. -/
theorem hasDerivAt_mallowsDist {n : ℕ} {α : ℝ} (hα : 0 < α) (π σ : Equiv.Perm (Fin n)) :
    HasDerivAt (fun x ↦ mallowsDist x π σ) (mallowsDerivDist α π σ) α := by
  simpa [mallowsDist_def, mallowsDerivDist_def] using
    HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
      hasDerivAt_mallowsCoordDist hα (π i) (σ i)

/-! ### 2. Mallows Weights, Partition Function, Matrix Permanent, Measure, and Marginals -/

/-- Unnormalized Mallows weight $\exp(-\beta \, d_\alpha(\pi, \sigma))$. -/
noncomputable def mallowsWeight {n : ℕ} (α β : ℝ) (π σ : Equiv.Perm (Fin n)) : ℝ :=
  Real.exp (-β * mallowsDist α π σ)

/-- Definitional unfolding of `mallowsWeight`. -/
theorem mallowsWeight_def {n : ℕ} (α β : ℝ) (π σ : Equiv.Perm (Fin n)) :
    mallowsWeight α β π σ = Real.exp (-β * mallowsDist α π σ) :=
  rfl

@[simp]
theorem mallowsWeight_pos {n : ℕ} (α β : ℝ) (π σ : Equiv.Perm (Fin n)) :
    0 < mallowsWeight α β π σ :=
  Real.exp_pos _

/-- Nonnegativity of `mallowsWeight`. -/
theorem mallowsWeight_nonneg {n : ℕ} (α β : ℝ) (π σ : Equiv.Perm (Fin n)) :
    0 ≤ mallowsWeight α β π σ :=
  (mallowsWeight_pos α β π σ).le

/-- Symmetry of `mallowsWeight` in $\pi$ and $\sigma$. -/
theorem mallowsWeight_comm {n : ℕ} (α β : ℝ) (π σ : Equiv.Perm (Fin n)) :
    mallowsWeight α β π σ = mallowsWeight α β σ π := by
  rw [mallowsWeight_def, mallowsWeight_def, mallowsDist_comm]

@[simp]
theorem mallowsWeight_mul_right {n : ℕ} (α β : ℝ) (π σ τ : Equiv.Perm (Fin n)) :
    mallowsWeight α β (π * τ) (σ * τ) = mallowsWeight α β π σ := by
  rw [mallowsWeight_def, mallowsWeight_def, mallowsDist_mul_right]

@[simp]
theorem mallowsWeight_inv_one {n : ℕ} (α β : ℝ) (π : Equiv.Perm (Fin n)) :
    mallowsWeight α β π⁻¹ 1 = mallowsWeight α β π 1 := by
  rw [mallowsWeight_def, mallowsWeight_def, mallowsDist_inv_one]

@[simp]
theorem mallowsWeight_conj_revPerm_one {n : ℕ} (α β : ℝ) (π : Equiv.Perm (Fin n)) :
    mallowsWeight α β (Fin.revPerm * π * Fin.revPerm) 1 = mallowsWeight α β π 1 := by
  rw [mallowsWeight_def, mallowsWeight_def, mallowsDist_conj_revPerm_one]

/-- Partition function
$Z_n(\alpha, \beta) = \sum_{\pi \in S_n} \exp(-\beta \, d_\alpha(\pi, \sigma))$
of the $L_\alpha$-Mallows model centered at $\sigma$. -/
noncomputable def mallowsPartition (n : ℕ) (α β : ℝ) (σ : Equiv.Perm (Fin n)) : ℝ :=
  ∑ π : Equiv.Perm (Fin n), mallowsWeight α β π σ

/-- Definitional unfolding of `mallowsPartition`. -/
theorem mallowsPartition_def (n : ℕ) (α β : ℝ) (σ : Equiv.Perm (Fin n)) :
    mallowsPartition n α β σ = ∑ π : Equiv.Perm (Fin n), mallowsWeight α β π σ :=
  rfl

@[simp]
theorem mallowsPartition_pos (n : ℕ) (α β : ℝ) (σ : Equiv.Perm (Fin n)) :
    0 < mallowsPartition n α β σ :=
  Finset.sum_pos (fun π _ ↦ mallowsWeight_pos α β π σ) Finset.univ_nonempty

/-- The partition function `mallowsPartition n α β σ` is nonzero. -/
theorem mallowsPartition_ne_zero (n : ℕ) (α β : ℝ) (σ : Equiv.Perm (Fin n)) :
    mallowsPartition n α β σ ≠ 0 :=
  (mallowsPartition_pos n α β σ).ne'

/-- Invariance of the partition function with respect to the central ranking $\sigma$:
$Z_n(\alpha, \beta, \sigma') = Z_n(\alpha, \beta, \sigma)$ for all $\sigma, \sigma' \in S_n$. -/
theorem mallowsPartition_eq_of_perm (n : ℕ) (α β : ℝ) (σ σ' : Equiv.Perm (Fin n)) :
    mallowsPartition n α β σ' = mallowsPartition n α β σ := by
  rw [mallowsPartition_def, mallowsPartition_def]
  refine (Equiv.sum_comp (Equiv.mulRight (σ⁻¹ * σ'))
    fun π ↦ mallowsWeight α β π σ').symm.trans ?_
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  simp only [Equiv.coe_mulRight]
  have hσ : σ * (σ⁻¹ * σ') = σ' := by simp
  calc
    mallowsWeight α β (π * (σ⁻¹ * σ')) σ'
      = mallowsWeight α β (π * (σ⁻¹ * σ')) (σ * (σ⁻¹ * σ')) := by rw [hσ]
    _ = mallowsWeight α β π σ := mallowsWeight_mul_right α β π σ (σ⁻¹ * σ')

/-- Normalization of the partition function to the identity central ranking:
$Z_n(\alpha, \beta, \sigma) = Z_n(\alpha, \beta, 1)$. -/
theorem mallowsPartition_eq_one (n : ℕ) (α β : ℝ) (σ : Equiv.Perm (Fin n)) :
    mallowsPartition n α β σ = mallowsPartition n α β 1 :=
  mallowsPartition_eq_of_perm n α β 1 σ

/-- The $n \times n$ Mallows weight matrix $A_n[i, j] = \exp(-\beta |i - j|^\alpha)$. -/
noncomputable def mallowsMatrix (n : ℕ) (α β : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ Real.exp (-β * mallowsCoordDist α i j)

@[simp]
theorem mallowsMatrix_apply (n : ℕ) (α β : ℝ) (i j : Fin n) :
    mallowsMatrix n α β i j = Real.exp (-β * mallowsCoordDist α i j) :=
  rfl

/-- Every entry of `mallowsMatrix n α β` is strictly positive. -/
theorem mallowsMatrix_pos (n : ℕ) (α β : ℝ) (i j : Fin n) :
    0 < mallowsMatrix n α β i j :=
  Real.exp_pos _

@[simp]
theorem mallowsMatrix_transpose (n : ℕ) (α β : ℝ) :
    (mallowsMatrix n α β)ᵀ = mallowsMatrix n α β := by
  ext i j
  simp [mallowsCoordDist_comm]

/-- Product of entries of `mallowsMatrix` along a permutation $\pi$ equals `mallowsWeight`. -/
theorem prod_mallowsMatrix_eq_mallowsWeight (n : ℕ) (α β : ℝ) (π : Equiv.Perm (Fin n)) :
    (∏ i : Fin n, mallowsMatrix n α β (π i) i) = mallowsWeight α β π 1 := by
  simp only [mallowsMatrix_apply, ← Real.exp_sum, mallowsWeight_def, mallowsDist_def,
    Equiv.Perm.one_apply, Finset.mul_sum]

/-- The permanent of `mallowsMatrix n α β` equals the partition function
$Z_n(\alpha, \beta, 1)$. -/
theorem permanent_mallowsMatrix (n : ℕ) (α β : ℝ) :
    (mallowsMatrix n α β).permanent = mallowsPartition n α β 1 := by
  rw [Matrix.permanent, mallowsPartition_def]
  exact Finset.sum_congr rfl fun π _ ↦ prod_mallowsMatrix_eq_mallowsWeight n α β π

/-- Scoped discrete measurable space on `Equiv.Perm (Fin n)`. -/
scoped instance instMeasurableSpacePerm (n : ℕ) : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤

/-- Scoped discrete measurable-set structure on `Equiv.Perm (Fin n)`. -/
scoped instance instDiscreteMeasurableSpacePerm (n : ℕ) :
    DiscreteMeasurableSpace (Equiv.Perm (Fin n)) := ⟨fun _ ↦ trivial⟩

/-- Probability mass function of the $L_\alpha$-Mallows distribution with parameters
$(\alpha, \beta, \sigma)$ on `Equiv.Perm (Fin n)`. -/
noncomputable def mallowsPMF (n : ℕ) (α β : ℝ) (σ : Equiv.Perm (Fin n)) :
    PMF (Equiv.Perm (Fin n)) :=
  PMF.ofFintype
    (fun π ↦ ENNReal.ofReal (mallowsWeight α β π σ / mallowsPartition n α β σ))
    (by
      have hnn : ∀ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
          0 ≤ mallowsWeight α β π σ / mallowsPartition n α β σ :=
        fun π _ ↦ div_nonneg (mallowsWeight_nonneg α β π σ) (mallowsPartition_pos n α β σ).le
      rw [← ENNReal.ofReal_sum_of_nonneg hnn, ← Finset.sum_div, ← mallowsPartition_def,
        div_self (mallowsPartition_ne_zero n α β σ), ENNReal.ofReal_one])

@[simp]
theorem mallowsPMF_apply (n : ℕ) (α β : ℝ) (σ π : Equiv.Perm (Fin n)) :
    mallowsPMF n α β σ π =
      ENNReal.ofReal (mallowsWeight α β π σ / mallowsPartition n α β σ) :=
  rfl

/-- Real-valued probability mass `(mallowsPMF n α β σ π).toReal`. -/
theorem mallowsPMF_apply_toReal (n : ℕ) (α β : ℝ) (σ π : Equiv.Perm (Fin n)) :
    (mallowsPMF n α β σ π).toReal = mallowsWeight α β π σ / mallowsPartition n α β σ := by
  rw [mallowsPMF_apply, ENNReal.toReal_ofReal]
  exact div_nonneg (mallowsWeight_nonneg α β π σ) (mallowsPartition_pos n α β σ).le

/-- Strict positivity of `mallowsPMF n α β σ π`. -/
theorem mallowsPMF_pos (n : ℕ) (α β : ℝ) (σ π : Equiv.Perm (Fin n)) :
    0 < mallowsPMF n α β σ π := by
  rw [mallowsPMF_apply, ENNReal.ofReal_pos]
  exact div_pos (mallowsWeight_pos α β π σ) (mallowsPartition_pos n α β σ)

/-- Every permutation $\pi \in S_n$ has nonzero probability mass under `mallowsPMF`. -/
theorem mallowsPMF_ne_zero (n : ℕ) (α β : ℝ) (σ π : Equiv.Perm (Fin n)) :
    mallowsPMF n α β σ π ≠ 0 :=
  (mallowsPMF_pos n α β σ π).ne'

@[simp]
theorem support_mallowsPMF (n : ℕ) (α β : ℝ) (σ : Equiv.Perm (Fin n)) :
    (mallowsPMF n α β σ).support = Set.univ := by
  ext π
  simp

/-- Probability measure on `Equiv.Perm (Fin n)` associated with `mallowsPMF n α β σ`. -/
noncomputable def mallowsMeasure (n : ℕ) (α β : ℝ) (σ : Equiv.Perm (Fin n)) :
    Measure (Equiv.Perm (Fin n)) :=
  (mallowsPMF n α β σ).toMeasure

/-- Definitional unfolding of `mallowsMeasure`. -/
theorem mallowsMeasure_def (n : ℕ) (α β : ℝ) (σ : Equiv.Perm (Fin n)) :
    mallowsMeasure n α β σ = (mallowsPMF n α β σ).toMeasure :=
  rfl

/-- `mallowsMeasure n α β σ` is a probability measure on `Equiv.Perm (Fin n)`. -/
scoped instance instIsProbabilityMeasureMallowsMeasure
    (n : ℕ) (α β : ℝ) (σ : Equiv.Perm (Fin n)) :
    IsProbabilityMeasure (mallowsMeasure n α β σ) :=
  PMF.toMeasure.isProbabilityMeasure _

@[simp]
theorem mallowsMeasure_singleton (n : ℕ) (α β : ℝ) (σ π : Equiv.Perm (Fin n)) :
    mallowsMeasure n α β σ {π} = mallowsPMF n α β σ π :=
  PMF.toMeasure_apply_singleton _ π (MeasurableSet.singleton π)

@[simp]
theorem mallowsMeasure_real_singleton (n : ℕ) (α β : ℝ) (σ π : Equiv.Perm (Fin n)) :
    (mallowsMeasure n α β σ).real {π} = mallowsWeight α β π σ / mallowsPartition n α β σ := by
  rw [measureReal_def, mallowsMeasure_singleton, mallowsPMF_apply_toReal]

/-- Expectation of a Banach-space-valued observable under `mallowsMeasure n α β σ`. -/
theorem integral_mallowsMeasure_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (n : ℕ) (α β : ℝ) (σ : Equiv.Perm (Fin n))
    (g : Equiv.Perm (Fin n) → E) :
    ∫ π, g π ∂mallowsMeasure n α β σ =
      ∑ π : Equiv.Perm (Fin n),
        (mallowsWeight α β π σ / mallowsPartition n α β σ) • g π := by
  rw [mallowsMeasure_def, PMF.integral_eq_sum]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [mallowsPMF_apply_toReal]

/-- Expectation of a real-valued function $g : S_n \to \mathbb{R}$ under
`mallowsMeasure n α β σ`. -/
theorem integral_mallowsMeasure (n : ℕ) (α β : ℝ) (σ : Equiv.Perm (Fin n))
    (g : Equiv.Perm (Fin n) → ℝ) :
    ∫ π, g π ∂mallowsMeasure n α β σ =
      ∑ π : Equiv.Perm (Fin n),
        (mallowsWeight α β π σ / mallowsPartition n α β σ) * g π := by
  simpa only [smul_eq_mul] using integral_mallowsMeasure_smul n α β σ g

/-- Right-equivariance of Bochner integrals under `mallowsMeasure`: shifting $\sigma$ to $1$
via $\pi \mapsto \pi \sigma$. -/
theorem integral_mallowsMeasure_eq_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (n : ℕ) (α β : ℝ) (σ : Equiv.Perm (Fin n))
    (g : Equiv.Perm (Fin n) → E) :
    ∫ π, g (π * σ⁻¹) ∂mallowsMeasure n α β σ =
      ∫ π, g π ∂mallowsMeasure n α β 1 := by
  rw [integral_mallowsMeasure_smul, integral_mallowsMeasure_smul,
    mallowsPartition_eq_one n α β σ]
  refine (Equiv.sum_comp (Equiv.mulRight σ) fun π ↦
    (mallowsWeight α β π σ / mallowsPartition n α β 1) • g (π * σ⁻¹)).symm.trans ?_
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  simp only [Equiv.coe_mulRight, mul_inv_cancel_right]
  have hw : mallowsWeight α β (π * σ) σ = mallowsWeight α β π 1 := by
    conv_lhs => rw [← one_mul σ]
    exact mallowsWeight_mul_right α β π 1 σ
  rw [hw]

/-- Invariance of $\mathbb{E}_{\alpha, \beta, \sigma}[d_{\tilde{\alpha}}(\Pi, \sigma)]$ with
respect to the central ranking $\sigma$. -/
theorem integral_mallowsDist_eq_one (n : ℕ) (α' α β : ℝ) (σ : Equiv.Perm (Fin n)) :
    ∫ π, mallowsDist α' π σ ∂mallowsMeasure n α β σ =
      ∫ π, mallowsDist α' π 1 ∂mallowsMeasure n α β 1 := by
  have h := integral_mallowsMeasure_eq_one n α β σ (fun π ↦ mallowsDist α' π 1)
  simpa only [← mallowsDist_mul_right α' _ 1 σ, inv_mul_cancel_right, one_mul] using h

/-- Invariance of $\mathbb{E}_{\alpha, \beta, \sigma}[\dot{d}_{\tilde{\alpha}}(\Pi, \sigma)]$ with
respect to the central ranking $\sigma$. -/
theorem integral_mallowsDerivDist_eq_one (n : ℕ) (α' α β : ℝ) (σ : Equiv.Perm (Fin n)) :
    ∫ π, mallowsDerivDist α' π σ ∂mallowsMeasure n α β σ =
      ∫ π, mallowsDerivDist α' π 1 ∂mallowsMeasure n α β 1 := by
  have h := integral_mallowsMeasure_eq_one n α β σ (fun π ↦ mallowsDerivDist α' π 1)
  simpa only [← mallowsDerivDist_mul_right α' _ 1 σ, inv_mul_cancel_right, one_mul] using h

/-- Partial derivative of `mallowsWeight α b π σ` with respect to dispersion $\beta$. -/
theorem hasDerivAt_mallowsWeight_beta {n : ℕ} (α β : ℝ) (π σ : Equiv.Perm (Fin n)) :
    HasDerivAt (fun b ↦ mallowsWeight α b π σ)
      (-mallowsDist α π σ * mallowsWeight α β π σ) β := by
  have hlin : HasDerivAt (fun b ↦ -b * mallowsDist α π σ) (-1 * mallowsDist α π σ) β :=
    (hasDerivAt_id β).neg.mul_const (mallowsDist α π σ)
  simpa [mallowsWeight_def, mul_comm] using hlin.exp

/-- Partial derivative of `mallowsWeight a β π σ` with respect to metric exponent $\alpha > 0$. -/
theorem hasDerivAt_mallowsWeight_alpha {n : ℕ} {α : ℝ} (hα : 0 < α) (β : ℝ)
    (π σ : Equiv.Perm (Fin n)) :
    HasDerivAt (fun a ↦ mallowsWeight a β π σ)
      (-β * mallowsDerivDist α π σ * mallowsWeight α β π σ) α := by
  have hmul : HasDerivAt (fun a ↦ -β * mallowsDist a π σ) (-β * mallowsDerivDist α π σ) α :=
    (hasDerivAt_mallowsDist hα π σ).const_mul (-β)
  simpa [mallowsWeight_def, mul_comm, mul_assoc] using hmul.exp

/-- Partial derivative of the partition function $Z_n(\alpha, \beta)$ with respect to $\beta$. -/
theorem hasDerivAt_mallowsPartition_beta (n : ℕ) (α β : ℝ) (σ : Equiv.Perm (Fin n)) :
    HasDerivAt (fun b ↦ mallowsPartition n α b σ)
      (-∑ π : Equiv.Perm (Fin n), mallowsDist α π σ * mallowsWeight α β π σ) β := by
  have hsum := HasDerivAt.fun_sum fun π (_ : π ∈ Finset.univ) ↦
    hasDerivAt_mallowsWeight_beta α β π σ
  simpa [mallowsPartition_def, Finset.sum_neg_distrib] using hsum

/-- Partial derivative of the partition function $Z_n(\alpha, \beta)$ with respect to
$\alpha > 0$. -/
theorem hasDerivAt_mallowsPartition_alpha (n : ℕ) {α : ℝ} (hα : 0 < α) (β : ℝ)
    (σ : Equiv.Perm (Fin n)) :
    HasDerivAt (fun a ↦ mallowsPartition n a β σ)
      (-β * ∑ π : Equiv.Perm (Fin n), mallowsDerivDist α π σ * mallowsWeight α β π σ) α := by
  have hsum := HasDerivAt.fun_sum fun π (_ : π ∈ Finset.univ) ↦
    hasDerivAt_mallowsWeight_alpha hα β π σ
  simpa [mallowsPartition_def, Finset.mul_sum, mul_assoc] using hsum

/-- Score identity for the dispersion parameter $\beta$:
$\frac{\partial}{\partial \beta} \log Z_n(\alpha, \beta) =
-\mathbb{E}_{\alpha, \beta, \sigma}[d_\alpha(\Pi, \sigma)]$. -/
theorem hasDerivAt_log_mallowsPartition_beta (n : ℕ) (α β : ℝ) (σ : Equiv.Perm (Fin n)) :
    HasDerivAt (fun b ↦ Real.log (mallowsPartition n α b σ))
      (-∫ π, mallowsDist α π σ ∂mallowsMeasure n α β σ) β := by
  have hderiv :
      (-∑ π : Equiv.Perm (Fin n), mallowsDist α π σ * mallowsWeight α β π σ) /
        mallowsPartition n α β σ =
      -∫ π, mallowsDist α π σ ∂mallowsMeasure n α β σ := by
    rw [integral_mallowsMeasure, neg_div]
    congr 1
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun π _ ↦ by ring
  rw [← hderiv]
  exact (hasDerivAt_mallowsPartition_beta n α β σ).log (mallowsPartition_ne_zero n α β σ)

/-- Score identity for the metric exponent $\alpha > 0$:
$\frac{\partial}{\partial \alpha} \log Z_n(\alpha, \beta) =
-\beta \, \mathbb{E}_{\alpha, \beta, \sigma}[\dot{d}_\alpha(\Pi, \sigma)]$. -/
theorem hasDerivAt_log_mallowsPartition_alpha (n : ℕ) {α : ℝ} (hα : 0 < α) (β : ℝ)
    (σ : Equiv.Perm (Fin n)) :
    HasDerivAt (fun a ↦ Real.log (mallowsPartition n a β σ))
      (-β * ∫ π, mallowsDerivDist α π σ ∂mallowsMeasure n α β σ) α := by
  have hderiv :
      (-β * ∑ π : Equiv.Perm (Fin n), mallowsDerivDist α π σ * mallowsWeight α β π σ) /
        mallowsPartition n α β σ =
      -β * ∫ π, mallowsDerivDist α π σ ∂mallowsMeasure n α β σ := by
    rw [integral_mallowsMeasure, mul_div_assoc]
    congr 1
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun π _ ↦ by ring
  rw [← hderiv]
  exact (hasDerivAt_mallowsPartition_alpha n hα β σ).log (mallowsPartition_ne_zero n α β σ)

/-- Marginal probability $P_n(i, j) = \mathbb{P}_{\alpha, \beta, \mathrm{id}}(\pi(i) = j)$ that item
`i` is mapped to position `j` under the identity-centered $L_\alpha$-Mallows distribution. -/
noncomputable def mallowsMarginal (n : ℕ) (α β : ℝ) (i j : Fin n) : ℝ :=
  ∑ π : Equiv.Perm (Fin n),
    if π i = j then mallowsWeight α β π 1 / mallowsPartition n α β 1 else 0

/-- Definitional unfolding of `mallowsMarginal`. -/
theorem mallowsMarginal_def (n : ℕ) (α β : ℝ) (i j : Fin n) :
    mallowsMarginal n α β i j =
      ∑ π : Equiv.Perm (Fin n),
        if π i = j then mallowsWeight α β π 1 / mallowsPartition n α β 1 else 0 :=
  rfl

/-- Strict positivity of `mallowsMarginal` for every pair `(i, j) : Fin n × Fin n`. -/
theorem mallowsMarginal_pos (n : ℕ) (α β : ℝ) (i j : Fin n) :
    0 < mallowsMarginal n α β i j := by
  rw [mallowsMarginal_def]
  refine Finset.sum_pos' (fun π _ ↦ ?_) ⟨Equiv.swap i j, Finset.mem_univ _, ?_⟩
  · split_ifs
    · exact div_nonneg (mallowsWeight_nonneg α β π 1) (mallowsPartition_pos n α β 1).le
    · exact le_rfl
  · simp only [Equiv.swap_apply_left, ↓reduceIte]
    exact div_pos (mallowsWeight_pos α β _ 1) (mallowsPartition_pos n α β 1)

/-- Nonnegativity of `mallowsMarginal`. -/
theorem mallowsMarginal_nonneg (n : ℕ) (α β : ℝ) (i j : Fin n) :
    0 ≤ mallowsMarginal n α β i j :=
  (mallowsMarginal_pos n α β i j).le

/-- Marginal probability `mallowsMarginal` expressed via `(mallowsMeasure n α β 1).real`. -/
theorem mallowsMarginal_eq_measureReal (n : ℕ) (α β : ℝ) (i j : Fin n) :
    mallowsMarginal n α β i j = (mallowsMeasure n α β 1).real {π | π i = j} := by
  have hofReal : ENNReal.ofReal (mallowsMarginal n α β i j) =
      (mallowsPMF n α β 1).toOuterMeasure {π | π i = j} := by
    have hnn : ∀ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
        0 ≤ if π i = j then mallowsWeight α β π 1 / mallowsPartition n α β 1 else 0 := fun π _ ↦ by
      split_ifs
      · exact div_nonneg (mallowsWeight_nonneg α β π 1) (mallowsPartition_pos n α β 1).le
      · exact le_rfl
    rw [mallowsMarginal_def, PMF.toOuterMeasure_apply_fintype, ENNReal.ofReal_sum_of_nonneg hnn]
    exact Finset.sum_congr rfl fun π _ ↦ by by_cases hpi : π i = j <;> simp [Set.indicator, hpi]
  have htoReal : mallowsMarginal n α β i j =
      ((mallowsPMF n α β 1).toOuterMeasure {π | π i = j}).toReal := by
    rw [← hofReal, ENNReal.toReal_ofReal (mallowsMarginal_nonneg n α β i j)]
  rw [htoReal, measureReal_def, mallowsMeasure_def,
    PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (MeasurableSet.of_discrete)]

private def revConjInvEquiv (n : ℕ) : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) where
  toFun π := Fin.revPerm * π⁻¹ * Fin.revPerm
  invFun π := Fin.revPerm * π⁻¹ * Fin.revPerm
  left_inv π := by ext i; simp
  right_inv π := by ext i; simp

private lemma revConjInvEquiv_apply (n : ℕ) (π : Equiv.Perm (Fin n)) :
    revConjInvEquiv n π = Fin.revPerm * π⁻¹ * Fin.revPerm :=
  rfl

/-- Marginal symmetry of the identity-centered $L_\alpha$-Mallows model:
$P_n(i, j) = P_n(\mathrm{rev}\, j, \mathrm{rev}\, i)$ for all $i, j \in \mathrm{Fin}\, n$. -/
theorem mallowsMarginal_symm (n : ℕ) (α β : ℝ) (i j : Fin n) :
    mallowsMarginal n α β i j = mallowsMarginal n α β (Fin.rev j) (Fin.rev i) := by
  rw [mallowsMarginal_def, mallowsMarginal_def]
  rw [← Equiv.sum_comp (revConjInvEquiv n) fun π ↦
    if π (Fin.rev j) = Fin.rev i then
      mallowsWeight α β π 1 / mallowsPartition n α β 1
    else 0]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  have hev : (revConjInvEquiv n π) (Fin.rev j) = Fin.rev i ↔ π i = j := by
    simp only [revConjInvEquiv, Equiv.coe_fn_mk, Equiv.Perm.mul_apply, Fin.revPerm_apply,
      Fin.rev_rev, Fin.rev_inj]
    exact ⟨fun h ↦ by rw [← h, Equiv.Perm.inv_def, π.apply_symm_apply],
      fun h ↦ by rw [← h, Equiv.Perm.inv_def, π.symm_apply_apply]⟩
  have hw : mallowsWeight α β (revConjInvEquiv n π) 1 = mallowsWeight α β π 1 := by
    rw [revConjInvEquiv_apply, mallowsWeight_conj_revPerm_one, mallowsWeight_inv_one]
  exact ite_congr (propext hev.symm)
    (fun _ ↦ congrArg (· / mallowsPartition n α β 1) hw.symm) (fun _ ↦ rfl)

/-- Boundary and positivity benchmark on `Fin 3` for the $\alpha$-derivative coordinate term
`mallowsDerivCoordDist`: zero at differences `0` and `1`, and strictly positive at
difference `2`. -/
theorem mallowsDerivCoordDist_benchmark_fin3 (α : ℝ) :
    mallowsDerivCoordDist α (0 : Fin 3) 0 = 0 ∧
      mallowsDerivCoordDist α (0 : Fin 3) 1 = 0 ∧
      0 < mallowsDerivCoordDist α (0 : Fin 3) 2 := by
  refine ⟨mallowsDerivCoordDist_self α 0,
    mallowsDerivCoordDist_eq_zero_of_absDiff_eq_one α (by simp [coordAbsDiff_def]), ?_⟩
  rw [mallowsDerivCoordDist_def]
  have hdiff : coordAbsDiff (0 : Fin 3) 2 = 2 := by simp [coordAbsDiff_def]
  rw [hdiff]
  exact mul_pos (Real.rpow_pos_of_pos zero_lt_two α) (Real.log_pos one_lt_two)

end Papers.arxiv_2507_08108

end
