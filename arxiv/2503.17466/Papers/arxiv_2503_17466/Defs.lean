/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: André Pedroso Kowacs, Alexandre Kirilov,
   "Global hypoellipticity and solvability with loss of derivatives on the torus",
   arXiv:2503.17466, https://arxiv.org/abs/2503.17466, DOI:
   https://doi.org/10.1016/j.jfa.2025.111231. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Distribution.Periodic.Hypoelliptic
public import PaperLib.Analysis.PDE.TorusElliptic.Embedding
public import Mathlib.Basic.ENNReal.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Module.ZLattice.Summable

/-!
# Core Definitions for Global Hypoellipticity and Solvability with Loss of Derivatives

This module establishes the foundational definitions and basic API for Fourier multiplier operators
on the $n$-dimensional torus $\mathbb{T}^n = (\mathbb{R} / 2\pi\mathbb{Z})^n$, built on the
canonical carriers `TorusDistribution` (`PaperLib.Analysis.PeriodicDistribution`) and
`TorusElliptic.TorusSobolev` (`PaperLib.Analysis.TorusElliptic.Embedding`).

## Main declarations

* `Papers.arxiv_2503_17466.l1Norm`, `Papers.arxiv_2503_17466.l2NormSq`,
  `Papers.arxiv_2503_17466.l1Norm_rpow_le_one_add_l2NormSq`: discrete $\ell^1$ and squared
  $\ell^2$ norms on $\mathbb{Z}^n$ and the comparison bound between $|\xi|$ and
  $(1+\|\xi\|^2)^{1/2}$.
* `Papers.arxiv_2503_17466.TorusDist`, `Papers.arxiv_2503_17466.MemSobolev`,
  `Papers.arxiv_2503_17466.toTorusDist`: bridge between `TorusElliptic.TorusSobolev n k` and
  `TorusDistribution (Fin n) (2 * Real.pi)`.
* `Papers.arxiv_2503_17466.IsSymbolOfOrder`, `Papers.arxiv_2503_17466.HasIntrinsicOrder`,
  `Papers.arxiv_2503_17466.IsEllipticSymbol`: symbol classes $S^m(\mathbb{Z}^n)$, intrinsic
  order $S^{[m]}(\mathbb{Z}^n)$, and ellipticity.
* `Papers.arxiv_2503_17466.fourierMultiplier`,
  `Papers.arxiv_2503_17466.fourierMultiplierSmooth`,
  `Papers.arxiv_2503_17466.transposeSymbol`, `Papers.arxiv_2503_17466.besselPotential`:
  Fourier multipliers on $\mathscr{D}'(\mathbb{T}^n)$ and $C^\infty(\mathbb{T}^n)$, formal
  transpose duality, and Bessel potentials $\Lambda^s$.
* `Papers.arxiv_2503_17466.partialDerivOp`, `Papers.arxiv_2503_17466.laplacianOp`,
  `Papers.arxiv_2503_17466.heatOp`, `Papers.arxiv_2503_17466.vectorFieldOp`,
  `Papers.arxiv_2503_17466.waveOp`: canonical differential operators on
  $\mathscr{D}'(\mathbb{T}^n)$ and their symbols.
* `Papers.arxiv_2503_17466.IsGH`, `Papers.arxiv_2503_17466.indGH`,
  `Papers.arxiv_2503_17466.InTransposeKerAnnihilator`, `Papers.arxiv_2503_17466.IsGS`,
  `Papers.arxiv_2503_17466.indGS`, `Papers.arxiv_2503_17466.sobolevRange`: global
  hypoellipticity and solvability with loss of $r$ derivatives, their indices, and Sobolev ranges.

## Source correspondence

* `main_v2.tex` (`arXiv:2503.17466`):
  * Section 2 (lines 207–275): norms, Sobolev spaces $H^k(\mathbb{T}^n)$, symbols
    $S^m(\mathbb{Z}^n)$, Definition 2.1 (intrinsic order $S^{[m]}(\mathbb{Z}^n)$),
    Definition 2.2 (GH-$r$ and $\mathrm{ind}_{GH}$), Bessel potentials $\Lambda^s$ (line 605).
  * Section 3 (lines 634–642, 927–933): Definition 3.1 (`def_GS`, GS-$r$ and
    $\mathrm{ind}_{GS}$), transpose annihilator $(\ker {}^t p(D) \cap C^\infty)^0$, and
    Sobolev range in $H^k(\mathbb{T}^n)$.

## Formalization Notes

None in definitions; see `README.md#formalization-notes` for downstream statement discrepancies.
-/

public section

open Complex Filter Function PaperLib Set
open scoped ENNReal Real Topology

noncomputable section

namespace Papers.arxiv_2503_17466

local instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### 1. Discrete Frequency Norms on $\mathbb{Z}^n$ -/

/-- Discrete $\ell^1$ norm $|\xi| = \sum_{j=1}^n |\xi_j|$ on $\mathbb{Z}^n$. -/
def l1Norm {n : ℕ} (ξ : Fin n → ℤ) : ℝ :=
  ∑ j : Fin n, |(ξ j : ℝ)|

theorem l1Norm_def {n : ℕ} (ξ : Fin n → ℤ) :
    l1Norm ξ = ∑ j : Fin n, |(ξ j : ℝ)| := by rfl

/-- Squared Euclidean norm $\|\xi\|^2 = \sum_{j=1}^n \xi_j^2$ on $\mathbb{Z}^n$. -/
def l2NormSq {n : ℕ} (ξ : Fin n → ℤ) : ℝ :=
  ∑ j : Fin n, (ξ j : ℝ) ^ 2

theorem l2NormSq_def {n : ℕ} (ξ : Fin n → ℤ) :
    l2NormSq ξ = ∑ j : Fin n, (ξ j : ℝ) ^ 2 := by rfl

@[simp]
theorem l1Norm_zero {n : ℕ} : l1Norm (0 : Fin n → ℤ) = 0 := by
  simp [l1Norm_def]

@[simp]
theorem l2NormSq_zero {n : ℕ} : l2NormSq (0 : Fin n → ℤ) = 0 := by
  simp [l2NormSq_def]

@[simp]
theorem l1Norm_neg {n : ℕ} (ξ : Fin n → ℤ) : l1Norm (-ξ) = l1Norm ξ := by
  simp [l1Norm_def]

@[simp]
theorem l2NormSq_neg {n : ℕ} (ξ : Fin n → ℤ) : l2NormSq (-ξ) = l2NormSq ξ := by
  simp [l2NormSq_def]

theorem l1Norm_nonneg {n : ℕ} (ξ : Fin n → ℤ) : 0 ≤ l1Norm ξ := by
  rw [l1Norm_def]
  exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

theorem l2NormSq_nonneg {n : ℕ} (ξ : Fin n → ℤ) : 0 ≤ l2NormSq ξ := by
  rw [l2NormSq_def]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem one_add_l2NormSq_pos {n : ℕ} (ξ : Fin n → ℤ) : 0 < 1 + l2NormSq ξ := by
  linarith [l2NormSq_nonneg ξ]

theorem one_le_one_add_l2NormSq {n : ℕ} (ξ : Fin n → ℤ) : 1 ≤ 1 + l2NormSq ξ := by
  linarith [l2NormSq_nonneg ξ]

theorem one_le_l1Norm_of_ne_zero {n : ℕ} {ξ : Fin n → ℤ} (hξ : ξ ≠ 0) : 1 ≤ l1Norm ξ := by
  have hex : ∃ j : Fin n, ξ j ≠ 0 := by
    by_contra h
    push Not at h
    exact hξ (funext h)
  obtain ⟨j, hj⟩ := hex
  have h1 : (1 : ℝ) ≤ |(ξ j : ℝ)| := by
    have hnat : (1 : ℤ) ≤ |ξ j| := Int.one_le_abs hj
    exact_mod_cast hnat
  calc
    (1 : ℝ) ≤ |(ξ j : ℝ)| := h1
    _ ≤ ∑ i : Fin n, |(ξ i : ℝ)| :=
      Finset.single_le_sum (fun i _ ↦ abs_nonneg (ξ i : ℝ)) (Finset.mem_univ j)
    _ = l1Norm ξ := by rw [l1Norm_def]

theorem l1Norm_pos_of_ne_zero {n : ℕ} {ξ : Fin n → ℤ} (hξ : ξ ≠ 0) : 0 < l1Norm ξ :=
  lt_of_lt_of_le zero_lt_one (one_le_l1Norm_of_ne_zero hξ)

theorem l2NormSq_le_l1Norm_sq {n : ℕ} (ξ : Fin n → ℤ) : l2NormSq ξ ≤ (l1Norm ξ) ^ 2 := by
  rw [l2NormSq_def, l1Norm_def]
  have h : ∑ j : Fin n, |(ξ j : ℝ)| ^ 2 ≤ (∑ j : Fin n, |(ξ j : ℝ)|) ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg fun j _ ↦ abs_nonneg _
  simpa only [sq_abs] using h

theorem l1Norm_sq_le_card_mul_l2NormSq {n : ℕ} (ξ : Fin n → ℤ) :
    (l1Norm ξ) ^ 2 ≤ (n : ℝ) * l2NormSq ξ := by
  rw [l1Norm_def, l2NormSq_def]
  have h := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
    (f := fun _ : Fin n ↦ (1 : ℝ)) (g := fun j : Fin n ↦ |(ξ j : ℝ)|)
  simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, sq_abs] using h

theorem one_add_l2NormSq_le_mul_l1Norm_sq {n : ℕ} {ξ : Fin n → ℤ} (hξ : ξ ≠ 0) :
    1 + l2NormSq ξ ≤ (1 + (n : ℝ)) * (l1Norm ξ) ^ 2 := by
  have h1 : (1 : ℝ) ≤ (l1Norm ξ) ^ 2 := by nlinarith [one_le_l1Norm_of_ne_zero hξ]
  have h2 : l2NormSq ξ ≤ (l1Norm ξ) ^ 2 := l2NormSq_le_l1Norm_sq ξ
  have hn : (1 : ℝ) ≤ (n : ℝ) := by
    have hnpos : 0 < n := by
      by_contra h0
      have hn0 : n = 0 := by omega
      subst hn0
      exact hξ (Subsingleton.elim ξ 0)
    exact_mod_cast hnpos
  nlinarith

theorem l1Norm_sq_le_mul_one_add_l2NormSq {n : ℕ} (ξ : Fin n → ℤ) :
    (l1Norm ξ) ^ 2 ≤ (1 + (n : ℝ)) * (1 + l2NormSq ξ) := by
  have h := l1Norm_sq_le_card_mul_l2NormSq ξ
  have h2 : 0 ≤ l2NormSq ξ := l2NormSq_nonneg ξ
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  nlinarith

/-- Key weight comparison inequality from Section 2/3 (`\eqref{good-bound}`):
for every $\xi \in \mathbb{Z}^n \setminus \{0\}$ and $\tau \in \mathbb{R}$,
$|\xi|^{-2\tau} \le (1 + n)^{|\tau|} (1 + \|\xi\|^2)^{-\tau}$. -/
theorem l1Norm_rpow_le_one_add_l2NormSq {n : ℕ} {ξ : Fin n → ℤ} (hξ : ξ ≠ 0) (τ : ℝ) :
    (l1Norm ξ) ^ (-(2 * τ)) ≤ (1 + (n : ℝ)) ^ |τ| * (1 + l2NormSq ξ) ^ (-τ) := by
  have hpos1 : 0 < l1Norm ξ := l1Norm_pos_of_ne_zero hξ
  have hpos2 : 0 < 1 + l2NormSq ξ := one_add_l2NormSq_pos ξ
  have hposn : 0 < 1 + (n : ℝ) := by positivity
  have hsq : (l1Norm ξ) ^ (-(2 * τ)) = ((l1Norm ξ) ^ 2) ^ (-τ) := by
    rw [← Real.rpow_natCast (l1Norm ξ) 2, ← Real.rpow_mul hpos1.le]
    congr 1; ring
  rw [hsq]
  rcases le_or_gt 0 τ with hτ | hτ
  · rw [abs_of_nonneg hτ]
    have hle : 1 + l2NormSq ξ ≤ (1 + (n : ℝ)) * (l1Norm ξ) ^ 2 :=
      one_add_l2NormSq_le_mul_l1Norm_sq hξ
    have hpow : (1 + l2NormSq ξ) ^ τ ≤ ((1 + (n : ℝ)) * (l1Norm ξ) ^ 2) ^ τ :=
      Real.rpow_le_rpow hpos2.le hle hτ
    rw [Real.mul_rpow hposn.le (sq_nonneg _)] at hpow
    rw [Real.rpow_neg (sq_nonneg _), Real.rpow_neg hpos2.le]
    have hA : 0 < ((l1Norm ξ) ^ 2) ^ τ := Real.rpow_pos_of_pos (sq_pos_of_pos hpos1) τ
    have hB : 0 < (1 + l2NormSq ξ) ^ τ := Real.rpow_pos_of_pos hpos2 τ
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hA hB]
    linarith
  · rw [abs_of_neg hτ]
    have hle : (l1Norm ξ) ^ 2 ≤ (1 + (n : ℝ)) * (1 + l2NormSq ξ) :=
      l1Norm_sq_le_mul_one_add_l2NormSq ξ
    have hpow : ((l1Norm ξ) ^ 2) ^ (-τ) ≤ ((1 + (n : ℝ)) * (1 + l2NormSq ξ)) ^ (-τ) :=
      Real.rpow_le_rpow (sq_nonneg _) hle (by linarith)
    rw [Real.mul_rpow hposn.le hpos2.le] at hpow
    exact hpow

/-- Companion comparison inequality:
$(1 + \|\xi\|^2)^{-\tau} \le (1 + n)^{|\tau|} |\xi|^{-2\tau}$ for $\xi \neq 0$. -/
theorem one_add_l2NormSq_rpow_le_l1Norm {n : ℕ} {ξ : Fin n → ℤ} (hξ : ξ ≠ 0) (τ : ℝ) :
    (1 + l2NormSq ξ) ^ (-τ) ≤ (1 + (n : ℝ)) ^ |τ| * (l1Norm ξ) ^ (-(2 * τ)) := by
  have h := l1Norm_rpow_le_one_add_l2NormSq hξ (-τ)
  simp only [mul_neg, neg_neg, abs_neg] at h
  have hpos1 : 0 < (l1Norm ξ) ^ (2 * τ) := Real.rpow_pos_of_pos (l1Norm_pos_of_ne_zero hξ) _
  have hpos2 : 0 < (1 + l2NormSq ξ) ^ τ := Real.rpow_pos_of_pos (one_add_l2NormSq_pos ξ) _
  rw [Real.rpow_neg (one_add_l2NormSq_pos ξ).le, Real.rpow_neg (l1Norm_pos_of_ne_zero hξ).le]
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hpos2 hpos1]
  linarith

theorem pi_norm_le_l1Norm {n : ℕ} (ξ : Fin n → ℤ) : ‖ξ‖ ≤ l1Norm ξ := by
  refine (pi_norm_le_iff_of_nonneg (l1Norm_nonneg ξ)).2 fun j ↦ ?_
  calc
    ‖ξ j‖ = |(ξ j : ℝ)| := by simp [Int.norm_eq_abs]
    _ ≤ l1Norm ξ := by
      rw [l1Norm_def]
      exact Finset.single_le_sum (fun i _ ↦ abs_nonneg (ξ i : ℝ)) (Finset.mem_univ j)

theorem l2NormSq_le_card_mul_pi_norm_sq {n : ℕ} (ξ : Fin n → ℤ) :
    l2NormSq ξ ≤ (n : ℝ) * ‖ξ‖ ^ 2 := by
  rw [l2NormSq_def]
  calc
    ∑ j : Fin n, (ξ j : ℝ) ^ 2 ≤ ∑ _j : Fin n, ‖ξ‖ ^ 2 := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have h : |(ξ j : ℝ)| ≤ ‖ξ‖ := by
        simpa [Int.norm_eq_abs] using norm_le_pi_norm ξ j
      nlinarith [sq_abs (ξ j : ℝ), abs_nonneg (ξ j : ℝ)]
    _ = (n : ℝ) * ‖ξ‖ ^ 2 := by simp

theorem one_add_l2NormSq_le_mul_one_add_pi_norm_sq {n : ℕ} (ξ : Fin n → ℤ) :
    1 + l2NormSq ξ ≤ (1 + (n : ℝ)) * (1 + ‖ξ‖) ^ 2 := by
  have h := l2NormSq_le_card_mul_pi_norm_sq ξ
  have hnorm : 0 ≤ ‖ξ‖ := norm_nonneg ξ
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  nlinarith

theorem one_add_pi_norm_le_mul_sqrt_one_add_l2NormSq {n : ℕ} (ξ : Fin n → ℤ) :
    (1 + ‖ξ‖) ^ 2 ≤ 4 * (1 + (n : ℝ)) * (1 + l2NormSq ξ) := by
  have h1 : ‖ξ‖ ^ 2 ≤ (l1Norm ξ) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg ξ) (pi_norm_le_l1Norm ξ) 2
  have h2 : (l1Norm ξ) ^ 2 ≤ (1 + (n : ℝ)) * (1 + l2NormSq ξ) :=
    l1Norm_sq_le_mul_one_add_l2NormSq ξ
  have h3 : (1 + ‖ξ‖) ^ 2 ≤ 2 * (1 + ‖ξ‖ ^ 2) := by nlinarith [sq_nonneg (1 - ‖ξ‖)]
  have h4 : 0 ≤ l2NormSq ξ := l2NormSq_nonneg ξ
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  nlinarith

theorem periodicBox_freqSq_two_pi {n : ℕ} (ξ : Fin n → ℤ) :
    PeriodicBox.freqSq (fun _ : Fin n ↦ 2 * Real.pi) ξ = l2NormSq ξ := by
  rw [PeriodicBox.freqSq_def, l2NormSq_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [PeriodicBox.freq_of_pos Real.two_pi_pos]
  have hpi : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
  field_simp [hpi]

/-! ### 2. Torus Distributions and Sobolev Spaces $H^k(\mathbb{T}^n)$ -/

/-- Periodic distributions $\mathscr{D}'(\mathbb{T}^n)$ on the $2\pi$-periodic $n$-torus. -/
abbrev TorusDist (n : ℕ) := TorusDistribution (Fin n) (2 * Real.pi)

/-- Smooth periodic functions $C^\infty(\mathbb{T}^n)$ on the $2\pi$-periodic $n$-torus. -/
abbrev SmoothTorus (n : ℕ) := SmoothTorusFun (Fin n) (2 * Real.pi)

/-- Membership of a periodic distribution $u \in \mathscr{D}'(\mathbb{T}^n)$ in the Sobolev space
$H^k(\mathbb{T}^n)$, i.e.
$\sum_{\xi \in \mathbb{Z}^n} (1 + \|\xi\|^2)^k |\widehat{u}(\xi)|^2 < \infty$. -/
def MemSobolev {n : ℕ} (k : ℝ) (u : TorusDist n) : Prop :=
  Summable fun ξ : Fin n → ℤ ↦ (1 + l2NormSq ξ) ^ k * ‖u.fourierCoeff ξ‖ ^ 2

theorem memSobolev_def {n : ℕ} (k : ℝ) (u : TorusDist n) :
    MemSobolev k u =
      Summable fun ξ : Fin n → ℤ ↦ (1 + l2NormSq ξ) ^ k * ‖u.fourierCoeff ξ‖ ^ 2 := by rfl

@[simp]
theorem memSobolev_iff {n : ℕ} (k : ℝ) (u : TorusDist n) :
    MemSobolev k u ↔
      Summable fun ξ : Fin n → ℤ ↦ (1 + l2NormSq ξ) ^ k * ‖u.fourierCoeff ξ‖ ^ 2 := by rfl

theorem memSobolev_zero {n : ℕ} (k : ℝ) : MemSobolev k (0 : TorusDist n) := by
  rw [memSobolev_iff]
  simp only [TorusDistribution.fourierCoeff_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero]
  exact summable_zero

theorem memSobolev_of_le {n : ℕ} {k₁ k₂ : ℝ} (h : k₁ ≤ k₂) {u : TorusDist n}
    (hu : MemSobolev k₂ u) : MemSobolev k₁ u := by
  rw [memSobolev_iff] at hu ⊢
  refine hu.of_nonneg_of_le
    (fun ξ ↦ mul_nonneg (Real.rpow_nonneg (one_add_l2NormSq_pos ξ).le _) (sq_nonneg _)) fun ξ ↦ ?_
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (one_le_one_add_l2NormSq ξ) h) (sq_nonneg _)

theorem memSobolev_ofSmooth {n : ℕ} (k : ℝ) (φ : SmoothTorus n) :
    MemSobolev k (TorusDistribution.ofSmooth φ) := by
  rw [memSobolev_iff]
  let N : ℕ := max 0 (Int.toNat ⌈k⌉ + n + 1)
  obtain ⟨C, hC, hbd⟩ :=
    SmoothTorusFun.exists_bound_one_add_norm_pow_mul_norm_fourierCoeff
      (d := Fin n) (T := 2 * Real.pi) N
  have hsum : Summable fun ξ : Fin n → ℤ ↦ (1 + ‖ξ‖) ^ (-((n + 1 : ℕ) : ℝ)) := by
    have h := TauCeti.summable_pi_int_inv_one_add_norm_pow (d := Fin n)
    refine h.congr fun ξ ↦ ?_
    rw [Fintype.card_fin, Real.rpow_neg (by linarith [norm_nonneg ξ]), Real.rpow_natCast]
  have hC1 : 0 ≤ (1 + (n : ℝ)) ^ |k| * (C * SmoothTorusFun.seminorm N φ) ^ 2 := by positivity
  refine (hsum.mul_left
    ((1 + (n : ℝ)) ^ |k| * (C * SmoothTorusFun.seminorm N φ) ^ 2)).of_nonneg_of_le
    (fun ξ ↦ mul_nonneg (Real.rpow_nonneg (one_add_l2NormSq_pos ξ).le _) (sq_nonneg _))
    fun ξ ↦ ?_
  rw [TorusDistribution.fourierCoeff_ofSmooth]
  have h1 : 1 ≤ 1 + ‖ξ‖ := by linarith [norm_nonneg ξ]
  have hpow : (1 + ‖ξ‖) ^ N * ‖φ.fourierCoeff ξ‖ ≤ C * SmoothTorusFun.seminorm N φ := hbd φ ξ
  have hcoeff : ‖φ.fourierCoeff ξ‖ ^ 2 ≤
      (C * SmoothTorusFun.seminorm N φ) ^ 2 * (1 + ‖ξ‖) ^ (-(2 * (N : ℝ))) := by
    have hsq : ((1 + ‖ξ‖) ^ N * ‖φ.fourierCoeff ξ‖) ^ 2 ≤ (C * SmoothTorusFun.seminorm N φ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hpow 2
    rw [mul_pow, ← pow_mul] at hsq
    rw [Real.rpow_neg (by linarith)]
    have h2N : (2 * (N : ℝ)) = ((2 * N : ℕ) : ℝ) := by push_cast; ring
    rw [h2N, Real.rpow_natCast, ← div_eq_mul_inv,
      le_div_iff₀ (pow_pos (by linarith : (0 : ℝ) < 1 + ‖ξ‖) (2 * N))]
    simpa [mul_comm] using hsq
  have hwt : (1 + l2NormSq ξ) ^ k ≤ (1 + (n : ℝ)) ^ |k| * (1 + ‖ξ‖) ^ (2 * max k 0) := by
    rcases le_or_gt 0 k with hk | hk
    · rw [abs_of_nonneg hk, max_eq_left hk]
      have hle := one_add_l2NormSq_le_mul_one_add_pi_norm_sq ξ
      have hp := Real.rpow_le_rpow (one_add_l2NormSq_pos ξ).le hle hk
      rw [Real.mul_rpow (by positivity) (sq_nonneg _), ← Real.rpow_natCast (1 + ‖ξ‖) 2,
        ← Real.rpow_mul (by linarith)] at hp
      simpa [mul_comm] using hp
    · rw [abs_of_neg hk, max_eq_right hk.le, mul_zero, Real.rpow_zero, mul_one]
      have hle1 : (1 + l2NormSq ξ) ^ k ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (one_le_one_add_l2NormSq ξ) hk.le
      have hge1 : (1 : ℝ) ≤ (1 + (n : ℝ)) ^ (-k) :=
        Real.one_le_rpow (by linarith) (by linarith)
      exact hle1.trans hge1
  have hexp : 2 * max k 0 + (-(2 * (N : ℝ))) ≤ -((n + 1 : ℕ) : ℝ) := by
    have hN : (Int.toNat ⌈k⌉ + n + 1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_right 0 _
    have hkceil : max k 0 ≤ (Int.toNat ⌈k⌉ : ℝ) := by
      rcases le_or_gt k 0 with hk0 | hk0
      · rw [max_eq_right hk0]; positivity
      · rw [max_eq_left hk0.le]
        have h1' : k ≤ (⌈k⌉ : ℝ) := Int.le_ceil k
        have h2 : (0 : ℤ) ≤ ⌈k⌉ := by exact_mod_cast (hk0.le.trans h1')
        have h3 : (Int.toNat ⌈k⌉ : ℤ) = ⌈k⌉ := Int.toNat_of_nonneg h2
        linarith [show (Int.toNat ⌈k⌉ : ℝ) = (⌈k⌉ : ℝ) from by exact_mod_cast h3]
    push_cast at hN ⊢
    linarith
  calc
    (1 + l2NormSq ξ) ^ k * ‖φ.fourierCoeff ξ‖ ^ 2
        ≤ ((1 + (n : ℝ)) ^ |k| * (1 + ‖ξ‖) ^ (2 * max k 0)) *
          ((C * SmoothTorusFun.seminorm N φ) ^ 2 * (1 + ‖ξ‖) ^ (-(2 * (N : ℝ)))) :=
          mul_le_mul hwt hcoeff (sq_nonneg _) (by positivity)
    _ = ((1 + (n : ℝ)) ^ |k| * (C * SmoothTorusFun.seminorm N φ) ^ 2) *
          ((1 + ‖ξ‖) ^ (2 * max k 0) * (1 + ‖ξ‖) ^ (-(2 * (N : ℝ)))) := by ring
    _ = ((1 + (n : ℝ)) ^ |k| * (C * SmoothTorusFun.seminorm N φ) ^ 2) *
          (1 + ‖ξ‖) ^ (2 * max k 0 + (-(2 * (N : ℝ)))) := by
          rw [← Real.rpow_add (by linarith)]
    _ ≤ ((1 + (n : ℝ)) ^ |k| * (C * SmoothTorusFun.seminorm N φ) ^ 2) *
          (1 + ‖ξ‖) ^ (-((n + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1 hexp) hC1

private lemma poly_bound_of_torusSobolev {n : ℕ} {k : ℝ} (u : TorusElliptic.TorusSobolev n k) :
    ∃ (M : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ ξ : Fin n → ℤ, ‖u.coeff ξ‖ ≤ C * (1 + ‖ξ‖) ^ M := by
  let M : ℕ := Int.toNat ⌈max (-k) 0⌉
  let L : Fin n → ℝ := fun _ ↦ 2 * Real.pi
  have hvol : 0 < Real.sqrt (PeriodicBox.boxVol L) :=
    Real.sqrt_pos.2 (PeriodicBox.boxVol_pos L)
  refine ⟨M, (‖u‖ / Real.sqrt (PeriodicBox.boxVol L)) * (1 + (n : ℝ)) ^ ((M : ℝ) / 2),
    by positivity, fun ξ ↦ ?_⟩
  have hbd := PeriodicBox.norm_coeff_le u ξ
  rw [PeriodicBox.normWeight_def, PeriodicBox.sobolevWeight_def, periodicBox_freqSq_two_pi] at hbd
  have hpos : 0 < (1 + l2NormSq ξ) ^ (k / 2) :=
    Real.rpow_pos_of_pos (one_add_l2NormSq_pos ξ) _
  have hstep : (1 + l2NormSq ξ) ^ (k / 2) * ‖u.coeff ξ‖ ≤
      ‖u‖ / Real.sqrt (PeriodicBox.boxVol L) := by
    rw [le_div_iff₀' hvol]
    simpa only [L, mul_assoc] using hbd
  have hcoeff : ‖u.coeff ξ‖ ≤
      (‖u‖ / Real.sqrt (PeriodicBox.boxVol L)) * (1 + l2NormSq ξ) ^ (-k / 2) := by
    rw [neg_div, Real.rpow_neg (one_add_l2NormSq_pos ξ).le, ← div_eq_mul_inv,
      le_div_iff₀ hpos, mul_comm]
    exact hstep
  have hM : -k ≤ (M : ℝ) := by
    have h1 : max (-k) 0 ≤ (⌈max (-k) 0⌉ : ℝ) := Int.le_ceil _
    have h2 : (0 : ℤ) ≤ ⌈max (-k) 0⌉ := by exact_mod_cast ((le_max_right (-k) 0).trans h1)
    have h3 : (M : ℝ) = (⌈max (-k) 0⌉ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg h2
    linarith [le_max_left (-k) 0]
  have hwt : (1 + l2NormSq ξ) ^ (-k / 2) ≤ (1 + (n : ℝ)) ^ ((M : ℝ) / 2) * (1 + ‖ξ‖) ^ M := by
    have h1 : (1 + l2NormSq ξ) ^ (-k / 2) ≤ (1 + l2NormSq ξ) ^ ((M : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le (one_le_one_add_l2NormSq ξ) (by linarith)
    have h2 : (1 + l2NormSq ξ) ^ ((M : ℝ) / 2) ≤
        ((1 + (n : ℝ)) * (1 + ‖ξ‖) ^ 2) ^ ((M : ℝ) / 2) :=
      Real.rpow_le_rpow (one_add_l2NormSq_pos ξ).le
        (one_add_l2NormSq_le_mul_one_add_pi_norm_sq ξ) (by positivity)
    rw [Real.mul_rpow (by positivity) (sq_nonneg _), ← Real.rpow_natCast (1 + ‖ξ‖) 2,
      ← Real.rpow_mul (by linarith [norm_nonneg ξ])] at h2
    have hpow : ((2 : ℕ) : ℝ) * ((M : ℝ) / 2) = (M : ℝ) := by push_cast; ring
    rw [hpow, Real.rpow_natCast] at h2
    exact h1.trans h2
  calc
    ‖u.coeff ξ‖ ≤ (‖u‖ / Real.sqrt (PeriodicBox.boxVol L)) * (1 + l2NormSq ξ) ^ (-k / 2) := hcoeff
    _ ≤ (‖u‖ / Real.sqrt (PeriodicBox.boxVol L)) *
        ((1 + (n : ℝ)) ^ ((M : ℝ) / 2) * (1 + ‖ξ‖) ^ M) :=
        mul_le_mul_of_nonneg_left hwt (by positivity)
    _ = (‖u‖ / Real.sqrt (PeriodicBox.boxVol L)) * (1 + (n : ℝ)) ^ ((M : ℝ) / 2) *
        (1 + ‖ξ‖) ^ M := by ring

/-- Canonical embedding of the Hilbert Sobolev space `TorusElliptic.TorusSobolev n k` into
periodic distributions `TorusDist n`. -/
def toTorusDist {n : ℕ} {k : ℝ} : TorusElliptic.TorusSobolev n k →ₗ[ℂ] TorusDist n where
  toFun u := TorusDistribution.ofFourierCoeffs u.coeff (poly_bound_of_torusSobolev u)
  map_add' u v := TorusDistribution.ext_fourierCoeff fun ξ ↦ by
    simp [TorusDistribution.fourierCoeff_ofFourierCoeffs, TorusDistribution.fourierCoeff_add]
  map_smul' c u := TorusDistribution.ext_fourierCoeff fun ξ ↦ by
    simp [TorusDistribution.fourierCoeff_ofFourierCoeffs, TorusDistribution.fourierCoeff_smul]

@[simp]
theorem fourierCoeff_toTorusDist {n : ℕ} {k : ℝ} (u : TorusElliptic.TorusSobolev n k)
    (ξ : Fin n → ℤ) : (toTorusDist u).fourierCoeff ξ = u.coeff ξ := by
  exact TorusDistribution.fourierCoeff_ofFourierCoeffs u.coeff (poly_bound_of_torusSobolev u) ξ

theorem toTorusDist_injective {n : ℕ} {k : ℝ} :
    Function.Injective (toTorusDist (n := n) (k := k)) := fun u v h ↦ by
  ext ξ
  have h' := congrArg (fun w : TorusDist n ↦ w.fourierCoeff ξ) h
  simpa only [fourierCoeff_toTorusDist] using h'

/-- Exact equivalence between `MemSobolev k u` and membership in the range of the canonical
embedding `toTorusDist : TorusElliptic.TorusSobolev n k →ₗ[ℂ] TorusDist n`. -/
theorem memSobolev_iff_mem_range_toTorusDist {n : ℕ} {k : ℝ} (u : TorusDist n) :
    MemSobolev k u ↔ u ∈ Set.range (toTorusDist (n := n) (k := k)) := by
  let L : Fin n → ℝ := fun _ ↦ 2 * Real.pi
  constructor
  · intro hu
    rw [memSobolev_iff] at hu
    have hmem : Memℓp (fun ξ ↦ PeriodicBox.normWeight L k ξ • u.fourierCoeff ξ) 2 := by
      rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
      have hsum := hu.mul_left (PeriodicBox.boxVol L)
      convert hsum using 1
      ext ξ
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_smul, Real.norm_eq_abs,
        abs_of_pos (PeriodicBox.normWeight_pos L k ξ), mul_pow, PeriodicBox.normWeight_sq,
        mul_assoc]
      rw [show PeriodicBox.freqSq L ξ = l2NormSq ξ from periodicBox_freqSq_two_pi ξ]
    refine ⟨⟨u.fourierCoeff, hmem⟩, TorusDistribution.ext_fourierCoeff fun ξ ↦ ?_⟩
    simp
  · rintro ⟨v, rfl⟩
    rw [memSobolev_iff]
    have hsum := (PeriodicBox.hasSum_norm_sq v).summable
    have hvol : 0 < PeriodicBox.boxVol L := PeriodicBox.boxVol_pos L
    have hdiv := hsum.mul_left (PeriodicBox.boxVol L)⁻¹
    convert hdiv using 1
    ext ξ
    simp only [fourierCoeff_toTorusDist, periodicBox_freqSq_two_pi, ← mul_assoc]
    rw [inv_mul_cancel₀ hvol.ne', one_mul]

/-- Construct an element of `TorusElliptic.TorusSobolev n k` from a distribution satisfying
`MemSobolev k u`. -/
def ofMemSobolev {n : ℕ} {k : ℝ} (u : TorusDist n) (hu : MemSobolev k u) :
    TorusElliptic.TorusSobolev n k :=
  ((memSobolev_iff_mem_range_toTorusDist u).1 hu).choose

@[simp]
theorem toTorusDist_ofMemSobolev {n : ℕ} {k : ℝ} (u : TorusDist n) (hu : MemSobolev k u) :
    toTorusDist (ofMemSobolev u hu) = u := by
  exact ((memSobolev_iff_mem_range_toTorusDist u).1 hu).choose_spec

@[simp]
theorem coeff_ofMemSobolev {n : ℕ} {k : ℝ} (u : TorusDist n) (hu : MemSobolev k u)
    (ξ : Fin n → ℤ) : (ofMemSobolev u hu).coeff ξ = u.fourierCoeff ξ := by
  rw [← fourierCoeff_toTorusDist, toTorusDist_ofMemSobolev]

/-! ### 3. Symbol Classes $S^m(\mathbb{Z}^n)$, Intrinsic Order $S^{[m]}(\mathbb{Z}^n)$,
and Ellipticity -/

/-- A function $p : \mathbb{Z}^n \to \mathbb{C}$ is a symbol of order $m \in \mathbb{R}$
($p \in S^m(\mathbb{Z}^n)$) if $|p(\xi)| \le C (1 + \|\xi\|^2)^{m/2}$ for some $C > 0$. -/
def IsSymbolOfOrder {n : ℕ} (p : (Fin n → ℤ) → ℂ) (m : ℝ) : Prop :=
  ∃ C > (0 : ℝ), ∀ ξ : Fin n → ℤ, ‖p ξ‖ ≤ C * (1 + l2NormSq ξ) ^ (m / 2)

theorem isSymbolOfOrder_def {n : ℕ} (p : (Fin n → ℤ) → ℂ) (m : ℝ) :
    IsSymbolOfOrder p m =
      (∃ C > (0 : ℝ), ∀ ξ : Fin n → ℤ, ‖p ξ‖ ≤ C * (1 + l2NormSq ξ) ^ (m / 2)) := by rfl

@[simp]
theorem isSymbolOfOrder_iff {n : ℕ} (p : (Fin n → ℤ) → ℂ) (m : ℝ) :
    IsSymbolOfOrder p m ↔
      ∃ C > (0 : ℝ), ∀ ξ : Fin n → ℤ, ‖p ξ‖ ≤ C * (1 + l2NormSq ξ) ^ (m / 2) := by rfl

theorem IsSymbolOfOrder.mono {n : ℕ} {p : (Fin n → ℤ) → ℂ} {m₁ m₂ : ℝ} (h : m₁ ≤ m₂)
    (hp : IsSymbolOfOrder p m₁) : IsSymbolOfOrder p m₂ := by
  obtain ⟨C, hC, hbd⟩ := hp
  refine ⟨C, hC, fun ξ ↦ (hbd ξ).trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (one_le_one_add_l2NormSq ξ) (by linarith)) hC.le

/-- Definition 2.1: A symbol $p : \mathbb{Z}^n \to \mathbb{C}$ has finite intrinsic order
$m \in \mathbb{R}$ ($p \in S^{[m]}(\mathbb{Z}^n)$) if
$m = \inf \{ m' \in \mathbb{R} : p \in S^{m'}(\mathbb{Z}^n) \}$. -/
def HasIntrinsicOrder {n : ℕ} (p : (Fin n → ℤ) → ℂ) (m : ℝ) : Prop :=
  IsGLB {m' : ℝ | IsSymbolOfOrder p m'} m

theorem hasIntrinsicOrder_def {n : ℕ} (p : (Fin n → ℤ) → ℂ) (m : ℝ) :
    HasIntrinsicOrder p m = IsGLB {m' : ℝ | IsSymbolOfOrder p m'} m := by rfl

theorem HasIntrinsicOrder.exists_order {n : ℕ} {p : (Fin n → ℤ) → ℂ} {m : ℝ}
    (hp : HasIntrinsicOrder p m) : ∃ m' : ℝ, IsSymbolOfOrder p m' := by
  by_contra h
  push Not at h
  have hemp : {m' : ℝ | IsSymbolOfOrder p m'} = ∅ := Set.eq_empty_iff_forall_notMem.2 h
  have hglb : IsGLB (∅ : Set ℝ) m := hemp ▸ hp
  have hle : m + 1 ≤ m := hglb.2 (by simp [lowerBounds])
  linarith

theorem HasIntrinsicOrder.isSymbolOfOrder_of_lt {n : ℕ} {p : (Fin n → ℤ) → ℂ} {m m' : ℝ}
    (hp : HasIntrinsicOrder p m) (hlt : m < m') : IsSymbolOfOrder p m' := by
  by_contra hnot
  have hlb : m' ∈ lowerBounds {x : ℝ | IsSymbolOfOrder p x} := by
    intro x hx
    by_contra hlt'
    push Not at hlt'
    exact hnot (hx.mono hlt'.le)
  exact absurd (hp.2 hlb) (not_le.2 hlt)

theorem hasIntrinsicOrder_of_isSymbolOfOrder_and_lower {n : ℕ} {p : (Fin n → ℤ) → ℂ} {m : ℝ}
    (hup : IsSymbolOfOrder p m)
    (hlo : ∀ m' < m, ¬ IsSymbolOfOrder p m') : HasIntrinsicOrder p m := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ hx hup⟩
  by_contra hlt
  push Not at hlt
  exact hlo x hlt hx

/-- A symbol $p \in S^{[m]}(\mathbb{Z}^n)$ is elliptic (of order $m$) if it has order $m$ and
satisfies $|p(\xi)| \ge c (1 + \|\xi\|^2)^{m/2}$ outside a bounded set of frequencies. -/
def IsEllipticSymbol {n : ℕ} (p : (Fin n → ℤ) → ℂ) (m : ℝ) : Prop :=
  IsSymbolOfOrder p m ∧ ∃ (c : ℝ) (R : ℝ), 0 < c ∧
    ∀ ξ : Fin n → ℤ, R ≤ l1Norm ξ → c * (1 + l2NormSq ξ) ^ (m / 2) ≤ ‖p ξ‖

theorem isEllipticSymbol_def {n : ℕ} (p : (Fin n → ℤ) → ℂ) (m : ℝ) :
    IsEllipticSymbol p m = (IsSymbolOfOrder p m ∧ ∃ (c : ℝ) (R : ℝ), 0 < c ∧
      ∀ ξ : Fin n → ℤ, R ≤ l1Norm ξ → c * (1 + l2NormSq ξ) ^ (m / 2) ≤ ‖p ξ‖) := by rfl

/-! ### 4. Fourier Multiplier Operators, Formal Transpose, and Bessel Potentials -/

/-- Formal transpose symbol ${}^t p(\xi) = p(-\xi)$. -/
def transposeSymbol {n : ℕ} (p : (Fin n → ℤ) → ℂ) : (Fin n → ℤ) → ℂ :=
  fun ξ ↦ p (-ξ)

@[simp]
theorem transposeSymbol_apply {n : ℕ} (p : (Fin n → ℤ) → ℂ) (ξ : Fin n → ℤ) :
    transposeSymbol p ξ = p (-ξ) := by rfl

theorem isSymbolOfOrder_transpose {n : ℕ} {p : (Fin n → ℤ) → ℂ} {m : ℝ}
    (hp : IsSymbolOfOrder p m) : IsSymbolOfOrder (transposeSymbol p) m := by
  obtain ⟨C, hC, hbd⟩ := hp
  exact ⟨C, hC, fun ξ ↦ by simpa [transposeSymbol, l2NormSq_neg] using hbd (-ξ)⟩

theorem exists_order_transpose {n : ℕ} {p : (Fin n → ℤ) → ℂ}
    (hp : ∃ m : ℝ, IsSymbolOfOrder p m) : ∃ m : ℝ, IsSymbolOfOrder (transposeSymbol p) m :=
  let ⟨m, hm⟩ := hp; ⟨m, isSymbolOfOrder_transpose hm⟩

private lemma poly_bound_of_symbol {n : ℕ} {p : (Fin n → ℤ) → ℂ}
    (hp : ∃ m : ℝ, IsSymbolOfOrder p m) :
    ∃ (M : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ ξ : Fin n → ℤ, ‖p ξ‖ ≤ C * (1 + ‖ξ‖) ^ M := by
  obtain ⟨m, C, hC, hbd⟩ := hp
  let M : ℕ := Int.toNat ⌈max m 0⌉
  have hmM : m ≤ (M : ℝ) := by
    have h1 : max m 0 ≤ (⌈max m 0⌉ : ℝ) := Int.le_ceil _
    have h2 : (0 : ℤ) ≤ ⌈max m 0⌉ := by exact_mod_cast ((le_max_right m 0).trans h1)
    have h3 : (M : ℝ) = (⌈max m 0⌉ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg h2
    linarith [le_max_left m 0]
  refine ⟨M, C * (1 + (n : ℝ)) ^ ((M : ℝ) / 2), by positivity, fun ξ ↦ ?_⟩
  have h1 := hbd ξ
  have h2 : (1 + l2NormSq ξ) ^ (m / 2) ≤ (1 + l2NormSq ξ) ^ ((M : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le (one_le_one_add_l2NormSq ξ) (by linarith)
  have h3 : (1 + l2NormSq ξ) ^ ((M : ℝ) / 2) ≤
      ((1 + (n : ℝ)) * (1 + ‖ξ‖) ^ 2) ^ ((M : ℝ) / 2) :=
    Real.rpow_le_rpow (one_add_l2NormSq_pos ξ).le
      (one_add_l2NormSq_le_mul_one_add_pi_norm_sq ξ) (by positivity)
  rw [Real.mul_rpow (by positivity) (sq_nonneg _), ← Real.rpow_natCast (1 + ‖ξ‖) 2,
    ← Real.rpow_mul (by linarith [norm_nonneg ξ])] at h3
  have hpow : ((2 : ℕ) : ℝ) * ((M : ℝ) / 2) = (M : ℝ) := by push_cast; ring
  rw [hpow, Real.rpow_natCast] at h3
  calc
    ‖p ξ‖ ≤ C * (1 + l2NormSq ξ) ^ (m / 2) := h1
    _ ≤ C * ((1 + (n : ℝ)) ^ ((M : ℝ) / 2) * (1 + ‖ξ‖) ^ M) :=
        mul_le_mul_of_nonneg_left (h2.trans h3) hC.le
    _ = C * (1 + (n : ℝ)) ^ ((M : ℝ) / 2) * (1 + ‖ξ‖) ^ M := by ring

private lemma poly_bound_mul_dist {n : ℕ} {p : (Fin n → ℤ) → ℂ}
    (hp : ∃ m : ℝ, IsSymbolOfOrder p m) (u : TorusDist n) :
    ∃ (K : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ ξ : Fin n → ℤ, ‖p ξ * u.fourierCoeff ξ‖ ≤ C * (1 + ‖ξ‖) ^ K := by
  obtain ⟨M₁, C₁, hC₁, hp_bd⟩ := poly_bound_of_symbol hp
  obtain ⟨M₂, C₂, hC₂, hu_bd⟩ := TorusDistribution.exists_norm_fourierCoeff_le_poly u
  refine ⟨M₁ + M₂, C₁ * C₂, mul_nonneg hC₁ hC₂, fun ξ ↦ ?_⟩
  rw [norm_mul, pow_add]
  calc
    ‖p ξ‖ * ‖u.fourierCoeff ξ‖ ≤ (C₁ * (1 + ‖ξ‖) ^ M₁) * (C₂ * (1 + ‖ξ‖) ^ M₂) :=
      mul_le_mul (hp_bd ξ) (hu_bd ξ) (norm_nonneg _) (by positivity)
    _ = C₁ * C₂ * ((1 + ‖ξ‖) ^ M₁ * (1 + ‖ξ‖) ^ M₂) := by ring

/-- Fourier multiplier operator $p(D) : \mathscr{D}'(\mathbb{T}^n) \to \mathscr{D}'(\mathbb{T}^n)$
associated to a symbol $p$ of some finite order $m \in \mathbb{R}$, satisfying
$\widehat{p(D) u}(\xi) = p(\xi) \widehat{u}(\xi)$. -/
def fourierMultiplier {n : ℕ} (p : (Fin n → ℤ) → ℂ)
    (hp : ∃ m : ℝ, IsSymbolOfOrder p m) : TorusDist n →ₗ[ℂ] TorusDist n where
  toFun u := TorusDistribution.ofFourierCoeffs (fun ξ ↦ p ξ * u.fourierCoeff ξ)
    (poly_bound_mul_dist hp u)
  map_add' u v := TorusDistribution.ext_fourierCoeff fun ξ ↦ by
    simp [TorusDistribution.fourierCoeff_ofFourierCoeffs, TorusDistribution.fourierCoeff_add,
      mul_add]
  map_smul' c u := TorusDistribution.ext_fourierCoeff fun ξ ↦ by
    simp [TorusDistribution.fourierCoeff_ofFourierCoeffs, TorusDistribution.fourierCoeff_smul,
      mul_left_comm]

@[simp]
theorem fourierCoeff_fourierMultiplier {n : ℕ} (p : (Fin n → ℤ) → ℂ)
    (hp : ∃ m : ℝ, IsSymbolOfOrder p m) (u : TorusDist n) (ξ : Fin n → ℤ) :
    (fourierMultiplier p hp u).fourierCoeff ξ = p ξ * u.fourierCoeff ξ := by
  exact TorusDistribution.fourierCoeff_ofFourierCoeffs
    (fun ξ ↦ p ξ * u.fourierCoeff ξ) (poly_bound_mul_dist hp u) ξ

theorem fourierMultiplier_comm {n : ℕ} (p q : (Fin n → ℤ) → ℂ)
    (hp : ∃ m : ℝ, IsSymbolOfOrder p m) (hq : ∃ m : ℝ, IsSymbolOfOrder q m)
    (u : TorusDist n) :
    fourierMultiplier p hp (fourierMultiplier q hq u) =
      fourierMultiplier q hq (fourierMultiplier p hp u) :=
  TorusDistribution.ext_fourierCoeff fun ξ ↦ by
    simp only [fourierCoeff_fourierMultiplier]; ring

private lemma rapidDecay_mul_smooth {n : ℕ} {p : (Fin n → ℤ) → ℂ}
    (hp : ∃ m : ℝ, IsSymbolOfOrder p m) (φ : SmoothTorus n) :
    ∀ k : ℕ, ∃ C : ℝ, ∀ ξ : Fin n → ℤ, ‖ξ‖ ^ k * ‖p ξ * φ.fourierCoeff ξ‖ ≤ C := by
  obtain ⟨M, C₁, hC₁, hp_bd⟩ := poly_bound_of_symbol hp
  intro k
  obtain ⟨C₂, hC₂, hφ_bd⟩ :=
    SmoothTorusFun.exists_bound_one_add_norm_pow_mul_norm_fourierCoeff
      (d := Fin n) (T := 2 * Real.pi) (k + M)
  refine ⟨C₁ * (C₂ * SmoothTorusFun.seminorm (k + M) φ), fun ξ ↦ ?_⟩
  rw [norm_mul]
  have hle : ‖ξ‖ ^ k ≤ (1 + ‖ξ‖) ^ k :=
    pow_le_pow_left₀ (norm_nonneg ξ) (by linarith) k
  calc
    ‖ξ‖ ^ k * (‖p ξ‖ * ‖φ.fourierCoeff ξ‖)
        ≤ (1 + ‖ξ‖) ^ k * (C₁ * (1 + ‖ξ‖) ^ M * ‖φ.fourierCoeff ξ‖) :=
          mul_le_mul hle (mul_le_mul_of_nonneg_right (hp_bd ξ) (norm_nonneg _))
            (by positivity) (by positivity)
    _ = C₁ * ((1 + ‖ξ‖) ^ (k + M) * ‖φ.fourierCoeff ξ‖) := by rw [pow_add]; ring
    _ ≤ C₁ * (C₂ * SmoothTorusFun.seminorm (k + M) φ) :=
          mul_le_mul_of_nonneg_left (hφ_bd φ ξ) hC₁

/-- Fourier multiplier $p(D) : C^\infty(\mathbb{T}^n) \to C^\infty(\mathbb{T}^n)$ on smooth
periodic functions. -/
def fourierMultiplierSmooth {n : ℕ} (p : (Fin n → ℤ) → ℂ)
    (hp : ∃ m : ℝ, IsSymbolOfOrder p m) : SmoothTorus n →ₗ[ℂ] SmoothTorus n where
  toFun φ :=
    (SmoothTorusFun.exists_smoothTorusFun_fourierCoeff_eq_of_rapidDecay
      (d := Fin n) (T := 2 * Real.pi) (rapidDecay_mul_smooth hp φ)).choose
  map_add' φ ψ := SmoothTorusFun.eq_of_fourierCoeff_eq fun ξ ↦ by
    have h1 := (SmoothTorusFun.exists_smoothTorusFun_fourierCoeff_eq_of_rapidDecay
      (d := Fin n) (T := 2 * Real.pi) (rapidDecay_mul_smooth hp (φ + ψ))).choose_spec.1.1 ξ
    have h2 := (SmoothTorusFun.exists_smoothTorusFun_fourierCoeff_eq_of_rapidDecay
      (d := Fin n) (T := 2 * Real.pi) (rapidDecay_mul_smooth hp φ)).choose_spec.1.1 ξ
    have h3 := (SmoothTorusFun.exists_smoothTorusFun_fourierCoeff_eq_of_rapidDecay
      (d := Fin n) (T := 2 * Real.pi) (rapidDecay_mul_smooth hp ψ)).choose_spec.1.1 ξ
    rw [SmoothTorusFun.fourierCoeff_add, h1, h2, h3, SmoothTorusFun.fourierCoeff_add, mul_add]
  map_smul' c φ := SmoothTorusFun.eq_of_fourierCoeff_eq fun ξ ↦ by
    have h1 := (SmoothTorusFun.exists_smoothTorusFun_fourierCoeff_eq_of_rapidDecay
      (d := Fin n) (T := 2 * Real.pi) (rapidDecay_mul_smooth hp (c • φ))).choose_spec.1.1 ξ
    have h2 := (SmoothTorusFun.exists_smoothTorusFun_fourierCoeff_eq_of_rapidDecay
      (d := Fin n) (T := 2 * Real.pi) (rapidDecay_mul_smooth hp φ)).choose_spec.1.1 ξ
    rw [RingHom.id_apply, SmoothTorusFun.fourierCoeff_smul, h1, h2,
      SmoothTorusFun.fourierCoeff_smul]
    ring

@[simp]
theorem fourierCoeff_fourierMultiplierSmooth {n : ℕ} (p : (Fin n → ℤ) → ℂ)
    (hp : ∃ m : ℝ, IsSymbolOfOrder p m) (φ : SmoothTorus n) (ξ : Fin n → ℤ) :
    (fourierMultiplierSmooth p hp φ).fourierCoeff ξ = p ξ * φ.fourierCoeff ξ := by
  exact (SmoothTorusFun.exists_smoothTorusFun_fourierCoeff_eq_of_rapidDecay
    (d := Fin n) (T := 2 * Real.pi) (rapidDecay_mul_smooth hp φ)).choose_spec.1.1 ξ

theorem fourierMultiplier_ofSmooth {n : ℕ} (p : (Fin n → ℤ) → ℂ)
    (hp : ∃ m : ℝ, IsSymbolOfOrder p m) (φ : SmoothTorus n) :
    fourierMultiplier p hp (TorusDistribution.ofSmooth φ) =
      TorusDistribution.ofSmooth (fourierMultiplierSmooth p hp φ) :=
  TorusDistribution.ext_fourierCoeff fun ξ ↦ by
    simp [TorusDistribution.fourierCoeff_ofSmooth]

/-- Formal transpose duality:
$\langle p(D) u, \varphi \rangle = \langle u, {}^t p(D) \varphi \rangle$ for all
$u \in \mathscr{D}'(\mathbb{T}^n)$ and $\varphi \in C^\infty(\mathbb{T}^n)$. -/
theorem fourierMultiplier_apply_eq_transpose {n : ℕ} (p : (Fin n → ℤ) → ℂ)
    (hp : ∃ m : ℝ, IsSymbolOfOrder p m) (u : TorusDist n) (φ : SmoothTorus n) :
    (fourierMultiplier p hp u) φ =
      u (fourierMultiplierSmooth (transposeSymbol p) (exists_order_transpose hp) φ) := by
  rw [TorusDistribution.apply_eq_tsum_fourierCoeff, TorusDistribution.apply_eq_tsum_fourierCoeff]
  refine tsum_congr fun ξ ↦ ?_
  simp only [fourierCoeff_fourierMultiplier, fourierCoeff_fourierMultiplierSmooth,
    transposeSymbol_apply]
  ring

/-- Symbol $(1 + \|\xi\|^2)^{-s/2}$ of the Bessel potential $\Lambda^s = (I - \Delta)^{-s/2}$. -/
def besselSymbol {n : ℕ} (s : ℝ) : (Fin n → ℤ) → ℂ :=
  fun ξ ↦ (((1 + l2NormSq ξ) ^ (-s / 2) : ℝ) : ℂ)

theorem isSymbolOfOrder_besselSymbol {n : ℕ} (s : ℝ) :
    IsSymbolOfOrder (besselSymbol (n := n) s) (-s) := by
  refine ⟨1, zero_lt_one, fun ξ ↦ ?_⟩
  simp only [besselSymbol, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos (one_add_l2NormSq_pos ξ) _), one_mul, le_refl]

/-- Bessel potential
$\Lambda^s = (I - \Delta)^{-s/2} : \mathscr{D}'(\mathbb{T}^n) \to \mathscr{D}'(\mathbb{T}^n)$. -/
def besselPotential {n : ℕ} (s : ℝ) : TorusDist n →ₗ[ℂ] TorusDist n :=
  fourierMultiplier (besselSymbol s) ⟨-s, isSymbolOfOrder_besselSymbol s⟩

@[simp]
theorem fourierCoeff_besselPotential {n : ℕ} (s : ℝ) (u : TorusDist n) (ξ : Fin n → ℤ) :
    (besselPotential s u).fourierCoeff ξ =
      (((1 + l2NormSq ξ) ^ (-s / 2) : ℝ) : ℂ) * u.fourierCoeff ξ := by
  exact fourierCoeff_fourierMultiplier _ _ u ξ

theorem besselPotential_comp_add {n : ℕ} (s t : ℝ) (u : TorusDist n) :
    besselPotential s (besselPotential t u) = besselPotential (s + t) u := by
  refine TorusDistribution.ext_fourierCoeff fun ξ ↦ ?_
  simp only [fourierCoeff_besselPotential, ← mul_assoc, ← Complex.ofReal_mul]
  rw [← Real.rpow_add (one_add_l2NormSq_pos ξ)]
  congr 3
  ring

@[simp]
theorem besselPotential_zero {n : ℕ} (u : TorusDist n) : besselPotential 0 u = u := by
  refine TorusDistribution.ext_fourierCoeff fun ξ ↦ ?_
  simp

theorem besselPotential_neg_comp {n : ℕ} (s : ℝ) (u : TorusDist n) :
    besselPotential (-s) (besselPotential s u) = u := by
  rw [besselPotential_comp_add, neg_add_cancel, besselPotential_zero]

theorem besselPotential_comp_neg {n : ℕ} (s : ℝ) (u : TorusDist n) :
    besselPotential s (besselPotential (-s) u) = u := by
  rw [besselPotential_comp_add, add_neg_cancel, besselPotential_zero]

theorem besselPotential_comm_fourierMultiplier {n : ℕ} (s : ℝ) (p : (Fin n → ℤ) → ℂ)
    (hp : ∃ m : ℝ, IsSymbolOfOrder p m) (u : TorusDist n) :
    fourierMultiplier p hp (besselPotential s u) =
      besselPotential s (fourierMultiplier p hp u) :=
  fourierMultiplier_comm _ _ _ _ u

/-- $\Lambda^s$ maps $H^k(\mathbb{T}^n)$ bijectively onto $H^{k+s}(\mathbb{T}^n)$:
$\Lambda^s u \in H^{k+s}(\mathbb{T}^n) \iff u \in H^k(\mathbb{T}^n)$. -/
theorem memSobolev_besselPotential_iff {n : ℕ} (k s : ℝ) (u : TorusDist n) :
    MemSobolev (k + s) (besselPotential s u) ↔ MemSobolev k u := by
  simp only [memSobolev_iff, fourierCoeff_besselPotential, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (one_add_l2NormSq_pos _) _), mul_pow]
  have hcongr : ∀ ξ : Fin n → ℤ,
      (1 + l2NormSq ξ) ^ (k + s) * (((1 + l2NormSq ξ) ^ (-s / 2)) ^ 2 * ‖u.fourierCoeff ξ‖ ^ 2) =
        (1 + l2NormSq ξ) ^ k * ‖u.fourierCoeff ξ‖ ^ 2 := fun ξ ↦ by
    have hpos := one_add_l2NormSq_pos ξ
    rw [← Real.rpow_natCast ((1 + l2NormSq ξ) ^ (-s / 2)) 2, ← Real.rpow_mul hpos.le]
    have h2 : (-s / 2) * (2 : ℕ) = -s := by push_cast; ring
    rw [h2, ← mul_assoc, ← Real.rpow_add hpos]
    congr 2; ring
  simp_rw [hcongr]

/-! ### 5. Differential Operators on $\mathscr{D}'(\mathbb{T}^n)$ -/

/-- Coordinate partial derivative $\partial_{x_j} = i D_j$ on $\mathscr{D}'(\mathbb{T}^n)$,
with Fourier symbol $i \xi_j$. -/
def partialDerivOp {n : ℕ} (j : Fin n) : TorusDist n →L[ℂ] TorusDist n :=
  Complex.I • TorusDistribution.derivOp j

@[simp]
theorem fourierCoeff_partialDerivOp {n : ℕ} (j : Fin n) (u : TorusDist n) (ξ : Fin n → ℤ) :
    (partialDerivOp j u).fourierCoeff ξ = Complex.I * (ξ j : ℂ) * u.fourierCoeff ξ := by
  simp only [partialDerivOp, FunLike.coe_smul, Pi.smul_apply,
    TorusDistribution.fourierCoeff_smul, TorusDistribution.fourierCoeff_derivOp_two_pi, mul_assoc]

/-- Symbol $p(\xi) = -\sum_{j=1}^n \xi_j^2$ of the torus Laplacian $\Delta_{\mathbb{T}^n}$. -/
def laplacianSymbol (n : ℕ) : (Fin n → ℤ) → ℂ :=
  fun ξ ↦ -∑ j : Fin n, (ξ j : ℂ) ^ 2

theorem laplacianSymbol_apply (n : ℕ) (ξ : Fin n → ℤ) :
    laplacianSymbol n ξ = -∑ j : Fin n, (ξ j : ℂ) ^ 2 := by rfl

/-- Torus Laplacian $\Delta_{\mathbb{T}^n} = \sum_{j=1}^n \partial_{x_j}^2$. -/
def laplacianOp (n : ℕ) : TorusDist n →L[ℂ] TorusDist n :=
  ∑ j : Fin n, (partialDerivOp j).comp (partialDerivOp j)

theorem fourierCoeff_laplacianOp (n : ℕ) (u : TorusDist n) (ξ : Fin n → ℤ) :
    (laplacianOp n u).fourierCoeff ξ = laplacianSymbol n ξ * u.fourierCoeff ξ := by
  have hsum : ∀ (S : Finset (Fin n)) (F : Fin n → TorusDist n),
      (∑ j ∈ S, F j).fourierCoeff ξ = ∑ j ∈ S, (F j).fourierCoeff ξ := fun S F ↦ by
    classical
    induction S using Finset.induction with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha,
        TorusDistribution.fourierCoeff_add, ih]
  rw [laplacianOp, FunLike.coe_sum, Finset.sum_apply, hsum]
  simp only [ContinuousLinearMap.comp_apply, fourierCoeff_partialDerivOp, laplacianSymbol,
    neg_mul, Finset.sum_mul]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  calc
    Complex.I * (ξ j : ℂ) * (Complex.I * (ξ j : ℂ) * u.fourierCoeff ξ)
        = (Complex.I ^ 2) * (ξ j : ℂ) ^ 2 * u.fourierCoeff ξ := by ring
    _ = -((ξ j : ℂ) ^ 2 * u.fourierCoeff ξ) := by rw [Complex.I_sq]; ring

/-- Symbol $p(\xi) = i \xi_1 + \sum_{j=2}^{n+1} \xi_j^2$ of the heat operator
$\partial_{x_1} - \Delta_{\mathbb{T}^n}$ on $\mathbb{T}^{n+1}$. -/
def heatSymbol (n : ℕ) : (Fin (n + 1) → ℤ) → ℂ :=
  fun ξ ↦ Complex.I * (ξ 0 : ℂ) + ∑ j : Fin n, (ξ j.succ : ℂ) ^ 2

theorem heatSymbol_apply (n : ℕ) (ξ : Fin (n + 1) → ℤ) :
    heatSymbol n ξ = Complex.I * (ξ 0 : ℂ) + ∑ j : Fin n, (ξ j.succ : ℂ) ^ 2 := by rfl

/-- Heat operator $\partial_{x_1} - \Delta_{\mathbb{T}^n}$ on $\mathscr{D}'(\mathbb{T}^{n+1})$. -/
def heatOp (n : ℕ) : TorusDist (n + 1) →L[ℂ] TorusDist (n + 1) :=
  partialDerivOp 0 - ∑ j : Fin n, (partialDerivOp j.succ).comp (partialDerivOp j.succ)

theorem fourierCoeff_heatOp (n : ℕ) (u : TorusDist (n + 1)) (ξ : Fin (n + 1) → ℤ) :
    (heatOp n u).fourierCoeff ξ = heatSymbol n ξ * u.fourierCoeff ξ := by
  have hsum : ∀ (S : Finset (Fin n)) (F : Fin n → TorusDist (n + 1)),
      (∑ j ∈ S, F j).fourierCoeff ξ = ∑ j ∈ S, (F j).fourierCoeff ξ := fun S F ↦ by
    classical
    induction S using Finset.induction with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha,
        TorusDistribution.fourierCoeff_add, ih]
  rw [heatOp, sub_apply, TorusDistribution.fourierCoeff_sub, fourierCoeff_partialDerivOp,
    FunLike.coe_sum, Finset.sum_apply, hsum]
  have h2 : ∑ j : Fin n, (((partialDerivOp j.succ).comp (partialDerivOp j.succ)) u).fourierCoeff ξ =
      -(∑ j : Fin n, (ξ j.succ : ℂ) ^ 2) * u.fourierCoeff ξ := by
    rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, fourierCoeff_partialDerivOp]
    calc
      Complex.I * (ξ j.succ : ℂ) * (Complex.I * (ξ j.succ : ℂ) * u.fourierCoeff ξ)
          = Complex.I ^ 2 * (ξ j.succ : ℂ) ^ 2 * u.fourierCoeff ξ := by ring
      _ = -((ξ j.succ : ℂ) ^ 2 * u.fourierCoeff ξ) := by rw [Complex.I_sq]; ring
  rw [h2, heatSymbol_apply]
  ring

/-- Symbol $p(\xi) = i(\xi_1 - \alpha \xi_2)$ of the vector field
$\partial_{x_1} - \alpha \partial_{x_2}$ on $\mathbb{T}^2$. -/
def vectorFieldSymbol (α : ℂ) : (Fin 2 → ℤ) → ℂ :=
  fun ξ ↦ Complex.I * ((ξ 0 : ℂ) - α * (ξ 1 : ℂ))

theorem vectorFieldSymbol_apply (α : ℂ) (ξ : Fin 2 → ℤ) :
    vectorFieldSymbol α ξ = Complex.I * ((ξ 0 : ℂ) - α * (ξ 1 : ℂ)) := by rfl

/-- Vector field $\partial_{x_1} - \alpha \partial_{x_2}$ on $\mathscr{D}'(\mathbb{T}^2)$. -/
def vectorFieldOp (α : ℂ) : TorusDist 2 →L[ℂ] TorusDist 2 :=
  partialDerivOp 0 - α • partialDerivOp 1

theorem fourierCoeff_vectorFieldOp (α : ℂ) (u : TorusDist 2) (ξ : Fin 2 → ℤ) :
    (vectorFieldOp α u).fourierCoeff ξ = vectorFieldSymbol α ξ * u.fourierCoeff ξ := by
  simp only [vectorFieldOp, sub_apply, smul_apply, TorusDistribution.fourierCoeff_sub,
    TorusDistribution.fourierCoeff_smul, fourierCoeff_partialDerivOp, vectorFieldSymbol_apply]
  ring

/-- Symbol $p(\xi) = -\xi_1^2 + \eta^2 \sum_{j=2}^{n+1} \xi_j^2$ of the wave operator
$\partial_{x_1}^2 - \eta^2 \Delta_{\mathbb{T}^n}$ on $\mathbb{T}^{n+1}$. -/
def waveSymbol (n : ℕ) (η : ℝ) : (Fin (n + 1) → ℤ) → ℂ :=
  fun ξ ↦ -((ξ 0 : ℂ) ^ 2) + (η : ℂ) ^ 2 * ∑ j : Fin n, (ξ j.succ : ℂ) ^ 2

theorem waveSymbol_apply (n : ℕ) (η : ℝ) (ξ : Fin (n + 1) → ℤ) :
    waveSymbol n η ξ = -((ξ 0 : ℂ) ^ 2) + (η : ℂ) ^ 2 * ∑ j : Fin n, (ξ j.succ : ℂ) ^ 2 := by
  rfl

/-- Wave operator $\partial_{x_1}^2 - \eta^2 \Delta_{\mathbb{T}^n}$ on
$\mathscr{D}'(\mathbb{T}^{n+1})$. -/
def waveOp (n : ℕ) (η : ℝ) : TorusDist (n + 1) →L[ℂ] TorusDist (n + 1) :=
  (partialDerivOp 0).comp (partialDerivOp 0) -
    ((η : ℂ) ^ 2) • ∑ j : Fin n, (partialDerivOp j.succ).comp (partialDerivOp j.succ)

theorem fourierCoeff_waveOp (n : ℕ) (η : ℝ) (u : TorusDist (n + 1)) (ξ : Fin (n + 1) → ℤ) :
    (waveOp n η u).fourierCoeff ξ = waveSymbol n η ξ * u.fourierCoeff ξ := by
  have hsum : ∀ (S : Finset (Fin n)) (F : Fin n → TorusDist (n + 1)),
      (∑ j ∈ S, F j).fourierCoeff ξ = ∑ j ∈ S, (F j).fourierCoeff ξ := fun S F ↦ by
    classical
    induction S using Finset.induction with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha,
        TorusDistribution.fourierCoeff_add, ih]
  simp only [waveOp, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    TorusDistribution.fourierCoeff_sub, TorusDistribution.fourierCoeff_smul,
    fourierCoeff_partialDerivOp, FunLike.coe_sum, Finset.sum_apply, hsum, waveSymbol_apply]
  have h1 : Complex.I * (ξ 0 : ℂ) * (Complex.I * (ξ 0 : ℂ) * u.fourierCoeff ξ) =
      -((ξ 0 : ℂ) ^ 2) * u.fourierCoeff ξ := by
    calc
      Complex.I * (ξ 0 : ℂ) * (Complex.I * (ξ 0 : ℂ) * u.fourierCoeff ξ)
          = Complex.I ^ 2 * (ξ 0 : ℂ) ^ 2 * u.fourierCoeff ξ := by ring
      _ = -((ξ 0 : ℂ) ^ 2) * u.fourierCoeff ξ := by rw [Complex.I_sq]; ring
  have h2 : ∑ x : Fin n, Complex.I * (ξ x.succ : ℂ) *
      (Complex.I * (ξ x.succ : ℂ) * u.fourierCoeff ξ) =
      -(∑ x : Fin n, (ξ x.succ : ℂ) ^ 2) * u.fourierCoeff ξ := by
    rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    calc
      Complex.I * (ξ j.succ : ℂ) * (Complex.I * (ξ j.succ : ℂ) * u.fourierCoeff ξ)
          = Complex.I ^ 2 * (ξ j.succ : ℂ) ^ 2 * u.fourierCoeff ξ := by ring
      _ = -((ξ j.succ : ℂ) ^ 2 * u.fourierCoeff ξ) := by rw [Complex.I_sq]; ring
  rw [h1, h2]
  ring

/-! ### 6. Global Hypoellipticity and Solvability with Loss of Derivatives -/

/-- Definition 2.2: A Fourier multiplier $p(D)$ with symbol $p \in S^{[m]}(\mathbb{Z}^n)$ is
**globally hypoelliptic with loss of $r \ge 0$ derivatives** (GH-$r$) if for every
$k \in \mathbb{R}$ and $u \in \mathscr{D}'(\mathbb{T}^n)$, $p(D) u \in H^k(\mathbb{T}^n)$ implies
$u \in H^{k + m - r}(\mathbb{T}^n)$. -/
def IsGH {n : ℕ} (p : (Fin n → ℤ) → ℂ) (hp : ∃ m', IsSymbolOfOrder p m') (m r : ℝ) : Prop :=
  ∀ (k : ℝ) (u : TorusDist n),
    MemSobolev k (fourierMultiplier p hp u) → MemSobolev (k + m - r) u

theorem isGH_def {n : ℕ} (p : (Fin n → ℤ) → ℂ) (hp : ∃ m', IsSymbolOfOrder p m') (m r : ℝ) :
    IsGH p hp m r = (∀ (k : ℝ) (u : TorusDist n),
      MemSobolev k (fourierMultiplier p hp u) → MemSobolev (k + m - r) u) := by rfl

@[simp]
theorem isGH_iff {n : ℕ} (p : (Fin n → ℤ) → ℂ) (hp : ∃ m', IsSymbolOfOrder p m') (m r : ℝ) :
    IsGH p hp m r ↔ ∀ (k : ℝ) (u : TorusDist n),
      MemSobolev k (fourierMultiplier p hp u) → MemSobolev (k + m - r) u := by rfl

theorem IsGH.mono {n : ℕ} {p : (Fin n → ℤ) → ℂ} {hp : ∃ m', IsSymbolOfOrder p m'}
    {m r₁ r₂ : ℝ} (h : r₁ ≤ r₂) (hgh : IsGH p hp m r₁) : IsGH p hp m r₂ :=
  fun k u hu ↦ memSobolev_of_le (by linarith) (hgh k u hu)

/-- Definition 2.2: The global hypoellipticity index
$\mathrm{ind}_{GH}(p(D)) := \inf \{ r \ge 0 : p(D) \text{ is GH-}r \} \in [0, \infty]$. -/
def indGH {n : ℕ} (p : (Fin n → ℤ) → ℂ) (hp : ∃ m', IsSymbolOfOrder p m') (m : ℝ) : ℝ≥0∞ :=
  sInf { t : ℝ≥0∞ | ∃ r : ℝ, 0 ≤ r ∧ t = ENNReal.ofReal r ∧ IsGH p hp m r }

theorem indGH_def {n : ℕ} (p : (Fin n → ℤ) → ℂ) (hp : ∃ m', IsSymbolOfOrder p m') (m : ℝ) :
    indGH p hp m =
      sInf { t : ℝ≥0∞ | ∃ r : ℝ, 0 ≤ r ∧ t = ENNReal.ofReal r ∧ IsGH p hp m r } := by rfl

theorem indGH_le_of_isGH {n : ℕ} {p : (Fin n → ℤ) → ℂ} {hp : ∃ m', IsSymbolOfOrder p m'}
    {m r : ℝ} (hr : 0 ≤ r) (hgh : IsGH p hp m r) : indGH p hp m ≤ ENNReal.ofReal r := by
  rw [indGH_def]
  exact sInf_le ⟨r, hr, rfl, hgh⟩

theorem le_indGH_iff {n : ℕ} {p : (Fin n → ℤ) → ℂ} {hp : ∃ m', IsSymbolOfOrder p m'}
    {m : ℝ} {a : ℝ≥0∞} :
    a ≤ indGH p hp m ↔ ∀ r : ℝ, 0 ≤ r → IsGH p hp m r → a ≤ ENNReal.ofReal r := by
  rw [indGH_def, le_sInf_iff]
  constructor
  · intro h r hr hgh; exact h _ ⟨r, hr, rfl, hgh⟩
  · rintro h _ ⟨r, hr, rfl, hgh⟩; exact h r hr hgh

theorem indGH_eq_top_iff {n : ℕ} (p : (Fin n → ℤ) → ℂ) (hp : ∃ m', IsSymbolOfOrder p m')
    (m : ℝ) : indGH p hp m = ⊤ ↔ ∀ r : ℝ, 0 ≤ r → ¬ IsGH p hp m r := by
  rw [eq_top_iff, le_indGH_iff]
  constructor
  · intro h r hr hgh
    exact absurd (h r hr hgh) (not_le.2 ENNReal.ofReal_lt_top)
  · intro h r hr hgh
    exact absurd hgh (h r hr)

/-- Membership of a distribution $f$ in the annihilator
$(\ker {}^t p(D) \cap C^\infty(\mathbb{T}^n))^0$. -/
def InTransposeKerAnnihilator {n : ℕ} (p : (Fin n → ℤ) → ℂ)
    (hp : ∃ m', IsSymbolOfOrder p m') (f : TorusDist n) : Prop :=
  ∀ φ : SmoothTorus n,
    fourierMultiplierSmooth (transposeSymbol p) (exists_order_transpose hp) φ = 0 → f φ = 0

theorem inTransposeKerAnnihilator_def {n : ℕ} (p : (Fin n → ℤ) → ℂ)
    (hp : ∃ m', IsSymbolOfOrder p m') (f : TorusDist n) :
    InTransposeKerAnnihilator p hp f =
      (∀ φ : SmoothTorus n,
        fourierMultiplierSmooth (transposeSymbol p) (exists_order_transpose hp) φ = 0 →
          f φ = 0) := by
  rfl

@[simp]
theorem inTransposeKerAnnihilator_iff {n : ℕ} (p : (Fin n → ℤ) → ℂ)
    (hp : ∃ m', IsSymbolOfOrder p m') (f : TorusDist n) :
    InTransposeKerAnnihilator p hp f ↔
      ∀ φ : SmoothTorus n,
        fourierMultiplierSmooth (transposeSymbol p) (exists_order_transpose hp) φ = 0 →
          f φ = 0 := by
  rfl

/-- Definition 3.1 (`def_GS`): A Fourier multiplier $p(D)$ with symbol $p \in S^{[m]}(\mathbb{Z}^n)$
is **globally solvable with loss of $r \ge 0$ derivatives** (GS-$r$) if for every $k \in \mathbb{R}$
and every $f \in H^k(\mathbb{T}^n) \cap (\ker {}^t p(D) \cap C^\infty(\mathbb{T}^n))^0$, there
exists $u \in H^{k + m - r}(\mathbb{T}^n)$ such that $p(D) u = f$. -/
def IsGS {n : ℕ} (p : (Fin n → ℤ) → ℂ) (hp : ∃ m', IsSymbolOfOrder p m') (m r : ℝ) : Prop :=
  ∀ (k : ℝ) (f : TorusDist n),
    MemSobolev k f → InTransposeKerAnnihilator p hp f →
      ∃ u : TorusDist n, MemSobolev (k + m - r) u ∧ fourierMultiplier p hp u = f

theorem isGS_def {n : ℕ} (p : (Fin n → ℤ) → ℂ) (hp : ∃ m', IsSymbolOfOrder p m') (m r : ℝ) :
    IsGS p hp m r = (∀ (k : ℝ) (f : TorusDist n),
      MemSobolev k f → InTransposeKerAnnihilator p hp f →
        ∃ u : TorusDist n, MemSobolev (k + m - r) u ∧ fourierMultiplier p hp u = f) := by rfl

@[simp]
theorem isGS_iff {n : ℕ} (p : (Fin n → ℤ) → ℂ) (hp : ∃ m', IsSymbolOfOrder p m') (m r : ℝ) :
    IsGS p hp m r ↔ ∀ (k : ℝ) (f : TorusDist n),
      MemSobolev k f → InTransposeKerAnnihilator p hp f →
        ∃ u : TorusDist n, MemSobolev (k + m - r) u ∧ fourierMultiplier p hp u = f := by rfl

theorem IsGS.mono {n : ℕ} {p : (Fin n → ℤ) → ℂ} {hp : ∃ m', IsSymbolOfOrder p m'}
    {m r₁ r₂ : ℝ} (h : r₁ ≤ r₂) (hgs : IsGS p hp m r₁) : IsGS p hp m r₂ := fun k f hf hann ↦ by
  obtain ⟨u, hu, hpu⟩ := hgs k f hf hann
  exact ⟨u, memSobolev_of_le (by linarith) hu, hpu⟩

/-- Definition 3.1 (`def_GS`): The global solvability index
$\mathrm{ind}_{GS}(p(D)) := \inf \{ r \ge 0 : p(D) \text{ is GS-}r \} \in [0, \infty]$. -/
def indGS {n : ℕ} (p : (Fin n → ℤ) → ℂ) (hp : ∃ m', IsSymbolOfOrder p m') (m : ℝ) : ℝ≥0∞ :=
  sInf { t : ℝ≥0∞ | ∃ r : ℝ, 0 ≤ r ∧ t = ENNReal.ofReal r ∧ IsGS p hp m r }

theorem indGS_def {n : ℕ} (p : (Fin n → ℤ) → ℂ) (hp : ∃ m', IsSymbolOfOrder p m') (m : ℝ) :
    indGS p hp m =
      sInf { t : ℝ≥0∞ | ∃ r : ℝ, 0 ≤ r ∧ t = ENNReal.ofReal r ∧ IsGS p hp m r } := by rfl

theorem indGS_le_of_isGS {n : ℕ} {p : (Fin n → ℤ) → ℂ} {hp : ∃ m', IsSymbolOfOrder p m'}
    {m r : ℝ} (hr : 0 ≤ r) (hgs : IsGS p hp m r) : indGS p hp m ≤ ENNReal.ofReal r := by
  rw [indGS_def]
  exact sInf_le ⟨r, hr, rfl, hgs⟩

theorem le_indGS_iff {n : ℕ} {p : (Fin n → ℤ) → ℂ} {hp : ∃ m', IsSymbolOfOrder p m'}
    {m : ℝ} {a : ℝ≥0∞} :
    a ≤ indGS p hp m ↔ ∀ r : ℝ, 0 ≤ r → IsGS p hp m r → a ≤ ENNReal.ofReal r := by
  rw [indGS_def, le_sInf_iff]
  constructor
  · intro h r hr hgs; exact h _ ⟨r, hr, rfl, hgs⟩
  · rintro h _ ⟨r, hr, rfl, hgs⟩; exact h r hr hgs

theorem indGS_eq_top_iff {n : ℕ} (p : (Fin n → ℤ) → ℂ) (hp : ∃ m', IsSymbolOfOrder p m')
    (m : ℝ) : indGS p hp m = ⊤ ↔ ∀ r : ℝ, 0 ≤ r → ¬ IsGS p hp m r := by
  rw [eq_top_iff, le_indGS_iff]
  constructor
  · intro h r hr hgs
    exact absurd (h r hr hgs) (not_le.2 ENNReal.ofReal_lt_top)
  · intro h r hr hgs
    exact absurd hgs (h r hr)

/-- Range in the Banach space $H^k(\mathbb{T}^n)$ of the densely defined operator
$p(D) : H^{k + m - r}(\mathbb{T}^n) \to H^k(\mathbb{T}^n)$ on its natural domain
$\{ u \in H^{k + m - r}(\mathbb{T}^n) : p(D) u \in H^k(\mathbb{T}^n) \}$. -/
def sobolevRange {n : ℕ} (p : (Fin n → ℤ) → ℂ) (hp : ∃ m', IsSymbolOfOrder p m')
    (m r k : ℝ) : Set (TorusElliptic.TorusSobolev n k) :=
  { f | ∃ u : TorusElliptic.TorusSobolev n (k + m - r),
      fourierMultiplier p hp (toTorusDist u) = toTorusDist f }

theorem sobolevRange_def {n : ℕ} (p : (Fin n → ℤ) → ℂ) (hp : ∃ m', IsSymbolOfOrder p m')
    (m r k : ℝ) :
    sobolevRange p hp m r k = { f | ∃ u : TorusElliptic.TorusSobolev n (k + m - r),
      fourierMultiplier p hp (toTorusDist u) = toTorusDist f } := by rfl

@[simp]
theorem mem_sobolevRange_iff {n : ℕ} (p : (Fin n → ℤ) → ℂ) (hp : ∃ m', IsSymbolOfOrder p m')
    (m r k : ℝ) (f : TorusElliptic.TorusSobolev n k) :
    f ∈ sobolevRange p hp m r k ↔
      ∃ u : TorusElliptic.TorusSobolev n (k + m - r),
        fourierMultiplier p hp (toTorusDist u) = toTorusDist f := by rfl

end Papers.arxiv_2503_17466

end
