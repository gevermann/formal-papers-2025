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

public import Papers.arxiv_2503_17466.Solvability
public import Papers.arxiv_2503_17466.DiophantineHelpers
public import Mathlib.NumberTheory.Transcendental.Liouville.Basic
public import Mathlib.RingTheory.Algebraic.Basic

import PaperLib.NumberTheory.DiophantineApproximation.Roth
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.ENNReal.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vector Fields on the Two-Torus: Global Hypoellipticity and Solvability

This module formalizes the Diophantine characterization of global hypoellipticity and global
solvability with loss of derivatives for constant-coefficient vector fields
$p(D) = \partial_{x_1} - \alpha \partial_{x_2}$ ($\alpha \in \mathbb{C}$) on the two-dimensional
torus $\mathbb{T}^2 = (\mathbb{R} / 2\pi\mathbb{Z})^2$. All results are proved under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2503_17466.hasIntrinsicOrder_vectorFieldSymbol`,
  `Papers.arxiv_2503_17466.vectorFieldOp_eq_fourierMultiplier`: intrinsic order $1$ of the
  symbol $p(\xi) = i(\xi_1 - \alpha \xi_2)$ and identification with its Fourier multiplier.
* `Papers.arxiv_2503_17466.isEllipticSymbol_vectorField_of_im_ne_zero`,
  `Papers.arxiv_2503_17466.isGH_zero_vectorField_of_im_ne_zero`,
  `Papers.arxiv_2503_17466.indGH_vectorField_eq_zero_of_im_ne_zero`: ellipticity and GH-$0$
  regularity when $\mathrm{Im}(\alpha) \neq 0$.
* `Papers.arxiv_2503_17466.not_isGH_vectorField_of_rat`,
  `Papers.arxiv_2503_17466.indGH_vectorField_eq_top_of_rat`: failure of GH-$r$ for rational
  slopes.
* `Papers.arxiv_2503_17466.isGH_degree_vectorField_of_isAlgebraic`,
  `Papers.arxiv_2503_17466.indGH_vectorField_le_degree_of_isAlgebraic`,
  `Papers.arxiv_2503_17466.isGH_vectorField_rpow_prime_inv`,
  `Papers.arxiv_2503_17466.indGH_vectorField_rpow_prime_inv_le`: Liouville degree bound for
  algebraic irrationals and the $\lambda^{1/d}$ example.
* `Papers.arxiv_2503_17466.roth_approx_int`: integer-denominator formulation of Roth's theorem.
* `Papers.arxiv_2503_17466.not_isGH_vectorField_of_lt_two`,
  `Papers.arxiv_2503_17466.two_le_indGH_vectorField_of_irrational`,
  `Papers.arxiv_2503_17466.indGH_vectorField_eq_two_of_isAlgebraic`,
  `Papers.arxiv_2503_17466.isGH_two_vectorField_of_natDegree_eq_two`: Dirichlet lower bound and
  index $2$ for algebraic irrationals (including GH-$2$ for quadratic irrationals).
* `Papers.arxiv_2503_17466.indGH_vectorField_eq_irrationalityExponent`,
  `Papers.arxiv_2503_17466.indGH_vectorField_eq_top_of_liouville`,
  `Papers.arxiv_2503_17466.isGH_vectorField_of_irrationalityExponent_lt`,
  `Papers.arxiv_2503_17466.ae_indGH_vectorField_eq_two`: equality with the irrationality
  exponent $\mu(\alpha)$, the Liouville case, and the full-Lebesgue-measure result.
* `Papers.arxiv_2503_17466.vectorField_im_ne_zero_char`,
  `Papers.arxiv_2503_17466.vectorField_rat_char`,
  `Papers.arxiv_2503_17466.vectorField_irrational_char`,
  `Papers.arxiv_2503_17466.vectorField_gh_intro_characterization`: complete GH/GS
  characterizations.
* `Papers.arxiv_2503_17466.vectorField_exp_one_indices`,
  `Papers.arxiv_2503_17466.vectorField_indices_of_irrationalityExponent_eq`,
  `Papers.arxiv_2503_17466.vectorField_regularity_of_irrationalityExponent_le`: explicit
  applications to Euler's number $e$ and irrational numbers with known or bounded irrationality
  exponent.

## Source correspondence

* `main_v2.tex` (`arXiv:2503.17466`):
  * Introduction Theorem 1.3 (`Thm-GHr-introduction`, lines 177–188).
  * Section 4 (lines 1059–1315): initial summary and prime-root example (lines 1117–1132),
    Theorem 4.3 (`Roth-Thm`), Proposition 4.4 (`Thm2-GHr-vf-T2`), Liouville case (lines 1192–1195),
    Proposition 4.8 (`Thm-irrational-measure`), Proposition 4.9 (`Lebesgue-measure`), Theorem 4.10
    (`Thm-GHr-GSr-characterization`), and Example 4.11 (lines 1292–1314).
-/

public section

open Complex Filter Function MeasureTheory Set
open scoped ENNReal Real Topology

noncomputable section

namespace Papers.arxiv_2503_17466

local instance instFactTwoPiPosVF : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### 1. Private Helpers for Two-Torus Frequencies and Vector Field Symbols -/

private lemma l1Norm_fin2 (ξ : Fin 2 → ℤ) : l1Norm ξ = |(ξ 0 : ℝ)| + |(ξ 1 : ℝ)| := by
  rw [l1Norm_def, Fin.sum_univ_two]

private lemma l2NormSq_fin2 (ξ : Fin 2 → ℤ) : l2NormSq ξ = (ξ 0 : ℝ) ^ 2 + (ξ 1 : ℝ) ^ 2 := by
  rw [l2NormSq_def, Fin.sum_univ_two]

private lemma norm_vectorFieldSymbol (α : ℂ) (ξ : Fin 2 → ℤ) :
    ‖vectorFieldSymbol α ξ‖ = ‖(ξ 0 : ℂ) - α * (ξ 1 : ℂ)‖ := by
  rw [vectorFieldSymbol_apply, norm_mul, Complex.norm_I, one_mul]

private lemma norm_vectorFieldSymbol_real (α : ℝ) (ξ : Fin 2 → ℤ) :
    ‖vectorFieldSymbol (α : ℂ) ξ‖ = |(ξ 0 : ℝ) - α * (ξ 1 : ℝ)| := by
  rw [norm_vectorFieldSymbol]
  have hcast : (ξ 0 : ℂ) - (α : ℂ) * (ξ 1 : ℂ) = (((ξ 0 : ℝ) - α * (ξ 1 : ℝ) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hcast, Complex.norm_real, Real.norm_eq_abs]

private lemma norm_vectorFieldSymbol_real_of_ne_zero (α : ℝ) {ξ : Fin 2 → ℤ} (h1 : ξ 1 ≠ 0) :
    ‖vectorFieldSymbol (α : ℂ) ξ‖ = |(ξ 1 : ℝ)| * |α - (ξ 0 : ℝ) / (ξ 1 : ℝ)| := by
  rw [norm_vectorFieldSymbol_real]
  have h1r : (ξ 1 : ℝ) ≠ 0 := Int.cast_ne_zero.2 h1
  have heq : (ξ 0 : ℝ) - α * (ξ 1 : ℝ) = -(ξ 1 : ℝ) * (α - (ξ 0 : ℝ) / (ξ 1 : ℝ)) := by
    field_simp [h1r]
    ring
  rw [heq, abs_mul, abs_neg]

private lemma vectorFieldSymbol_real_eq_zero_iff {α : ℝ} (hirr : Irrational α) (ξ : Fin 2 → ℤ) :
    vectorFieldSymbol (α : ℂ) ξ = 0 ↔ ξ = 0 := by
  constructor
  · intro h0
    have hnorm : |(ξ 0 : ℝ) - α * (ξ 1 : ℝ)| = 0 := by
      rw [← norm_vectorFieldSymbol_real, h0, norm_zero]
    have hsub : (ξ 0 : ℝ) - α * (ξ 1 : ℝ) = 0 := abs_eq_zero.1 hnorm
    by_cases h1 : ξ 1 = 0
    · have h0r : (ξ 0 : ℝ) = 0 := by
        rw [h1, Int.cast_zero, mul_zero, sub_zero] at hsub
        exact hsub
      have h0z : ξ 0 = 0 := Int.cast_eq_zero.1 h0r
      ext i
      fin_cases i
      · exact h0z
      · exact h1
    · exfalso
      have h1r : (ξ 1 : ℝ) ≠ 0 := Int.cast_ne_zero.2 h1
      have hq : (((ξ 0 : ℚ) / (ξ 1 : ℚ) : ℚ) : ℝ) = α := by
        push_cast
        exact (div_eq_iff h1r).2 (by linarith)
      exact hirr ⟨(ξ 0 : ℚ) / (ξ 1 : ℚ), hq⟩
  · rintro rfl
    simp [vectorFieldSymbol_apply]

private lemma finite_zeros_vectorFieldSymbol_of_irrational {α : ℝ} (hirr : Irrational α) :
    {ξ : Fin 2 → ℤ | vectorFieldSymbol (α : ℂ) ξ = 0}.Finite := by
  have heq : {ξ : Fin 2 → ℤ | vectorFieldSymbol (α : ℂ) ξ = 0} = {0} := by
    ext ξ
    exact vectorFieldSymbol_real_eq_zero_iff hirr ξ
  rw [heq]
  exact Set.finite_singleton 0

private lemma isSymbolOfOrder_vectorFieldSymbol (α : ℂ) :
    IsSymbolOfOrder (vectorFieldSymbol α) 1 := by
  rw [isSymbolOfOrder_iff]
  refine ⟨2 * (1 + ‖α‖), by positivity, fun ξ ↦ ?_⟩
  have hnorm : ‖vectorFieldSymbol α ξ‖ ≤ (1 + ‖α‖) * l1Norm ξ := by
    rw [norm_vectorFieldSymbol, l1Norm_fin2]
    have htri : ‖(ξ 0 : ℂ) - α * (ξ 1 : ℂ)‖ ≤ ‖(ξ 0 : ℂ)‖ + ‖α * (ξ 1 : ℂ)‖ := norm_sub_le _ _
    have h0 : ‖(ξ 0 : ℂ)‖ = |(ξ 0 : ℝ)| := by
      rw [show (ξ 0 : ℂ) = ((ξ 0 : ℝ) : ℂ) by simp, Complex.norm_real, Real.norm_eq_abs]
    have h1 : ‖(ξ 1 : ℂ)‖ = |(ξ 1 : ℝ)| := by
      rw [show (ξ 1 : ℂ) = ((ξ 1 : ℝ) : ℂ) by simp, Complex.norm_real, Real.norm_eq_abs]
    rw [norm_mul, h0, h1] at htri
    nlinarith [abs_nonneg (ξ 0 : ℝ), abs_nonneg (ξ 1 : ℝ), norm_nonneg α]
  have hl1 : l1Norm ξ ≤ 2 * (1 + l2NormSq ξ) ^ ((1 : ℝ) / 2) := by
    have hsq : (l1Norm ξ) ^ 2 ≤ (2 * (1 + l2NormSq ξ) ^ ((1 : ℝ) / 2)) ^ 2 := by
      have hcard := l1Norm_sq_le_card_mul_l2NormSq ξ
      have hpos : 0 ≤ 1 + l2NormSq ξ := (one_add_l2NormSq_pos ξ).le
      have hrpow : ((1 + l2NormSq ξ) ^ ((1 : ℝ) / 2)) ^ 2 = 1 + l2NormSq ξ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hpos]
        norm_num
      rw [mul_pow, hrpow]
      have h2 : 0 ≤ l2NormSq ξ := l2NormSq_nonneg ξ
      norm_num at hcard
      nlinarith
    have hnonneg : 0 ≤ 2 * (1 + l2NormSq ξ) ^ ((1 : ℝ) / 2) :=
      mul_nonneg (by norm_num) (Real.rpow_nonneg (one_add_l2NormSq_pos ξ).le _)
    nlinarith [l1Norm_nonneg ξ]
  calc
    ‖vectorFieldSymbol α ξ‖ ≤ (1 + ‖α‖) * l1Norm ξ := hnorm
    _ ≤ (1 + ‖α‖) * (2 * (1 + l2NormSq ξ) ^ ((1 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left hl1 (by positivity)
    _ = 2 * (1 + ‖α‖) * (1 + l2NormSq ξ) ^ ((1 : ℝ) / 2) := by ring

private lemma isGH_vectorField_of_diophantine_bound {α r : ℝ} (hirr : Irrational α)
    (hr : 1 ≤ r)
    (hA : ∃ A > (0 : ℝ), ∀ (ξ₁ ξ₂ : ℤ), ξ₂ ≠ 0 →
      A / |(ξ₂ : ℝ)| ^ r ≤ |α - (ξ₁ : ℝ) / (ξ₂ : ℝ)|)
    (hp : HasIntrinsicOrder (vectorFieldSymbol (α : ℂ)) 1) :
    IsGH (vectorFieldSymbol (α : ℂ)) hp.exists_order 1 r := by
  rw [isGH_iff_finite_zeros_and_lower_bound (by linarith) hp]
  refine ⟨finite_zeros_vectorFieldSymbol_of_irrational hirr, ?_⟩
  obtain ⟨A, hA_pos, hA⟩ := hA
  refine ⟨min A 1, lt_min hA_pos zero_lt_one, fun ξ hξ _ ↦ ?_⟩
  by_cases h1 : ξ 1 = 0
  · have hl1 : l1Norm ξ = |(ξ 0 : ℝ)| := by
      rw [l1Norm_fin2, h1, Int.cast_zero, abs_zero, add_zero]
    have hnorm : ‖vectorFieldSymbol (α : ℂ) ξ‖ = l1Norm ξ := by
      rw [norm_vectorFieldSymbol_real, h1, Int.cast_zero, mul_zero, sub_zero, hl1]
    have hge1 : 1 ≤ l1Norm ξ := one_le_l1Norm_of_ne_zero hξ
    have hrpow : (l1Norm ξ) ^ (1 - r) ≤ l1Norm ξ := by
      calc (l1Norm ξ) ^ (1 - r) ≤ (l1Norm ξ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hge1 (by linarith)
        _ = l1Norm ξ := Real.rpow_one _
    calc min A 1 * (l1Norm ξ) ^ (1 - r)
        ≤ 1 * (l1Norm ξ) ^ (1 - r) :=
          mul_le_mul_of_nonneg_right (min_le_right A 1) (Real.rpow_nonneg (l1Norm_nonneg ξ) _)
      _ = (l1Norm ξ) ^ (1 - r) := one_mul _
      _ ≤ l1Norm ξ := hrpow
      _ = ‖vectorFieldSymbol (α : ℂ) ξ‖ := hnorm.symm
  · have h1pos : 0 < |(ξ 1 : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 h1)
    have h1le : |(ξ 1 : ℝ)| ≤ l1Norm ξ := by
      rw [l1Norm_fin2]
      linarith [abs_nonneg (ξ 0 : ℝ)]
    have hbd := hA (ξ 0) (ξ 1) h1
    have hsym : A * |(ξ 1 : ℝ)| ^ (1 - r) ≤ ‖vectorFieldSymbol (α : ℂ) ξ‖ := by
      rw [norm_vectorFieldSymbol_real_of_ne_zero α h1]
      have hpow : |(ξ 1 : ℝ)| * (A / |(ξ 1 : ℝ)| ^ r) = A * |(ξ 1 : ℝ)| ^ (1 - r) := by
        rw [sub_eq_add_neg, Real.rpow_add h1pos, Real.rpow_one, Real.rpow_neg h1pos.le]
        ring
      rw [← hpow]
      exact mul_le_mul_of_nonneg_left hbd h1pos.le
    have hmono : (l1Norm ξ) ^ (1 - r) ≤ |(ξ 1 : ℝ)| ^ (1 - r) :=
      Real.rpow_le_rpow_of_nonpos h1pos h1le (by linarith)
    calc min A 1 * (l1Norm ξ) ^ (1 - r)
        ≤ A * (l1Norm ξ) ^ (1 - r) :=
          mul_le_mul_of_nonneg_right (min_le_left A 1) (Real.rpow_nonneg (l1Norm_nonneg ξ) _)
      _ ≤ A * |(ξ 1 : ℝ)| ^ (1 - r) := mul_le_mul_of_nonneg_left hmono hA_pos.le
      _ ≤ ‖vectorFieldSymbol (α : ℂ) ξ‖ := hsym

private lemma infinite_small_vectorFieldSymbol_of_infinite_approx {α τ : ℝ} (hτ : 1 ≤ τ)
    (hinf : {pq : ℤ × ℤ | 0 < pq.2 ∧
      |α - (pq.1 : ℝ) / (pq.2 : ℝ)| < (pq.2 : ℝ) ^ (-τ)}.Infinite) :
    ∃ K' > (0 : ℝ),
      {ξ : Fin 2 → ℤ | ξ ≠ 0 ∧
        ‖vectorFieldSymbol (α : ℂ) ξ‖ ≤ K' * (l1Norm ξ) ^ (1 - τ)}.Infinite := by
  let K' : ℝ := (|α| + 2) ^ (τ - 1)
  have hK'pos : 0 < K' := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨K', hK'pos, ?_⟩
  let g : ℤ × ℤ → (Fin 2 → ℤ) := fun pq ↦ ![pq.1, pq.2]
  have hginj : Function.Injective g := by
    intro a b hab
    have h0 : a.1 = b.1 := congrFun hab 0
    have h1 : a.2 = b.2 := congrFun hab 1
    exact Prod.ext h0 h1
  refine (hinf.image hginj.injOn).mono ?_
  rintro _ ⟨⟨p, q⟩, ⟨hqpos, happrox⟩, rfl⟩
  have hqne : q ≠ 0 := ne_of_gt hqpos
  have hqr_pos : (0 : ℝ) < (q : ℝ) := Int.cast_pos.2 hqpos
  have hqr_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ q by omega)
  have hgne : g (p, q) ≠ 0 := by
    intro h0
    have h1 : q = 0 := congrFun h0 1
    exact hqne h1
  refine ⟨hgne, ?_⟩
  have hqpow_le1 : (q : ℝ) ^ (-τ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hqr_ge1 (by linarith)
  have hp_bound : |(p : ℝ)| ≤ (|α| + 1) * (q : ℝ) := by
    have hdiv : |(p : ℝ) / (q : ℝ)| ≤ |α| + 1 := by
      have htri : |(p : ℝ) / (q : ℝ)| ≤ |α| + |α - (p : ℝ) / (q : ℝ)| := by
        have h1 := abs_sub_abs_le_abs_sub ((p : ℝ) / (q : ℝ)) α
        rw [abs_sub_comm] at h1
        linarith
      linarith
    rw [abs_div, abs_of_pos hqr_pos, div_le_iff₀ hqr_pos] at hdiv
    exact hdiv
  have hl1_le : l1Norm (g (p, q)) ≤ (|α| + 2) * (q : ℝ) := by
    rw [l1Norm_fin2]
    dsimp [g]
    rw [abs_of_pos hqr_pos]
    linarith
  have hl1_pos : 0 < l1Norm (g (p, q)) := l1Norm_pos_of_ne_zero hgne
  have h1tau_le : ((|α| + 2) * (q : ℝ)) ^ (1 - τ) ≤ (l1Norm (g (p, q))) ^ (1 - τ) :=
    Real.rpow_le_rpow_of_nonpos hl1_pos hl1_le (by linarith)
  rw [Real.mul_rpow (by positivity) hqr_pos.le] at h1tau_le
  have hq_rpow : (q : ℝ) ^ (1 - τ) ≤ K' * (l1Norm (g (p, q))) ^ (1 - τ) := by
    dsimp only [K']
    have hcancel : (|α| + 2) ^ (τ - 1) * (|α| + 2) ^ (1 - τ) = 1 := by
      rw [← Real.rpow_add (by positivity : (0 : ℝ) < |α| + 2)]
      norm_num
    calc (q : ℝ) ^ (1 - τ)
        = (|α| + 2) ^ (τ - 1) * ((|α| + 2) ^ (1 - τ) * (q : ℝ) ^ (1 - τ)) := by
            rw [← mul_assoc, hcancel, one_mul]
      _ ≤ (|α| + 2) ^ (τ - 1) * (l1Norm (g (p, q))) ^ (1 - τ) :=
            mul_le_mul_of_nonneg_left h1tau_le hK'pos.le
  have hsym : ‖vectorFieldSymbol (α : ℂ) (g (p, q))‖ < (q : ℝ) ^ (1 - τ) := by
    rw [norm_vectorFieldSymbol_real_of_ne_zero α (show g (p, q) 1 ≠ 0 from hqne)]
    dsimp [g]
    rw [abs_of_pos hqr_pos]
    calc (q : ℝ) * |α - (p : ℝ) / (q : ℝ)|
        < (q : ℝ) * (q : ℝ) ^ (-τ) := mul_lt_mul_of_pos_left happrox hqr_pos
      _ = (q : ℝ) ^ (1 - τ) := by
          rw [sub_eq_add_neg, Real.rpow_add hqr_pos, Real.rpow_one]
  exact hsym.le.trans hq_rpow

private lemma irrational_of_natDegree_minpoly_eq_two {α : ℝ}
    (hdeg : (minpoly ℚ α).natDegree = 2) : Irrational α := by
  intro ⟨q, hq⟩
  rw [← hq] at hdeg
  have hpoly : minpoly ℚ (q : ℝ) = Polynomial.X - Polynomial.C q := by
    refine (minpoly.eq_of_irreducible_of_monic (Polynomial.irreducible_X_sub_C q) ?_
      (Polynomial.monic_X_sub_C q)).symm
    simp
  rw [hpoly, Polynomial.natDegree_X_sub_C] at hdeg
  omega

/-! ### 2. Intrinsic Order of the Vector Field Symbol -/

/-- The symbol $p(\xi) = i(\xi_1 - \alpha \xi_2)$ of the vector field
$\partial_{x_1} - \alpha \partial_{x_2}$ on $\mathbb{T}^2$ has intrinsic order $1$. -/
theorem hasIntrinsicOrder_vectorFieldSymbol (α : ℂ) :
    HasIntrinsicOrder (vectorFieldSymbol α) 1 := by
  refine hasIntrinsicOrder_of_isSymbolOfOrder_and_lower (isSymbolOfOrder_vectorFieldSymbol α)
    fun m' hm' hsym ↦ ?_
  rw [isSymbolOfOrder_iff] at hsym
  obtain ⟨C, hC, hbd⟩ := hsym
  have htend : Tendsto (fun k : ℕ ↦ ((k : ℝ) ^ (1 - m'))) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.2 hm')).comp tendsto_natCast_atTop_atTop
  obtain ⟨k, hk1, hk2⟩ :=
    ((htend.eventually_gt_atTop (C * (2 : ℝ) ^ max (m' / 2) 0)).and
      (Filter.eventually_ge_atTop (1 : ℕ))).exists
  let ξ : Fin 2 → ℤ := ![(k : ℤ), 0]
  have hspec := hbd ξ
  have hnorm : ‖vectorFieldSymbol α ξ‖ = (k : ℝ) := by
    rw [norm_vectorFieldSymbol]
    simp [ξ]
  have hl2 : l2NormSq ξ = (k : ℝ) ^ 2 := by
    rw [l2NormSq_fin2]
    simp [ξ]
  rw [hnorm, hl2] at hspec
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk2)
  have hkge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have hpow_le : (1 + (k : ℝ) ^ 2) ^ (m' / 2) ≤ (2 : ℝ) ^ max (m' / 2) 0 * (k : ℝ) ^ m' := by
    have hsq : ((k : ℝ) ^ 2) ^ (m' / 2) = (k : ℝ) ^ m' := by
      rw [← Real.rpow_natCast (k : ℝ) 2, ← Real.rpow_mul hkpos.le]
      congr 1; push_cast; ring
    rcases le_or_gt 0 m' with hm0 | hm0
    · rw [max_eq_left (by linarith)]
      have hle : 1 + (k : ℝ) ^ 2 ≤ 2 * (k : ℝ) ^ 2 := by nlinarith
      have h1 := Real.rpow_le_rpow (by positivity) hle (by linarith : 0 ≤ m' / 2)
      rw [Real.mul_rpow (by positivity) (sq_nonneg _), hsq] at h1
      exact h1
    · rw [max_eq_right (by linarith), Real.rpow_zero, one_mul]
      have hle : (k : ℝ) ^ 2 ≤ 1 + (k : ℝ) ^ 2 := by linarith
      have h1 := Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hkpos) hle (by linarith : m' / 2 ≤ 0)
      rwa [hsq] at h1
  have hleC : (k : ℝ) ≤ C * (2 : ℝ) ^ max (m' / 2) 0 * (k : ℝ) ^ m' := by
    calc (k : ℝ) ≤ C * (1 + (k : ℝ) ^ 2) ^ (m' / 2) := hspec
      _ ≤ C * ((2 : ℝ) ^ max (m' / 2) 0 * (k : ℝ) ^ m') :=
          mul_le_mul_of_nonneg_left hpow_le hC.le
      _ = C * (2 : ℝ) ^ max (m' / 2) 0 * (k : ℝ) ^ m' := by ring
  have hkpow_pos : 0 < (k : ℝ) ^ m' := Real.rpow_pos_of_pos hkpos m'
  have hdiv : (k : ℝ) ^ (1 - m') ≤ C * (2 : ℝ) ^ max (m' / 2) 0 := by
    refine le_of_mul_le_mul_right ?_ hkpow_pos
    rwa [← Real.rpow_add hkpos, sub_add_cancel, Real.rpow_one]
  linarith

/-- The vector field $\partial_{x_1} - \alpha \partial_{x_2}$ agrees with the Fourier multiplier
associated to `vectorFieldSymbol α`. -/
theorem vectorFieldOp_eq_fourierMultiplier (α : ℂ) (u : TorusDist 2) :
    vectorFieldOp α u =
      fourierMultiplier (vectorFieldSymbol α)
        (hasIntrinsicOrder_vectorFieldSymbol α).exists_order u :=
  PaperLib.TorusDistribution.ext_fourierCoeff fun ξ ↦ by
    rw [fourierCoeff_vectorFieldOp, fourierCoeff_fourierMultiplier]

/-! ### 3. Non-Real Slopes, Rational Slopes, Algebraic Degree Bound, and Prime-Root Example -/

/-- When $\mathrm{Im}(\alpha) \neq 0$, the symbol $p(\xi) = i(\xi_1 - \alpha \xi_2)$ is
elliptic of order $1$. -/
theorem isEllipticSymbol_vectorField_of_im_ne_zero {α : ℂ} (hα : α.im ≠ 0) :
    IsEllipticSymbol (vectorFieldSymbol α) 1 := by
  rw [isEllipticSymbol_def]
  refine ⟨isSymbolOfOrder_vectorFieldSymbol α, ?_⟩
  have him_pos : 0 < |α.im| := abs_pos.2 hα
  let M : ℝ := 1 + (1 + |α.re|) / |α.im|
  have hM_pos : 0 < M := by positivity
  refine ⟨(2 * M)⁻¹, 1, by positivity, fun ξ hξ1 ↦ ?_⟩
  have hξne : ξ ≠ 0 := by
    intro h0
    rw [h0, l1Norm_zero] at hξ1
    linarith
  have hz_im : |α.im| * |(ξ 1 : ℝ)| ≤ ‖vectorFieldSymbol α ξ‖ := by
    rw [norm_vectorFieldSymbol]
    have him : ((ξ 0 : ℂ) - α * (ξ 1 : ℂ)).im = -(α.im * (ξ 1 : ℝ)) := by
      simp [Complex.sub_im, Complex.mul_im]
    calc |α.im| * |(ξ 1 : ℝ)|
        = |-(α.im * (ξ 1 : ℝ))| := by rw [abs_neg, abs_mul]
      _ = |((ξ 0 : ℂ) - α * (ξ 1 : ℂ)).im| := by rw [him]
      _ ≤ ‖(ξ 0 : ℂ) - α * (ξ 1 : ℂ)‖ := Complex.abs_im_le_norm _
  have hz_re : |(ξ 0 : ℝ) - α.re * (ξ 1 : ℝ)| ≤ ‖vectorFieldSymbol α ξ‖ := by
    rw [norm_vectorFieldSymbol]
    have hre : ((ξ 0 : ℂ) - α * (ξ 1 : ℂ)).re = (ξ 0 : ℝ) - α.re * (ξ 1 : ℝ) := by
      simp [Complex.sub_re, Complex.mul_re]
    rw [← hre]
    exact Complex.abs_re_le_norm _
  have h1_le : |(ξ 1 : ℝ)| ≤ ‖vectorFieldSymbol α ξ‖ / |α.im| := by
    rw [le_div_iff₀ him_pos, mul_comm]
    exact hz_im
  have h0_le :
      |(ξ 0 : ℝ)| ≤ ‖vectorFieldSymbol α ξ‖ + |α.re| * (‖vectorFieldSymbol α ξ‖ / |α.im|) := by
    have htri : |(ξ 0 : ℝ)| ≤ |(ξ 0 : ℝ) - α.re * (ξ 1 : ℝ)| + |α.re * (ξ 1 : ℝ)| := by
      have h := abs_add_le ((ξ 0 : ℝ) - α.re * (ξ 1 : ℝ)) (α.re * (ξ 1 : ℝ))
      simpa using h
    rw [abs_mul] at htri
    nlinarith [abs_nonneg α.re]
  have hl1_le : l1Norm ξ ≤ M * ‖vectorFieldSymbol α ξ‖ := by
    rw [l1Norm_fin2]
    dsimp only [M]
    have hsum : |(ξ 0 : ℝ)| + |(ξ 1 : ℝ)| ≤
        (1 + (1 + |α.re|) / |α.im|) * ‖vectorFieldSymbol α ξ‖ := by
      have heq : (1 + (1 + |α.re|) / |α.im|) * ‖vectorFieldSymbol α ξ‖ =
          ‖vectorFieldSymbol α ξ‖ + |α.re| * (‖vectorFieldSymbol α ξ‖ / |α.im|) +
            ‖vectorFieldSymbol α ξ‖ / |α.im| := by
        field_simp [him_pos.ne']
        ring
      linarith
    exact hsum
  have hl2_le : (1 + l2NormSq ξ) ^ ((1 : ℝ) / 2) ≤ 2 * l1Norm ξ := by
    have hsq : ((1 + l2NormSq ξ) ^ ((1 : ℝ) / 2)) ^ 2 ≤ (2 * l1Norm ξ) ^ 2 := by
      have hrpow : ((1 + l2NormSq ξ) ^ ((1 : ℝ) / 2)) ^ 2 = 1 + l2NormSq ξ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (one_add_l2NormSq_pos ξ).le]
        norm_num
      rw [hrpow, mul_pow]
      have h1 := one_add_l2NormSq_le_mul_l1Norm_sq hξne
      norm_num at h1
      nlinarith [sq_nonneg (l1Norm ξ)]
    have hnn1 : 0 ≤ (1 + l2NormSq ξ) ^ ((1 : ℝ) / 2) :=
      Real.rpow_nonneg (one_add_l2NormSq_pos ξ).le _
    have hnn2 : 0 ≤ 2 * l1Norm ξ := by linarith [l1Norm_nonneg ξ]
    nlinarith
  have hmul : (1 + l2NormSq ξ) ^ ((1 : ℝ) / 2) ≤ (2 * M) * ‖vectorFieldSymbol α ξ‖ := by
    calc (1 + l2NormSq ξ) ^ ((1 : ℝ) / 2)
        ≤ 2 * l1Norm ξ := hl2_le
      _ ≤ 2 * (M * ‖vectorFieldSymbol α ξ‖) := mul_le_mul_of_nonneg_left hl1_le (by norm_num)
      _ = (2 * M) * ‖vectorFieldSymbol α ξ‖ := by ring
  rw [← div_eq_inv_mul, div_le_iff₀ (by positivity)]
  linarith

/-- If $\mathrm{Im}(\alpha) \neq 0$, then $\partial_{x_1} - \alpha \partial_{x_2}$ is
GH-$0$. -/
theorem isGH_zero_vectorField_of_im_ne_zero {α : ℂ} (hα : α.im ≠ 0) :
    IsGH (vectorFieldSymbol α) (hasIntrinsicOrder_vectorFieldSymbol α).exists_order 1 0 :=
  isGH_zero_of_isEllipticSymbol (isEllipticSymbol_vectorField_of_im_ne_zero hα)
    (hasIntrinsicOrder_vectorFieldSymbol α)

/-- If $\mathrm{Im}(\alpha) \neq 0$, then $\mathrm{ind}_{GH}(\partial_{x_1} - \alpha
\partial_{x_2}) = 0$. -/
theorem indGH_vectorField_eq_zero_of_im_ne_zero {α : ℂ} (hα : α.im ≠ 0) :
    indGH (vectorFieldSymbol α) (hasIntrinsicOrder_vectorFieldSymbol α).exists_order 1 = 0 :=
  indGH_eq_zero_of_isEllipticSymbol (isEllipticSymbol_vectorField_of_im_ne_zero hα)
    (hasIntrinsicOrder_vectorFieldSymbol α)

/-- If $\alpha \in \mathbb{Q}$, then $\partial_{x_1} - \alpha \partial_{x_2}$ is not GH-$r$ for
any $r \ge 0$. -/
theorem not_isGH_vectorField_of_rat (q : ℚ) (r : ℝ) (hr : 0 ≤ r) :
    ¬ IsGH (vectorFieldSymbol (q : ℂ))
        (hasIntrinsicOrder_vectorFieldSymbol (q : ℂ)).exists_order 1 r := by
  intro hgh
  have hfin := ((isGH_iff_finite_zeros_and_lower_bound hr
    (hasIntrinsicOrder_vectorFieldSymbol (q : ℂ))).1 hgh).1
  let f : ℤ → (Fin 2 → ℤ) := fun k ↦ ![k * q.num, k * (q.den : ℤ)]
  have hfinj : Function.Injective f := by
    intro k₁ k₂ h
    have h1 : k₁ * (q.den : ℤ) = k₂ * (q.den : ℤ) := congrFun h 1
    exact mul_right_cancel₀ (Int.natCast_ne_zero.2 q.pos.ne') h1
  have hsub : Set.range f ⊆ {ξ : Fin 2 → ℤ | vectorFieldSymbol (q : ℂ) ξ = 0} := by
    rintro _ ⟨k, rfl⟩
    rw [Set.mem_ofPred_eq, vectorFieldSymbol_apply]
    have hq : (q : ℂ) * (q.den : ℂ) = (q.num : ℂ) := by
      exact_mod_cast Rat.mul_den_eq_num q
    dsimp [f]
    have hzero : ((k * q.num : ℤ) : ℂ) - (q : ℂ) * ((k * (q.den : ℤ) : ℤ) : ℂ) = 0 := by
      push_cast
      calc (k : ℂ) * (q.num : ℂ) - (q : ℂ) * ((k : ℂ) * (q.den : ℂ))
          = (k : ℂ) * ((q.num : ℂ) - (q : ℂ) * (q.den : ℂ)) := by ring
        _ = 0 := by rw [hq, sub_self, mul_zero]
    rw [hzero, mul_zero]
  exact (Set.infinite_range_of_injective hfinj) (hfin.subset hsub)

/-- If $\alpha \in \mathbb{Q}$, then $\mathrm{ind}_{GH}(\partial_{x_1} - \alpha \partial_{x_2})
= \infty$. -/
theorem indGH_vectorField_eq_top_of_rat (q : ℚ) :
    indGH (vectorFieldSymbol (q : ℂ))
      (hasIntrinsicOrder_vectorFieldSymbol (q : ℂ)).exists_order 1 = ⊤ :=
  (indGH_eq_top_iff _ _ _).2 (not_isGH_vectorField_of_rat q)

/-- If $\alpha \in \mathbb{R} \setminus \mathbb{Q}$ is algebraic over $\mathbb{Q}$ of degree $d$,
then $\partial_{x_1} - \alpha \partial_{x_2}$ is GH-$d$. -/
theorem isGH_degree_vectorField_of_isAlgebraic {α : ℝ}
    (hα : IsAlgebraic ℚ α) (hirr : Irrational α) :
    IsGH (vectorFieldSymbol (α : ℂ))
      (hasIntrinsicOrder_vectorFieldSymbol (α : ℂ)).exists_order 1
      ((minpoly ℚ α).natDegree : ℝ) := by
  obtain ⟨hdeg2, K, hK, hbd⟩ := liouville_approx_of_isAlgebraic hα hirr
  refine isGH_vectorField_of_diophantine_bound hirr (by exact_mod_cast (by omega : 1 ≤ _))
    ⟨K, hK, fun ξ₁ ξ₂ hξ₂ ↦ ?_⟩ (hasIntrinsicOrder_vectorFieldSymbol (α : ℂ))
  simpa [Real.rpow_natCast] using hbd ξ₁ ξ₂ hξ₂

/-- If $\alpha \in \mathbb{R} \setminus \mathbb{Q}$ is algebraic over $\mathbb{Q}$ of degree $d$,
then $\mathrm{ind}_{GH}(\partial_{x_1} - \alpha \partial_{x_2}) \le d$. -/
theorem indGH_vectorField_le_degree_of_isAlgebraic {α : ℝ}
    (hα : IsAlgebraic ℚ α) (hirr : Irrational α) :
    indGH (vectorFieldSymbol (α : ℂ))
      (hasIntrinsicOrder_vectorFieldSymbol (α : ℂ)).exists_order 1 ≤
        ENNReal.ofReal ((minpoly ℚ α).natDegree : ℝ) :=
  indGH_le_of_isGH (Nat.cast_nonneg _) (isGH_degree_vectorField_of_isAlgebraic hα hirr)

/-- For any integer $d \ge 2$ and prime $\lambda$, the vector field
$\partial_{x_1} - \lambda^{1/d} \partial_{x_2}$ is GH-$d$. -/
theorem isGH_vectorField_rpow_prime_inv {d lam : ℕ} (hd : 2 ≤ d) (hlam : lam.Prime) :
    IsGH (vectorFieldSymbol (((lam : ℝ) ^ ((d : ℝ)⁻¹) : ℝ) : ℂ))
      (hasIntrinsicOrder_vectorFieldSymbol (((lam : ℝ) ^ ((d : ℝ)⁻¹) : ℝ) : ℂ)).exists_order
      1 (d : ℝ) := by
  have h := isGH_degree_vectorField_of_isAlgebraic
    (isAlgebraic_rpow_prime_inv hd hlam) (irrational_rpow_prime_inv hd hlam)
  rwa [natDegree_minpoly_rpow_prime_inv hd hlam] at h

/-- For any integer $d \ge 2$ and prime $\lambda$, the vector field
$\partial_{x_1} - \lambda^{1/d} \partial_{x_2}$ has global hypoellipticity index at most $d$. -/
theorem indGH_vectorField_rpow_prime_inv_le {d lam : ℕ} (hd : 2 ≤ d) (hlam : lam.Prime) :
    indGH (vectorFieldSymbol (((lam : ℝ) ^ ((d : ℝ)⁻¹) : ℝ) : ℂ))
      (hasIntrinsicOrder_vectorFieldSymbol (((lam : ℝ) ^ ((d : ℝ)⁻¹) : ℝ) : ℂ)).exists_order 1 ≤
        ENNReal.ofReal (d : ℝ) :=
  indGH_le_of_isGH (Nat.cast_nonneg d) (isGH_vectorField_rpow_prime_inv hd hlam)

/-! ### 4. Roth's Theorem and Algebraic Irrational Index $2$ -/

/-- Integer-denominator formulation of Roth's theorem: for any real algebraic irrational $\alpha$
and $\varepsilon > 0$, there exists $A > 0$ such that
$|\alpha - \xi_1 / \xi_2| \ge A / |\xi_2|^{2 + \varepsilon}$ for all $\xi_1, \xi_2 \in \mathbb{Z}$
with $\xi_2 \neq 0$. -/
theorem roth_approx_int {α : ℝ} (hα : IsAlgebraic ℚ α) (hirr : Irrational α)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ A > (0 : ℝ), ∀ (ξ₁ ξ₂ : ℤ), ξ₂ ≠ 0 →
      A / |(ξ₂ : ℝ)| ^ (2 + ε) ≤ |α - (ξ₁ : ℝ) / (ξ₂ : ℝ)| := by
  obtain ⟨A, hA_pos, hA⟩ := hα.exists_pos_mul_rpow_neg_le_abs_sub_div hirr hε
  refine ⟨A, hA_pos, fun ξ₁ ξ₂ hξ₂ ↦ ?_⟩
  rcases lt_or_gt_of_ne hξ₂ with hneg | hpos
  · have hqpos : 0 < (-ξ₂).toNat := by omega
    have hqcast : ((-ξ₂).toNat : ℝ) = -(ξ₂ : ℝ) := by
      have h1 : ((-ξ₂).toNat : ℤ) = -ξ₂ := Int.toNat_of_nonneg (by omega)
      exact_mod_cast h1
    have hqabs : ((-ξ₂).toNat : ℝ) = |(ξ₂ : ℝ)| := by
      rw [hqcast, abs_of_neg (Int.cast_lt_zero.2 hneg)]
    have hbd := hA (-ξ₁) (-ξ₂).toNat hqpos
    rw [Real.rpow_neg (Nat.cast_nonneg _), ← div_eq_mul_inv, hqabs] at hbd
    have hdiv : ((-ξ₁ : ℤ) : ℝ) / |(ξ₂ : ℝ)| = (ξ₁ : ℝ) / (ξ₂ : ℝ) := by
      rw [← hqabs, hqcast, Int.cast_neg, neg_div_neg_eq]
    rwa [hdiv] at hbd
  · have hqpos : 0 < ξ₂.toNat := by omega
    have hqcast : (ξ₂.toNat : ℝ) = (ξ₂ : ℝ) := by
      have h1 : (ξ₂.toNat : ℤ) = ξ₂ := Int.toNat_of_nonneg (by omega)
      exact_mod_cast h1
    have hqabs : (ξ₂.toNat : ℝ) = |(ξ₂ : ℝ)| := by
      rw [hqcast, abs_of_pos (Int.cast_pos.2 hpos)]
    have hbd := hA ξ₁ ξ₂.toNat hqpos
    rw [Real.rpow_neg (Nat.cast_nonneg _), ← div_eq_mul_inv, hqcast] at hbd
    rwa [abs_of_pos (Int.cast_pos.2 hpos)]

/-- For every irrational $\alpha \in \mathbb{R}$ and $0 \le r < 2$, the vector field
$\partial_{x_1} - \alpha \partial_{x_2}$ is not GH-$r$. -/
theorem not_isGH_vectorField_of_lt_two {α : ℝ} (hirr : Irrational α)
    {r : ℝ} (hr0 : 0 ≤ r) (hr2 : r < 2) :
    ¬ IsGH (vectorFieldSymbol (α : ℂ))
        (hasIntrinsicOrder_vectorFieldSymbol (α : ℂ)).exists_order 1 r := by
  have hinf_rat := hirr.infinite_rat_abs_sub_lt_inv_den_sq
  let f : ℚ → ℤ × ℤ := fun q ↦ (q.num, (q.den : ℤ))
  have hfinj : Function.Injective f := fun q₁ q₂ h ↦
    Rat.ext (congrArg Prod.fst h) (Int.ofNat.inj (congrArg Prod.snd h))
  have hinf_int : {pq : ℤ × ℤ | 0 < pq.2 ∧
      |α - (pq.1 : ℝ) / (pq.2 : ℝ)| < (pq.2 : ℝ) ^ (-(2 : ℝ))}.Infinite := by
    refine (hinf_rat.image hfinj.injOn).mono ?_
    rintro _ ⟨q, hq, rfl⟩
    refine ⟨Int.natCast_pos.2 q.pos, ?_⟩
    have hcast : ((q.num : ℤ) : ℝ) / (((q.den : ℤ) : ℝ)) = (q : ℝ) := by
      rw [Int.cast_natCast, Rat.cast_def]
    rw [hcast, Int.cast_natCast]
    exact hq
  exact not_isGH_of_infinite_upper_bound (by norm_num : (0 : ℝ) < 2)
    (hasIntrinsicOrder_vectorFieldSymbol (α : ℂ))
    (infinite_small_vectorFieldSymbol_of_infinite_approx (by norm_num : (1 : ℝ) ≤ 2) hinf_int)
    r hr0 hr2

/-- For every irrational $\alpha \in \mathbb{R}$,
$\mathrm{ind}_{GH}(\partial_{x_1} - \alpha \partial_{x_2}) \ge 2$. -/
theorem two_le_indGH_vectorField_of_irrational {α : ℝ} (hirr : Irrational α) :
    2 ≤ indGH (vectorFieldSymbol (α : ℂ))
      (hasIntrinsicOrder_vectorFieldSymbol (α : ℂ)).exists_order 1 := by
  rw [le_indGH_iff]
  intro r hr hgh
  have h2le : 2 ≤ r := by
    by_contra hlt
    push Not at hlt
    exact not_isGH_vectorField_of_lt_two hirr hr hlt hgh
  calc (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    _ ≤ ENNReal.ofReal r := ENNReal.ofReal_le_ofReal h2le

/-- For every real algebraic irrational $\alpha$,
$\mathrm{ind}_{GH}(\partial_{x_1} - \alpha \partial_{x_2}) = 2$. -/
theorem indGH_vectorField_eq_two_of_isAlgebraic {α : ℝ}
    (hα : IsAlgebraic ℚ α) (hirr : Irrational α) :
    indGH (vectorFieldSymbol (α : ℂ))
      (hasIntrinsicOrder_vectorFieldSymbol (α : ℂ)).exists_order 1 = 2 := by
  refine le_antisymm ?_ (two_le_indGH_vectorField_of_irrational hirr)
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  have hδpos : (0 : ℝ) < (δ : ℝ) := NNReal.coe_pos.2 hδ
  have hgh : IsGH (vectorFieldSymbol (α : ℂ))
      (hasIntrinsicOrder_vectorFieldSymbol (α : ℂ)).exists_order 1 (2 + (δ : ℝ)) :=
    isGH_vectorField_of_diophantine_bound hirr (by linarith)
      (roth_approx_int hα hirr hδpos) (hasIntrinsicOrder_vectorFieldSymbol (α : ℂ))
  calc indGH (vectorFieldSymbol (α : ℂ))
        (hasIntrinsicOrder_vectorFieldSymbol (α : ℂ)).exists_order 1
      ≤ ENNReal.ofReal (2 + (δ : ℝ)) := indGH_le_of_isGH (by linarith) hgh
    _ = ENNReal.ofReal 2 + ENNReal.ofReal (δ : ℝ) := ENNReal.ofReal_add (by norm_num) hδpos.le
    _ = 2 + (δ : ℝ≥0∞) := by rw [ENNReal.ofReal_coe_nnreal]; norm_num

/-- If $\alpha \in \mathbb{R}$ is an algebraic number of degree $2$, then
$\partial_{x_1} - \alpha \partial_{x_2}$ is GH-$2$. -/
theorem isGH_two_vectorField_of_natDegree_eq_two {α : ℝ}
    (hα : IsAlgebraic ℚ α) (hdeg : (minpoly ℚ α).natDegree = 2) :
    IsGH (vectorFieldSymbol (α : ℂ))
      (hasIntrinsicOrder_vectorFieldSymbol (α : ℂ)).exists_order 1 2 := by
  have hirr : Irrational α := irrational_of_natDegree_minpoly_eq_two hdeg
  have h := isGH_degree_vectorField_of_isAlgebraic hα hirr
  rw [hdeg] at h
  simpa using h

/-! ### 5. Irrationality Exponent, Liouville Numbers, and Almost-Everywhere Index $2$ -/

/-- If $\alpha \in \mathbb{R}$ is irrational and $\mu(\alpha) < r$, then
$\partial_{x_1} - \alpha \partial_{x_2}$ is GH-$r$. -/
theorem isGH_vectorField_of_irrationalityExponent_lt {α : ℝ} (hirr : Irrational α)
    {r : ℝ} (hr : TauCeti.irrationalityExponent α < ENNReal.ofReal r) :
    IsGH (vectorFieldSymbol (α : ℂ))
      (hasIntrinsicOrder_vectorFieldSymbol (α : ℂ)).exists_order 1 r := by
  have htop : TauCeti.irrationalityExponent α ≠ ⊤ := ne_top_of_lt hr
  let μ : ℝ := (TauCeti.irrationalityExponent α).toReal
  have hμ_eq : ENNReal.ofReal μ = TauCeti.irrationalityExponent α := ENNReal.ofReal_toReal htop
  have h2le : (2 : ℝ≥0∞) ≤ ENNReal.ofReal μ := by
    rw [hμ_eq]
    exact (TauCeti.two_le_irrationalityExponent_iff α).2 hirr
  have h2lt : (2 : ℝ≥0∞) < ENNReal.ofReal r := lt_of_le_of_lt h2le (by rwa [hμ_eq])
  have hrpos : 0 < r := by
    by_contra hle
    push Not at hle
    rw [ENNReal.ofReal_of_nonpos hle] at h2lt
    exact not_lt_zero h2lt
  have hμr : μ < r := (ENNReal.ofReal_lt_ofReal_iff hrpos).1 (by rwa [hμ_eq])
  have hμ2 : 2 ≤ μ := by
    have h2' : ENNReal.ofReal 2 ≤ ENNReal.ofReal μ := by simpa using h2le
    by_contra hlt
    push Not at hlt
    by_cases hμ0 : μ ≤ 0
    · rw [ENNReal.ofReal_of_nonpos hμ0] at h2le
      exact absurd h2le (by norm_num)
    · push Not at hμ0
      linarith [(ENNReal.ofReal_le_ofReal_iff hμ0.le).1 h2']
  have hε : 0 < r - μ := sub_pos.2 hμr
  have hA := exists_const_abs_sub_div_ge_of_irrationalityExponent_le hirr (le_of_eq hμ_eq.symm) hε
  rw [add_sub_cancel] at hA
  exact isGH_vectorField_of_diophantine_bound hirr (by linarith) hA
    (hasIntrinsicOrder_vectorFieldSymbol (α : ℂ))

/-- For every irrational $\alpha \in \mathbb{R}$,
$\mathrm{ind}_{GH}(\partial_{x_1} - \alpha \partial_{x_2}) = \mu(\alpha)$. -/
theorem indGH_vectorField_eq_irrationalityExponent {α : ℝ} (hirr : Irrational α) :
    indGH (vectorFieldSymbol (α : ℂ))
      (hasIntrinsicOrder_vectorFieldSymbol (α : ℂ)).exists_order 1 =
        TauCeti.irrationalityExponent α := by
  apply le_antisymm
  · by_cases htop : TauCeti.irrationalityExponent α = ⊤
    · rw [htop]; exact le_top
    · let μ : ℝ := (TauCeti.irrationalityExponent α).toReal
      have hμ_eq : ENNReal.ofReal μ = TauCeti.irrationalityExponent α := ENNReal.ofReal_toReal htop
      have hμ_nn : 0 ≤ μ := ENNReal.toReal_nonneg
      refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
      have hδpos : (0 : ℝ) < (δ : ℝ) := NNReal.coe_pos.2 hδ
      have hlt : TauCeti.irrationalityExponent α < ENNReal.ofReal (μ + (δ : ℝ)) := by
        rw [← hμ_eq]
        exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
      have hgh := isGH_vectorField_of_irrationalityExponent_lt hirr hlt
      calc indGH (vectorFieldSymbol (α : ℂ))
            (hasIntrinsicOrder_vectorFieldSymbol (α : ℂ)).exists_order 1
          ≤ ENNReal.ofReal (μ + (δ : ℝ)) := indGH_le_of_isGH (by linarith) hgh
        _ = ENNReal.ofReal μ + ENNReal.ofReal (δ : ℝ) := ENNReal.ofReal_add hμ_nn hδpos.le
        _ = TauCeti.irrationalityExponent α + (δ : ℝ≥0∞) := by
            rw [hμ_eq, ENNReal.ofReal_coe_nnreal]
  · by_contra hlt
    push Not at hlt
    have hfin : indGH (vectorFieldSymbol (α : ℂ))
        (hasIntrinsicOrder_vectorFieldSymbol (α : ℂ)).exists_order 1 ≠ ⊤ := ne_top_of_lt hlt
    let s : ℝ := (indGH (vectorFieldSymbol (α : ℂ))
      (hasIntrinsicOrder_vectorFieldSymbol (α : ℂ)).exists_order 1).toReal
    have hs_eq : ENNReal.ofReal s = indGH (vectorFieldSymbol (α : ℂ))
        (hasIntrinsicOrder_vectorFieldSymbol (α : ℂ)).exists_order 1 := ENNReal.ofReal_toReal hfin
    have h2le : (2 : ℝ≥0∞) ≤ ENNReal.ofReal s := by
      rw [hs_eq]
      exact two_le_indGH_vectorField_of_irrational hirr
    have hs2 : 2 ≤ s := by
      have h2' : ENNReal.ofReal 2 ≤ ENNReal.ofReal s := by simpa using h2le
      exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1 h2'
    have hex : ∃ τ : ℝ, s < τ ∧ ENNReal.ofReal τ < TauCeti.irrationalityExponent α := by
      by_cases htop : TauCeti.irrationalityExponent α = ⊤
      · refine ⟨s + 1, by linarith, ?_⟩
        rw [htop]
        exact ENNReal.ofReal_lt_top
      · let μ : ℝ := (TauCeti.irrationalityExponent α).toReal
        have hμ_eq : ENNReal.ofReal μ = TauCeti.irrationalityExponent α :=
          ENNReal.ofReal_toReal htop
        have hpos : 0 < μ := ENNReal.toReal_pos (ne_of_gt (lt_of_le_of_lt bot_le hlt)) htop
        have hslt : s < μ := by
          have h' : ENNReal.ofReal s < ENNReal.ofReal μ := by rwa [hs_eq, hμ_eq]
          exact (ENNReal.ofReal_lt_ofReal_iff hpos).1 h'
        refine ⟨(s + μ) / 2, by linarith, ?_⟩
        rw [← hμ_eq]
        exact (ENNReal.ofReal_lt_ofReal_iff hpos).2 (by linarith)
    obtain ⟨τ, hsτ, hτlt⟩ := hex
    have hinf_int := infinite_int_approx_of_lt_irrationalityExponent hτlt
    have hτ_le := le_indGH_of_infinite_upper_bound (by linarith : 0 < τ)
      (hasIntrinsicOrder_vectorFieldSymbol (α : ℂ))
      (infinite_small_vectorFieldSymbol_of_infinite_approx (by linarith : 1 ≤ τ) hinf_int)
    rw [← hs_eq, ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at hτ_le
    linarith

/-- If $\alpha \in \mathbb{R}$ is a Liouville number, then
$\mathrm{ind}_{GH}(\partial_{x_1} - \alpha \partial_{x_2}) = \infty$. -/
theorem indGH_vectorField_eq_top_of_liouville {α : ℝ} (hL : Liouville α) :
    indGH (vectorFieldSymbol (α : ℂ))
      (hasIntrinsicOrder_vectorFieldSymbol (α : ℂ)).exists_order 1 = ⊤ := by
  rw [indGH_vectorField_eq_irrationalityExponent hL.irrational,
    (TauCeti.irrationalityExponent_eq_top_iff α).2 hL]

/-- For Lebesgue-almost every $\alpha \in \mathbb{R}$,
$\mathrm{ind}_{GH}(\partial_{x_1} - \alpha \partial_{x_2}) = 2$. -/
theorem ae_indGH_vectorField_eq_two :
    ∀ᵐ α : ℝ,
      indGH (vectorFieldSymbol (α : ℂ))
        (hasIntrinsicOrder_vectorFieldSymbol (α : ℂ)).exists_order 1 = 2 := by
  filter_upwards [TauCeti.ae_irrationalityExponent_eq_two] with α hα
  have hirr : Irrational α := (TauCeti.two_le_irrationalityExponent_iff α).1 (by rw [hα])
  rw [indGH_vectorField_eq_irrationalityExponent hirr, hα]

/-! ### 6. Complete GH/GS Characterization and Introduction Theorem -/

/-- Complete GH and GS characterization for $\partial_{x_1} - \alpha \partial_{x_2}$ when
$\mathrm{Im}(\alpha) \neq 0$. -/
theorem vectorField_im_ne_zero_char {α : ℂ} (hα : α.im ≠ 0) :
    indGH (vectorFieldSymbol α) (hasIntrinsicOrder_vectorFieldSymbol α).exists_order 1 = 0 ∧
    indGS (vectorFieldSymbol α) (hasIntrinsicOrder_vectorFieldSymbol α).exists_order 1 = 0 ∧
    IsGH (vectorFieldSymbol α) (hasIntrinsicOrder_vectorFieldSymbol α).exists_order 1 0 ∧
    IsGS (vectorFieldSymbol α) (hasIntrinsicOrder_vectorFieldSymbol α).exists_order 1 0 :=
  ⟨indGH_vectorField_eq_zero_of_im_ne_zero hα,
    indGS_eq_zero_of_isEllipticSymbol (isEllipticSymbol_vectorField_of_im_ne_zero hα)
      (hasIntrinsicOrder_vectorFieldSymbol α),
    isGH_zero_vectorField_of_im_ne_zero hα,
    isGS_zero_of_isEllipticSymbol (isEllipticSymbol_vectorField_of_im_ne_zero hα)
      (hasIntrinsicOrder_vectorFieldSymbol α)⟩

/-- Complete GH and GS characterization for $\partial_{x_1} - q \partial_{x_2}$ when
$q \in \mathbb{Q}$: $\mathrm{ind}_{GH} = \infty$, $\mathrm{ind}_{GS} = 1$, and the operator
is GS-$1$. -/
theorem vectorField_rat_char (q : ℚ) :
    indGH (vectorFieldSymbol (q : ℂ))
      (hasIntrinsicOrder_vectorFieldSymbol (q : ℂ)).exists_order 1 = ⊤ ∧
    indGS (vectorFieldSymbol (q : ℂ))
      (hasIntrinsicOrder_vectorFieldSymbol (q : ℂ)).exists_order 1 = 1 ∧
    IsGS (vectorFieldSymbol (q : ℂ))
      (hasIntrinsicOrder_vectorFieldSymbol (q : ℂ)).exists_order 1 1 := by
  have hgs : IsGS (vectorFieldSymbol (q : ℂ))
      (hasIntrinsicOrder_vectorFieldSymbol (q : ℂ)).exists_order 1 1 := by
    rw [isGS_iff_lower_bound zero_le_one (hasIntrinsicOrder_vectorFieldSymbol (q : ℂ))]
    have hden_pos : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.2 q.pos
    refine ⟨(q.den : ℝ)⁻¹, inv_pos.2 hden_pos, fun ξ _ hpne ↦ ?_⟩
    rw [sub_self, Real.rpow_zero, mul_one,
      show (q : ℂ) = ((q : ℝ) : ℂ) by simp, norm_vectorFieldSymbol_real]
    have hnum_ne : (q.den : ℤ) * ξ 0 - q.num * ξ 1 ≠ 0 := by
      intro h0
      apply hpne
      rw [vectorFieldSymbol_apply]
      have hq : (q : ℂ) * (q.den : ℂ) = (q.num : ℂ) := by
        exact_mod_cast Rat.mul_den_eq_num q
      have h0c : (q.den : ℂ) * ((ξ 0 : ℂ) - (q : ℂ) * (ξ 1 : ℂ)) = 0 := by
        have h0' : ((q.den : ℤ) * ξ 0 - q.num * ξ 1 : ℂ) = 0 := by exact_mod_cast h0
        calc (q.den : ℂ) * ((ξ 0 : ℂ) - (q : ℂ) * (ξ 1 : ℂ))
            = (q.den : ℂ) * (ξ 0 : ℂ) - ((q : ℂ) * (q.den : ℂ)) * (ξ 1 : ℂ) := by ring
          _ = (q.den : ℂ) * (ξ 0 : ℂ) - (q.num : ℂ) * (ξ 1 : ℂ) := by rw [hq]
          _ = ((q.den : ℤ) * ξ 0 - q.num * ξ 1 : ℂ) := by push_cast; ring
          _ = 0 := h0'
      have hden_ne : (q.den : ℂ) ≠ 0 := Nat.cast_ne_zero.2 q.pos.ne'
      have hsub0 : (ξ 0 : ℂ) - (q : ℂ) * (ξ 1 : ℂ) = 0 :=
        (mul_eq_zero.1 h0c).resolve_left hden_ne
      rw [hsub0, mul_zero]
    have h1le : (1 : ℝ) ≤ |((q.den : ℤ) * ξ 0 - q.num * ξ 1 : ℝ)| := by
      have hz : (1 : ℤ) ≤ |(q.den : ℤ) * ξ 0 - q.num * ξ 1| := Int.one_le_abs hnum_ne
      exact_mod_cast hz
    have hfac : (ξ 0 : ℝ) - (q : ℝ) * (ξ 1 : ℝ) =
        (q.den : ℝ)⁻¹ * ((q.den : ℤ) * ξ 0 - q.num * ξ 1 : ℝ) := by
      have hq : (q : ℝ) * (q.den : ℝ) = (q.num : ℝ) := by
        exact_mod_cast Rat.mul_den_eq_num q
      field_simp [hden_pos.ne']
      push_cast
      calc ((ξ 0 : ℝ) - (q : ℝ) * (ξ 1 : ℝ)) * (q.den : ℝ)
          = (q.den : ℝ) * (ξ 0 : ℝ) - ((q : ℝ) * (q.den : ℝ)) * (ξ 1 : ℝ) := by ring
        _ = (q.den : ℝ) * (ξ 0 : ℝ) - (q.num : ℝ) * (ξ 1 : ℝ) := by rw [hq]
        _ = (ξ 0 : ℝ) * (q.den : ℝ) - (ξ 1 : ℝ) * (q.num : ℝ) := by ring
    rw [hfac, abs_mul, abs_of_pos (inv_pos.2 hden_pos)]
    calc (q.den : ℝ)⁻¹ = (q.den : ℝ)⁻¹ * 1 := (mul_one _).symm
      _ ≤ (q.den : ℝ)⁻¹ * |((q.den : ℤ) * ξ 0 - q.num * ξ 1 : ℝ)| :=
          mul_le_mul_of_nonneg_left h1le (inv_nonneg.2 hden_pos.le)
  have hindGS : indGS (vectorFieldSymbol (q : ℂ))
      (hasIntrinsicOrder_vectorFieldSymbol (q : ℂ)).exists_order 1 = 1 := by
    apply le_antisymm
    · simpa using indGS_le_of_isGS zero_le_one hgs
    · let f : ℕ → (Fin 2 → ℤ) :=
        fun k ↦ ![1 + ((k + 1 : ℕ) : ℤ) * q.num, ((k + 1 : ℕ) : ℤ) * (q.den : ℤ)]
      have hfinj : Function.Injective f := by
        intro k₁ k₂ h
        have h1 : ((k₁ + 1 : ℕ) : ℤ) * (q.den : ℤ) = ((k₂ + 1 : ℕ) : ℤ) * (q.den : ℤ) :=
          congrFun h 1
        have h2 : ((k₁ + 1 : ℕ) : ℤ) = ((k₂ + 1 : ℕ) : ℤ) :=
          mul_right_cancel₀ (Int.natCast_ne_zero.2 q.pos.ne') h1
        omega
      have hinf : {ξ : Fin 2 → ℤ | ξ ≠ 0 ∧ 0 < ‖vectorFieldSymbol (q : ℂ) ξ‖ ∧
          ‖vectorFieldSymbol (q : ℂ) ξ‖ ≤ 1 * (l1Norm ξ) ^ ((1 : ℝ) - 1)}.Infinite := by
        refine (Set.infinite_range_of_injective hfinj).mono ?_
        rintro _ ⟨k, rfl⟩
        have hfne : f k ≠ 0 := by
          intro h0
          have h1 : ((k + 1 : ℕ) : ℤ) * (q.den : ℤ) = 0 := congrFun h0 1
          have hpos : (0 : ℤ) < ((k + 1 : ℕ) : ℤ) * (q.den : ℤ) := by
            have hk : (0 : ℤ) < ((k + 1 : ℕ) : ℤ) := by positivity
            have hd : (0 : ℤ) < (q.den : ℤ) := Int.natCast_pos.2 q.pos
            exact mul_pos hk hd
          linarith
        have hval : ‖vectorFieldSymbol (q : ℂ) (f k)‖ = 1 := by
          rw [show (q : ℂ) = ((q : ℝ) : ℂ) by simp, norm_vectorFieldSymbol_real]
          dsimp [f]
          have hq : (q : ℝ) * (q.den : ℝ) = (q.num : ℝ) := by
            exact_mod_cast Rat.mul_den_eq_num q
          have heq : ((1 + ((k : ℤ) + 1) * q.num : ℤ) : ℝ) -
              (q : ℝ) * ((((k : ℤ) + 1) * (q.den : ℤ) : ℤ) : ℝ) = 1 := by
            push_cast
            calc (1 : ℝ) + ((k : ℝ) + 1) * (q.num : ℝ) -
                  (q : ℝ) * (((k : ℝ) + 1) * (q.den : ℝ))
                = 1 + ((k : ℝ) + 1) * ((q.num : ℝ) - (q : ℝ) * (q.den : ℝ)) := by ring
              _ = 1 := by rw [hq, sub_self, mul_zero, add_zero]
          rw [heq, abs_one]
        refine ⟨hfne, by rw [hval]; norm_num, ?_⟩
        rw [hval, sub_self, Real.rpow_zero, mul_one]
      simpa using le_indGS_of_infinite_upper_bound zero_lt_one
        (hasIntrinsicOrder_vectorFieldSymbol (q : ℂ)) ⟨1, zero_lt_one, hinf⟩
  exact ⟨indGH_vectorField_eq_top_of_rat q, hindGS, hgs⟩

/-- Complete GH and GS characterization for $\partial_{x_1} - \alpha \partial_{x_2}$ when
$\alpha \in \mathbb{R} \setminus \mathbb{Q}$: both indices equal $\mu(\alpha)$, and if $\alpha$
is quadratic algebraic then the operator is both GH-$2$ and GS-$2$. -/
theorem vectorField_irrational_char {α : ℝ} (hirr : Irrational α) :
    indGH (vectorFieldSymbol (α : ℂ))
      (hasIntrinsicOrder_vectorFieldSymbol (α : ℂ)).exists_order 1 =
        TauCeti.irrationalityExponent α ∧
    indGS (vectorFieldSymbol (α : ℂ))
      (hasIntrinsicOrder_vectorFieldSymbol (α : ℂ)).exists_order 1 =
        TauCeti.irrationalityExponent α ∧
    (IsAlgebraic ℚ α ∧ (minpoly ℚ α).natDegree = 2 →
      IsGH (vectorFieldSymbol (α : ℂ))
        (hasIntrinsicOrder_vectorFieldSymbol (α : ℂ)).exists_order 1 2 ∧
      IsGS (vectorFieldSymbol (α : ℂ))
        (hasIntrinsicOrder_vectorFieldSymbol (α : ℂ)).exists_order 1 2) := by
  have hindGH := indGH_vectorField_eq_irrationalityExponent hirr
  have hindGS : indGS (vectorFieldSymbol (α : ℂ))
      (hasIntrinsicOrder_vectorFieldSymbol (α : ℂ)).exists_order 1 =
        TauCeti.irrationalityExponent α := by
    rw [indGS_eq_indGH_of_finite_zeros (hasIntrinsicOrder_vectorFieldSymbol (α : ℂ))
      (finite_zeros_vectorFieldSymbol_of_irrational hirr), hindGH]
  refine ⟨hindGH, hindGS, fun ⟨hα, hdeg⟩ ↦ ?_⟩
  have hgh := isGH_two_vectorField_of_natDegree_eq_two hα hdeg
  exact ⟨hgh, isGS_of_isGH (by norm_num) (hasIntrinsicOrder_vectorFieldSymbol (α : ℂ)) hgh⟩

/-- Four-case global hypoellipticity characterization for the vector field
$\partial_{x_1} - \alpha \partial_{x_2}$ on $\mathbb{T}^2$. -/
theorem vectorField_gh_intro_characterization :
    (∀ α : ℂ, α.im ≠ 0 →
      IsGH (vectorFieldSymbol α) (hasIntrinsicOrder_vectorFieldSymbol α).exists_order 1 0) ∧
    (∀ α : ℂ, ((∃ q : ℚ, α = (q : ℂ)) ∨ (∃ x : ℝ, α = (x : ℂ) ∧ Liouville x)) →
      ∀ r : ℝ, 0 ≤ r →
        ¬ IsGH (vectorFieldSymbol α) (hasIntrinsicOrder_vectorFieldSymbol α).exists_order 1 r) ∧
    (∀ x : ℝ, IsAlgebraic ℚ x → Irrational x → ∀ r : ℝ, 2 < r →
      IsGH (vectorFieldSymbol (x : ℂ))
        (hasIntrinsicOrder_vectorFieldSymbol (x : ℂ)).exists_order 1 r) ∧
    (∀ x : ℝ, Transcendental ℚ x → TauCeti.irrationalityExponent x < ⊤ →
      ∀ r : ℝ, TauCeti.irrationalityExponent x < ENNReal.ofReal r →
        IsGH (vectorFieldSymbol (x : ℂ))
          (hasIntrinsicOrder_vectorFieldSymbol (x : ℂ)).exists_order 1 r) := by
  refine ⟨fun _ hα ↦ isGH_zero_vectorField_of_im_ne_zero hα, ?_, ?_, ?_⟩
  · rintro α (⟨q, rfl⟩ | ⟨x, rfl, hL⟩) r hr
    · exact not_isGH_vectorField_of_rat q r hr
    · exact (indGH_eq_top_iff _ _ _).1 (indGH_vectorField_eq_top_of_liouville hL) r hr
  · intro x hx hirr r hr
    have hε : 0 < r - 2 := sub_pos.2 hr
    have hA := roth_approx_int hx hirr hε
    rw [add_sub_cancel] at hA
    exact isGH_vectorField_of_diophantine_bound hirr (by linarith) hA
      (hasIntrinsicOrder_vectorFieldSymbol (x : ℂ))
  · intro x htrans _ r hr
    have hirr : Irrational x := by
      rintro ⟨q, rfl⟩
      exact htrans (isAlgebraic_algebraMap q)
    exact isGH_vectorField_of_irrationalityExponent_lt hirr hr

/-! ### 7. Explicit Applications: Euler's Number $e$ and Bounded Irrationality Measure -/

/-- For Euler's number $e$, the vector field $\partial_{x_1} - e \partial_{x_2}$ satisfies
$\mathrm{ind}_{GH} = \mathrm{ind}_{GS} = 2$. -/
theorem vectorField_exp_one_indices :
    indGH (vectorFieldSymbol (Real.exp 1 : ℂ))
      (hasIntrinsicOrder_vectorFieldSymbol (Real.exp 1 : ℂ)).exists_order 1 = 2 ∧
    indGS (vectorFieldSymbol (Real.exp 1 : ℂ))
      (hasIntrinsicOrder_vectorFieldSymbol (Real.exp 1 : ℂ)).exists_order 1 = 2 := by
  have hirr : Irrational (Real.exp 1) := by simpa using irrational_exp_nat 1 one_pos
  have hchar := vectorField_irrational_char hirr
  rw [irrationalityExponent_exp_one] at hchar
  exact ⟨hchar.1, hchar.2.1⟩

/-- If $\alpha \in \mathbb{R}$ is irrational with irrationality exponent $\mu(\alpha) = \mu$,
then $\mathrm{ind}_{GH}(\partial_{x_1} - \alpha \partial_{x_2}) =
\mathrm{ind}_{GS}(\partial_{x_1} - \alpha \partial_{x_2}) = \mu$. -/
theorem vectorField_indices_of_irrationalityExponent_eq {α : ℝ} (hirr : Irrational α)
    {μ : ℝ≥0∞} (hμ : TauCeti.irrationalityExponent α = μ) :
    indGH (vectorFieldSymbol (α : ℂ))
      (hasIntrinsicOrder_vectorFieldSymbol (α : ℂ)).exists_order 1 = μ ∧
    indGS (vectorFieldSymbol (α : ℂ))
      (hasIntrinsicOrder_vectorFieldSymbol (α : ℂ)).exists_order 1 = μ := by
  have hchar := vectorField_irrational_char hirr
  rw [hμ] at hchar
  exact ⟨hchar.1, hchar.2.1⟩

/-- If $\alpha \in \mathbb{R}$ is irrational with $\mu(\alpha) \le M$, then
$2 \le \mathrm{ind}_{GH} = \mathrm{ind}_{GS} \le M$, and every distributional solution of
$(\partial_{x_1} - \alpha \partial_{x_2}) u \in H^k(\mathbb{T}^2)$ satisfies
$u \in H^{k + 1 - (M + \varepsilon)}(\mathbb{T}^2)$ for every $\varepsilon > 0$. -/
theorem vectorField_regularity_of_irrationalityExponent_le {α : ℝ} (hirr : Irrational α)
    {M : ℝ} (hM : TauCeti.irrationalityExponent α ≤ ENNReal.ofReal M) :
    (2 : ℝ≥0∞) ≤ indGH (vectorFieldSymbol (α : ℂ))
        (hasIntrinsicOrder_vectorFieldSymbol (α : ℂ)).exists_order 1 ∧
    indGH (vectorFieldSymbol (α : ℂ))
        (hasIntrinsicOrder_vectorFieldSymbol (α : ℂ)).exists_order 1 =
      indGS (vectorFieldSymbol (α : ℂ))
        (hasIntrinsicOrder_vectorFieldSymbol (α : ℂ)).exists_order 1 ∧
    indGS (vectorFieldSymbol (α : ℂ))
        (hasIntrinsicOrder_vectorFieldSymbol (α : ℂ)).exists_order 1 ≤ ENNReal.ofReal M ∧
    ∀ (k ε : ℝ), 0 < ε → ∀ u : TorusDist 2,
      MemSobolev k (vectorFieldOp (α : ℂ) u) → MemSobolev (k + 1 - (M + ε)) u := by
  have hchar := vectorField_irrational_char hirr
  have h2le : (2 : ℝ≥0∞) ≤ ENNReal.ofReal M :=
    ((TauCeti.two_le_irrationalityExponent_iff α).2 hirr).trans hM
  have hMpos : 0 < M := by
    by_contra hle
    push Not at hle
    rw [ENNReal.ofReal_of_nonpos hle] at h2le
    exact absurd h2le (by norm_num)
  refine ⟨two_le_indGH_vectorField_of_irrational hirr,
    by rw [hchar.1, hchar.2.1], by rw [hchar.2.1]; exact hM, fun k ε hε u hu ↦ ?_⟩
  have hlt : TauCeti.irrationalityExponent α < ENNReal.ofReal (M + ε) :=
    lt_of_le_of_lt hM ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith))
  have hgh := isGH_vectorField_of_irrationalityExponent_lt hirr hlt
  rw [vectorFieldOp_eq_fourierMultiplier] at hu
  exact (isGH_iff _ _ _ _).1 hgh k u hu

end Papers.arxiv_2503_17466

end
