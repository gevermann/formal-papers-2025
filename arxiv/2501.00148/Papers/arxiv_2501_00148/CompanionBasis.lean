module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natig Atakishiyev, "On the eigenvectors of
   the 5D discrete Fourier transform number operator in Newtonian basis", arXiv:2501.00148 (v1),
   https://arxiv.org/abs/2501.00148v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_00148.HigherEigenvectors
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring


/-!
# Companion Number Operator, Mixing Parameter, and Discrete Recurrences (`arXiv:2501.00148v1`)

This module formalizes Section 4, Steps $1^\circ$ and $2^\circ$ of `arXiv:2501.00148v1`:

1. The companion discrete number operator $\mathcal{N}_5^{(s)} = A_5 A_5^{\intercal}$, the mixing
   angle $\varphi = \arctan(s_1^2 / 4)$ and parameter $\eta = \cos\varphi = 4 / \sqrt{21 - 5 c_2}$,
   and the orthonormal eigenvectors $g_0, g_1, g_2, g_3, g_4$ of $\mathcal{N}_5^{(s)}$.
2. The discrete ladder-power formula $f_n = (\eta \prod_{k=1}^n \lambda_k^{1/2})^{-1}
   (A_5^{\intercal})^n f_0$ for $n = 1, 2, 3, 4$, the three-term recurrence relations at
   $n = 2, 3$, and the four-term recurrence relation at $n = 1$.

## Main declarations

* `Papers.arxiv_2501_00148.N₅Sym`: the companion operator
  $\mathcal{N}_5^{(s)} = A_5 A_5^{\intercal}$.
* `Papers.arxiv_2501_00148.mixAngle`, `Papers.arxiv_2501_00148.η`: the mixing angle $\varphi$
  and parameter $\eta = \cos\varphi$.
* `Papers.arxiv_2501_00148.companionEigenvec`: the orthonormal eigenvectors $g_0, \dots, g_4$ of
  $\mathcal{N}_5^{(s)}$.
* `Papers.arxiv_2501_00148.eigenvec_succ_eq_A₅_transpose_pow_f₀`: discrete ladder-power
  representation of $f_n$ for $n = 1, 2, 3, 4$.
* `Papers.arxiv_2501_00148.three_term_recurrence_two`,
  `Papers.arxiv_2501_00148.three_term_recurrence_three`,
  `Papers.arxiv_2501_00148.four_term_recurrence_one`: three-term and four-term recurrences.

## Source correspondence

* Section 4, Step $1^\circ$ (`\label{N{s}}`): `N₅Sym`, `N₅Sym_def`, `mixAngle`, `η`,
  `cos_mixAngle_eq_η`, `sin_mixAngle_eq`, `s_one_sq_div_four_eq`, `η_eq_two_s_two_div_sqrt`,
  `companionEigenvec`, `N₅Sym_mulVec_companionEigenvec`, `companionEigenvec_orthonormal`.
* Section 4, Step $2^\circ$ (`\label{fnf0}`, `\label{a}`--`\label{4RR}`):
  `eigenvec_succ_eq_A₅_transpose_pow_f₀`, `three_term_recurrence_three`,
  `three_term_recurrence_two`, `A₅_mulVec_f₁_eq_sqrt5_comb`, `four_term_recurrence_one`.

## Formalization Notes

* Section 4, Step $1^\circ$ (following Eq. `(\ref{gn})`): states
  $\eta = 8 s_2 / \sqrt{\lambda_1 \lambda_4}$, whereas the exact identity is
  $\eta = 2 s_2 / \sqrt{\lambda_1 \lambda_4}$ (`η_eq_two_s_two_div_sqrt`, `errata_η_prefactor`).
-/

@[expose] public section

namespace Papers.arxiv_2501_00148

open Complex Matrix
open scoped Matrix

/-! ### Section 4, Step $1^\circ$: Companion operator $\mathcal{N}_5^{(s)}$ and mixing parameter -/

/-- The companion $5 \times 5$ discrete number operator $\mathcal{N}_5^{(s)} := A_5 A_5^{\intercal}$
(`\label{N{s}}`). -/
noncomputable def N₅Sym : Matrix (Fin 5) (Fin 5) ℂ :=
  A₅ * A₅ᵀ

lemma N₅Sym_def : N₅Sym = A₅ * A₅ᵀ := rfl

/-- $\mathcal{N}_5^{(s)}$ is Hermitian (`\label{N{s}}`). -/
theorem N₅Sym_hermitian : N₅Sym.IsHermitian := by
  have hA : ∀ a b : Fin 5, star (A₅ a b) = A₅ a b := fun a b ↦ by
    simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using
      congrFun (congrFun A₅_conjTranspose_eq b) a
  change N₅Symᴴ = N₅Sym
  ext k l
  simp only [Matrix.conjTranspose_apply, N₅Sym_def, Matrix.mul_apply, Matrix.transpose_apply,
    star_sum, star_mul, hA]

/-- The mixing angle $\varphi = \arctan(s_1^2 / 4)$. -/
noncomputable def mixAngle : ℝ :=
  Real.arctan (s 1 ^ 2 / 4)

lemma mixAngle_def : mixAngle = Real.arctan (s 1 ^ 2 / 4) := rfl

/-- Positivity of $21 - 5 c_2$. -/
theorem twenty_one_sub_five_c_two_pos : 0 < 21 - 5 * c 2 := by
  linarith [c_two_neg]

/-- The mixing parameter $\eta = 4 / \sqrt{21 - 5 c_2}$. -/
noncomputable def η : ℝ :=
  4 / Real.sqrt (21 - 5 * c 2)

lemma η_def : η = 4 / Real.sqrt (21 - 5 * c 2) := rfl

/-- Positivity of $\eta$. -/
theorem η_pos : 0 < η := by
  rw [η_def]
  exact div_pos (by positivity) (Real.sqrt_pos.mpr twenty_one_sub_five_c_two_pos)

private lemma sixteen_add_s_one_pow_four : 16 + s 1 ^ 4 = 21 - 5 * c 2 := by
  have hs4 : s 1 ^ 4 = (2 - c 2) ^ 2 := by
    calc
      s 1 ^ 4 = (s 1 ^ 2) ^ 2 := by ring
      _ = (2 - c 2) ^ 2 := by rw [s_one_sq]
  calc
    16 + s 1 ^ 4 = 16 + (2 - c 2) ^ 2 := by rw [hs4]
    _ = 20 - 4 * c 2 + c 2 ^ 2 := by ring
    _ = 20 - 4 * c 2 + (1 - c 2) := by rw [c_two_sq]
    _ = 21 - 5 * c 2 := by ring

private lemma one_add_tan_sq :
    1 + (s 1 ^ 2 / 4) ^ 2 = (Real.sqrt (21 - 5 * c 2) / 4) ^ 2 := by
  have hsq : Real.sqrt (21 - 5 * c 2) ^ 2 = 21 - 5 * c 2 :=
    Real.sq_sqrt twenty_one_sub_five_c_two_pos.le
  calc
    1 + (s 1 ^ 2 / 4) ^ 2 = (16 + s 1 ^ 4) / 16 := by ring
    _ = (21 - 5 * c 2) / 16 := by rw [sixteen_add_s_one_pow_four]
    _ = (Real.sqrt (21 - 5 * c 2) / 4) ^ 2 := by rw [div_pow, hsq]; ring

/-- $\cos\varphi = \eta = 4 / \sqrt{21 - 5 c_2}$. -/
theorem cos_mixAngle_eq_η : Real.cos mixAngle = η := by
  rw [mixAngle_def, Real.cos_arctan, one_add_tan_sq,
    Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (21 - 5 * c 2) / 4), one_div_div, η_def]

/-- $\sin\varphi = \eta s_1^2 / 4$. -/
theorem sin_mixAngle_eq : Real.sin mixAngle = η * (s 1 ^ 2 / 4) := by
  rw [mixAngle_def, Real.sin_arctan, one_add_tan_sq,
    Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (21 - 5 * c 2) / 4), η_def]
  ring

/-- Golden-ratio expression $s_1^2 / 4 = (5 + \sqrt{5}) / 8$. -/
theorem s_one_sq_div_four_eq : s 1 ^ 2 / 4 = (5 + Real.sqrt 5) / 8 := by
  have hc2 : 2 * c 2 = -1 - Real.sqrt 5 := by
    linear_combination c_one_add_c_two - c_one_sub_c_two
  rw [s_one_sq]
  linarith

private lemma four_mul_eigval_one_mul_eigval_four :
    4 * (eigval 1 * eigval 4) = s 2 ^ 2 * (21 - 5 * c 2) := by
  rw [eigval_one, eigval_four]
  have hL : 4 * (((c 1 * (s 2 - 1) + 7) / 2) * ((7 - c 1 * (1 + s 2)) / 2)) =
      47 - 11 * c 1 := by
    calc
      4 * (((c 1 * (s 2 - 1) + 7) / 2) * ((7 - c 1 * (1 + s 2)) / 2))
          = 49 - 14 * c 1 + c 1 ^ 2 - c 1 ^ 2 * s 2 ^ 2 := by ring
      _ = (49 - 14 * c 1 + (1 - c 1)) - (1 - c 1) * (2 - c 1) := by rw [c_one_sq, s_two_sq]
      _ = 48 - 12 * c 1 - c 1 ^ 2 := by ring
      _ = 48 - 12 * c 1 - (1 - c 1) := by rw [c_one_sq]
      _ = 47 - 11 * c 1 := by ring
  have hR : s 2 ^ 2 * (21 - 5 * c 2) = 47 - 11 * c 1 := by
    have hc2 : 21 - 5 * c 2 = 26 + 5 * c 1 := by linear_combination -5 * c_one_add_c_two
    calc
      s 2 ^ 2 * (21 - 5 * c 2) = (2 - c 1) * (26 + 5 * c 1) := by rw [s_two_sq, hc2]
      _ = 52 - 16 * c 1 - 5 * c 1 ^ 2 := by ring
      _ = 52 - 16 * c 1 - 5 * (1 - c 1) := by rw [c_one_sq]
      _ = 47 - 11 * c 1 := by ring
  rw [hL, hR]

/-- Exact eigenvalue formula $\eta = 2 s_2 / \sqrt{\lambda_1 \lambda_4}$
(following `\label{gn}`). -/
theorem η_eq_two_s_two_div_sqrt : η = 2 * s 2 / Real.sqrt (eigval 1 * eigval 4) := by
  have hpos14 : 0 < eigval 1 * eigval 4 := mul_pos eigval_one_pos eigval_four_pos
  have hden : Real.sqrt (eigval 1 * eigval 4) = s 2 * Real.sqrt (21 - 5 * c 2) / 2 := by
    have hsq : Real.sqrt (eigval 1 * eigval 4) ^ 2 =
        (s 2 * Real.sqrt (21 - 5 * c 2) / 2) ^ 2 := by
      rw [Real.sq_sqrt hpos14.le, div_pow, mul_pow,
        Real.sq_sqrt twenty_one_sub_five_c_two_pos.le]
      linarith [four_mul_eigval_one_mul_eigval_four]
    have hlhs : 0 ≤ Real.sqrt (eigval 1 * eigval 4) := Real.sqrt_nonneg _
    have hrhs : 0 ≤ s 2 * Real.sqrt (21 - 5 * c 2) / 2 := by
      have := s_two_pos.le
      positivity
    nlinarith
  have hs2ne : s 2 ≠ 0 := s_two_pos.ne'
  have hrtne : Real.sqrt (21 - 5 * c 2) ≠ 0 :=
    (Real.sqrt_pos.mpr twenty_one_sub_five_c_two_pos).ne'
  rw [hden, η_def]
  field_simp [hs2ne, hrtne]
  ring

/-- Counterexample to the scalar factor in Section 4, Step $1^\circ$ (following Eq. `(\ref{gn})`):
$8 s_2 / \sqrt{\lambda_1 \lambda_4} = 4\eta \ne \eta$. -/
theorem errata_η_prefactor :
    8 * s 2 / Real.sqrt (eigval 1 * eigval 4) = 4 * η ∧
      8 * s 2 / Real.sqrt (eigval 1 * eigval 4) ≠ η := by
  have heq : 8 * s 2 / Real.sqrt (eigval 1 * eigval 4) = 4 * η := by
    rw [η_eq_two_s_two_div_sqrt]
    ring
  exact ⟨heq, by linarith [η_pos]⟩

/-- Action of $A_5^{\intercal}$ on $f_0$: $A_5^{\intercal} f_0 = \eta\sqrt{\lambda_1} f_1$. -/
theorem A₅_transpose_mulVec_f₀ :
    A₅ᵀ.mulVec f₀ = (η * Real.sqrt (eigval 1) : ℂ) • f₁ := by
  rw [f₀_eq_f₀Unnorm, A₅_transpose_mulVec_f₀Unnorm, f₁_def, smul_smul]
  congr 1
  have hpos24 : 0 < eigval 2 * eigval 4 := mul_pos eigval_two_pos eigval_four_pos
  have hpos1 : 0 < s 2 * ξ₁ := by
    have hξ : 0 < ξ₁ := by rw [ξ₁_def]; linarith [s_two_pos]
    exact mul_pos s_two_pos hξ
  have hscale :
      s 1 * Real.sqrt 2 * Real.sqrt (s 2 * ξ₁) * Real.sqrt (21 - 5 * c 2) =
        4 * Real.sqrt (eigval 1) * Real.sqrt (eigval 2 * eigval 4) := by
    have hsq :
        (s 1 * Real.sqrt 2 * Real.sqrt (s 2 * ξ₁) * Real.sqrt (21 - 5 * c 2)) ^ 2 =
          (4 * Real.sqrt (eigval 1) * Real.sqrt (eigval 2 * eigval 4)) ^ 2 := by
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)
      have hsq1 : Real.sqrt (s 2 * ξ₁) ^ 2 = s 2 * ξ₁ := Real.sq_sqrt hpos1.le
      have hsq21 : Real.sqrt (21 - 5 * c 2) ^ 2 = 21 - 5 * c 2 :=
        Real.sq_sqrt twenty_one_sub_five_c_two_pos.le
      have hsqe1 : Real.sqrt (eigval 1) ^ 2 = eigval 1 := Real.sq_sqrt eigval_one_pos.le
      have hsqe24 : Real.sqrt (eigval 2 * eigval 4) ^ 2 = eigval 2 * eigval 4 :=
        Real.sq_sqrt hpos24.le
      have hid : s 1 ^ 2 * ξ₁ = 2 * s 2 * eigval 2 := by
        rw [ξ₁_def, eigval_two]
        linear_combination s 1 * s_two_mul_c_two
      calc
        (s 1 * Real.sqrt 2 * Real.sqrt (s 2 * ξ₁) * Real.sqrt (21 - 5 * c 2)) ^ 2
            = 2 * s 2 * (s 1 ^ 2 * ξ₁) * (21 - 5 * c 2) := by
              rw [mul_pow, mul_pow, mul_pow, hsq2, hsq1, hsq21]; ring
        _ = 4 * eigval 2 * (s 2 ^ 2 * (21 - 5 * c 2)) := by rw [hid]; ring
        _ = 16 * eigval 1 * (eigval 2 * eigval 4) := by
              rw [← four_mul_eigval_one_mul_eigval_four]; ring
        _ = (4 * Real.sqrt (eigval 1) * Real.sqrt (eigval 2 * eigval 4)) ^ 2 := by
              rw [mul_pow, mul_pow, hsqe1, hsqe24]; ring
    have hlhs : 0 ≤ s 1 * Real.sqrt 2 * Real.sqrt (s 2 * ξ₁) * Real.sqrt (21 - 5 * c 2) := by
      have := s_one_pos.le
      positivity
    have hrhs : 0 ≤ 4 * Real.sqrt (eigval 1) * Real.sqrt (eigval 2 * eigval 4) := by
      positivity
    nlinarith
  have hsC :
      (s 1 : ℂ) * (Real.sqrt 2 : ℂ) * (Real.sqrt (s 2 * ξ₁) : ℂ) *
        (Real.sqrt (21 - 5 * c 2) : ℂ) =
      4 * (Real.sqrt (eigval 1) : ℂ) * (Real.sqrt (eigval 2 * eigval 4) : ℂ) := by
    exact_mod_cast hscale
  have hden1 : (Real.sqrt (eigval 2 * eigval 4) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hpos24).ne'
  have hden2 : (Real.sqrt (s 2 * ξ₁) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hpos1).ne'
  have hden3 : (Real.sqrt (21 - 5 * c 2) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr twenty_one_sub_five_c_two_pos).ne'
  rw [η_def]
  push_cast
  field_simp [hden1, hden2, hden3]
  linear_combination hsC

/-- Key algebraic relation $\sqrt{5}\,c_2 = -s_1^2$. -/
theorem sqrt_five_mul_c_two : Real.sqrt 5 * c 2 = -(s 1 ^ 2) := by
  calc
    Real.sqrt 5 * c 2 = (c 1 - c 2) * c 2 := by rw [c_one_sub_c_two]
    _ = c 1 * c 2 - c 2 ^ 2 := by ring
    _ = -1 - (1 - c 2) := by rw [c_one_mul_c_two, c_two_sq]
    _ = -(2 - c 2) := by ring
    _ = -(s 1 ^ 2) := by rw [s_one_sq]

/-- Lowering action of $A_5$ on $f_1$ in terms of $\cos\varphi, \sin\varphi$. -/
theorem A₅_mulVec_f₁_eq_comb :
    A₅.mulVec f₁ =
      (Real.sqrt (eigval 1) : ℂ) •
        ((Real.cos mixAngle : ℂ) • f₀ - (Real.sin mixAngle : ℂ) • f₄) := by
  rw [A₅_mulVec_f₁, cos_mixAngle_eq_η, sin_mixAngle_eq, η_def]
  have hpos1 : 0 < s 2 * ξ₁ := by
    have hξ : 0 < ξ₁ := by rw [ξ₁_def]; linarith [s_two_pos]
    exact mul_pos s_two_pos hξ
  have hpos24 : 0 < eigval 2 * eigval 4 := mul_pos eigval_two_pos eigval_four_pos
  have hscaleR :
      (2 * Real.sqrt (2 * s 2 * ξ₁)) * (Real.sqrt (eigval 1) * (s 1 * eigval 4)) =
        (2 * s 2 ^ 2) * (Real.sqrt (21 - 5 * c 2) * Real.sqrt (eigval 2 * eigval 4)) := by
    have hsq :
        ((2 * Real.sqrt (2 * s 2 * ξ₁)) * (Real.sqrt (eigval 1) * (s 1 * eigval 4))) ^ 2 =
          ((2 * s 2 ^ 2) *
            (Real.sqrt (21 - 5 * c 2) * Real.sqrt (eigval 2 * eigval 4))) ^ 2 := by
      have hsq1 : Real.sqrt (2 * s 2 * ξ₁) ^ 2 = 2 * s 2 * ξ₁ :=
        Real.sq_sqrt (by linarith [hpos1] : 0 ≤ 2 * s 2 * ξ₁)
      have hsqe1 : Real.sqrt (eigval 1) ^ 2 = eigval 1 := Real.sq_sqrt eigval_one_pos.le
      have hsq21 : Real.sqrt (21 - 5 * c 2) ^ 2 = 21 - 5 * c 2 :=
        Real.sq_sqrt twenty_one_sub_five_c_two_pos.le
      have hsqe24 : Real.sqrt (eigval 2 * eigval 4) ^ 2 = eigval 2 * eigval 4 :=
        Real.sq_sqrt hpos24.le
      have hid : s 1 ^ 2 * ξ₁ = 2 * s 2 * eigval 2 := by
        rw [ξ₁_def, eigval_two]
        linear_combination s 1 * s_two_mul_c_two
      calc
        ((2 * Real.sqrt (2 * s 2 * ξ₁)) * (Real.sqrt (eigval 1) * (s 1 * eigval 4))) ^ 2
            = 8 * s 2 * (s 1 ^ 2 * ξ₁) * eigval 1 * eigval 4 ^ 2 := by
              rw [mul_pow, mul_pow, mul_pow, hsq1, hsqe1]; ring
        _ = 4 * s 2 ^ 2 * (4 * (eigval 1 * eigval 4)) * (eigval 2 * eigval 4) := by
              rw [hid]; ring
        _ = ((2 * s 2 ^ 2) *
              (Real.sqrt (21 - 5 * c 2) * Real.sqrt (eigval 2 * eigval 4))) ^ 2 := by
              rw [four_mul_eigval_one_mul_eigval_four, mul_pow, mul_pow, mul_pow, hsq21, hsqe24]
              ring
    have hlhs :
        0 ≤ (2 * Real.sqrt (2 * s 2 * ξ₁)) * (Real.sqrt (eigval 1) * (s 1 * eigval 4)) := by
      have := s_one_pos.le
      have := eigval_four_pos.le
      positivity
    have hrhs : 0 ≤ (2 * s 2 ^ 2) *
        (Real.sqrt (21 - 5 * c 2) * Real.sqrt (eigval 2 * eigval 4)) := by
      positivity
    nlinarith
  have hscale :
      (2 * (Real.sqrt (2 * s 2 * ξ₁) : ℂ)) *
          ((Real.sqrt (eigval 1) : ℂ) * ((s 1 : ℂ) * (eigval 4 : ℂ))) =
        (2 * (s 2 : ℂ) ^ 2) *
          ((Real.sqrt (21 - 5 * c 2) : ℂ) * (Real.sqrt (eigval 2 * eigval 4) : ℂ)) := by
    exact_mod_cast hscaleR
  have hf1_aux : s 1 * (7 - c 1 * (1 + s 2)) = 7 * s 1 - s 2 - 2 + c 1 := by
    calc
      s 1 * (7 - c 1 * (1 + s 2))
          = 7 * s 1 - s 1 * c 1 - s 1 * (s 2 * c 1) := by ring
      _ = 7 * s 1 - s 2 - s 1 * (s 1 - s 2) := by
            rw [← s_two_eq_s_one_mul_c_one, s_two_mul_c_one]
      _ = 7 * s 1 - s 2 - s 1 ^ 2 + s 1 * s 2 := by ring
      _ = 7 * s 1 - s 2 - (2 - c 2) + (c 1 - c 2) := by
            rw [s_one_sq, s_one_mul_s_two_eq_c_sub]
      _ = 7 * s 1 - s 2 - 2 + c 1 := by ring
  have hc0 :
      (2 * (s 2 : ℂ) ^ 2) * (2 * ((s 1 : ℂ) - 2 * (c 2 : ℂ)) - ((s 1 : ℂ) ^ 2 / 4) * 2) =
        ((s 1 : ℂ) * (eigval 4 : ℂ)) * (2 * (ξ₁ : ℂ)) := by
    exact_mod_cast (by
      rw [eigval_four, ξ₁_def]
      have hL : 2 * s 2 ^ 2 * (2 * (s 1 - 2 * c 2) - s 1 ^ 2 / 4 * 2) =
          8 * s 1 + 16 * c 1 - 4 * s 2 + 3 := by
        calc
          2 * s 2 ^ 2 * (2 * (s 1 - 2 * c 2) - s 1 ^ 2 / 4 * 2)
              = (2 - c 1) * (4 * s 1 - 8 * c 2 - (2 - c 2)) := by rw [s_two_sq, s_one_sq]; ring
          _ = 8 * s 1 - 14 * c 2 - 4 - 4 * (s 1 * c 1) + 7 * (c 1 * c 2) + 2 * c 1 := by ring
          _ = 8 * s 1 - 14 * c 2 - 4 - 4 * s 2 - 7 + 2 * c 1 := by
                rw [← s_two_eq_s_one_mul_c_one, c_one_mul_c_two]; ring
          _ = 8 * s 1 + 16 * c 1 - 4 * s 2 + 3 := by linear_combination -14 * c_one_add_c_two
      have hR : s 1 * ((7 - c 1 * (1 + s 2)) / 2) * (2 * (1 + s 2)) =
          8 * s 1 + 16 * c 1 - 4 * s 2 + 3 := by
        calc
          s 1 * ((7 - c 1 * (1 + s 2)) / 2) * (2 * (1 + s 2))
              = (s 1 * (7 - c 1 * (1 + s 2))) * (1 + s 2) := by ring
          _ = (7 * s 1 - s 2 - 2 + c 1) * (1 + s 2) := by rw [hf1_aux]
          _ = 7 * s 1 + 7 * (s 1 * s 2) - s 2 - s 2 ^ 2 - 2 - 2 * s 2 + c 1 + s 2 * c 1 := by ring
          _ = 7 * s 1 + 7 * (c 1 - c 2) - s 2 - (2 - c 1) - 2 - 2 * s 2 + c 1 + (s 1 - s 2) := by
                rw [s_one_mul_s_two_eq_c_sub, s_two_sq, s_two_mul_c_one]
          _ = 8 * s 1 + 9 * c 1 - 7 * c 2 - 4 * s 2 - 4 := by ring
          _ = 8 * s 1 + 16 * c 1 - 4 * s 2 + 3 := by
                linear_combination -7 * c_one_add_c_two
      rw [hL, hR] :
      2 * s 2 ^ 2 * (2 * (s 1 - 2 * c 2) - s 1 ^ 2 / 4 * 2) = s 1 * eigval 4 * (2 * ξ₁))
  have hc1 :
      (2 * (s 2 : ℂ) ^ 2) *
          (2 * (1 + (s 2 : ℂ)) - ((s 1 : ℂ) ^ 2 / 4) * ((c 2 : ℂ) - 2 * (s 1 : ℂ))) =
        ((s 1 : ℂ) * (eigval 4 : ℂ)) * ((s 1 : ℂ) * (ξ₁ : ℂ) + (c 1 : ℂ)) := by
    exact_mod_cast (by
      rw [eigval_four, ξ₁_def]
      have hL : 2 * (2 * s 2 ^ 2 * (2 * (1 + s 2) - s 1 ^ 2 / 4 * (c 2 - 2 * s 1))) =
          21 - 3 * c 1 + 2 * s 1 + 24 * s 2 := by
        calc
          2 * (2 * s 2 ^ 2 * (2 * (1 + s 2) - s 1 ^ 2 / 4 * (c 2 - 2 * s 1)))
              = s 2 ^ 2 * (8 + 8 * s 2 - s 1 ^ 2 * c 2 + 2 * s 1 * s 1 ^ 2) := by ring
          _ = (2 - c 1) * (8 + 8 * s 2 - (2 - c 2) * c 2 + 2 * s 1 * (2 - c 2)) := by
                rw [s_two_sq, s_one_sq]
          _ = (2 - c 1) * (8 + 8 * s 2 - 2 * c 2 + c 2 ^ 2 + 4 * s 1 - 2 * (s 1 * c 2)) := by ring
          _ = (2 - c 1) * (8 + 8 * s 2 - 2 * c 2 + (1 - c 2) + 4 * s 1 - 2 * (-(s 1 + s 2))) := by
                rw [c_two_sq, s_one_mul_c_two]
          _ = (2 - c 1) * (12 + 3 * c 1 + 6 * s 1 + 10 * s 2) := by
                linear_combination -3 * (2 - c 1) * c_one_add_c_two
          _ = 24 - 6 * c 1 - 3 * c 1 ^ 2 + 12 * s 1 - 6 * (s 1 * c 1) + 20 * s 2 -
                10 * (s 2 * c 1) := by ring
          _ = 24 - 6 * c 1 - 3 * (1 - c 1) + 12 * s 1 - 6 * s 2 + 20 * s 2 - 10 * (s 1 - s 2) := by
                rw [c_one_sq, ← s_two_eq_s_one_mul_c_one, s_two_mul_c_one]
          _ = 21 - 3 * c 1 + 2 * s 1 + 24 * s 2 := by ring
      have hR : 2 * (s 1 * ((7 - c 1 * (1 + s 2)) / 2) * (s 1 * (1 + s 2) + c 1)) =
          21 - 3 * c 1 + 2 * s 1 + 24 * s 2 := by
        have hf2 : s 1 * (1 + s 2) + c 1 = s 1 + 3 * c 1 + 1 := by
          calc
            s 1 * (1 + s 2) + c 1 = s 1 + s 1 * s 2 + c 1 := by ring
            _ = s 1 + (c 1 - c 2) + c 1 := by rw [s_one_mul_s_two_eq_c_sub]
            _ = s 1 + 3 * c 1 + 1 := by linear_combination -c_one_add_c_two
        calc
          2 * (s 1 * ((7 - c 1 * (1 + s 2)) / 2) * (s 1 * (1 + s 2) + c 1))
              = (s 1 * (7 - c 1 * (1 + s 2))) * (s 1 * (1 + s 2) + c 1) := by ring
          _ = (7 * s 1 - s 2 - 2 + c 1) * (s 1 + 3 * c 1 + 1) := by rw [hf1_aux, hf2]
          _ = 7 * s 1 ^ 2 + 22 * (s 1 * c 1) + 5 * s 1 - (s 1 * s 2) - 3 * (s 2 * c 1) -
                s 2 + 3 * c 1 ^ 2 - 5 * c 1 - 2 := by ring
          _ = 7 * (2 - c 2) + 22 * s 2 + 5 * s 1 - (c 1 - c 2) - 3 * (s 1 - s 2) - s 2 +
                3 * (1 - c 1) - 5 * c 1 - 2 := by
                rw [s_one_sq, ← s_two_eq_s_one_mul_c_one, s_one_mul_s_two_eq_c_sub,
                  s_two_mul_c_one, c_one_sq]
          _ = 15 - 9 * c 1 - 6 * c 2 + 2 * s 1 + 24 * s 2 := by ring
          _ = 21 - 3 * c 1 + 2 * s 1 + 24 * s 2 := by linear_combination -6 * c_one_add_c_two
      linarith :
      2 * s 2 ^ 2 * (2 * (1 + s 2) - s 1 ^ 2 / 4 * (c 2 - 2 * s 1)) =
        s 1 * eigval 4 * (s 1 * ξ₁ + c 1))
  have hc2 :
      (2 * (s 2 : ℂ) ^ 2) *
          (2 - ((s 1 : ℂ) ^ 2 / 4) * (2 * (s 1 : ℂ) - (c 2 : ℂ) + 2 * (c 1 : ℂ))) =
        ((s 1 : ℂ) * (eigval 4 : ℂ)) * ((c 2 : ℂ) - (c 1 : ℂ) ^ 2 * (s 2 : ℂ)) := by
    exact_mod_cast (by
      rw [eigval_four]
      have hL : 2 * (2 * s 2 ^ 2 * (2 - s 1 ^ 2 / 4 * (2 * s 1 - c 2 + 2 * c 1))) =
          11 - 23 * c 1 - 10 * s 1 := by
        calc
          2 * (2 * s 2 ^ 2 * (2 - s 1 ^ 2 / 4 * (2 * s 1 - c 2 + 2 * c 1)))
              = s 2 ^ 2 * (8 - 2 * s 1 * s 1 ^ 2 + s 1 ^ 2 * c 2 - 2 * s 1 ^ 2 * c 1) := by ring
          _ = (2 - c 1) * (8 - 2 * s 1 * (2 - c 2) + (2 - c 2) * c 2 - 2 * (2 - c 2) * c 1) := by
                rw [s_two_sq, s_one_sq]
          _ = (2 - c 1) * (8 - 4 * s 1 + 2 * (s 1 * c 2) + 2 * c 2 - c 2 ^ 2 - 4 * c 1 +
                2 * (c 1 * c 2)) := by ring
          _ = (2 - c 1) * (8 - 4 * s 1 + 2 * (s 1 * c 2) + 2 * c 2 - (1 - c 2) - 4 * c 1 +
                2 * (c 1 * c 2)) := by rw [c_two_sq]
          _ = (2 - c 1) * (5 - 4 * s 1 - 2 * (s 1 + s 2) + 3 * c 2 - 4 * c 1) := by
                rw [s_one_mul_c_two, c_one_mul_c_two]; ring
          _ = (2 - c 1) * (2 - 7 * c 1 - 6 * s 1 - 2 * s 2) := by
                linear_combination 3 * (2 - c 1) * c_one_add_c_two
          _ = 4 - 16 * c 1 + 7 * c 1 ^ 2 - 12 * s 1 + 6 * (s 1 * c 1) - 4 * s 2 +
                2 * (s 2 * c 1) := by ring
          _ = 4 - 16 * c 1 + 7 * (1 - c 1) - 12 * s 1 + 6 * s 2 - 4 * s 2 + 2 * (s 1 - s 2) := by
                rw [c_one_sq, ← s_two_eq_s_one_mul_c_one, s_two_mul_c_one]
          _ = 11 - 23 * c 1 - 10 * s 1 := by ring
      have hR : 2 * (s 1 * ((7 - c 1 * (1 + s 2)) / 2) * (c 2 - c 1 ^ 2 * s 2)) =
          11 - 23 * c 1 - 10 * s 1 := by
        have hf2 : c 2 - c 1 ^ 2 * s 2 = -1 - c 1 + s 1 - 2 * s 2 := by
          calc
            c 2 - c 1 ^ 2 * s 2 = c 2 - (1 - c 1) * s 2 := by rw [c_one_sq]
            _ = c 2 - s 2 + (s 2 * c 1) := by ring
            _ = c 2 - s 2 + (s 1 - s 2) := by rw [s_two_mul_c_one]
            _ = -1 - c 1 + s 1 - 2 * s 2 := by linear_combination c_one_add_c_two
        calc
          2 * (s 1 * ((7 - c 1 * (1 + s 2)) / 2) * (c 2 - c 1 ^ 2 * s 2))
              = (s 1 * (7 - c 1 * (1 + s 2))) * (c 2 - c 1 ^ 2 * s 2) := by ring
          _ = (7 * s 1 - s 2 - 2 + c 1) * (-1 - c 1 + s 1 - 2 * s 2) := by rw [hf1_aux, hf2]
          _ = 7 * s 1 ^ 2 - 6 * (s 1 * c 1) - 9 * s 1 - 15 * (s 1 * s 2) - (s 2 * c 1) +
                5 * s 2 + 2 * s 2 ^ 2 - c 1 ^ 2 + c 1 + 2 := by ring
          _ = 7 * (2 - c 2) - 6 * s 2 - 9 * s 1 - 15 * (c 1 - c 2) - (s 1 - s 2) + 5 * s 2 +
                2 * (2 - c 1) - (1 - c 1) + c 1 + 2 := by
                rw [s_one_sq, ← s_two_eq_s_one_mul_c_one, s_one_mul_s_two_eq_c_sub,
                  s_two_mul_c_one, s_two_sq, c_one_sq]
          _ = 19 - 15 * c 1 + 8 * c 2 - 10 * s 1 := by ring
          _ = 11 - 23 * c 1 - 10 * s 1 := by linear_combination 8 * c_one_add_c_two
      linarith :
      2 * s 2 ^ 2 * (2 - s 1 ^ 2 / 4 * (2 * s 1 - c 2 + 2 * c 1)) =
        s 1 * eigval 4 * (c 2 - c 1 ^ 2 * s 2))
  set D_u : ℂ := 2 * (Real.sqrt (2 * s 2 * ξ₁) : ℂ)
  set D_f : ℂ :=
    4 * (Real.sqrt (21 - 5 * c 2) : ℂ) * (Real.sqrt (eigval 2 * eigval 4) : ℂ)
  have hDu_ne : D_u ≠ 0 := by
    dsimp [D_u]
    have h2p : 0 < 2 * s 2 * ξ₁ := by linarith [hpos1]
    exact_mod_cast (mul_pos two_pos (Real.sqrt_pos.mpr h2p)).ne'
  have hDf_ne : D_f ≠ 0 := by
    dsimp [D_f]
    have h21 := twenty_one_sub_five_c_two_pos
    exact_mod_cast
      (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) (Real.sqrt_pos.mpr h21))
        (Real.sqrt_pos.mpr hpos24)).ne'
  have hs1e4_ne : (s 1 : ℂ) * (eigval 4 : ℂ) ≠ 0 := by
    exact_mod_cast (mul_pos s_one_pos eigval_four_pos).ne'
  have hcomb_eq :
      ∀ v_u v_comb : ℂ,
        (2 * (s 2 : ℂ) ^ 2) * v_comb = ((s 1 : ℂ) * (eigval 4 : ℂ)) * v_u →
          D_u⁻¹ * v_u = (Real.sqrt (eigval 1) : ℂ) * (D_f⁻¹ * (4 * v_comb)) := by
    intro v_u v_comb hv
    have hmul :
        D_u * (D_u⁻¹ * v_u) * (D_f * ((s 1 : ℂ) * (eigval 4 : ℂ))) =
          D_u * ((Real.sqrt (eigval 1) : ℂ) * (D_f⁻¹ * (4 * v_comb))) *
            (D_f * ((s 1 : ℂ) * (eigval 4 : ℂ))) := by
      calc
        D_u * (D_u⁻¹ * v_u) * (D_f * ((s 1 : ℂ) * (eigval 4 : ℂ)))
            = (D_u * D_u⁻¹) * (((s 1 : ℂ) * (eigval 4 : ℂ)) * v_u) * D_f := by ring
        _ = 1 * ((2 * (s 2 : ℂ) ^ 2) * v_comb) * D_f := by
              rw [mul_inv_cancel₀ hDu_ne, hv]
        _ = (2 * (s 2 : ℂ) ^ 2) *
              ((Real.sqrt (21 - 5 * c 2) : ℂ) * (Real.sqrt (eigval 2 * eigval 4) : ℂ)) *
              (4 * v_comb) := by
              dsimp [D_f]; ring
        _ = (D_u * ((Real.sqrt (eigval 1) : ℂ) * ((s 1 : ℂ) * (eigval 4 : ℂ)))) *
              (4 * v_comb) := by
              rw [← hscale]
        _ = D_u * ((Real.sqrt (eigval 1) : ℂ) * ((D_f⁻¹ * D_f) * (4 * v_comb))) *
              ((s 1 : ℂ) * (eigval 4 : ℂ)) := by
              rw [inv_mul_cancel₀ hDf_ne, one_mul]; ring
        _ = D_u * ((Real.sqrt (eigval 1) : ℂ) * (D_f⁻¹ * (4 * v_comb))) *
              (D_f * ((s 1 : ℂ) * (eigval 4 : ℂ))) := by ring
    exact mul_right_cancel₀ (mul_ne_zero hDf_ne hs1e4_ne) (mul_left_cancel₀ hDu_ne (by
      simpa only [mul_assoc] using hmul))
  have hpre0 :
      (4 / (Real.sqrt (21 - 5 * c 2) : ℂ)) * ((2 * (Real.sqrt (eigval 2 * eigval 4) : ℂ))⁻¹) =
        8 * D_f⁻¹ := by
    have h1 : (2 * (Real.sqrt (eigval 2 * eigval 4) : ℂ)) ≠ 0 := by
      exact_mod_cast (mul_pos two_pos (Real.sqrt_pos.mpr hpos24)).ne'
    have h2 : (Real.sqrt (21 - 5 * c 2) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr twenty_one_sub_five_c_two_pos).ne'
    have hmul :
        (4 / (Real.sqrt (21 - 5 * c 2) : ℂ)) * ((2 * (Real.sqrt (eigval 2 * eigval 4) : ℂ))⁻¹) *
            D_f =
          (8 * D_f⁻¹) * D_f := by
      calc
        (4 / (Real.sqrt (21 - 5 * c 2) : ℂ)) *
            ((2 * (Real.sqrt (eigval 2 * eigval 4) : ℂ))⁻¹) * D_f
            = 8 * ((Real.sqrt (21 - 5 * c 2) : ℂ) / (Real.sqrt (21 - 5 * c 2) : ℂ)) *
                ((2 * (Real.sqrt (eigval 2 * eigval 4) : ℂ))⁻¹ *
                  (2 * (Real.sqrt (eigval 2 * eigval 4) : ℂ))) := by
              dsimp [D_f]; ring
        _ = 8 * 1 * 1 := by rw [div_self h2, inv_mul_cancel₀ h1]
        _ = 8 * (D_f⁻¹ * D_f) := by rw [inv_mul_cancel₀ hDf_ne]; ring
        _ = (8 * D_f⁻¹) * D_f := by ring
    exact mul_right_cancel₀ hDf_ne hmul
  have hpre4 :
      (((s 1 : ℂ) ^ 2) / (Real.sqrt (21 - 5 * c 2) : ℂ)) *
          ((4 * (Real.sqrt (eigval 2 * eigval 4) : ℂ))⁻¹) =
        (s 1 : ℂ) ^ 2 * D_f⁻¹ := by
    have h1 : (4 * (Real.sqrt (eigval 2 * eigval 4) : ℂ)) ≠ 0 := by
      exact_mod_cast (mul_pos (by norm_num : (0 : ℝ) < 4) (Real.sqrt_pos.mpr hpos24)).ne'
    have h2 : (Real.sqrt (21 - 5 * c 2) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr twenty_one_sub_five_c_two_pos).ne'
    have hmul :
        (((s 1 : ℂ) ^ 2) / (Real.sqrt (21 - 5 * c 2) : ℂ)) *
            ((4 * (Real.sqrt (eigval 2 * eigval 4) : ℂ))⁻¹) * D_f =
          ((s 1 : ℂ) ^ 2 * D_f⁻¹) * D_f := by
      calc
        (((s 1 : ℂ) ^ 2) / (Real.sqrt (21 - 5 * c 2) : ℂ)) *
            ((4 * (Real.sqrt (eigval 2 * eigval 4) : ℂ))⁻¹) * D_f
            = (s 1 : ℂ) ^ 2 *
                ((Real.sqrt (21 - 5 * c 2) : ℂ) / (Real.sqrt (21 - 5 * c 2) : ℂ)) *
                ((4 * (Real.sqrt (eigval 2 * eigval 4) : ℂ))⁻¹ *
                  (4 * (Real.sqrt (eigval 2 * eigval 4) : ℂ))) := by
              dsimp [D_f]; ring
        _ = (s 1 : ℂ) ^ 2 * 1 * 1 := by rw [div_self h2, inv_mul_cancel₀ h1]
        _ = (s 1 : ℂ) ^ 2 * (D_f⁻¹ * D_f) := by rw [inv_mul_cancel₀ hDf_ne]; ring
        _ = ((s 1 : ℂ) ^ 2 * D_f⁻¹) * D_f := by ring
    exact mul_right_cancel₀ hDf_ne hmul
  ext k
  fin_cases k <;>
    (simp only [uVec_def, f₀_def, f₄_def, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
       Matrix.cons_val_zero, Matrix.cons_val, Matrix.cons_val_two, Matrix.cons_val_three,
       Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one,
       Fin.reduceFinMk];
     push_cast;
     change D_u⁻¹ * _ = _)
  · rw [hcomb_eq _ _ hc0]
    linear_combination
      (Real.sqrt (eigval 1) : ℂ) *
        (-((s 1 : ℂ) - 2 * (c 2 : ℂ)) * hpre0 + 2 * hpre4)
  · rw [hcomb_eq _ _ hc1]
    linear_combination
      (Real.sqrt (eigval 1) : ℂ) *
        (-(1 + (s 2 : ℂ)) * hpre0 + ((c 2 : ℂ) - 2 * (s 1 : ℂ)) * hpre4)
  · rw [hcomb_eq _ _ hc2]
    linear_combination
      (Real.sqrt (eigval 1) : ℂ) *
        (-hpre0 + (2 * (s 1 : ℂ) - (c 2 : ℂ) + 2 * (c 1 : ℂ)) * hpre4)
  · rw [hcomb_eq _ _ hc2]
    linear_combination
      (Real.sqrt (eigval 1) : ℂ) *
        (-hpre0 + (2 * (s 1 : ℂ) - (c 2 : ℂ) + 2 * (c 1 : ℂ)) * hpre4)
  · rw [hcomb_eq _ _ hc1]
    linear_combination
      (Real.sqrt (eigval 1) : ℂ) *
        (-(1 + (s 2 : ℂ)) * hpre0 + ((c 2 : ℂ) - 2 * (s 1 : ℂ)) * hpre4)

/-- Lowering action $A_5 f_1 = \sqrt{\lambda_1} \eta (f_0 + \frac{\sqrt{5}\,c_2}{4} f_4)$. -/
theorem A₅_mulVec_f₁_eq_sqrt5_comb :
    A₅.mulVec f₁ =
      ((Real.sqrt (eigval 1) * η : ℝ) : ℂ) •
        (f₀ + ((Real.sqrt 5 * c 2 / 4 : ℝ) : ℂ) • f₄) := by
  rw [A₅_mulVec_f₁_eq_comb, cos_mixAngle_eq_η, sin_mixAngle_eq]
  have hrel : -((η : ℂ) * ((s 1 ^ 2 / 4 : ℝ) : ℂ)) =
      (η : ℂ) * ((Real.sqrt 5 * c 2 / 4 : ℝ) : ℂ) := by
    exact_mod_cast (by
      have := sqrt_five_mul_c_two
      linear_combination -(η / 4) * this :
      -(η * (s 1 ^ 2 / 4)) = η * (Real.sqrt 5 * c 2 / 4))
  ext k
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul, Complex.ofReal_mul]
  linear_combination (Real.sqrt (eigval 1) : ℂ) * (f₄ k) * hrel

/-! ### Step $1^\circ$ (Section 4): Companion operator $\mathcal{N}_5^{(s)} = A_5 A_5^{\intercal}$
and rotated eigenbasis $g_n$ -/

/-- Eigenbasis $g_0, \dots, g_4$ of $\mathcal{N}_5^{(s)} = A_5 A_5^{\intercal}$. -/
noncomputable def companionEigenvec : Fin 5 → (Fin 5 → ℂ)
  | 0 => (Real.sin mixAngle : ℂ) • f₀ + (Real.cos mixAngle : ℂ) • f₄
  | 1 => (Real.cos mixAngle : ℂ) • f₀ - (Real.sin mixAngle : ℂ) • f₄
  | 2 => f₁
  | 3 => f₂
  | 4 => f₃

@[simp] lemma companionEigenvec_zero :
    companionEigenvec 0 = (Real.sin mixAngle : ℂ) • f₀ + (Real.cos mixAngle : ℂ) • f₄ := rfl
@[simp] lemma companionEigenvec_one :
    companionEigenvec 1 = (Real.cos mixAngle : ℂ) • f₀ - (Real.sin mixAngle : ℂ) • f₄ := rfl
@[simp] lemma companionEigenvec_two : companionEigenvec 2 = f₁ := rfl
@[simp] lemma companionEigenvec_three : companionEigenvec 3 = f₂ := rfl
@[simp] lemma companionEigenvec_four : companionEigenvec 4 = f₃ := rfl

/-- $\eta$-parameterized form $g_0 = \eta (\frac{s_1^2}{4} f_0 + f_4)$. -/
theorem companionEigenvec_zero_eq_η :
    companionEigenvec 0 = (η : ℂ) • (((s 1 ^ 2 / 4 : ℝ) : ℂ) • f₀ + f₄) := by
  rw [companionEigenvec_zero, sin_mixAngle_eq, cos_mixAngle_eq_η]
  ext k
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  ring

/-- $\eta$-parameterized form $g_1 = \eta (f_0 - \frac{s_1^2}{4} f_4)$. -/
theorem companionEigenvec_one_eq_η :
    companionEigenvec 1 = (η : ℂ) • (f₀ - ((s 1 ^ 2 / 4 : ℝ) : ℂ) • f₄) := by
  rw [companionEigenvec_one, sin_mixAngle_eq, cos_mixAngle_eq_η]
  ext k
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  ring

/-- Orthonormality $(g_k, g_l) = \delta_{k,l}$ of the companion eigenvectors $g_k$. -/
theorem companionEigenvec_orthonormal (k l : Fin 5) :
    star (companionEigenvec k) ⬝ᵥ companionEigenvec l = if k = l then 1 else 0 := by
  have h00 : star f₀ ⬝ᵥ f₀ = 1 := inner_f₀_f₀
  have h44 : star f₄ ⬝ᵥ f₄ = 1 := inner_f₄_f₄
  have h04 : star f₀ ⬝ᵥ f₄ = 0 := by
    simpa [eigenvec_zero, eigenvec_four] using eigenvec_orthonormal 0 4
  have h40 : star f₄ ⬝ᵥ f₀ = 0 := by
    simpa [eigenvec_zero, eigenvec_four] using eigenvec_orthonormal 4 0
  have hcs :
      (Real.cos mixAngle : ℂ) ^ 2 + (Real.sin mixAngle : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq mixAngle
  have horth_f : ∀ m : Fin 5, m ≠ 0 → m ≠ 4 →
      star f₀ ⬝ᵥ eigenvec m = 0 ∧ star (eigenvec m) ⬝ᵥ f₀ = 0 ∧
      star f₄ ⬝ᵥ eigenvec m = 0 ∧ star (eigenvec m) ⬝ᵥ f₄ = 0 := by
    intro m hm0 hm4
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [eigenvec_zero, hm0.symm] using eigenvec_orthonormal 0 m
    · simpa [eigenvec_zero, hm0] using eigenvec_orthonormal m 0
    · simpa [eigenvec_four, hm4.symm] using eigenvec_orthonormal 4 m
    · simpa [eigenvec_four, hm4] using eigenvec_orthonormal m 4
  fin_cases k <;> fin_cases l <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, companionEigenvec_zero,
      companionEigenvec_one, companionEigenvec_two, companionEigenvec_three,
      companionEigenvec_four, Fin.reduceEq, ↓reduceIte]
  · simp only [dotProduct, Pi.star_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      star_add, star_mul, RCLike.star_def, Complex.conj_ofReal, Fin.sum_univ_five]
      at h00 h44 h04 h40 ⊢
    linear_combination ((Real.sin mixAngle : ℂ) ^ 2) * h00 +
      ((Real.cos mixAngle : ℂ) ^ 2) * h44 +
      ((Real.sin mixAngle : ℂ) * (Real.cos mixAngle : ℂ)) * (h04 + h40) + hcs
  · simp only [dotProduct, Pi.star_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      star_add, star_mul, RCLike.star_def, Complex.conj_ofReal, Fin.sum_univ_five]
      at h00 h44 h04 h40 ⊢
    linear_combination ((Real.sin mixAngle : ℂ) * (Real.cos mixAngle : ℂ)) * (h00 - h44) -
      ((Real.sin mixAngle : ℂ) ^ 2) * h04 + ((Real.cos mixAngle : ℂ) ^ 2) * h40
  · have ⟨h01, _, h41, _⟩ := horth_f 1 (by decide) (by decide)
    rw [eigenvec_one] at h01 h41
    simp only [dotProduct, Pi.star_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      star_add, star_mul, RCLike.star_def, Complex.conj_ofReal, Fin.sum_univ_five] at h01 h41 ⊢
    linear_combination (Real.sin mixAngle : ℂ) * h01 + (Real.cos mixAngle : ℂ) * h41
  · have ⟨h02, _, h42, _⟩ := horth_f 2 (by decide) (by decide)
    rw [eigenvec_two] at h02 h42
    simp only [dotProduct, Pi.star_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      star_add, star_mul, RCLike.star_def, Complex.conj_ofReal, Fin.sum_univ_five] at h02 h42 ⊢
    linear_combination (Real.sin mixAngle : ℂ) * h02 + (Real.cos mixAngle : ℂ) * h42
  · have ⟨h03, _, h43, _⟩ := horth_f 3 (by decide) (by decide)
    rw [eigenvec_three] at h03 h43
    simp only [dotProduct, Pi.star_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      star_add, star_mul, RCLike.star_def, Complex.conj_ofReal, Fin.sum_univ_five] at h03 h43 ⊢
    linear_combination (Real.sin mixAngle : ℂ) * h03 + (Real.cos mixAngle : ℂ) * h43
  · simp only [dotProduct, Pi.star_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      star_sub, star_mul, RCLike.star_def, Complex.conj_ofReal, Fin.sum_univ_five]
      at h00 h44 h04 h40 ⊢
    linear_combination ((Real.sin mixAngle : ℂ) * (Real.cos mixAngle : ℂ)) * (h00 - h44) +
      ((Real.cos mixAngle : ℂ) ^ 2) * h04 - ((Real.sin mixAngle : ℂ) ^ 2) * h40
  · simp only [dotProduct, Pi.star_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      star_sub, star_mul, RCLike.star_def, Complex.conj_ofReal, Fin.sum_univ_five]
      at h00 h44 h04 h40 ⊢
    linear_combination ((Real.cos mixAngle : ℂ) ^ 2) * h00 +
      ((Real.sin mixAngle : ℂ) ^ 2) * h44 -
      ((Real.sin mixAngle : ℂ) * (Real.cos mixAngle : ℂ)) * (h04 + h40) + hcs
  · have ⟨h01, _, h41, _⟩ := horth_f 1 (by decide) (by decide)
    rw [eigenvec_one] at h01 h41
    simp only [dotProduct, Pi.star_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      star_sub, star_mul, RCLike.star_def, Complex.conj_ofReal, Fin.sum_univ_five] at h01 h41 ⊢
    linear_combination (Real.cos mixAngle : ℂ) * h01 - (Real.sin mixAngle : ℂ) * h41
  · have ⟨h02, _, h42, _⟩ := horth_f 2 (by decide) (by decide)
    rw [eigenvec_two] at h02 h42
    simp only [dotProduct, Pi.star_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      star_sub, star_mul, RCLike.star_def, Complex.conj_ofReal, Fin.sum_univ_five] at h02 h42 ⊢
    linear_combination (Real.cos mixAngle : ℂ) * h02 - (Real.sin mixAngle : ℂ) * h42
  · have ⟨h03, _, h43, _⟩ := horth_f 3 (by decide) (by decide)
    rw [eigenvec_three] at h03 h43
    simp only [dotProduct, Pi.star_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      star_sub, star_mul, RCLike.star_def, Complex.conj_ofReal, Fin.sum_univ_five] at h03 h43 ⊢
    linear_combination (Real.cos mixAngle : ℂ) * h03 - (Real.sin mixAngle : ℂ) * h43
  · have ⟨_, h10, _, h14⟩ := horth_f 1 (by decide) (by decide)
    rw [eigenvec_one] at h10 h14
    simp only [dotProduct, Pi.star_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Fin.sum_univ_five] at h10 h14 ⊢
    linear_combination (Real.sin mixAngle : ℂ) * h10 + (Real.cos mixAngle : ℂ) * h14
  · have ⟨_, h10, _, h14⟩ := horth_f 1 (by decide) (by decide)
    rw [eigenvec_one] at h10 h14
    simp only [dotProduct, Pi.star_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Fin.sum_univ_five] at h10 h14 ⊢
    linear_combination (Real.cos mixAngle : ℂ) * h10 - (Real.sin mixAngle : ℂ) * h14
  · exact inner_f₁_f₁
  · simpa [eigenvec_one, eigenvec_two] using eigenvec_orthonormal 1 2
  · simpa [eigenvec_one, eigenvec_three] using eigenvec_orthonormal 1 3
  · have ⟨_, h20, _, h24⟩ := horth_f 2 (by decide) (by decide)
    rw [eigenvec_two] at h20 h24
    simp only [dotProduct, Pi.star_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Fin.sum_univ_five] at h20 h24 ⊢
    linear_combination (Real.sin mixAngle : ℂ) * h20 + (Real.cos mixAngle : ℂ) * h24
  · have ⟨_, h20, _, h24⟩ := horth_f 2 (by decide) (by decide)
    rw [eigenvec_two] at h20 h24
    simp only [dotProduct, Pi.star_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Fin.sum_univ_five] at h20 h24 ⊢
    linear_combination (Real.cos mixAngle : ℂ) * h20 - (Real.sin mixAngle : ℂ) * h24
  · simpa [eigenvec_two, eigenvec_one] using eigenvec_orthonormal 2 1
  · exact inner_f₂_f₂
  · simpa [eigenvec_two, eigenvec_three] using eigenvec_orthonormal 2 3
  · have ⟨_, h30, _, h34⟩ := horth_f 3 (by decide) (by decide)
    rw [eigenvec_three] at h30 h34
    simp only [dotProduct, Pi.star_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Fin.sum_univ_five] at h30 h34 ⊢
    linear_combination (Real.sin mixAngle : ℂ) * h30 + (Real.cos mixAngle : ℂ) * h34
  · have ⟨_, h30, _, h34⟩ := horth_f 3 (by decide) (by decide)
    rw [eigenvec_three] at h30 h34
    simp only [dotProduct, Pi.star_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Fin.sum_univ_five] at h30 h34 ⊢
    linear_combination (Real.cos mixAngle : ℂ) * h30 - (Real.sin mixAngle : ℂ) * h34
  · simpa [eigenvec_three, eigenvec_one] using eigenvec_orthonormal 3 1
  · simpa [eigenvec_three, eigenvec_two] using eigenvec_orthonormal 3 2
  · exact inner_f₃_f₃

/-- Eigenvalue equation $\mathcal{N}_5^{(s)} g_n = \lambda_n g_n$ (`\label{N{s}}`). -/
theorem N₅Sym_mulVec_companionEigenvec (n : Fin 5) :
    N₅Sym.mulVec (companionEigenvec n) = (eigval n : ℂ) • companionEigenvec n := by
  have hg1 : N₅Sym.mulVec (companionEigenvec 1) = (eigval 1 : ℂ) • companionEigenvec 1 := by
    have h1 := A₅_mulVec_f₁_eq_comb
    rw [← companionEigenvec_one] at h1
    have hne : (Real.sqrt (eigval 1) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr eigval_one_pos).ne'
    have hsq : (Real.sqrt (eigval 1) : ℂ) * (Real.sqrt (eigval 1) : ℂ) = (eigval 1 : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt eigval_one_pos.le
    have hAt : A₅ᵀ.mulVec (companionEigenvec 1) = (Real.sqrt (eigval 1) : ℂ) • f₁ := by
      have hN := N₅_mulVec_f₁
      rw [N₅_def, ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_smul] at hN
      ext k
      have hk := congrFun hN k
      simp only [Pi.smul_apply, smul_eq_mul] at hk ⊢
      exact mul_left_cancel₀ hne (by linear_combination hk - (f₁ k) * hsq)
    rw [N₅Sym_def, ← Matrix.mulVec_mulVec, hAt, Matrix.mulVec_smul, h1, smul_smul, hsq]
  have hg2 : N₅Sym.mulVec (companionEigenvec 2) = (eigval 2 : ℂ) • companionEigenvec 2 := by
    rw [companionEigenvec_two, N₅Sym_def, ← Matrix.mulVec_mulVec, A₅_transpose_mulVec_f₁,
      Matrix.mulVec_smul, A₅_mulVec_f₂, smul_smul]
    congr 1
    exact_mod_cast Real.mul_self_sqrt eigval_two_pos.le
  have hg3 : N₅Sym.mulVec (companionEigenvec 3) = (eigval 3 : ℂ) • companionEigenvec 3 := by
    rw [companionEigenvec_three, N₅Sym_def, ← Matrix.mulVec_mulVec, A₅_transpose_mulVec_f₂,
      Matrix.mulVec_smul, A₅_mulVec_f₃, smul_smul]
    congr 1
    exact_mod_cast Real.mul_self_sqrt eigval_three_pos.le
  have hg4 : N₅Sym.mulVec (companionEigenvec 4) = (eigval 4 : ℂ) • companionEigenvec 4 := by
    rw [companionEigenvec_four, N₅Sym_def, ← Matrix.mulVec_mulVec, A₅_transpose_mulVec_f₃_eq,
      Matrix.mulVec_smul, A₅_mulVec_f₄, smul_smul]
    congr 1
    exact_mod_cast Real.mul_self_sqrt eigval_four_pos.le
  fin_cases n
  · simp only [Fin.zero_eta]
    have hA : ∀ a b : Fin 5, star (A₅ a b) = A₅ a b := fun a b ↦ by
      simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using
        congrFun (congrFun A₅_conjTranspose_eq b) a
    have hadj : ∀ u v : Fin 5 → ℂ,
        star u ⬝ᵥ (A₅ᵀ.mulVec v) = star (A₅.mulVec u) ⬝ᵥ v := by
      intro u v
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Pi.star_apply,
        star_sum, star_mul, hA, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hsmul_orth : ∀ (r : ℝ) (k : Fin 5), k ≠ 0 →
        star ((r : ℂ) • companionEigenvec k) ⬝ᵥ companionEigenvec 0 = 0 := by
      intro r k hk
      have hk0 := companionEigenvec_orthonormal k 0
      simp only [hk, ↓reduceIte] at hk0
      simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul,
        RCLike.star_def, Complex.conj_ofReal] at hk0 ⊢
      calc
        ∑ i : Fin 5, (starRingEnd ℂ) (companionEigenvec k i) * (r : ℂ) * companionEigenvec 0 i
            = (r : ℂ) *
                ∑ i : Fin 5, (starRingEnd ℂ) (companionEigenvec k i) * companionEigenvec 0 i := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = 0 := by rw [hk0, mul_zero]
    have horth : ∀ m : Fin 5, star (eigenvec m) ⬝ᵥ (A₅ᵀ.mulVec (companionEigenvec 0)) = 0 := by
      intro m
      rw [hadj]
      fin_cases m
      · have hf0 : A₅.mulVec f₀ = 0 := by rw [f₀_eq_f₀Unnorm, A₅_mulVec_f₀Unnorm]
        simp [Fin.zero_eta, eigenvec_zero, hf0]
      · rw [Fin.mk_one, eigenvec_one, A₅_mulVec_f₁_eq_comb, ← companionEigenvec_one]
        exact hsmul_orth _ 1 (by decide)
      · change star (A₅.mulVec (eigenvec 2)) ⬝ᵥ companionEigenvec 0 = 0
        rw [eigenvec_two, A₅_mulVec_f₂, ← companionEigenvec_two]
        exact hsmul_orth _ 2 (by decide)
      · change star (A₅.mulVec (eigenvec 3)) ⬝ᵥ companionEigenvec 0 = 0
        rw [eigenvec_three, A₅_mulVec_f₃, ← companionEigenvec_three]
        exact hsmul_orth _ 3 (by decide)
      · change star (A₅.mulVec (eigenvec 4)) ⬝ᵥ companionEigenvec 0 = 0
        rw [eigenvec_four, A₅_mulVec_f₄, ← companionEigenvec_four]
        exact hsmul_orth _ 4 (by decide)
    set F : Matrix (Fin 5) (Fin 5) ℂ := Matrix.of fun m j ↦ star (eigenvec m j)
    have hFF : F * Fᴴ = 1 := by
      ext m l
      simp only [F, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        star_star, Matrix.one_apply]
      exact eigenvec_orthonormal m l
    have hFF' : Fᴴ * F = 1 := mul_eq_one_comm.mp hFF
    have hFw : F.mulVec (A₅ᵀ.mulVec (companionEigenvec 0)) = 0 := by
      ext m
      simpa only [F, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.star_apply,
        Pi.zero_apply] using horth m
    have hAt0 : A₅ᵀ.mulVec (companionEigenvec 0) = 0 := by
      calc
        A₅ᵀ.mulVec (companionEigenvec 0)
            = (1 : Matrix (Fin 5) (Fin 5) ℂ).mulVec (A₅ᵀ.mulVec (companionEigenvec 0)) :=
              (Matrix.one_mulVec _).symm
        _ = (Fᴴ * F).mulVec (A₅ᵀ.mulVec (companionEigenvec 0)) := by rw [hFF']
        _ = Fᴴ.mulVec (F.mulVec (A₅ᵀ.mulVec (companionEigenvec 0))) :=
              (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hFw, Matrix.mulVec_zero]
    rw [N₅Sym_def, ← Matrix.mulVec_mulVec, hAt0, Matrix.mulVec_zero, eigval_zero,
      Complex.ofReal_zero, zero_smul]
  · exact hg1
  · exact hg2
  · exact hg3
  · exact hg4

/-! ### Step $2^\circ$ (Section 4): Raising-power formula and discrete recurrence relations -/

/-- Raising-power representation
$f_n = (\eta \prod_{k=1}^n \sqrt{\lambda_k})^{-1} (A_5^{\intercal})^n f_0$
for $n = 1, 2, 3, 4$. -/
theorem eigenvec_succ_eq_A₅_transpose_pow_f₀ :
    eigenvec 1 = ((η * Real.sqrt (eigval 1) : ℝ) : ℂ)⁻¹ • (A₅ᵀ ^ 1).mulVec f₀ ∧
    eigenvec 2 =
      ((η * Real.sqrt (eigval 1) * Real.sqrt (eigval 2) : ℝ) : ℂ)⁻¹ • (A₅ᵀ ^ 2).mulVec f₀ ∧
    eigenvec 3 =
      ((η * Real.sqrt (eigval 1) * Real.sqrt (eigval 2) * Real.sqrt (eigval 3) : ℝ) : ℂ)⁻¹ •
        (A₅ᵀ ^ 3).mulVec f₀ ∧
    eigenvec 4 =
      ((η * Real.sqrt (eigval 1) * Real.sqrt (eigval 2) * Real.sqrt (eigval 3) *
        Real.sqrt (eigval 4) : ℝ) : ℂ)⁻¹ • (A₅ᵀ ^ 4).mulVec f₀ := by
  have h1 : (A₅ᵀ ^ 1).mulVec f₀ = ((η * Real.sqrt (eigval 1) : ℝ) : ℂ) • f₁ := by
    rw [pow_one, A₅_transpose_mulVec_f₀]
    push_cast
    rfl
  have h2 : (A₅ᵀ ^ 2).mulVec f₀ =
      ((η * Real.sqrt (eigval 1) * Real.sqrt (eigval 2) : ℝ) : ℂ) • f₂ := by
    have h1' : A₅ᵀ.mulVec f₀ = ((η * Real.sqrt (eigval 1) : ℝ) : ℂ) • f₁ := by
      simpa using h1
    rw [pow_two, ← Matrix.mulVec_mulVec, h1', Matrix.mulVec_smul,
      A₅_transpose_mulVec_f₁, smul_smul]
    congr 1
    push_cast
    ring
  have h3 : (A₅ᵀ ^ 3).mulVec f₀ =
      ((η * Real.sqrt (eigval 1) * Real.sqrt (eigval 2) * Real.sqrt (eigval 3) : ℝ) : ℂ) •
        f₃ := by
    rw [pow_succ' A₅ᵀ 2, ← Matrix.mulVec_mulVec, h2, Matrix.mulVec_smul,
      A₅_transpose_mulVec_f₂, smul_smul]
    congr 1
    push_cast
    ring
  have h4 : (A₅ᵀ ^ 4).mulVec f₀ =
      ((η * Real.sqrt (eigval 1) * Real.sqrt (eigval 2) * Real.sqrt (eigval 3) *
        Real.sqrt (eigval 4) : ℝ) : ℂ) • f₄ := by
    rw [pow_succ' A₅ᵀ 3, ← Matrix.mulVec_mulVec, h3, Matrix.mulVec_smul,
      A₅_transpose_mulVec_f₃_eq, smul_smul]
    congr 1
    push_cast
    ring
  have hη : 0 < η := by
    rw [η_def]
    have := twenty_one_sub_five_c_two_pos
    positivity
  have hne1 : ((η * Real.sqrt (eigval 1) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (mul_pos hη (Real.sqrt_pos.mpr eigval_one_pos)).ne'
  have hne2 : ((η * Real.sqrt (eigval 1) * Real.sqrt (eigval 2) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast
      (mul_pos (mul_pos hη (Real.sqrt_pos.mpr eigval_one_pos))
        (Real.sqrt_pos.mpr eigval_two_pos)).ne'
  have hne3 : ((η * Real.sqrt (eigval 1) * Real.sqrt (eigval 2) *
      Real.sqrt (eigval 3) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast
      (mul_pos (mul_pos (mul_pos hη (Real.sqrt_pos.mpr eigval_one_pos))
        (Real.sqrt_pos.mpr eigval_two_pos)) (Real.sqrt_pos.mpr eigval_three_pos)).ne'
  have hne4 : ((η * Real.sqrt (eigval 1) * Real.sqrt (eigval 2) * Real.sqrt (eigval 3) *
      Real.sqrt (eigval 4) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast
      (mul_pos (mul_pos (mul_pos (mul_pos hη (Real.sqrt_pos.mpr eigval_one_pos))
        (Real.sqrt_pos.mpr eigval_two_pos)) (Real.sqrt_pos.mpr eigval_three_pos))
        (Real.sqrt_pos.mpr eigval_four_pos)).ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [eigenvec_one, h1, inv_smul_smul₀ hne1]
  · rw [eigenvec_two, h2, inv_smul_smul₀ hne2]
  · rw [eigenvec_three, h3, inv_smul_smul₀ hne3]
  · rw [eigenvec_four, h4, inv_smul_smul₀ hne4]

/-- Three-term recurrence relation at $n = 2$:
$\sqrt{2\lambda_3}\,f_3 + \sqrt{2\lambda_2}\,f_1 = 2 X_5 f_2$. -/
theorem three_term_recurrence_two :
    ((Real.sqrt (2 * eigval 3) : ℝ) : ℂ) • f₃ + ((Real.sqrt (2 * eigval 2) : ℝ) : ℂ) • f₁ =
      (2 : ℂ) • (X₅.mulVec f₂) := by
  have hsum : (A₅ + A₅ᵀ).mulVec f₂ = ((Real.sqrt 2 : ℝ) : ℂ) • (X₅.mulVec f₂) := by
    rw [A₅_add_A₅_transpose, Matrix.smul_mulVec]
  rw [Matrix.add_mulVec, A₅_mulVec_f₂, A₅_transpose_mulVec_f₂] at hsum
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) * (Real.sqrt (eigval 2) : ℂ) =
      ((Real.sqrt (2 * eigval 2) : ℝ) : ℂ) := by
    exact_mod_cast (Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2) (eigval 2)).symm
  have hs3 : ((Real.sqrt 2 : ℝ) : ℂ) * (Real.sqrt (eigval 3) : ℂ) =
      ((Real.sqrt (2 * eigval 3) : ℝ) : ℂ) := by
    exact_mod_cast (Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2) (eigval 3)).symm
  have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 2)
  ext k
  have hk := congrFun hsum k
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk ⊢
  calc
    ((Real.sqrt (2 * eigval 3) : ℝ) : ℂ) * f₃ k +
        ((Real.sqrt (2 * eigval 2) : ℝ) : ℂ) * f₁ k
        = ((Real.sqrt 2 : ℝ) : ℂ) *
            ((Real.sqrt (eigval 2) : ℂ) * f₁ k + (Real.sqrt (eigval 3) : ℂ) * f₃ k) := by
          rw [← hs2, ← hs3]; ring
    _ = ((Real.sqrt 2 : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ) : ℂ) * (X₅.mulVec f₂ k)) := by rw [hk]
    _ = 2 * (X₅.mulVec f₂ k) := by linear_combination (X₅.mulVec f₂ k) * hsq2

/-- Three-term recurrence relation at $n = 3$:
$\sqrt{2\lambda_4}\,f_4 + \sqrt{2\lambda_3}\,f_2 = 2 X_5 f_3$. -/
theorem three_term_recurrence_three :
    ((Real.sqrt (2 * eigval 4) : ℝ) : ℂ) • f₄ + ((Real.sqrt (2 * eigval 3) : ℝ) : ℂ) • f₂ =
      (2 : ℂ) • (X₅.mulVec f₃) := by
  have hsum : (A₅ + A₅ᵀ).mulVec f₃ = ((Real.sqrt 2 : ℝ) : ℂ) • (X₅.mulVec f₃) := by
    rw [A₅_add_A₅_transpose, Matrix.smul_mulVec]
  rw [Matrix.add_mulVec, A₅_mulVec_f₃, A₅_transpose_mulVec_f₃_eq] at hsum
  have hs3 : ((Real.sqrt 2 : ℝ) : ℂ) * (Real.sqrt (eigval 3) : ℂ) =
      ((Real.sqrt (2 * eigval 3) : ℝ) : ℂ) := by
    exact_mod_cast (Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2) (eigval 3)).symm
  have hs4 : ((Real.sqrt 2 : ℝ) : ℂ) * (Real.sqrt (eigval 4) : ℂ) =
      ((Real.sqrt (2 * eigval 4) : ℝ) : ℂ) := by
    exact_mod_cast (Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2) (eigval 4)).symm
  have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 2)
  ext k
  have hk := congrFun hsum k
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk ⊢
  calc
    ((Real.sqrt (2 * eigval 4) : ℝ) : ℂ) * f₄ k +
        ((Real.sqrt (2 * eigval 3) : ℝ) : ℂ) * f₂ k
        = ((Real.sqrt 2 : ℝ) : ℂ) *
            ((Real.sqrt (eigval 3) : ℂ) * f₂ k + (Real.sqrt (eigval 4) : ℂ) * f₄ k) := by
          rw [← hs3, ← hs4]; ring
    _ = ((Real.sqrt 2 : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ) : ℂ) * (X₅.mulVec f₃ k)) := by rw [hk]
    _ = 2 * (X₅.mulVec f₃ k) := by linear_combination (X₅.mulVec f₃ k) * hsq2

/-- Four-term recurrence relation at $n = 1$:
$\sqrt{2\lambda_2}\,f_2 + \sqrt{2\lambda_1}\,\eta\,(f_0 + \frac{\sqrt{5}\,c_2}{4}\,f_4) = 2 X_5
f_1$. -/
theorem four_term_recurrence_one :
    ((Real.sqrt (2 * eigval 2) : ℝ) : ℂ) • f₂ +
        ((Real.sqrt (2 * eigval 1) * η : ℝ) : ℂ) •
          (f₀ + ((Real.sqrt 5 * c 2 / 4 : ℝ) : ℂ) • f₄) =
      (2 : ℂ) • (X₅.mulVec f₁) := by
  have hsum : (A₅ + A₅ᵀ).mulVec f₁ = ((Real.sqrt 2 : ℝ) : ℂ) • (X₅.mulVec f₁) := by
    rw [A₅_add_A₅_transpose, Matrix.smul_mulVec]
  rw [Matrix.add_mulVec, A₅_mulVec_f₁_eq_sqrt5_comb, A₅_transpose_mulVec_f₁] at hsum
  have hs1 : ((Real.sqrt 2 : ℝ) : ℂ) * (Real.sqrt (eigval 1) : ℂ) =
      ((Real.sqrt (2 * eigval 1) : ℝ) : ℂ) := by
    exact_mod_cast (Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2) (eigval 1)).symm
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) * (Real.sqrt (eigval 2) : ℂ) =
      ((Real.sqrt (2 * eigval 2) : ℝ) : ℂ) := by
    exact_mod_cast (Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2) (eigval 2)).symm
  have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 2)
  ext k
  have hk := congrFun hsum k
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul] at hk ⊢
  calc
    ((Real.sqrt (2 * eigval 2) : ℝ) : ℂ) * f₂ k +
        ((Real.sqrt (2 * eigval 1) : ℝ) : ℂ) * (η : ℂ) *
          (f₀ k + ((Real.sqrt 5 * c 2 / 4 : ℝ) : ℂ) * f₄ k)
        = ((Real.sqrt 2 : ℝ) : ℂ) *
            ((Real.sqrt (eigval 1) : ℂ) * (η : ℂ) *
                (f₀ k + ((Real.sqrt 5 * c 2 / 4 : ℝ) : ℂ) * f₄ k) +
              (Real.sqrt (eigval 2) : ℂ) * f₂ k) := by
          rw [← hs1, ← hs2]; ring
    _ = ((Real.sqrt 2 : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ) : ℂ) * (X₅.mulVec f₁ k)) := by rw [hk]
    _ = 2 * (X₅.mulVec f₁ k) := by linear_combination (X₅.mulVec f₁ k) * hsq2

/-- `Orthonormal ℂ` property of the companion eigenvectors $(g_0, \dots, g_4)$ in
`EuclideanSpace ℂ (Fin 5)`. -/
theorem orthonormal_companionEigenvec :
    Orthonormal ℂ (fun k : Fin 5 ↦ WithLp.toLp 2 (companionEigenvec k)) := by
  rw [orthonormal_iff_ite]
  intro k l
  rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
  exact companionEigenvec_orthonormal k l

/-- Bundled `OrthonormalBasis` of `EuclideanSpace ℂ (Fin 5)` formed by the companion eigenvectors
$(g_0, g_1, g_2, g_3, g_4)$ of $\mathcal{N}_5^{(s)} = A_5 A_5^{\intercal}$. -/
noncomputable def companionOrthonormalBasis :
    OrthonormalBasis (Fin 5) ℂ (EuclideanSpace ℂ (Fin 5)) :=
  (basisOfLinearIndependentOfCardEqFinrank orthonormal_companionEigenvec.linearIndependent
    (Module.finrank_eq_card_basis (EuclideanSpace.basisFun (Fin 5) ℂ).toBasis).symm
  ).toOrthonormalBasis (by
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
    exact orthonormal_companionEigenvec)

/-- Evaluation of `companionOrthonormalBasis` on basis index $k$. -/
@[simp]
theorem companionOrthonormalBasis_apply (k : Fin 5) :
    companionOrthonormalBasis k = WithLp.toLp 2 (companionEigenvec k) := by
  simp [companionOrthonormalBasis, coe_basisOfLinearIndependentOfCardEqFinrank]

/-- Uniform product-indexed raising-power representation
$f_n = (\eta \prod_{k=1}^n \lambda_k^{1/2})^{-1} (A_5^{\intercal})^n f_0$ for all $n \in
\{1, 2, 3, 4\}$. -/
theorem eigenvec_eq_prod_A₅_transpose_pow_f₀ {n : Fin 5} (hn : n ≠ 0) :
    eigenvec n =
      ((η * ∏ k ∈ Finset.univ.filter (fun k : Fin 5 ↦ 1 ≤ k.val ∧ k.val ≤ n.val),
          Real.sqrt (eigval k) : ℝ) : ℂ)⁻¹ •
        (A₅ᵀ ^ n.val).mulVec f₀ := by
  obtain ⟨h1, h2, h3, h4⟩ := eigenvec_succ_eq_A₅_transpose_pow_f₀
  fin_cases n
  · exact absurd rfl hn
  · have hS : (Finset.univ.filter fun k : Fin 5 ↦ 1 ≤ k.val ∧ k.val ≤ 1) = {1} := by decide
    simp only [Fin.mk_one, hS, Finset.prod_singleton]
    exact h1
  · have hS : (Finset.univ.filter fun k : Fin 5 ↦ 1 ≤ k.val ∧ k.val ≤ 2) = {1, 2} := by decide
    have hprod : (∏ k ∈ ({1, 2} : Finset (Fin 5)), Real.sqrt (eigval k)) =
        Real.sqrt (eigval 1) * Real.sqrt (eigval 2) := by
      simp
    simp only [Fin.reduceFinMk, hS, hprod, ← mul_assoc]
    exact h2
  · have hS : (Finset.univ.filter fun k : Fin 5 ↦ 1 ≤ k.val ∧ k.val ≤ 3) = {1, 2, 3} := by decide
    have hprod : (∏ k ∈ ({1, 2, 3} : Finset (Fin 5)), Real.sqrt (eigval k)) =
        Real.sqrt (eigval 1) * Real.sqrt (eigval 2) * Real.sqrt (eigval 3) := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
        mul_assoc]
    change eigenvec 3 =
      ((η * ∏ k ∈ Finset.univ.filter (fun k : Fin 5 ↦ 1 ≤ k.val ∧ k.val ≤ 3),
          Real.sqrt (eigval k) : ℝ) : ℂ)⁻¹ • (A₅ᵀ ^ 3).mulVec f₀
    rw [hS, hprod, ← mul_assoc, ← mul_assoc]
    exact h3
  · have hS : (Finset.univ.filter fun k : Fin 5 ↦ 1 ≤ k.val ∧ k.val ≤ 4) = {1, 2, 3, 4} := by
      decide
    have hprod : (∏ k ∈ ({1, 2, 3, 4} : Finset (Fin 5)), Real.sqrt (eigval k)) =
        Real.sqrt (eigval 1) * Real.sqrt (eigval 2) * Real.sqrt (eigval 3) *
          Real.sqrt (eigval 4) := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_singleton]
      ring
    change eigenvec 4 =
      ((η * ∏ k ∈ Finset.univ.filter (fun k : Fin 5 ↦ 1 ≤ k.val ∧ k.val ≤ 4),
          Real.sqrt (eigval k) : ℝ) : ℂ)⁻¹ • (A₅ᵀ ^ 4).mulVec f₀
    rw [hS, hprod, ← mul_assoc, ← mul_assoc, ← mul_assoc]
    exact h4

/-- Uniform three-term recurrence relation
$\sqrt{2\lambda_{n+1}}\,f_{n+1} + \sqrt{2\lambda_n}\,f_{n-1} = 2 X_5 f_n$ for $n \in \{2, 3\}$. -/
theorem three_term_recurrence {n : Fin 5} (hn : n = 2 ∨ n = 3) :
    ((Real.sqrt (2 * eigval (n + 1)) : ℝ) : ℂ) • eigenvec (n + 1) +
        ((Real.sqrt (2 * eigval n) : ℝ) : ℂ) • eigenvec (n - 1) =
      (2 : ℂ) • (X₅.mulVec (eigenvec n)) := by
  rcases hn with rfl | rfl
  · simpa [eigenvec_one, eigenvec_two, eigenvec_three] using three_term_recurrence_two
  · simpa [eigenvec_two, eigenvec_three, eigenvec_four] using three_term_recurrence_three

end Papers.arxiv_2501_00148
