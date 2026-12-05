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

public import Papers.arxiv_2501_00148.Eigenvectors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Higher Eigenvectors and Complete Orthonormal Basis (`arXiv:2501.00148v1`)

This module continues `Papers.arxiv_2501_00148.Eigenvectors` by constructing the third and fourth
excited eigenvectors $f_3, f_4$ of the $5 \times 5$ discrete number operator $\mathcal{N}_5$,
establishing the uniform eigenvalue-parameterized representations and orthonormality of
$f_0, f_1, f_2, f_3, f_4$ of $\mathcal{N}_5$ and $\Phi_5$ in Section 3 of
`arXiv:2501.00148v1`.

## Main declarations

* `Papers.arxiv_2501_00148.f₃`, `Papers.arxiv_2501_00148.vVec`,
  `Papers.arxiv_2501_00148.f₄`, `Papers.arxiv_2501_00148.f₀`,
  `Papers.arxiv_2501_00148.eigenvec`: the complete orthonormal eigenbasis $(f_0, \dots, f_4)$
  of $\mathcal{N}_5$ and $\Phi_5$.
* `Papers.arxiv_2501_00148.N₅_mulVec_eigenvec`: $\mathcal{N}_5 f_k = \lambda_k f_k$.
* `Papers.arxiv_2501_00148.Φ₅_mulVec_eigenvec`: $\Phi_5 f_k = i^k f_k$.
* `Papers.arxiv_2501_00148.eigenvec_orthonormal`: $(f_k, f_l) = \delta_{k,l}$.

## Source correspondence

* Section 3, Step $4^\circ$ (`\label{A(int)f2}`--`\label{lambda3}`): `f₃`,
  `A₅_transpose_mulVec_f₂_eq`, `A₅_transpose_mulVec_f₂`, `Φ₅_mulVec_f₃`, `A₅_mulVec_f₃`,
  `N₅_mulVec_f₃`.
* Section 3, Step $5^\circ$ (`\label{A(int)f3}`--`\label{f4}`): `vVec`,
  `A₅_transpose_mulVec_f₃`, `Φ₅_mulVec_vVec`, `A₅_mulVec_vVec`, `N₅_mulVec_vVec`, `f₄`,
  `vVec_eq_sqrt_eigval_four_smul_f₄`, `A₅_transpose_mulVec_f₃_eq`, `A₅_mulVec_f₄`,
  `N₅_mulVec_f₄`, `Φ₅_mulVec_f₄`.
* Section 3, Remark 1 (`\label{f0-3}`--`\label{ortno}`): `f₀`, `eigenvec`, `f₁_eq_eigval_form`,
  `f₂_eq_eigval_form`, `f₃_eq_eigval_form`, `N₅_mulVec_eigenvec`, `Φ₅_mulVec_eigenvec`,
  `eigenvec_orthonormal`.

## Formalization Notes

* Section 3, Step $5^\circ$ and Remark 1: scalar prefactor and normalization typos in
  `arXiv:2501.00148v1`
  are repaired here and refuted by explicit counterexamples in
  `Papers.arxiv_2501_00148.Section3Errata` (see `README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2501_00148

open Complex Matrix
open scoped Matrix

/-! ### Step $4^\circ$: Third excited eigenvector $f_3$ and eigenvalue $\lambda_3$ -/

/-- Unit-length $P_d$-antisymmetric third excited eigenvector
$f_3 = \frac{1}{2\sqrt{s_2(s_2 - 1)}}(0, 1 - s_2, c_1, -c_1, s_2 - 1)^{\intercal}$. -/
noncomputable def f₃ : Fin 5 → ℂ :=
  ((2 * Real.sqrt (s 2 * (s 2 - 1)) : ℂ)⁻¹) •
    ![0, (1 - s 2 : ℂ), (c 1 : ℂ), -(c 1 : ℂ), (s 2 - 1 : ℂ)]

lemma f₃_def :
    f₃ = ((2 * Real.sqrt (s 2 * (s 2 - 1)) : ℂ)⁻¹) •
      ![0, (1 - s 2 : ℂ), (c 1 : ℂ), -(c 1 : ℂ), (s 2 - 1 : ℂ)] :=
  rfl

/-- $P_d$-antisymmetry of the third excited eigenvector $f_3$. -/
theorem isPdAntisymmetric_f₃ : IsPdAntisymmetric f₃ := by
  rw [isPdAntisymmetric_iff]
  simp [f₃_def]
  ring

/-- Unit Euclidean norm $(f_3, f_3) = 1$. -/
theorem inner_f₃_f₃ : star f₃ ⬝ᵥ f₃ = 1 := by
  have hpos : 0 < s 2 * (s 2 - 1) := mul_pos s_two_pos (sub_pos.mpr one_lt_s_two)
  have hsq : (Real.sqrt (s 2 * (s 2 - 1)) : ℂ) * (Real.sqrt (s 2 * (s 2 - 1)) : ℂ) =
      (s 2 * (s 2 - 1) : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hpos.le
  have hne : (4 * (s 2 * (s 2 - 1) : ℂ)) ≠ 0 := by
    exact_mod_cast (by positivity : 0 < 4 * (s 2 * (s 2 - 1))).ne'
  have hraw : 2 * ((1 - (s 2 : ℂ)) ^ 2 + (c 1 : ℂ) ^ 2) = 4 * (s 2 * (s 2 - 1) : ℂ) := by
    exact_mod_cast (by
      linear_combination -2 * s_two_sq + 2 * c_one_sq :
        2 * ((1 - s 2) ^ 2 + c 1 ^ 2) = 4 * (s 2 * (s 2 - 1)))
  have hsum :
      star f₃ ⬝ᵥ f₃ =
        (((Real.sqrt (s 2 * (s 2 - 1)) : ℂ) * (Real.sqrt (s 2 * (s 2 - 1)) : ℂ))⁻¹) *
          (2 * ((1 - (s 2 : ℂ)) ^ 2 + (c 1 : ℂ) ^ 2)) / 4 := by
    simp [f₃_def, dotProduct, Fin.sum_univ_five, Complex.conj_ofReal, map_ofNat]
    ring
  rw [hsum, hsq, hraw]
  have hposC : (s 2 : ℂ) * ((s 2 : ℂ) - 1) ≠ 0 := by exact_mod_cast hpos.ne'
  calc
    ((s 2 : ℂ) * ((s 2 : ℂ) - 1))⁻¹ * (4 * ((s 2 : ℂ) * ((s 2 : ℂ) - 1))) / 4
        = (((s 2 : ℂ) * ((s 2 : ℂ) - 1))⁻¹ * ((s 2 : ℂ) * ((s 2 : ℂ) - 1))) * (4 / 4) := by ring
    _ = 1 := by rw [inv_mul_cancel₀ hposC]; norm_num

/-- Explicit matrix evaluation of $A_5^{\intercal} f_2$. -/
theorem A₅_transpose_mulVec_f₂_eq :
    A₅ᵀ.mulVec f₂ = ((2 * Real.sqrt 2 * c 1 : ℂ)⁻¹) •
      ![0, (1 - s 2 : ℂ), (c 1 : ℂ), -(c 1 : ℂ), (s 2 - 1 : ℂ)] := by
  rw [A₅_transpose_mulVec_of_isPdSymmetric_of_Φ₅_neg isPdSymmetric_f₂ Φ₅_mulVec_f₂]
  have hs2ne : (s 2 : ℂ) ≠ 0 := by exact_mod_cast s_two_pos.ne'
  have hc1ne : (c 1 : ℂ) ≠ 0 := by exact_mod_cast c_one_pos.ne'
  have hrow1 : (s 1 : ℂ) + (c 2 : ℂ) - (c 1 : ℂ) = (s 1 : ℂ) * (1 - (s 2 : ℂ)) := by
    exact_mod_cast (by
      linear_combination s_one_mul_s_two_eq_c_sub : s 1 + c 2 - c 1 = s 1 * (1 - s 2))
  have hs2 : (s 2 : ℂ) = (s 1 : ℂ) * (c 1 : ℂ) := by exact_mod_cast s_two_eq_s_one_mul_c_one
  have hrow1_4 :
      -(c 1 : ℂ) * ((s 1 : ℂ) + (c 2 : ℂ) - (c 1 : ℂ)) = -(s 2 : ℂ) + (s 2 : ℂ) ^ 2 := by
    rw [hrow1]
    linear_combination (1 - (s 2 : ℂ)) * hs2
  ext k
  fin_cases k <;>
    (simp only [f₂_def, X₅_apply, Matrix.mulVec, dotProduct, Matrix.sub_apply,
      Pi.smul_apply, Fin.sum_univ_five, Matrix.cons_val_zero,
      Fin.zero_eta, Fin.mk_one, Fin.val_zero, Fin.val_one, smul_eq_mul];
     rw [ℬ_sym_def];
     norm_num;
     first
     | done
     | (try rw [s_three_eq_neg_s_two];
        try rw [s_four_eq_neg_s_one];
        push_cast;
        field_simp [hs2ne, hc1ne];
        first
        | linear_combination (c 1 : ℂ) * hrow1 - (1 - (s 2 : ℂ)) * hs2
        | linear_combination hrow1_4
        | ring))

private lemma two_mul_sqrt_s_two_mul_s_two_sub_one :
    2 * Real.sqrt (s 2 * (s 2 - 1)) = 2 * Real.sqrt 2 * c 1 * Real.sqrt (eigval 3) := by
  have hpos : 0 < s 2 * (s 2 - 1) := mul_pos s_two_pos (sub_pos.mpr one_lt_s_two)
  have hsq : (2 * Real.sqrt (s 2 * (s 2 - 1))) ^ 2 =
      (2 * Real.sqrt 2 * c 1 * Real.sqrt (eigval 3)) ^ 2 := by
    have hsq1 : (Real.sqrt (s 2 * (s 2 - 1))) ^ 2 = s 2 * (s 2 - 1) := Real.sq_sqrt hpos.le
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)
    have hsq3 : (Real.sqrt (eigval 3)) ^ 2 = eigval 3 := Real.sq_sqrt eigval_three_pos.le
    calc
      (2 * Real.sqrt (s 2 * (s 2 - 1))) ^ 2
          = 4 * (s 2 * (s 2 - 1)) := by rw [mul_pow, hsq1]; ring
      _ = 4 * (2 * c 1 ^ 2 * eigval 3) := by rw [eigval_three_eq_s_two_div_c_one_sq]
      _ = (2 * Real.sqrt 2 * c 1 * Real.sqrt (eigval 3)) ^ 2 := by
            rw [mul_pow, mul_pow, mul_pow, hsq2, hsq3]; ring
  have hlhs_pos : 0 ≤ 2 * Real.sqrt (s 2 * (s 2 - 1)) := by positivity
  have hrhs_pos : 0 ≤ 2 * Real.sqrt 2 * c 1 * Real.sqrt (eigval 3) := by
    have := c_one_pos.le
    positivity
  nlinarith

/-- Ladder relation $A_5^{\intercal} f_2 = \sqrt{\lambda_3} f_3$. -/
theorem A₅_transpose_mulVec_f₂ :
    A₅ᵀ.mulVec f₂ = (Real.sqrt (eigval 3) : ℂ) • f₃ := by
  rw [A₅_transpose_mulVec_f₂_eq, f₃_def, smul_smul]
  congr 1
  have hpos : 0 < s 2 * (s 2 - 1) := mul_pos s_two_pos (sub_pos.mpr one_lt_s_two)
  have hc1 := c_one_pos
  have hsC : 2 * (Real.sqrt (s 2 * (s 2 - 1)) : ℂ) =
      2 * (Real.sqrt 2 : ℂ) * (c 1 : ℂ) * (Real.sqrt (eigval 3) : ℂ) := by
    exact_mod_cast two_mul_sqrt_s_two_mul_s_two_sub_one
  have hden1 : 2 * (Real.sqrt 2 : ℂ) * (c 1 : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : 0 < 2 * Real.sqrt 2 * c 1).ne'
  have hden2 : 2 * (Real.sqrt (s 2 * (s 2 - 1)) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : 0 < 2 * Real.sqrt (s 2 * (s 2 - 1))).ne'
  set D1 : ℂ := 2 * (Real.sqrt 2 : ℂ) * (c 1 : ℂ)
  set D2 : ℂ := 2 * (Real.sqrt (s 2 * (s 2 - 1)) : ℂ)
  have h1 : D1 * D1⁻¹ * D2 = D1 * ((Real.sqrt (eigval 3) : ℂ) * D2⁻¹) * D2 := by
    calc
      D1 * D1⁻¹ * D2 = 1 * D2 := by rw [mul_inv_cancel₀ hden1]
      _ = 2 * (Real.sqrt (s 2 * (s 2 - 1)) : ℂ) := by dsimp [D2]; ring
      _ = (2 * (Real.sqrt 2 : ℂ) * (c 1 : ℂ)) * (Real.sqrt (eigval 3) : ℂ) := hsC
      _ = D1 * ((Real.sqrt (eigval 3) : ℂ) * (D2⁻¹ * D2)) := by rw [inv_mul_cancel₀ hden2]; ring
      _ = D1 * ((Real.sqrt (eigval 3) : ℂ) * D2⁻¹) * D2 := by ring
  exact mul_right_cancel₀ hden2 (mul_left_cancel₀ hden1 (by simpa only [mul_assoc] using h1))

/-- $\Phi_5 f_3 = -i f_3$. -/
theorem Φ₅_mulVec_f₃ : Φ₅.mulVec f₃ = -Complex.I • f₃ := by
  have hΦ2 : Φ₅.mulVec (A₅ᵀ.mulVec f₂) = (Complex.I * (-1)) • A₅ᵀ.mulVec f₂ :=
    Φ₅_mulVec_A₅_transpose_mulVec (by rw [Φ₅_mulVec_f₂, neg_one_smul])
  rw [A₅_transpose_mulVec_f₂, Matrix.mulVec_smul, smul_smul] at hΦ2
  have hne : (Real.sqrt (eigval 3) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr eigval_three_pos).ne'
  ext k
  have hk := congrFun hΦ2 k
  simp only [Pi.smul_apply, smul_eq_mul] at hk ⊢
  exact mul_left_cancel₀ hne (by linear_combination hk)

/-- Lowering relation $A_5 f_3 = \sqrt{\lambda_3} f_2$. -/
theorem A₅_mulVec_f₃ : A₅.mulVec f₃ = (Real.sqrt (eigval 3) : ℂ) • f₂ := by
  rw [A₅_mulVec_of_isPdAntisymmetric_of_Φ₅_neg_I isPdAntisymmetric_f₃ Φ₅_mulVec_f₃]
  have hs2pos := s_two_pos
  have hc1pos := c_one_pos
  have hs2ne : (s 2 : ℂ) ≠ 0 := by exact_mod_cast hs2pos.ne'
  have hc1ne : (c 1 : ℂ) ≠ 0 := by exact_mod_cast hc1pos.ne'
  have hpos : 0 < s 2 * (s 2 - 1) := mul_pos hs2pos (sub_pos.mpr one_lt_s_two)
  have hscale :
      ((Real.sqrt 2 : ℂ)⁻¹) * ((2 * Real.sqrt (s 2 * (s 2 - 1)) : ℂ)⁻¹) *
        (((s 2 : ℂ) - 1) / (c 1 : ℂ)) =
        (Real.sqrt (eigval 3) : ℂ) * ((2 * (s 2 : ℂ))⁻¹) := by
    have hrel1 : 2 * (Real.sqrt (s 2 * (s 2 - 1)) : ℂ) =
        2 * (Real.sqrt 2 : ℂ) * (c 1 : ℂ) * (Real.sqrt (eigval 3) : ℂ) := by
      exact_mod_cast two_mul_sqrt_s_two_mul_s_two_sub_one
    have hrel2 : 2 * (c 1 : ℂ) ^ 2 * (eigval 3 : ℂ) = (s 2 : ℂ) * ((s 2 : ℂ) - 1) := by
      exact_mod_cast eigval_three_eq_s_two_div_c_one_sq
    have hsq3 : (Real.sqrt (eigval 3) : ℂ) * (Real.sqrt (eigval 3) : ℂ) = (eigval 3 : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt eigval_three_pos.le
    have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      exact_mod_cast Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 2)
    have hden1 : (Real.sqrt 2 : ℂ) * (2 * (Real.sqrt (s 2 * (s 2 - 1)) : ℂ)) * (c 1 : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity :
        0 < Real.sqrt 2 * (2 * Real.sqrt (s 2 * (s 2 - 1))) * c 1).ne'
    have hden2 : 2 * (s 2 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 0 < 2 * s 2).ne'
    set D1 : ℂ := (Real.sqrt 2 : ℂ) * (2 * (Real.sqrt (s 2 * (s 2 - 1)) : ℂ)) * (c 1 : ℂ)
    set D2 : ℂ := 2 * (s 2 : ℂ)
    have h1 :
        D1 * (((Real.sqrt 2 : ℂ)⁻¹) * ((2 * Real.sqrt (s 2 * (s 2 - 1)) : ℂ)⁻¹) *
          (((s 2 : ℂ) - 1) / (c 1 : ℂ))) * D2 =
        D1 * ((Real.sqrt (eigval 3) : ℂ) * D2⁻¹) * D2 := by
      have hl :
          D1 * (((Real.sqrt 2 : ℂ)⁻¹) * ((2 * Real.sqrt (s 2 * (s 2 - 1)) : ℂ)⁻¹) *
            (((s 2 : ℂ) - 1) / (c 1 : ℂ))) = (s 2 : ℂ) - 1 := by
        have ha : (Real.sqrt 2 : ℂ) ≠ 0 := by
          exact_mod_cast (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2)).ne'
        have hb : 2 * (Real.sqrt (s 2 * (s 2 - 1)) : ℂ) ≠ 0 := by
          exact_mod_cast (by positivity : 0 < 2 * Real.sqrt (s 2 * (s 2 - 1))).ne'
        calc
          ((Real.sqrt 2 : ℂ) * (2 * (Real.sqrt (s 2 * (s 2 - 1)) : ℂ)) * (c 1 : ℂ)) *
              (((Real.sqrt 2 : ℂ)⁻¹) * ((2 * Real.sqrt (s 2 * (s 2 - 1)) : ℂ)⁻¹) *
                (((s 2 : ℂ) - 1) * (c 1 : ℂ)⁻¹))
              = ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)⁻¹) *
                  ((2 * (Real.sqrt (s 2 * (s 2 - 1)) : ℂ)) *
                    (2 * (Real.sqrt (s 2 * (s 2 - 1)) : ℂ))⁻¹) *
                  ((c 1 : ℂ) * (c 1 : ℂ)⁻¹) * ((s 2 : ℂ) - 1) := by ring
          _ = (s 2 : ℂ) - 1 := by
                rw [mul_inv_cancel₀ ha, mul_inv_cancel₀ hb, mul_inv_cancel₀ hc1ne]; ring
      calc
        D1 * (((Real.sqrt 2 : ℂ)⁻¹) * ((2 * Real.sqrt (s 2 * (s 2 - 1)) : ℂ)⁻¹) *
              (((s 2 : ℂ) - 1) / (c 1 : ℂ))) * D2
            = ((s 2 : ℂ) - 1) * (2 * (s 2 : ℂ)) := by rw [hl]
        _ = 2 * ((s 2 : ℂ) * ((s 2 : ℂ) - 1)) := by ring
        _ = 2 * (2 * (c 1 : ℂ) ^ 2 * (eigval 3 : ℂ)) := by rw [← hrel2]
        _ = ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) *
              (2 * (c 1 : ℂ) ^ 2 * ((Real.sqrt (eigval 3) : ℂ) * (Real.sqrt (eigval 3) : ℂ))) := by
            rw [h2, hsq3]
        _ = (Real.sqrt (eigval 3) : ℂ) *
              ((Real.sqrt 2 : ℂ) *
                (2 * (Real.sqrt 2 : ℂ) * (c 1 : ℂ) * (Real.sqrt (eigval 3) : ℂ))) *
              (c 1 : ℂ) := by ring
        _ = (Real.sqrt (eigval 3) : ℂ) *
              ((Real.sqrt 2 : ℂ) * (2 * (Real.sqrt (s 2 * (s 2 - 1)) : ℂ))) * (c 1 : ℂ) := by
            rw [← hrel1]
        _ = D1 * ((Real.sqrt (eigval 3) : ℂ) * (D2⁻¹ * D2)) := by
            rw [inv_mul_cancel₀ hden2]; dsimp [D1]; ring
        _ = D1 * ((Real.sqrt (eigval 3) : ℂ) * D2⁻¹) * D2 := by ring
    exact mul_right_cancel₀ hden2 (mul_left_cancel₀ hden1 (by simpa only [mul_assoc] using h1))
  have hrow0 : ((s 2 : ℂ)⁻¹) * (-2 * (1 - (s 2 : ℂ)) - 2 * (c 1 : ℂ) ^ 2) =
      (-2 * (c 1 : ℂ)) * (((s 2 : ℂ) - 1) / (c 1 : ℂ)) := by
    have hnum : -2 * (1 - (s 2 : ℂ)) - 2 * (c 1 : ℂ) ^ 2 = -2 * (s 2 : ℂ) * ((s 2 : ℂ) - 1) := by
      exact_mod_cast (by
        linear_combination 2 * s_two_sq - 2 * c_one_sq :
          -2 * (1 - s 2) - 2 * c 1 ^ 2 = -2 * s 2 * (s 2 - 1))
    rw [hnum]
    field_simp [hs2ne, hc1ne]
  have hrow1 :
      (s 1 : ℂ) * (1 - (s 2 : ℂ)) - ((s 2 : ℂ)⁻¹) * ((c 1 : ℂ) * (1 - (s 2 : ℂ)) - (c 1 : ℂ)) =
        ((s 2 : ℂ) - 1) / (c 1 : ℂ) := by
    have hid : ((s 1 : ℂ) * (1 - (s 2 : ℂ)) + (c 1 : ℂ)) * (c 1 : ℂ) = (s 2 : ℂ) - 1 := by
      exact_mod_cast (by
        calc
          (s 1 * (1 - s 2) + c 1) * c 1
              = (s 1 * c 1) * (1 - s 2) + c 1 ^ 2 := by ring
          _ = s 2 * (1 - s 2) + (1 - c 1) := by rw [← s_two_eq_s_one_mul_c_one, c_one_sq]
          _ = s 2 - s 2 ^ 2 + 1 - c 1 := by ring
          _ = s 2 - (2 - c 1) + 1 - c 1 := by rw [s_two_sq]
          _ = s 2 - 1 := by ring :
          (s 1 * (1 - s 2) + c 1) * c 1 = s 2 - 1)
    have hnum : (c 1 : ℂ) * (1 - (s 2 : ℂ)) - (c 1 : ℂ) = -(c 1 : ℂ) * (s 2 : ℂ) := by ring
    rw [hnum]
    field_simp [hs2ne, hc1ne]
    linear_combination hid
  have hrow2 : -((s 2 : ℂ)⁻¹) * ((c 2 : ℂ) * (1 - (s 2 : ℂ))) +
      ((s 2 : ℂ) - ((s 2 : ℂ)⁻¹) * ((c 1 : ℂ) ^ 2)) * (c 1 : ℂ) =
      ((s 2 : ℂ) - 1) / (c 1 : ℂ) := by
    have hid : (-((c 2 : ℂ) * (1 - (s 2 : ℂ))) + ((s 2 : ℂ) ^ 2 - (c 1 : ℂ) ^ 2) * (c 1 : ℂ)) *
        (c 1 : ℂ) = (s 2 : ℂ) * ((s 2 : ℂ) - 1) := by
      exact_mod_cast (by
        have hc2 : c 2 = -1 - c 1 := by linear_combination c_one_add_c_two
        calc
          (-(c 2 * (1 - s 2)) + (s 2 ^ 2 - c 1 ^ 2) * c 1) * c 1
              = (-((-1 - c 1) * (1 - s 2)) + ((2 - c 1) - (1 - c 1)) * c 1) * c 1 := by
                rw [hc2, s_two_sq, c_one_sq]
          _ = (1 + 2 * c 1 - s 2 - s 2 * c 1) * c 1 := by ring
          _ = (1 + 2 * c 1 - s 2 - (s 1 - s 2)) * c 1 := by rw [s_two_mul_c_one]
          _ = c 1 + 2 * c 1 ^ 2 - s 1 * c 1 := by ring
          _ = c 1 + 2 * (1 - c 1) - s 2 := by rw [c_one_sq, ← s_two_eq_s_one_mul_c_one]
          _ = (2 - c 1) - s 2 := by ring
          _ = s 2 ^ 2 - s 2 := by rw [s_two_sq]
          _ = s 2 * (s 2 - 1) := by ring :
          (-(c 2 * (1 - s 2)) + (s 2 ^ 2 - c 1 ^ 2) * c 1) * c 1 = s 2 * (s 2 - 1))
    field_simp [hs2ne, hc1ne]
    linear_combination hid
  ext k
  fin_cases k <;>
    (simp only [f₃_def, f₂_def, X₅_apply, Matrix.mulVec, dotProduct, Matrix.sub_apply,
      Pi.smul_apply, Matrix.smul_apply, Fin.sum_univ_five, Matrix.cons_val_zero,
      Fin.zero_eta, Fin.mk_one, Fin.val_zero, Fin.val_one, smul_eq_mul];
     rw [ℬ_anti_def];
     norm_num [-eigval_three];
     try simp only [s_three_eq_neg_s_two, s_four_eq_neg_s_one];
     push_cast;
     first
     | linear_combination
         ((Real.sqrt 2 : ℂ)⁻¹) * ((2 * Real.sqrt (s 2 * (s 2 - 1)) : ℂ)⁻¹) * hrow0 +
           (-2 * (c 1 : ℂ)) * hscale
     | linear_combination
         ((Real.sqrt 2 : ℂ)⁻¹) * ((2 * Real.sqrt (s 2 * (s 2 - 1)) : ℂ)⁻¹) * hrow1 + hscale
     | linear_combination
         ((Real.sqrt 2 : ℂ)⁻¹) * ((2 * Real.sqrt (s 2 * (s 2 - 1)) : ℂ)⁻¹) * hrow2 + hscale)

/-- Eigenvalue equation $\mathcal{N}_5 f_3 = \lambda_3 f_3$. -/
theorem N₅_mulVec_f₃ : N₅.mulVec f₃ = (eigval 3 : ℂ) • f₃ := by
  rw [N₅_def, ← Matrix.mulVec_mulVec, A₅_mulVec_f₃, Matrix.mulVec_smul,
    A₅_transpose_mulVec_f₂, smul_smul]
  congr 1
  exact_mod_cast Real.mul_self_sqrt eigval_three_pos.le

/-! ### Step $5^\circ$: Fourth excited eigenvector $f_4$ and eigenvalue $\lambda_4$ -/

/-- Intermediate $P_d$-symmetric vector
$v = \frac{\sqrt{\lambda_3}}{2 s_2}(2 c_1, -(2 s_2 + 1), 2 s_2 + 3 - 2 c_1,
2 s_2 + 3 - 2 c_1, -(2 s_2 + 1))^{\intercal}$. -/
noncomputable def vVec : Fin 5 → ℂ :=
  ((Real.sqrt (eigval 3) / (2 * s 2) : ℂ)) •
    ![(2 * c 1 : ℂ), -(2 * s 2 + 1 : ℂ), (2 * s 2 + 3 - 2 * c 1 : ℂ),
      (2 * s 2 + 3 - 2 * c 1 : ℂ), -(2 * s 2 + 1 : ℂ)]

lemma vVec_def :
    vVec = ((Real.sqrt (eigval 3) / (2 * s 2) : ℂ)) •
      ![(2 * c 1 : ℂ), -(2 * s 2 + 1 : ℂ), (2 * s 2 + 3 - 2 * c 1 : ℂ),
        (2 * s 2 + 3 - 2 * c 1 : ℂ), -(2 * s 2 + 1 : ℂ)] :=
  rfl

/-- $P_d$-symmetry of the intermediate vector $v = A_5^{\intercal} f_3$. -/
theorem isPdSymmetric_vVec : IsPdSymmetric vVec := by
  rw [isPdSymmetric_iff]
  simp [vVec_def]

/-- Ladder action $A_5^{\intercal} f_3 = v$. -/
theorem A₅_transpose_mulVec_f₃ : A₅ᵀ.mulVec f₃ = vVec := by
  rw [A₅_transpose_mulVec_of_isPdAntisymmetric_of_Φ₅_neg_I isPdAntisymmetric_f₃ Φ₅_mulVec_f₃]
  have hs2pos := s_two_pos
  have hc1pos := c_one_pos
  have hs2ne : (s 2 : ℂ) ≠ 0 := by exact_mod_cast hs2pos.ne'
  have hc1ne : (c 1 : ℂ) ≠ 0 := by exact_mod_cast hc1pos.ne'
  have hpos : 0 < s 2 * (s 2 - 1) := mul_pos hs2pos (sub_pos.mpr one_lt_s_two)
  have hscale :
      ((Real.sqrt 2 : ℂ)⁻¹) * ((2 * Real.sqrt (s 2 * (s 2 - 1)) : ℂ)⁻¹) *
        (((s 2 : ℂ) - 1) / (c 1 : ℂ)) =
        (Real.sqrt (eigval 3) : ℂ) / (2 * (s 2 : ℂ)) := by
    have hrel1 : 2 * (Real.sqrt (s 2 * (s 2 - 1)) : ℂ) =
        2 * (Real.sqrt 2 : ℂ) * (c 1 : ℂ) * (Real.sqrt (eigval 3) : ℂ) := by
      exact_mod_cast two_mul_sqrt_s_two_mul_s_two_sub_one
    have hrel2 : 2 * (c 1 : ℂ) ^ 2 * (eigval 3 : ℂ) = (s 2 : ℂ) * ((s 2 : ℂ) - 1) := by
      exact_mod_cast eigval_three_eq_s_two_div_c_one_sq
    have hsq3 : (Real.sqrt (eigval 3) : ℂ) * (Real.sqrt (eigval 3) : ℂ) = (eigval 3 : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt eigval_three_pos.le
    have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hden1 : (Real.sqrt 2 : ℂ) * (2 * (Real.sqrt (s 2 * (s 2 - 1)) : ℂ)) * (c 1 : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity :
        0 < Real.sqrt 2 * (2 * Real.sqrt (s 2 * (s 2 - 1))) * c 1).ne'
    have hden2 : 2 * (s 2 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 0 < 2 * s 2).ne'
    set D1 : ℂ := (Real.sqrt 2 : ℂ) * (2 * (Real.sqrt (s 2 * (s 2 - 1)) : ℂ)) * (c 1 : ℂ)
    set D2 : ℂ := 2 * (s 2 : ℂ)
    have h1 :
        D1 * (((Real.sqrt 2 : ℂ)⁻¹) * ((2 * Real.sqrt (s 2 * (s 2 - 1)) : ℂ)⁻¹) *
          (((s 2 : ℂ) - 1) / (c 1 : ℂ))) * D2 =
        D1 * ((Real.sqrt (eigval 3) : ℂ) / D2) * D2 := by
      have hl :
          D1 * (((Real.sqrt 2 : ℂ)⁻¹) * ((2 * Real.sqrt (s 2 * (s 2 - 1)) : ℂ)⁻¹) *
            (((s 2 : ℂ) - 1) / (c 1 : ℂ))) = (s 2 : ℂ) - 1 := by
        have ha : (Real.sqrt 2 : ℂ) ≠ 0 := by
          exact_mod_cast (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2)).ne'
        have hb : 2 * (Real.sqrt (s 2 * (s 2 - 1)) : ℂ) ≠ 0 := by
          exact_mod_cast (by positivity : 0 < 2 * Real.sqrt (s 2 * (s 2 - 1))).ne'
        calc
          D1 * (((Real.sqrt 2 : ℂ)⁻¹) * ((2 * Real.sqrt (s 2 * (s 2 - 1)) : ℂ)⁻¹) *
                (((s 2 : ℂ) - 1) / (c 1 : ℂ)))
              = ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)⁻¹) *
                  ((2 * (Real.sqrt (s 2 * (s 2 - 1)) : ℂ)) *
                    (2 * (Real.sqrt (s 2 * (s 2 - 1)) : ℂ))⁻¹) *
                  ((c 1 : ℂ) * (c 1 : ℂ)⁻¹) * ((s 2 : ℂ) - 1) := by
                dsimp [D1]; rw [div_eq_mul_inv]; ring
          _ = (s 2 : ℂ) - 1 := by
                rw [mul_inv_cancel₀ ha, mul_inv_cancel₀ hb, mul_inv_cancel₀ hc1ne]; ring
      calc
        D1 * (((Real.sqrt 2 : ℂ)⁻¹) * ((2 * Real.sqrt (s 2 * (s 2 - 1)) : ℂ)⁻¹) *
              (((s 2 : ℂ) - 1) / (c 1 : ℂ))) * D2
            = ((s 2 : ℂ) - 1) * (2 * (s 2 : ℂ)) := by rw [hl]
        _ = 2 * ((s 2 : ℂ) * ((s 2 : ℂ) - 1)) := by ring
        _ = 2 * (2 * (c 1 : ℂ) ^ 2 * (eigval 3 : ℂ)) := by rw [← hrel2]
        _ = ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) *
              (2 * (c 1 : ℂ) ^ 2 * ((Real.sqrt (eigval 3) : ℂ) * (Real.sqrt (eigval 3) : ℂ))) := by
            rw [h2, hsq3]
        _ = (Real.sqrt (eigval 3) : ℂ) *
              ((Real.sqrt 2 : ℂ) *
                (2 * (Real.sqrt 2 : ℂ) * (c 1 : ℂ) * (Real.sqrt (eigval 3) : ℂ))) *
              (c 1 : ℂ) := by ring
        _ = (Real.sqrt (eigval 3) : ℂ) *
              ((Real.sqrt 2 : ℂ) * (2 * (Real.sqrt (s 2 * (s 2 - 1)) : ℂ))) * (c 1 : ℂ) := by
            rw [← hrel1]
        _ = D1 * ((Real.sqrt (eigval 3) : ℂ) * (D2⁻¹ * D2)) := by
            rw [inv_mul_cancel₀ hden2]; dsimp [D1]; ring
        _ = D1 * ((Real.sqrt (eigval 3) : ℂ) / D2) * D2 := by rw [div_eq_mul_inv]; ring
    exact mul_right_cancel₀ hden2 (mul_left_cancel₀ hden1 (by simpa only [mul_assoc] using h1))
  have hrow0 : ((s 2 : ℂ)⁻¹) * (2 * (1 - (s 2 : ℂ)) + 2 * (c 1 : ℂ) ^ 2) =
      (2 * (c 1 : ℂ)) * (((s 2 : ℂ) - 1) / (c 1 : ℂ)) := by
    have hnum : 2 * (1 - (s 2 : ℂ)) + 2 * (c 1 : ℂ) ^ 2 = 2 * (s 2 : ℂ) * ((s 2 : ℂ) - 1) := by
      exact_mod_cast (by
        linear_combination -2 * s_two_sq + 2 * c_one_sq :
          2 * (1 - s 2) + 2 * c 1 ^ 2 = 2 * s 2 * (s 2 - 1))
    rw [hnum]
    field_simp [hs2ne, hc1ne]
  have hrow1 :
      (s 1 : ℂ) * (1 - (s 2 : ℂ)) + ((s 2 : ℂ)⁻¹) * ((c 1 : ℂ) * (1 - (s 2 : ℂ)) - (c 1 : ℂ)) =
        -(2 * (s 2 : ℂ) + 1) * (((s 2 : ℂ) - 1) / (c 1 : ℂ)) := by
    have hid : ((s 1 : ℂ) * (1 - (s 2 : ℂ)) - (c 1 : ℂ)) * (c 1 : ℂ) =
        -(2 * (s 2 : ℂ) + 1) * ((s 2 : ℂ) - 1) := by
      exact_mod_cast (by
        linear_combination -(1 - s 2) * s_two_eq_s_one_mul_c_one + s_two_sq - c_one_sq :
          (s 1 * (1 - s 2) - c 1) * c 1 = -(2 * s 2 + 1) * (s 2 - 1))
    have hnum : (c 1 : ℂ) * (1 - (s 2 : ℂ)) - (c 1 : ℂ) = -(c 1 : ℂ) * (s 2 : ℂ) := by ring
    rw [hnum]
    field_simp [hs2ne, hc1ne]
    linear_combination hid
  have hrow2 : ((s 2 : ℂ)⁻¹) * ((c 2 : ℂ) * (1 - (s 2 : ℂ))) +
      ((s 2 : ℂ) + ((s 2 : ℂ)⁻¹) * ((c 1 : ℂ) ^ 2)) * (c 1 : ℂ) =
      (2 * (s 2 : ℂ) + 3 - 2 * (c 1 : ℂ)) * (((s 2 : ℂ) - 1) / (c 1 : ℂ)) := by
    have hid : ((c 2 : ℂ) * (1 - (s 2 : ℂ)) + ((s 2 : ℂ) ^ 2 + (c 1 : ℂ) ^ 2) * (c 1 : ℂ)) *
        (c 1 : ℂ) = (2 * (s 2 : ℂ) + 3 - 2 * (c 1 : ℂ)) * ((s 2 : ℂ) * ((s 2 : ℂ) - 1)) := by
      exact_mod_cast (by
        have hc2 : c 2 = -1 - c 1 := by linear_combination c_one_add_c_two
        have hc13 : c 1 ^ 3 = c 1 * (1 - c 1) := by
          calc
            c 1 ^ 3 = c 1 * c 1 ^ 2 := by ring
            _ = c 1 * (1 - c 1) := by rw [c_one_sq]
        have hLHS : (c 2 * (1 - s 2) + (s 2 ^ 2 + c 1 ^ 2) * c 1) * c 1 = 4 - 7 * c 1 + s 2 := by
          calc
            (c 2 * (1 - s 2) + (s 2 ^ 2 + c 1 ^ 2) * c 1) * c 1
                = ((-1 - c 1) * (1 - s 2) + ((2 - c 1) + (1 - c 1)) * c 1) * c 1 := by
                  rw [hc2, s_two_sq, c_one_sq]
            _ = -c 1 + 2 * c 1 ^ 2 + s 2 * c 1 + s 2 * c 1 ^ 2 - 2 * c 1 ^ 3 := by ring
            _ = -c 1 + 2 * (1 - c 1) + (s 1 - s 2) + s 2 * (1 - c 1) - 2 * (c 1 * (1 - c 1)) := by
                  rw [c_one_sq, s_two_mul_c_one, hc13]
            _ = 2 - 5 * c 1 + 2 * c 1 ^ 2 + s 1 - s 2 * c 1 := by ring
            _ = 2 - 5 * c 1 + 2 * (1 - c 1) + s 1 - (s 1 - s 2) := by
                  rw [c_one_sq, s_two_mul_c_one]
            _ = 4 - 7 * c 1 + s 2 := by ring
        have hRHS : (2 * s 2 + 3 - 2 * c 1) * (s 2 * (s 2 - 1)) = 4 - 7 * c 1 + s 2 := by
          calc
            (2 * s 2 + 3 - 2 * c 1) * (s 2 * (s 2 - 1))
                = (2 * s 2 + 3 - 2 * c 1) * (s 2 ^ 2 - s 2) := by ring
            _ = (2 * s 2 + 3 - 2 * c 1) * ((2 - c 1) - s 2) := by rw [s_two_sq]
            _ = 6 - 7 * c 1 + 2 * c 1 ^ 2 + s 2 - 2 * s 2 ^ 2 := by ring
            _ = 6 - 7 * c 1 + 2 * (1 - c 1) + s 2 - 2 * (2 - c 1) := by
                  rw [c_one_sq, s_two_sq]
            _ = 4 - 7 * c 1 + s 2 := by ring
        exact hLHS.trans hRHS.symm :
          (c 2 * (1 - s 2) + (s 2 ^ 2 + c 1 ^ 2) * c 1) * c 1 =
            (2 * s 2 + 3 - 2 * c 1) * (s 2 * (s 2 - 1)))
    field_simp [hs2ne, hc1ne]
    linear_combination hid
  ext k
  fin_cases k <;>
    (simp only [f₃_def, vVec_def, X₅_apply, Matrix.mulVec, dotProduct, Matrix.add_apply,
      Pi.smul_apply, Matrix.smul_apply, Fin.sum_univ_five, Matrix.cons_val_zero,
      Fin.zero_eta, Fin.mk_one, Fin.val_zero, Fin.val_one, smul_eq_mul];
     rw [ℬ_anti_def];
     norm_num [-eigval_three];
     try simp only [s_three_eq_neg_s_two, s_four_eq_neg_s_one];
     push_cast;
     first
     | linear_combination
         ((Real.sqrt 2 : ℂ)⁻¹) * ((2 * Real.sqrt (s 2 * (s 2 - 1)) : ℂ)⁻¹) * hrow0 +
           (2 * (c 1 : ℂ)) * hscale
     | linear_combination
         ((Real.sqrt 2 : ℂ)⁻¹) * ((2 * Real.sqrt (s 2 * (s 2 - 1)) : ℂ)⁻¹) * hrow1 +
           -(2 * (s 2 : ℂ) + 1) * hscale
     | linear_combination
         ((Real.sqrt 2 : ℂ)⁻¹) * ((2 * Real.sqrt (s 2 * (s 2 - 1)) : ℂ)⁻¹) * hrow2 +
           (2 * (s 2 : ℂ) + 3 - 2 * (c 1 : ℂ)) * hscale)

/-- $\Phi_5 v = v$. -/
theorem Φ₅_mulVec_vVec : Φ₅.mulVec vVec = vVec := by
  have hΦ3 := Φ₅_mulVec_A₅_transpose_mulVec Φ₅_mulVec_f₃
  rw [A₅_transpose_mulVec_f₃] at hΦ3
  have hII : Complex.I * -Complex.I = 1 := by linear_combination -Complex.I_sq
  rw [hII, one_smul] at hΦ3
  exact hΦ3

/-- Lowering relation $A_5 v = \lambda_4 f_3$. -/
theorem A₅_mulVec_vVec : A₅.mulVec vVec = (eigval 4 : ℂ) • f₃ := by
  rw [A₅_mulVec_of_isPdSymmetric_of_Φ₅_fix isPdSymmetric_vVec Φ₅_mulVec_vVec]
  have hs2ne : (s 2 : ℂ) ≠ 0 := by exact_mod_cast s_two_pos.ne'
  have hc1ne : (c 1 : ℂ) ≠ 0 := by exact_mod_cast c_one_pos.ne'
  have hpos : 0 < s 2 * (s 2 - 1) := mul_pos s_two_pos (sub_pos.mpr one_lt_s_two)
  have hscale :
      ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt (eigval 3) : ℂ) / (2 * (s 2 : ℂ))) *
        (((s 2 : ℂ) - 1) / (c 1 : ℂ)) =
        (eigval 4 : ℂ) * ((2 * Real.sqrt (s 2 * (s 2 - 1)) : ℂ)⁻¹) *
          (1 / (eigval 4 : ℂ)) * (((s 2 : ℂ) - 1) * (eigval 3 : ℂ) / (s 2 : ℂ)) := by
    have hrel1 : 2 * (Real.sqrt (s 2 * (s 2 - 1)) : ℂ) =
        2 * (Real.sqrt 2 : ℂ) * (c 1 : ℂ) * (Real.sqrt (eigval 3) : ℂ) := by
      exact_mod_cast two_mul_sqrt_s_two_mul_s_two_sub_one
    have hrel1' : (Real.sqrt (s 2 * (s 2 - 1)) : ℂ) =
        (Real.sqrt 2 : ℂ) * (c 1 : ℂ) * (Real.sqrt (eigval 3) : ℂ) := by
      linear_combination (1 / 2 : ℂ) * hrel1
    have hsq3 : (Real.sqrt (eigval 3) : ℂ) * (Real.sqrt (eigval 3) : ℂ) = (eigval 3 : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt eigval_three_pos.le
    have hden1 : (Real.sqrt 2 : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    have hden5 : (Real.sqrt (s 2 * (s 2 - 1)) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
    have h4ne : (eigval 4 : ℂ) ≠ 0 := by exact_mod_cast eigval_four_pos.ne'
    field_simp [hden1, hden5, hs2ne, hc1ne, h4ne]
    calc
      (Real.sqrt (eigval 3) : ℂ) * ((s 2 : ℂ) - 1) * (Real.sqrt (s 2 * (s 2 - 1)) : ℂ)
          = (Real.sqrt (eigval 3) : ℂ) * ((s 2 : ℂ) - 1) *
              ((Real.sqrt 2 : ℂ) * (c 1 : ℂ) * (Real.sqrt (eigval 3) : ℂ)) := by
            rw [hrel1']
      _ = ((Real.sqrt (eigval 3) : ℂ) * (Real.sqrt (eigval 3) : ℂ)) *
            ((Real.sqrt 2 : ℂ) * ((s 2 : ℂ) - 1) * (c 1 : ℂ)) := by ring
      _ = (Real.sqrt 2 : ℂ) * ((s 2 : ℂ) - 1) * (c 1 : ℂ) * (eigval 3 : ℂ) := by
            rw [hsq3]; ring
  have hc2R : c 2 = -1 - c 1 := by linear_combination c_one_add_c_two
  have hc1sqR : c 1 ^ 2 = 1 - c 1 := c_one_sq
  have hs1sqR : s 1 ^ 2 = 3 + c 1 := by
    linear_combination s_one_sq - hc2R
  have hs1_3R : s 1 ^ 3 = s 1 * (3 + c 1) := by
    calc
      s 1 ^ 3 = s 1 * s 1 ^ 2 := by ring
      _ = s 1 * (3 + c 1) := by rw [hs1sqR]
  have hc1_3R : c 1 ^ 3 = 2 * c 1 - 1 := by
    calc
      c 1 ^ 3 = c 1 * c 1 ^ 2 := by ring
      _ = c 1 * (1 - c 1) := by rw [hc1sqR]
      _ = c 1 - c 1 ^ 2 := by ring
      _ = c 1 - (1 - c 1) := by rw [hc1sqR]
      _ = 2 * c 1 - 1 := by ring
  have hc1_4R : c 1 ^ 4 = 2 - 3 * c 1 := by
    calc
      c 1 ^ 4 = c 1 * c 1 ^ 3 := by ring
      _ = c 1 * (2 * c 1 - 1) := by rw [hc1_3R]
      _ = 2 * c 1 ^ 2 - c 1 := by ring
      _ = 2 * (1 - c 1) - c 1 := by rw [hc1sqR]
      _ = 2 - 3 * c 1 := by ring
  have hrow1 :
      (-(s 1 : ℂ) - (c 2 : ℂ)) * (2 * (s 2 : ℂ) + 1) -
        (c 1 : ℂ) * (2 * (s 2 : ℂ) + 3 - 2 * (c 1 : ℂ)) =
      (1 - (s 2 : ℂ)) * (((s 2 : ℂ) * (eigval 4 : ℂ)) / ((c 1 : ℂ) * (eigval 3 : ℂ))) := by
    have hne : (c 1 : ℂ) * (eigval 3 : ℂ) ≠ 0 := by
      exact_mod_cast (mul_pos c_one_pos eigval_three_pos).ne'
    have hidR :
        ((-(s 1) - c 2) * (2 * s 2 + 1) - c 1 * (2 * s 2 + 3 - 2 * c 1)) *
          (c 1 * eigval 3) = (1 - s 2) * (s 2 * eigval 4) := by
      rw [eigval_three_eq, eigval_four, hc2R, s_two_eq_s_one_mul_c_one]
      ring_nf
      rw [hs1_3R, hs1sqR, hc1sqR, hc1_3R, hc1_4R]
      ring_nf
      rw [hc1sqR]
      ring
    have hid :
        ((-(s 1 : ℂ) - (c 2 : ℂ)) * (2 * (s 2 : ℂ) + 1) -
          (c 1 : ℂ) * (2 * (s 2 : ℂ) + 3 - 2 * (c 1 : ℂ))) *
          ((c 1 : ℂ) * (eigval 3 : ℂ)) =
        (1 - (s 2 : ℂ)) * ((s 2 : ℂ) * (eigval 4 : ℂ)) := by exact_mod_cast hidR
    rw [← mul_div_assoc, eq_div_iff hne]
    exact hid
  have hrow2 :
      (2 * (s 2 : ℂ) + 1) + ((s 2 : ℂ) + 1) * (2 * (s 2 : ℂ) + 3 - 2 * (c 1 : ℂ)) =
      (c 1 : ℂ) * (((s 2 : ℂ) * (eigval 4 : ℂ)) / ((c 1 : ℂ) * (eigval 3 : ℂ))) := by
    have hne : (c 1 : ℂ) * (eigval 3 : ℂ) ≠ 0 := by
      exact_mod_cast (mul_pos c_one_pos eigval_three_pos).ne'
    have hidR :
        ((2 * s 2 + 1) + (s 2 + 1) * (2 * s 2 + 3 - 2 * c 1)) * (c 1 * eigval 3) =
          c 1 * (s 2 * eigval 4) := by
      rw [eigval_three_eq, eigval_four, hc2R, s_two_eq_s_one_mul_c_one]
      ring_nf
      rw [hs1_3R, hs1sqR, hc1sqR, hc1_3R, hc1_4R]
      ring_nf
      rw [hc1sqR]
      ring
    have hid :
        ((2 * (s 2 : ℂ) + 1) + ((s 2 : ℂ) + 1) * (2 * (s 2 : ℂ) + 3 - 2 * (c 1 : ℂ))) *
          ((c 1 : ℂ) * (eigval 3 : ℂ)) =
        (c 1 : ℂ) * ((s 2 : ℂ) * (eigval 4 : ℂ)) := by exact_mod_cast hidR
    rw [← mul_div_assoc, eq_div_iff hne]
    exact hid
  have hcomb :
      ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt (eigval 3) : ℂ) / (2 * (s 2 : ℂ))) *
        (((s 2 : ℂ) * (eigval 4 : ℂ)) / ((c 1 : ℂ) * (eigval 3 : ℂ))) =
      (eigval 4 : ℂ) * ((2 * Real.sqrt (s 2 * (s 2 - 1)) : ℂ)⁻¹) := by
    have hrel1 : 2 * (Real.sqrt (s 2 * (s 2 - 1)) : ℂ) =
        2 * (Real.sqrt 2 : ℂ) * (c 1 : ℂ) * (Real.sqrt (eigval 3) : ℂ) := by
      exact_mod_cast two_mul_sqrt_s_two_mul_s_two_sub_one
    have hrel1' : (Real.sqrt (s 2 * (s 2 - 1)) : ℂ) =
        (Real.sqrt 2 : ℂ) * (c 1 : ℂ) * (Real.sqrt (eigval 3) : ℂ) := by
      linear_combination (1 / 2 : ℂ) * hrel1
    have hsq3 : (Real.sqrt (eigval 3) : ℂ) * (Real.sqrt (eigval 3) : ℂ) = (eigval 3 : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt eigval_three_pos.le
    have hden1 : (Real.sqrt 2 : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    have hden2 : (s 2 : ℂ) ≠ 0 := by exact_mod_cast s_two_pos.ne'
    have hden3 : (c 1 : ℂ) ≠ 0 := by exact_mod_cast c_one_pos.ne'
    have hden4 : (eigval 3 : ℂ) ≠ 0 := by exact_mod_cast eigval_three_pos.ne'
    have hden5 : (Real.sqrt (s 2 * (s 2 - 1)) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
    field_simp [hden1, hden2, hden3, hden4, hden5]
    calc
      (Real.sqrt (eigval 3) : ℂ) * (eigval 4 : ℂ) * (Real.sqrt (s 2 * (s 2 - 1)) : ℂ)
          = (Real.sqrt (eigval 3) : ℂ) * (eigval 4 : ℂ) *
              ((Real.sqrt 2 : ℂ) * (c 1 : ℂ) * (Real.sqrt (eigval 3) : ℂ)) := by
            rw [hrel1']
      _ = (Real.sqrt 2 : ℂ) * (eigval 4 : ℂ) * (c 1 : ℂ) *
            ((Real.sqrt (eigval 3) : ℂ) * (Real.sqrt (eigval 3) : ℂ)) := by ring
      _ = (Real.sqrt 2 : ℂ) * (eigval 4 : ℂ) * (c 1 : ℂ) * (eigval 3 : ℂ) := by
            rw [hsq3]
  have hev3 : (Real.sqrt (s 1 * (s 1 + c 2)) : ℂ) / (Real.sqrt 2 : ℂ) =
      (Real.sqrt (eigval 3) : ℂ) := by
    exact_mod_cast (by
      have hp : 0 ≤ s 1 * (s 1 + c 2) := by
        have : 0 < 2 * eigval 3 := mul_pos (by norm_num) eigval_three_pos
        linarith [eigval_three]
      rw [eigval_three, Real.sqrt_div hp] :
      Real.sqrt (s 1 * (s 1 + c 2)) / Real.sqrt 2 = Real.sqrt (eigval 3))
  have he4 : ((7 - (c 1 : ℂ) * (1 + (s 2 : ℂ))) / 2) = (eigval 4 : ℂ) := by
    exact_mod_cast eigval_four.symm
  have h1_rhs :
      (eigval 4 : ℂ) * ((Real.sqrt (s 2 * (s 2 - 1)) : ℂ)⁻¹ * (1 / 2) * (1 - (s 2 : ℂ))) =
      ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt (eigval 3) : ℂ) / (2 * (s 2 : ℂ))) *
        ((-(s 1 : ℂ) - (c 2 : ℂ)) * (2 * (s 2 : ℂ) + 1) -
          (c 1 : ℂ) * (2 * (s 2 : ℂ) + 3 - 2 * (c 1 : ℂ))) := by
    calc
      (eigval 4 : ℂ) * ((Real.sqrt (s 2 * (s 2 - 1)) : ℂ)⁻¹ * (1 / 2) * (1 - (s 2 : ℂ)))
          = ((eigval 4 : ℂ) * ((2 * Real.sqrt (s 2 * (s 2 - 1)) : ℂ)⁻¹)) * (1 - (s 2 : ℂ)) := by
            rw [mul_inv]; ring
      _ = (((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt (eigval 3) : ℂ) / (2 * (s 2 : ℂ)))) *
            ((1 - (s 2 : ℂ)) * (((s 2 : ℂ) * (eigval 4 : ℂ)) / ((c 1 : ℂ) * (eigval 3 : ℂ)))) := by
            rw [← hcomb]; ring
      _ = ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt (eigval 3) : ℂ) / (2 * (s 2 : ℂ))) *
            ((-(s 1 : ℂ) - (c 2 : ℂ)) * (2 * (s 2 : ℂ) + 1) -
              (c 1 : ℂ) * (2 * (s 2 : ℂ) + 3 - 2 * (c 1 : ℂ))) := by
            rw [← hrow1]
  have h2_rhs :
      (eigval 4 : ℂ) * ((Real.sqrt (s 2 * (s 2 - 1)) : ℂ)⁻¹ * (1 / 2) * (c 1 : ℂ)) =
      ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt (eigval 3) : ℂ) / (2 * (s 2 : ℂ))) *
        ((2 * (s 2 : ℂ) + 1) +
          ((s 2 : ℂ) + 1) * (2 * (s 2 : ℂ) + 3 - 2 * (c 1 : ℂ))) := by
    calc
      (eigval 4 : ℂ) * ((Real.sqrt (s 2 * (s 2 - 1)) : ℂ)⁻¹ * (1 / 2) * (c 1 : ℂ))
          = ((eigval 4 : ℂ) * ((2 * Real.sqrt (s 2 * (s 2 - 1)) : ℂ)⁻¹)) * (c 1 : ℂ) := by
            rw [mul_inv]; ring
      _ = (((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt (eigval 3) : ℂ) / (2 * (s 2 : ℂ)))) *
            ((c 1 : ℂ) * (((s 2 : ℂ) * (eigval 4 : ℂ)) / ((c 1 : ℂ) * (eigval 3 : ℂ)))) := by
            rw [← hcomb]; ring
      _ = ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt (eigval 3) : ℂ) / (2 * (s 2 : ℂ))) *
            ((2 * (s 2 : ℂ) + 1) +
              ((s 2 : ℂ) + 1) * (2 * (s 2 : ℂ) + 3 - 2 * (c 1 : ℂ))) := by
            rw [← hrow2]
  have h4_rhs :
      (eigval 4 : ℂ) * ((Real.sqrt (s 2 * (s 2 - 1)) : ℂ)⁻¹ * (1 / 2) * ((s 2 : ℂ) - 1)) =
      -(((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt (eigval 3) : ℂ) / (2 * (s 2 : ℂ))) *
        ((-(s 1 : ℂ) - (c 2 : ℂ)) * (2 * (s 2 : ℂ) + 1) -
          (c 1 : ℂ) * (2 * (s 2 : ℂ) + 3 - 2 * (c 1 : ℂ)))) := by
    have hneg : (Real.sqrt (s 2 * (s 2 - 1)) : ℂ)⁻¹ * (1 / 2) * ((s 2 : ℂ) - 1) =
        -((Real.sqrt (s 2 * (s 2 - 1)) : ℂ)⁻¹ * (1 / 2) * (1 - (s 2 : ℂ))) := by ring
    rw [hneg, mul_neg, h1_rhs]
  ext k
  fin_cases k <;>
    (simp only [vVec_def, f₃_def, X₅_apply, Matrix.mulVec, dotProduct, Matrix.sub_apply,
      Pi.smul_apply, Fin.sum_univ_five, Matrix.cons_val_zero, Fin.zero_eta, Fin.mk_one,
      Fin.val_zero, Fin.val_one, smul_eq_mul];
     rw [ℬ_sym_def];
     norm_num;
     first
     | done
     | (try simp only [s_three_eq_neg_s_two, s_four_eq_neg_s_one];
        push_cast;
        rw [hev3, he4];
        first
        | (rw [h1_rhs]; ring)
        | (rw [h2_rhs]; ring)
        | (rw [h4_rhs]; ring)))

/-- Eigenvalue equation $\mathcal{N}_5 v = \lambda_4 v$. -/
theorem N₅_mulVec_vVec : N₅.mulVec vVec = (eigval 4 : ℂ) • vVec := by
  rw [N₅_def, ← Matrix.mulVec_mulVec, A₅_mulVec_vVec, Matrix.mulVec_smul, A₅_transpose_mulVec_f₃]

/-- Unit-length $P_d$-symmetric fourth excited eigenvector
$f_4 = \frac{1}{4\sqrt{\lambda_2 \lambda_4}}(2, c_2 - 2 s_1, 2 s_1 - c_2 + 2 c_1,
2 s_1 - c_2 + 2 c_1, c_2 - 2 s_1)^{\intercal}$. -/
noncomputable def f₄ : Fin 5 → ℂ :=
  ((4 * Real.sqrt (eigval 2 * eigval 4) : ℂ)⁻¹) •
    ![2, (c 2 - 2 * s 1 : ℂ), (2 * s 1 - c 2 + 2 * c 1 : ℂ),
      (2 * s 1 - c 2 + 2 * c 1 : ℂ), (c 2 - 2 * s 1 : ℂ)]

lemma f₄_def :
    f₄ = ((4 * Real.sqrt (eigval 2 * eigval 4) : ℂ)⁻¹) •
      ![2, (c 2 - 2 * s 1 : ℂ), (2 * s 1 - c 2 + 2 * c 1 : ℂ),
        (2 * s 1 - c 2 + 2 * c 1 : ℂ), (c 2 - 2 * s 1 : ℂ)] :=
  rfl

/-- $P_d$-symmetry of the fourth excited eigenvector $f_4$. -/
theorem isPdSymmetric_f₄ : IsPdSymmetric f₄ := by
  rw [isPdSymmetric_iff]
  simp [f₄_def]

/-- Relation $v = \sqrt{\lambda_4} f_4$. -/
theorem vVec_eq_sqrt_eigval_four_smul_f₄ :
    vVec = (Real.sqrt (eigval 4) : ℂ) • f₄ := by
  have hscale :
      4 * Real.sqrt (eigval 2 * eigval 4) * Real.sqrt (eigval 3) =
        2 * s 1 * Real.sqrt (eigval 4) := by
    have hsq :
        (4 * Real.sqrt (eigval 2 * eigval 4) * Real.sqrt (eigval 3)) ^ 2 =
          (2 * s 1 * Real.sqrt (eigval 4)) ^ 2 := by
      have hsq24 : (Real.sqrt (eigval 2 * eigval 4)) ^ 2 = eigval 2 * eigval 4 :=
        Real.sq_sqrt (mul_pos eigval_two_pos eigval_four_pos).le
      have hsq3 : (Real.sqrt (eigval 3)) ^ 2 = eigval 3 := Real.sq_sqrt eigval_three_pos.le
      have hsq4 : (Real.sqrt (eigval 4)) ^ 2 = eigval 4 := Real.sq_sqrt eigval_four_pos.le
      calc
        (4 * Real.sqrt (eigval 2 * eigval 4) * Real.sqrt (eigval 3)) ^ 2
            = 16 * (eigval 2 * eigval 3) * eigval 4 := by
              rw [mul_pow, mul_pow, hsq24, hsq3]; ring
        _ = 16 * (s 1 ^ 2 / 4) * eigval 4 := by rw [eigval_two_mul_eigval_three]
        _ = (2 * s 1 * Real.sqrt (eigval 4)) ^ 2 := by rw [mul_pow, mul_pow, hsq4]; ring
    have hlhs_pos : 0 ≤ 4 * Real.sqrt (eigval 2 * eigval 4) * Real.sqrt (eigval 3) :=
      mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    have hrhs_pos : 0 ≤ 2 * s 1 * Real.sqrt (eigval 4) :=
      mul_nonneg (mul_nonneg (by norm_num) s_one_pos.le) (Real.sqrt_nonneg _)
    nlinarith
  have hsC :
      4 * (Real.sqrt (eigval 2 * eigval 4) : ℂ) * (Real.sqrt (eigval 3) : ℂ) =
        2 * (s 1 : ℂ) * (Real.sqrt (eigval 4) : ℂ) := by exact_mod_cast hscale
  have hden1 : (s 2 : ℂ) ≠ 0 := by exact_mod_cast s_two_pos.ne'
  have hden2 : (Real.sqrt (eigval 2 * eigval 4) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (mul_pos eigval_two_pos eigval_four_pos)).ne'
  have hs2 : (s 2 : ℂ) = (s 1 : ℂ) * (c 1 : ℂ) := by exact_mod_cast s_two_eq_s_one_mul_c_one
  have hrow0 : (2 * (s 1 : ℂ)) * (2 * (c 1 : ℂ)) = (2 * (s 2 : ℂ)) * 2 := by rw [hs2]; ring
  have hrow1 : (2 * (s 1 : ℂ)) * -(2 * (s 2 : ℂ) + 1) =
      (2 * (s 2 : ℂ)) * ((c 2 : ℂ) - 2 * (s 1 : ℂ)) := by
    exact_mod_cast (by
      linear_combination -2 * s_two_mul_c_two :
        2 * s 1 * -(2 * s 2 + 1) = 2 * s 2 * (c 2 - 2 * s 1))
  have hrow2 : (2 * (s 1 : ℂ)) * (2 * (s 2 : ℂ) + 3 - 2 * (c 1 : ℂ)) =
      (2 * (s 2 : ℂ)) * (2 * (s 1 : ℂ) - (c 2 : ℂ) + 2 * (c 1 : ℂ)) := by
    exact_mod_cast (by
      linear_combination 4 * s_two_eq_s_one_mul_c_one + 2 * s_two_mul_c_two -
        4 * s_two_mul_c_one :
        2 * s 1 * (2 * s 2 + 3 - 2 * c 1) = 2 * s 2 * (2 * s 1 - c 2 + 2 * c 1))
  ext k
  fin_cases k <;>
    (simp [vVec_def, f₄_def, -eigval_two, -eigval_three, -eigval_four, -Real.sqrt_mul];
     field_simp [hden1, hden2];
     first
     | linear_combination
         (1 / 2 : ℂ) * ((2 * (c 1 : ℂ)) * hsC + (Real.sqrt (eigval 4) : ℂ) * hrow0)
     | linear_combination
         (Real.sqrt (eigval 4) : ℂ) * hrow1 - (2 * (s 2 : ℂ) + 1) * hsC
     | linear_combination
         (2 * (s 2 : ℂ) - 2 * (c 1 : ℂ) + 3) * hsC + (Real.sqrt (eigval 4) : ℂ) * hrow2)

/-- Ladder relation $A_5^{\intercal} f_3 = \sqrt{\lambda_4} f_4$. -/
theorem A₅_transpose_mulVec_f₃_eq :
    A₅ᵀ.mulVec f₃ = (Real.sqrt (eigval 4) : ℂ) • f₄ := by
  rw [A₅_transpose_mulVec_f₃, vVec_eq_sqrt_eigval_four_smul_f₄]

/-- Lowering relation $A_5 f_4 = \sqrt{\lambda_4} f_3$. -/
theorem A₅_mulVec_f₄ : A₅.mulVec f₄ = (Real.sqrt (eigval 4) : ℂ) • f₃ := by
  have h := A₅_mulVec_vVec
  rw [vVec_eq_sqrt_eigval_four_smul_f₄, Matrix.mulVec_smul] at h
  have hne : (Real.sqrt (eigval 4) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr eigval_four_pos).ne'
  have hsq : (Real.sqrt (eigval 4) : ℂ) * (Real.sqrt (eigval 4) : ℂ) = (eigval 4 : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt eigval_four_pos.le
  ext k
  have hk := congrFun h k
  simp only [Pi.smul_apply, smul_eq_mul] at hk ⊢
  exact mul_left_cancel₀ hne (by linear_combination hk - (f₃ k) * hsq)


/-- Unit normalization $(f_4, f_4) = 1$. -/
theorem inner_f₄_f₄ : star f₄ ⬝ᵥ f₄ = 1 := by
  have hne : (eigval 4 : ℂ) ≠ 0 := by exact_mod_cast eigval_four_pos.ne'
  have hsq : (Real.sqrt (eigval 4) : ℂ) * (Real.sqrt (eigval 4) : ℂ) = (eigval 4 : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt eigval_four_pos.le
  have hA : ∀ a b : Fin 5, star (A₅ a b) = A₅ a b := fun a b ↦ by
    simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using
      congrFun (congrFun A₅_conjTranspose_eq b) a
  have h1 : star (A₅.mulVec f₄) ⬝ᵥ (A₅.mulVec f₄) = star f₄ ⬝ᵥ (N₅.mulVec f₄) := by
    simp only [N₅_def, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
      Pi.star_apply, star_sum, star_mul, hA, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext j
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  have hN4 : N₅.mulVec f₄ = (eigval 4 : ℂ) • f₄ := by
    rw [N₅_def, ← Matrix.mulVec_mulVec, A₅_mulVec_f₄, Matrix.mulVec_smul,
      A₅_transpose_mulVec_f₃_eq, smul_smul]
    congr 1
  rw [A₅_mulVec_f₄, hN4] at h1
  simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul,
    Complex.star_def, Complex.conj_ofReal] at h1
  have hfactor : (eigval 4 : ℂ) * (star f₃ ⬝ᵥ f₃) = (eigval 4 : ℂ) * (star f₄ ⬝ᵥ f₄) := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Finset.mul_sum]
    calc
      ∑ i : Fin 5, (eigval 4 : ℂ) * (starRingEnd ℂ (f₃ i) * f₃ i)
          = ∑ i : Fin 5, (starRingEnd ℂ (f₃ i) * (Real.sqrt (eigval 4) : ℂ)) *
              ((Real.sqrt (eigval 4) : ℂ) * f₃ i) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            linear_combination -(starRingEnd ℂ (f₃ i) * f₃ i) * hsq
      _ = ∑ i : Fin 5, starRingEnd ℂ (f₄ i) * ((eigval 4 : ℂ) * f₄ i) := h1
      _ = ∑ i : Fin 5, (eigval 4 : ℂ) * (starRingEnd ℂ (f₄ i) * f₄ i) := by
            refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [inner_f₃_f₃] at hfactor
  exact mul_left_cancel₀ hne hfactor.symm

/-- Eigenvalue equation $\mathcal{N}_5 f_4 = \lambda_4 f_4$. -/
theorem N₅_mulVec_f₄ : N₅.mulVec f₄ = (eigval 4 : ℂ) • f₄ := by
  rw [N₅_def, ← Matrix.mulVec_mulVec, A₅_mulVec_f₄, Matrix.mulVec_smul,
    A₅_transpose_mulVec_f₃_eq, smul_smul]
  congr 1
  exact_mod_cast Real.mul_self_sqrt eigval_four_pos.le

/-- $\Phi_5 f_4 = f_4$. -/
theorem Φ₅_mulVec_f₄ : Φ₅.mulVec f₄ = f₄ := by
  have h := Φ₅_mulVec_vVec
  rw [vVec_eq_sqrt_eigval_four_smul_f₄, Matrix.mulVec_smul] at h
  have hne : (Real.sqrt (eigval 4) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr eigval_four_pos).ne'
  ext k
  have hk := congrFun h k
  simp only [Pi.smul_apply, smul_eq_mul] at hk ⊢
  exact mul_left_cancel₀ hne (by linear_combination hk)

/-! ### Remark 1: Uniform eigenvalue forms, complete eigenbasis, and orthonormality -/

/-- Unit-length $P_d$-symmetric ground eigenvector
$f_0 = \frac{1}{2\sqrt{\lambda_2 \lambda_4}}(s_1 - 2 c_2, 1 + s_2, 1, 1, 1 + s_2)^{\intercal}$. -/
noncomputable def f₀ : Fin 5 → ℂ :=
  ((2 * Real.sqrt (eigval 2 * eigval 4) : ℂ)⁻¹) •
    ![(s 1 - 2 * c 2 : ℂ), (1 + s 2 : ℂ), 1, 1, (1 + s 2 : ℂ)]

lemma f₀_def :
    f₀ = ((2 * Real.sqrt (eigval 2 * eigval 4) : ℂ)⁻¹) •
      ![(s 1 - 2 * c 2 : ℂ), (1 + s 2 : ℂ), 1, 1, (1 + s 2 : ℂ)] :=
  rfl

/-- `f₀` coincides with `f₀Unnorm` at the normalized scalar
$x_2 = (2\sqrt{\lambda_2 \lambda_4})^{-1}$. -/
theorem f₀_eq_f₀Unnorm :
    f₀ = f₀Unnorm ((2 * Real.sqrt (eigval 2 * eigval 4) : ℂ)⁻¹) := by
  rw [f₀_def, f₀Unnorm_def]
  simp [ξ₀_def, ξ₁_def]

/-- Unit normalization $(f_0, f_0) = 1$. -/
theorem inner_f₀_f₀ : star f₀ ⬝ᵥ f₀ = 1 := by
  have hraw : (s 1 - 2 * c 2) ^ 2 + 2 * (1 + s 2) ^ 2 + 2 = 4 * (eigval 2 * eigval 4) := by
    rw [eigval_two_eq, eigval_four]
    have hL : (s 1 - 2 * c 2) ^ 2 + 2 * (1 + s 2) ^ 2 + 2 = 19 + 3 * c 1 + 4 * s 1 + 8 * s 2 := by
      calc
        (s 1 - 2 * c 2) ^ 2 + 2 * (1 + s 2) ^ 2 + 2
            = s 1 ^ 2 - 4 * (s 1 * c 2) + 4 * c 2 ^ 2 + 2 * s 2 ^ 2 + 4 * s 2 + 4 := by ring
        _ = (2 - c 2) - 4 * -(s 1 + s 2) + 4 * (1 - c 2) + 2 * (2 - c 1) + 4 * s 2 + 4 := by
              rw [s_one_sq, s_one_mul_c_two, c_two_sq, s_two_sq]
        _ = 19 + 3 * c 1 + 4 * s 1 + 8 * s 2 := by
              linear_combination -5 * c_one_add_c_two
    have hR : 4 * (((2 - c 2 + s 1 + s 2) / 2) * ((7 - c 1 * (1 + s 2)) / 2)) =
        19 + 3 * c 1 + 4 * s 1 + 8 * s 2 := by
      calc
        4 * (((2 - c 2 + s 1 + s 2) / 2) * ((7 - c 1 * (1 + s 2)) / 2))
            = (2 - c 2 + s 1 + s 2) * (7 - c 1 - c 1 * s 2) := by ring
        _ = (3 + c 1 + s 1 + s 2) * (7 - c 1 - c 1 * s 2) := by
              linear_combination -(7 - c 1 - c 1 * s 2) * c_one_add_c_two
        _ = 21 + 4 * c 1 + 7 * s 1 + 7 * s 2 - 4 * (s 2 * c 1) - (1 + s 2) * c 1 ^ 2 -
              (s 1 * c 1) * (1 + s 2) - c 1 * s 2 ^ 2 := by ring
        _ = 21 + 4 * c 1 + 7 * s 1 + 7 * s 2 - 4 * (s 1 - s 2) - (1 + s 2) * (1 - c 1) -
              s 2 * (1 + s 2) - c 1 * (2 - c 1) := by
              rw [s_two_mul_c_one, c_one_sq, ← s_two_eq_s_one_mul_c_one, s_two_sq]
        _ = 20 + 3 * c 1 + 3 * s 1 + 9 * s 2 + (s 2 * c 1) - s 2 ^ 2 + c 1 ^ 2 := by ring
        _ = 20 + 3 * c 1 + 3 * s 1 + 9 * s 2 + (s 1 - s 2) - (2 - c 1) + (1 - c 1) := by
              rw [s_two_mul_c_one, s_two_sq, c_one_sq]
        _ = 19 + 3 * c 1 + 4 * s 1 + 8 * s 2 := by ring
    rw [hL, hR]
  have hpos : 0 < eigval 2 * eigval 4 := mul_pos eigval_two_pos eigval_four_pos
  have hsq : (Real.sqrt (eigval 2 * eigval 4) : ℂ) * (Real.sqrt (eigval 2 * eigval 4) : ℂ) =
      (eigval 2 * eigval 4 : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hpos.le
  have hsqne : (eigval 2 : ℂ) * (eigval 4 : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hrawC : ((s 1 : ℂ) - 2 * (c 2 : ℂ)) ^ 2 + 2 * (1 + (s 2 : ℂ)) ^ 2 + 2 =
      4 * ((eigval 2 : ℂ) * (eigval 4 : ℂ)) := by exact_mod_cast hraw
  have hsum :
      star f₀ ⬝ᵥ f₀ =
        (((Real.sqrt (eigval 2 * eigval 4) : ℂ) * (Real.sqrt (eigval 2 * eigval 4) : ℂ))⁻¹) *
          (((s 1 : ℂ) - 2 * (c 2 : ℂ)) ^ 2 + 2 * (1 + (s 2 : ℂ)) ^ 2 + 2) * (4⁻¹ : ℂ) := by
    simp [f₀_def, dotProduct, Fin.sum_univ_five, -eigval_two, -eigval_four, map_ofNat]
    ring
  rw [hsum, hsq, hrawC]
  calc
    ((eigval 2 : ℂ) * (eigval 4 : ℂ))⁻¹ * (4 * ((eigval 2 : ℂ) * (eigval 4 : ℂ))) * (4⁻¹ : ℂ)
        = (((eigval 2 : ℂ) * (eigval 4 : ℂ))⁻¹ * ((eigval 2 : ℂ) * (eigval 4 : ℂ))) *
            (4 * (4⁻¹ : ℂ)) := by ring
    _ = 1 := by rw [inv_mul_cancel₀ hsqne]; norm_num

/-- Uniform eigenvalue-parameterized form of $f_1$. -/
theorem f₁_eq_eigval_form :
    f₁ = ((2 * Real.sqrt (2 * eigval 2) : ℂ)⁻¹) •
      ![0, (s 1 - c 2 : ℂ), 1, -1, (c 2 - s 1 : ℂ)] := by
  have hpos : 0 < s 2 * ξ₁ := by
    have hξ : 0 < ξ₁ := by rw [ξ₁_def]; linarith [s_two_pos]
    exact mul_pos s_two_pos hξ
  have h2e2 : 0 < 2 * eigval 2 := mul_pos (by norm_num) eigval_two_pos
  have hscale : Real.sqrt (s 2 * ξ₁) * (s 1 - c 2) = Real.sqrt (2 * eigval 2) * ξ₁ := by
    have hsq : (Real.sqrt (s 2 * ξ₁) * (s 1 - c 2)) ^ 2 = (Real.sqrt (2 * eigval 2) * ξ₁) ^ 2 := by
      have hsq1 : (Real.sqrt (s 2 * ξ₁)) ^ 2 = s 2 * ξ₁ := Real.sq_sqrt hpos.le
      have hsq2 : (Real.sqrt (2 * eigval 2)) ^ 2 = 2 * eigval 2 := Real.sq_sqrt h2e2.le
      have hid : s 2 * (s 1 - c 2) ^ 2 = s 1 * (s 1 - c 2) * ξ₁ := by
        rw [ξ₁_def]
        calc
          s 2 * (s 1 - c 2) ^ 2
              = (s 1 ^ 2 * s 2 - s 1 * (s 2 * c 2)) -
                  (s 1 * (s 2 * c 2) - c 2 * (s 2 * c 2)) := by ring
          _ = (s 1 ^ 2 * s 2 - s 1 * (-s 1)) - (s 1 * (-s 1) - c 2 * (-s 1)) := by
                rw [s_two_mul_c_two]
          _ = s 1 * (s 1 - c 2) * (1 + s 2) + s 1 * (s 2 * c 2) - s 1 * (-s 1) := by ring
          _ = s 1 * (s 1 - c 2) * (1 + s 2) := by rw [s_two_mul_c_two]; ring
      calc
        (Real.sqrt (s 2 * ξ₁) * (s 1 - c 2)) ^ 2
            = (s 2 * (s 1 - c 2) ^ 2) * ξ₁ := by rw [mul_pow, hsq1]; ring
        _ = (s 1 * (s 1 - c 2) * ξ₁) * ξ₁ := by rw [hid]
        _ = (2 * eigval 2) * ξ₁ ^ 2 := by rw [eigval_two]; ring
        _ = (Real.sqrt (2 * eigval 2) * ξ₁) ^ 2 := by rw [mul_pow, hsq2]
    have hlhs_pos : 0 ≤ Real.sqrt (s 2 * ξ₁) * (s 1 - c 2) :=
      mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr (le_trans c_two_neg.le s_one_pos.le))
    have hrhs_pos : 0 ≤ Real.sqrt (2 * eigval 2) * ξ₁ := by
      have hξ : 0 ≤ ξ₁ := by rw [ξ₁_def]; linarith [s_two_pos]
      exact mul_nonneg (Real.sqrt_nonneg _) hξ
    nlinarith
  have hsC : (Real.sqrt (s 2 * ξ₁) : ℂ) * ((s 1 : ℂ) - (c 2 : ℂ)) =
      (Real.sqrt (2 * eigval 2) : ℂ) * (ξ₁ : ℂ) := by exact_mod_cast hscale
  have hden1 : (Real.sqrt (s 2 * ξ₁) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
  have hden2 : (Real.sqrt (2 * eigval 2) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr h2e2).ne'
  have hid2 : (Real.sqrt (s 2 * ξ₁) : ℂ) * 1 = (Real.sqrt (2 * eigval 2) : ℂ) * (c 1 : ℂ) := by
    exact_mod_cast (by
      have hsq : (Real.sqrt (s 2 * ξ₁) * 1) ^ 2 = (Real.sqrt (2 * eigval 2) * c 1) ^ 2 := by
        have hsq1 : (Real.sqrt (s 2 * ξ₁)) ^ 2 = s 2 * ξ₁ := Real.sq_sqrt hpos.le
        have hsq2 : (Real.sqrt (2 * eigval 2)) ^ 2 = 2 * eigval 2 := Real.sq_sqrt h2e2.le
        rw [mul_pow, mul_pow, hsq1, hsq2, ξ₁_def, eigval_two]
        calc
          s 2 * (1 + s 2) * 1 ^ 2
              = s 2 * (s 2 - (-1)) := by ring
          _ = (s 1 * c 1) * (s 1 * c 1 - c 1 * c 2) := by
                rw [← s_two_eq_s_one_mul_c_one, c_one_mul_c_two]
          _ = 2 * (s 1 * (s 1 - c 2) / 2) * c 1 ^ 2 := by ring
      have hlhs_pos : 0 ≤ Real.sqrt (s 2 * ξ₁) * 1 := mul_nonneg (Real.sqrt_nonneg _) zero_le_one
      have hrhs_pos : 0 ≤ Real.sqrt (2 * eigval 2) * c 1 :=
        mul_nonneg (Real.sqrt_nonneg _) c_one_pos.le
      nlinarith : Real.sqrt (s 2 * ξ₁) * 1 = Real.sqrt (2 * eigval 2) * c 1)
  norm_num [-eigval_two, -Real.sqrt_mul] at hsC hid2
  ext k
  fin_cases k <;>
    (simp only [f₁_def, Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      smul_eq_mul, mul_zero];
     first
     | done
     | (field_simp [hden1, hden2];
        first
        | linear_combination hsC
        | linear_combination hid2
        | linear_combination -hid2
        | linear_combination -hsC))

/-- Uniform eigenvalue-parameterized form of $f_2$. -/
theorem f₂_eq_eigval_form :
    f₂ = -((4 * Real.sqrt (eigval 2 * eigval 3) : ℂ)⁻¹) •
      ![2, (c 2 : ℂ), (c 2 : ℂ), (c 2 : ℂ), (c 2 : ℂ)] := by
  have h23 : 0 < eigval 2 * eigval 3 := mul_pos eigval_two_pos eigval_three_pos
  have hscale : 4 * Real.sqrt (eigval 2 * eigval 3) = 2 * s 1 := by
    have hsq : (4 * Real.sqrt (eigval 2 * eigval 3)) ^ 2 = (2 * s 1) ^ 2 := by
      have hsq1 : (Real.sqrt (eigval 2 * eigval 3)) ^ 2 = eigval 2 * eigval 3 := Real.sq_sqrt h23.le
      rw [mul_pow, hsq1, eigval_two_mul_eigval_three]; ring
    have hlhs_pos : 0 ≤ 4 * Real.sqrt (eigval 2 * eigval 3) :=
      mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
    have hrhs_pos : 0 ≤ 2 * s 1 := mul_nonneg (by norm_num) s_one_pos.le
    nlinarith
  have hsC : 4 * (Real.sqrt (eigval 2 * eigval 3) : ℂ) = 2 * (s 1 : ℂ) := by exact_mod_cast hscale
  have hden1 : (s 2 : ℂ) ≠ 0 := by exact_mod_cast s_two_pos.ne'
  have hden2 : (Real.sqrt (eigval 2 * eigval 3) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr h23).ne'
  have hs2 : (s 2 : ℂ) = (s 1 : ℂ) * (c 1 : ℂ) := by exact_mod_cast s_two_eq_s_one_mul_c_one
  have hc12 : (c 1 : ℂ) * (c 2 : ℂ) = -1 := by exact_mod_cast c_one_mul_c_two
  ext k
  fin_cases k <;>
    (simp [f₂_def, -eigval_two, -eigval_three, -Real.sqrt_mul];
     field_simp [hden1, hden2];
     first
     | linear_combination (c 1 : ℂ) * hsC - 2 * hs2
     | linear_combination hsC + 2 * (c 2 : ℂ) * hs2 + 2 * (s 1 : ℂ) * hc12)

/-- Uniform eigenvalue-parameterized form of $f_3$. -/
theorem f₃_eq_eigval_form :
    f₃ = ((2 * Real.sqrt (2 * eigval 3) : ℂ)⁻¹) •
      ![0, -(s 1 + c 2 : ℂ), 1, -1, (s 1 + c 2 : ℂ)] := by
  have hpos : 0 < s 2 * (s 2 - 1) := mul_pos s_two_pos (sub_pos.mpr one_lt_s_two)
  have h2e3 : 0 < 2 * eigval 3 := mul_pos (by norm_num) eigval_three_pos
  have hscale : Real.sqrt (s 2 * (s 2 - 1)) * -(s 1 + c 2) =
      Real.sqrt (2 * eigval 3) * (1 - s 2) := by
    have hid1 : Real.sqrt (s 2 * (s 2 - 1)) = Real.sqrt 2 * Real.sqrt (eigval 3) * c 1 := by
      linear_combination (1 / 2 : ℝ) * two_mul_sqrt_s_two_mul_s_two_sub_one
    have h2 : Real.sqrt (2 * eigval 3) = Real.sqrt 2 * Real.sqrt (eigval 3) :=
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) (eigval 3)
    have hid2 : c 1 * -(s 1 + c 2) = 1 - s 2 := by
      linear_combination s_two_eq_s_one_mul_c_one - c_one_mul_c_two
    rw [hid1, mul_assoc, h2, hid2]
  have hid2' : Real.sqrt (s 2 * (s 2 - 1)) * 1 = Real.sqrt (2 * eigval 3) * c 1 := by
    have hsq : (Real.sqrt (s 2 * (s 2 - 1)) * 1) ^ 2 = (Real.sqrt (2 * eigval 3) * c 1) ^ 2 := by
      have hsq1 : (Real.sqrt (s 2 * (s 2 - 1))) ^ 2 = s 2 * (s 2 - 1) := Real.sq_sqrt hpos.le
      have hsq2 : (Real.sqrt (2 * eigval 3)) ^ 2 = 2 * eigval 3 := Real.sq_sqrt h2e3.le
      rw [mul_pow, mul_pow, hsq1, hsq2]
      linear_combination -eigval_three_eq_s_two_div_c_one_sq
    have hlhs_pos : 0 ≤ Real.sqrt (s 2 * (s 2 - 1)) * 1 :=
      mul_nonneg (Real.sqrt_nonneg _) zero_le_one
    have hrhs_pos : 0 ≤ Real.sqrt (2 * eigval 3) * c 1 :=
      mul_nonneg (Real.sqrt_nonneg _) c_one_pos.le
    nlinarith
  have hsC : (Real.sqrt (s 2 * (s 2 - 1)) : ℂ) * -((s 1 : ℂ) + (c 2 : ℂ)) =
      (Real.sqrt (2 * eigval 3) : ℂ) * (1 - (s 2 : ℂ)) := by exact_mod_cast hscale
  have hsC2 : (Real.sqrt (s 2 * (s 2 - 1)) : ℂ) * 1 =
      (Real.sqrt (2 * eigval 3) : ℂ) * (c 1 : ℂ) := by exact_mod_cast hid2'
  have hden1 : (Real.sqrt (s 2 * (s 2 - 1)) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
  have hden2 : (Real.sqrt (2 * eigval 3) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr h2e3).ne'
  norm_num [-eigval_three, -Real.sqrt_mul] at hsC hsC2
  ext k
  fin_cases k <;>
    (simp only [f₃_def, Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      smul_eq_mul, mul_zero];
     first
     | done
     | (field_simp [hden1, hden2];
        first
        | linear_combination hsC
        | linear_combination hsC2
        | linear_combination -hsC2
        | linear_combination -hsC))

/-- Complete orthonormal eigenbasis $(f_0, f_1, f_2, f_3, f_4)$ of $\mathcal{N}_5$ and $\Phi_5$. -/
noncomputable def eigenvec : Fin 5 → (Fin 5 → ℂ)
  | 0 => f₀
  | 1 => f₁
  | 2 => f₂
  | 3 => f₃
  | 4 => f₄

@[simp] lemma eigenvec_zero : eigenvec 0 = f₀ := rfl
@[simp] lemma eigenvec_one : eigenvec 1 = f₁ := rfl
@[simp] lemma eigenvec_two : eigenvec 2 = f₂ := rfl
@[simp] lemma eigenvec_three : eigenvec 3 = f₃ := rfl
@[simp] lemma eigenvec_four : eigenvec 4 = f₄ := rfl

/-- Eigenvalue equation $\mathcal{N}_5 f_k = \lambda_k f_k$ for all $k \in \mathbb{Z}_5$. -/
theorem N₅_mulVec_eigenvec (k : Fin 5) :
    N₅.mulVec (eigenvec k) = (eigval k : ℂ) • eigenvec k := by
  fin_cases k <;>
    simp [eigenvec_zero, eigenvec_one, eigenvec_two, eigenvec_three, eigenvec_four,
      f₀_eq_f₀Unnorm, N₅_mulVec_f₀Unnorm, N₅_mulVec_f₁, N₅_mulVec_f₂, N₅_mulVec_f₃,
      N₅_mulVec_f₄]

/-- Simultaneous DFT eigenvalue equation $\Phi_5 f_k = i^k f_k$ for all $k \in \mathbb{Z}_5$. -/
theorem Φ₅_mulVec_eigenvec (k : Fin 5) :
    Φ₅.mulVec (eigenvec k) = (Complex.I ^ k.val) • eigenvec k := by
  have hI3 : Complex.I ^ 3 = -Complex.I := by
    calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
    _ = -Complex.I := by rw [Complex.I_sq]; ring
  have hI4 : Complex.I ^ 4 = 1 := by
    calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
    _ = 1 := by rw [Complex.I_sq]; ring
  fin_cases k <;>
    simp [eigenvec_zero, eigenvec_one, eigenvec_two, eigenvec_three, eigenvec_four,
      f₀_eq_f₀Unnorm, Φ₅_mulVec_f₀Unnorm, Φ₅_mulVec_f₁, Φ₅_mulVec_f₂, Φ₅_mulVec_f₃,
      Φ₅_mulVec_f₄, Complex.I_sq, hI3, hI4]

/-- Orthonormality $(f_k, f_l) = \delta_{k,l}$ of the eigenvectors $f_k$. -/
theorem eigenvec_orthonormal (k l : Fin 5) :
    star (eigenvec k) ⬝ᵥ eigenvec l = if k = l then 1 else 0 := by
  by_cases hkl : k = l
  · subst hkl
    simp only [↓reduceIte]
    fin_cases k
    · exact inner_f₀_f₀
    · exact inner_f₁_f₁
    · exact inner_f₂_f₂
    · exact inner_f₃_f₃
    · exact inner_f₄_f₄
  · simp only [hkl, ↓reduceIte]
    have hN : ∀ a b : Fin 5, star (N₅ a b) = N₅ b a := fun a b ↦ by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun N₅_hermitian b) a
    have h1 : star (N₅.mulVec (eigenvec k)) ⬝ᵥ eigenvec l =
        star (eigenvec k) ⬝ᵥ (N₅.mulVec (eigenvec l)) := by
      simp only [Matrix.mulVec, dotProduct, Pi.star_apply, star_sum, star_mul, hN,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [N₅_mulVec_eigenvec k, N₅_mulVec_eigenvec l] at h1
    simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul, Complex.star_def,
      Complex.conj_ofReal] at h1
    have hdiff : ((eigval k : ℂ) - (eigval l : ℂ)) * (star (eigenvec k) ⬝ᵥ eigenvec l) = 0 := by
      simp only [dotProduct, Pi.star_apply, Complex.star_def, Finset.mul_sum, sub_mul,
        Finset.sum_sub_distrib]
      have h1' :
          ∑ x : Fin 5, (eigval k : ℂ) * (starRingEnd ℂ (eigenvec k x) * eigenvec l x) =
            ∑ x : Fin 5, (eigval l : ℂ) * (starRingEnd ℂ (eigenvec k x) * eigenvec l x) := by
        calc
          ∑ x : Fin 5, (eigval k : ℂ) * (starRingEnd ℂ (eigenvec k x) * eigenvec l x)
              = ∑ x : Fin 5, starRingEnd ℂ (eigenvec k x) * (eigval k : ℂ) * eigenvec l x := by
                refine Finset.sum_congr rfl fun x _ ↦ by ring
          _ = ∑ x : Fin 5, starRingEnd ℂ (eigenvec k x) * ((eigval l : ℂ) * eigenvec l x) := h1
          _ = ∑ x : Fin 5, (eigval l : ℂ) * (starRingEnd ℂ (eigenvec k x) * eigenvec l x) := by
                refine Finset.sum_congr rfl fun x _ ↦ by ring
      exact sub_eq_zero.mpr h1'
    have hne : (eigval k : ℂ) - (eigval l : ℂ) ≠ 0 := by
      have : eigval k ≠ eigval l := fun h ↦ hkl (eigval_injective h)
      exact sub_ne_zero.mpr (by exact_mod_cast this)
    exact (mul_eq_zero.mp hdiff).resolve_left hne

/-- `Orthonormal ℂ` property of the eigenvectors $(f_0, \dots, f_4)$ in
`EuclideanSpace ℂ (Fin 5)`. -/
theorem orthonormal_eigenvec :
    Orthonormal ℂ (fun k : Fin 5 ↦ WithLp.toLp 2 (eigenvec k)) := by
  rw [orthonormal_iff_ite]
  intro k l
  rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
  exact eigenvec_orthonormal k l

/-- Bundled `OrthonormalBasis` of `EuclideanSpace ℂ (Fin 5)` formed by the eigenvectors
$(f_0, f_1, f_2, f_3, f_4)$ of $\mathcal{N}_5$ and $\Phi_5$. -/
noncomputable def eigenvecOrthonormalBasis :
    OrthonormalBasis (Fin 5) ℂ (EuclideanSpace ℂ (Fin 5)) :=
  (basisOfLinearIndependentOfCardEqFinrank orthonormal_eigenvec.linearIndependent
    (Module.finrank_eq_card_basis (EuclideanSpace.basisFun (Fin 5) ℂ).toBasis).symm
  ).toOrthonormalBasis (by
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
    exact orthonormal_eigenvec)

/-- Evaluation of `eigenvecOrthonormalBasis` on basis index $k$. -/
@[simp]
theorem eigenvecOrthonormalBasis_apply (k : Fin 5) :
    eigenvecOrthonormalBasis k = WithLp.toLp 2 (eigenvec k) := by
  simp [eigenvecOrthonormalBasis, coe_basisOfLinearIndependentOfCardEqFinrank]

end Papers.arxiv_2501_00148
