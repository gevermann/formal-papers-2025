module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deeparnab Chakrabarty, Xi Chen,
   Simeon Ristic, C. Seshadhri, and Erik Waingarten, "Monotonicity Testing of High-Dimensional
   Distributions with Subcube Conditioning", arXiv:2502.16355 (v1),
   https://arxiv.org/abs/2502.16355v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.LinearAlgebra.Vandermonde

import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Vandermonde Moment System and Uniform L1 Bound

This module formalizes the Vandermonde moment linear system and its uniform $\ell_1$-norm solution
bound from Section 3.2 of Deeparnab Chakrabarty, Xi Chen, Simeon Ristic,
C. Seshadhri, and Erik Waingarten, *Monotonicity Testing of High-Dimensional Distributions with
Subcube Conditioning* (`arXiv:2502.16355v1`), proved unconditionally under standard Lean axioms.

Given $\ell \in \mathbb{N}$ and cube nodes $\alpha_j = j^3$ ($j \in \{1, \dots, \ell\}$), we define
`momentSystemMatrix`, prove its Vandermonde determinant formula and invertibility, construct the
Lagrange-product solution `momentSystemVec` to $A z = e_0$, and establish the uniform $\ell_1$-norm
bound `sum_abs_momentSystemVec_le` and `exists_momentSystemVec_l1_bound`.

## Main declarations

- `momentSystemMatrix`, `det_momentSystemMatrix`, `det_momentSystemMatrix_eq_prod`,
  `det_momentSystemMatrix_pos`, `det_momentSystemMatrix_ne_zero`, `isUnit_momentSystemMatrix`:
  moment-system matrix, Vandermonde determinant formula, positivity, and invertibility.
- `momentSystemVec`, `momentSystemMatrix_mulVec_momentSystemVec`, `eq_momentSystemVec_of_mulVec_eq`,
  `momentSystemMatrix_mulVec_eq_iff`: explicit Lagrange-product solution to $A z = e_0$ and
  uniqueness.
- `momentSystemL1Bound`, `one_le_momentSystemL1Bound`, `abs_momentSystemVec_succ_le`,
  `sum_abs_momentSystemVec_le`, `exists_momentSystemVec_l1_bound`: geometric coordinate decay and
  uniform $\ell_1$-norm bound on `momentSystemVec`.

## Source correspondence

Source file: `lower-bound.tex` (`arXiv:2502.16355v1`):

- Claim `\label{clm:inv-and-z}`: `momentSystemMatrix`, `det_momentSystemMatrix`,
  `det_momentSystemMatrix_eq_prod`, `det_momentSystemMatrix_pos`, `det_momentSystemMatrix_ne_zero`,
  `isUnit_momentSystemMatrix`, `momentSystemVec`, `momentSystemMatrix_mulVec_momentSystemVec`,
  `eq_momentSystemVec_of_mulVec_eq`, `momentSystemMatrix_mulVec_eq_iff`, `momentSystemL1Bound`,
  `one_le_momentSystemL1Bound`, `abs_momentSystemVec_succ_le`, `sum_abs_momentSystemVec_le`,
  `exists_momentSystemVec_l1_bound`.

## Formalization notes

None.
-/

public section

open scoped BigOperators Finset Matrix Polynomial

namespace Papers.arxiv_2502_16355

section MomentSystem

private lemma strictMono_cubeNode (ℓ : ℕ) : StrictMono fun j : Fin ℓ ↦ ((j : ℕ) + 1 : ℝ) ^ 3 :=
  fun i j hij ↦ pow_lt_pow_left₀ (by exact_mod_cast Nat.add_lt_add_right hij 1)
    (by positivity) (by norm_num)

/-- The $(\ell + 1) \times (\ell + 1)$ moment-system matrix with $0$-th row $(1, 0, \dots, 0)$ and
$(r + 1)$-th row ($r \in \mathrm{Fin}\,\ell$) equal to $((-1)^r, 1^3{}^r, \dots, \ell^3{}^r)$. -/
def momentSystemMatrix (ℓ : ℕ) : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℝ :=
  Matrix.of <| Fin.cases (Fin.cases 1 fun _ ↦ 0)
    (fun r ↦ Fin.cases ((-1 : ℝ) ^ (r : ℕ)) fun j ↦ (((j : ℕ) + 1 : ℝ) ^ 3) ^ (r : ℕ))

/-- Unfolding formula for `momentSystemMatrix`. -/
lemma momentSystemMatrix_def (ℓ : ℕ) :
    momentSystemMatrix ℓ = Matrix.of (Fin.cases (Fin.cases 1 fun _ ↦ 0)
      (fun r ↦ Fin.cases ((-1 : ℝ) ^ (r : ℕ)) fun j ↦ (((j : ℕ) + 1 : ℝ) ^ 3) ^ (r : ℕ))) := by rfl

@[simp, grind =] lemma momentSystemMatrix_zero_zero (ℓ : ℕ) : momentSystemMatrix ℓ 0 0 = 1 := by rfl
@[simp, grind =] lemma momentSystemMatrix_zero_succ (ℓ : ℕ) (j : Fin ℓ) :
    momentSystemMatrix ℓ 0 j.succ = 0 := by rfl
@[simp, grind =] lemma momentSystemMatrix_succ_zero (ℓ : ℕ) (r : Fin ℓ) :
    momentSystemMatrix ℓ r.succ 0 = (-1 : ℝ) ^ (r : ℕ) := by rfl
@[simp, grind =] lemma momentSystemMatrix_succ_succ (ℓ : ℕ) (r j : Fin ℓ) :
    momentSystemMatrix ℓ r.succ j.succ = (((j : ℕ) + 1 : ℝ) ^ 3) ^ (r : ℕ) := by rfl

/-- The determinant of `momentSystemMatrix ℓ` equals the Vandermonde determinant on
$j \mapsto ((j : \mathbb{N}) + 1)^3$ ($j \in \mathrm{Fin}\,\ell$). -/
theorem det_momentSystemMatrix (ℓ : ℕ) :
    (momentSystemMatrix ℓ).det =
      (Matrix.vandermonde fun j : Fin ℓ ↦ ((j : ℕ) + 1 : ℝ) ^ 3).det := by
  rw [Matrix.det_succ_row_zero, Finset.sum_eq_single 0]
  · have hsub : (momentSystemMatrix ℓ).submatrix Fin.succ (Fin.succAbove 0) =
        (Matrix.vandermonde fun j : Fin ℓ ↦ ((j : ℕ) + 1 : ℝ) ^ 3)ᵀ := by ext r j; simp
    rw [hsub, Matrix.det_transpose]; simp
  · intro j _ hj0; obtain ⟨k, rfl⟩ := Fin.eq_succ_of_ne_zero hj0; simp
  · simp

/-- Product formula for the determinant of `momentSystemMatrix ℓ`. -/
theorem det_momentSystemMatrix_eq_prod (ℓ : ℕ) :
    (momentSystemMatrix ℓ).det =
      ∏ i : Fin ℓ, ∏ j ∈ Finset.Ioi i, (((j : ℕ) + 1 : ℝ) ^ 3 - ((i : ℕ) + 1 : ℝ) ^ 3) := by
  rw [det_momentSystemMatrix, Matrix.det_vandermonde]

/-- The determinant of `momentSystemMatrix ℓ` is strictly positive. -/
theorem det_momentSystemMatrix_pos (ℓ : ℕ) : 0 < (momentSystemMatrix ℓ).det := by
  rw [det_momentSystemMatrix_eq_prod]
  exact Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j hj ↦
    sub_pos.mpr (strictMono_cubeNode ℓ (Finset.mem_Ioi.mp hj))

/-- The determinant of `momentSystemMatrix ℓ` is nonzero. -/
theorem det_momentSystemMatrix_ne_zero (ℓ : ℕ) : (momentSystemMatrix ℓ).det ≠ 0 :=
  (det_momentSystemMatrix_pos ℓ).ne'

/-- For every $\ell \in \mathbb{N}$, `momentSystemMatrix ℓ` is invertible. -/
theorem isUnit_momentSystemMatrix (ℓ : ℕ) : IsUnit (momentSystemMatrix ℓ) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]; exact det_momentSystemMatrix_ne_zero ℓ

/-- Explicit Lagrange-product vector $z \in \mathbb{R}^{\ell + 1}$ solving
`momentSystemMatrix ℓ *ᵥ z = Pi.single 0 1`. -/
noncomputable def momentSystemVec (ℓ : ℕ) : Fin (ℓ + 1) → ℝ :=
  Fin.cases 1 fun i ↦ - ∏ j ∈ Finset.univ.erase i,
    ((-1 : ℝ) - ((j.1 + 1 : ℝ) ^ 3)) / (((i.1 + 1 : ℝ) ^ 3) - ((j.1 + 1 : ℝ) ^ 3))

/-- Unfolding formula for `momentSystemVec`. -/
lemma momentSystemVec_def (ℓ : ℕ) :
    momentSystemVec ℓ = Fin.cases 1 fun i ↦ - ∏ j ∈ Finset.univ.erase i,
      ((-1 : ℝ) - ((j.1 + 1 : ℝ) ^ 3)) / (((i.1 + 1 : ℝ) ^ 3) - ((j.1 + 1 : ℝ) ^ 3)) := by rfl

@[simp, grind =] lemma momentSystemVec_zero (ℓ : ℕ) : momentSystemVec ℓ 0 = 1 := by rfl
@[simp, grind =] lemma momentSystemVec_succ (ℓ : ℕ) (i : Fin ℓ) :
    momentSystemVec ℓ i.succ = - ∏ j ∈ Finset.univ.erase i,
      ((-1 : ℝ) - ((j.1 + 1 : ℝ) ^ 3)) / (((i.1 + 1 : ℝ) ^ 3) - ((j.1 + 1 : ℝ) ^ 3)) := by rfl

/-- The explicit vector `momentSystemVec ℓ` solves $A z = e_0$. -/
theorem momentSystemMatrix_mulVec_momentSystemVec (ℓ : ℕ) :
    momentSystemMatrix ℓ *ᵥ momentSystemVec ℓ = Pi.single 0 1 := by
  ext idx
  refine Fin.cases (by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]) (fun r ↦ ?_) idx
  rw [Pi.single_eq_of_ne (Fin.succ_ne_zero r)]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, momentSystemMatrix_succ_zero,
    momentSystemVec_zero, mul_one, momentSystemMatrix_succ_succ]
  set v : Fin ℓ → ℝ := fun j ↦ ((j : ℕ) + 1 : ℝ) ^ 3
  have hinj : Set.InjOn v (Finset.univ : Finset (Fin ℓ)) := (strictMono_cubeNode ℓ).injective.injOn
  have hdeg : ((Polynomial.X : ℝ[X]) ^ (r : ℕ)).degree < #(Finset.univ : Finset (Fin ℓ)) := by
    rw [Polynomial.degree_X_pow, Finset.card_fin]; exact_mod_cast r.isLt
  have hinterp := congr_arg (Polynomial.eval (-1 : ℝ)) (Lagrange.eq_interpolate hinj hdeg)
  simp only [Lagrange.interpolate_apply, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C] at hinterp
  have hsum : (∑ j : Fin ℓ, v j ^ (r : ℕ) * momentSystemVec ℓ j.succ) =
      - ∑ j : Fin ℓ, v j ^ (r : ℕ) * (Lagrange.basis Finset.univ v j).eval (-1 : ℝ) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Lagrange.basis, Polynomial.eval_prod, momentSystemVec_succ, mul_neg]
    congr 2; exact Finset.prod_congr rfl fun m _ ↦ by
      simp [Lagrange.basisDivisor, v, div_eq_inv_mul]
  rw [hsum, ← hinterp, add_neg_cancel]

/-- Uniqueness of the solution to `momentSystemMatrix ℓ *ᵥ z = Pi.single 0 1`. -/
theorem eq_momentSystemVec_of_mulVec_eq {ℓ : ℕ} {z : Fin (ℓ + 1) → ℝ}
    (hz : momentSystemMatrix ℓ *ᵥ z = Pi.single 0 1) : z = momentSystemVec ℓ :=
  sub_eq_zero.mp <| Matrix.eq_zero_of_mulVec_eq_zero (det_momentSystemMatrix_ne_zero ℓ) <| by
    rw [Matrix.mulVec_sub, hz, momentSystemMatrix_mulVec_momentSystemVec, sub_self]

/-- `momentSystemMatrix ℓ *ᵥ z = Pi.single 0 1` holds iff $z = \mathrm{momentSystemVec}\,\ell$. -/
theorem momentSystemMatrix_mulVec_eq_iff (ℓ : ℕ) (z : Fin (ℓ + 1) → ℝ) :
    momentSystemMatrix ℓ *ᵥ z = Pi.single 0 1 ↔ z = momentSystemVec ℓ :=
  ⟨eq_momentSystemVec_of_mulVec_eq, fun h ↦ h ▸ momentSystemMatrix_mulVec_momentSystemVec ℓ⟩

end MomentSystem

section L1Bound

private lemma prod_one_add_inv_cube_erase_le (ℓ m : ℕ) :
    (∏ k ∈ (Finset.Icc 1 ℓ).erase m, (1 + 1 / (k : ℝ) ^ 3)) ≤ Real.exp 2 := by
  have hsum2 : ∑ k ∈ Finset.Icc 1 ℓ, (1 / (k : ℝ) ^ 3) ≤ 2 := by
    rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
    · simp
    · suffices ∑ k ∈ Finset.Icc 1 ℓ, (1 / (k : ℝ) ^ 3) ≤ 2 - 1 / (ℓ : ℝ) by
        linarith [show (0 : ℝ) ≤ 1 / (ℓ : ℝ) by positivity]
      induction ℓ, hℓ using Nat.le_induction with
      | base => norm_num
      | succ n hn ih =>
        rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp)]; push_cast
        have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        have hd : (1 / (n : ℝ) - 1 / ((n : ℝ) + 1)) - 1 / ((n : ℝ) + 1) ^ 3 =
            ((n : ℝ) ^ 2 + (n : ℝ) + 1) / ((n : ℝ) * ((n : ℝ) + 1) ^ 3) := by field_simp; ring
        have hp : 0 ≤ ((n : ℝ) ^ 2 + (n : ℝ) + 1) / ((n : ℝ) * ((n : ℝ) + 1) ^ 3) := by positivity
        linarith
  have h1 : (∏ k ∈ (Finset.Icc 1 ℓ).erase m, (1 + 1 / (k : ℝ) ^ 3)) ≤
      ∏ k ∈ (Finset.Icc 1 ℓ).erase m, Real.exp (1 / (k : ℝ) ^ 3) := by
    gcongr with k _; linarith [Real.add_one_le_exp (1 / (k : ℝ) ^ 3)]
  rw [← Real.exp_sum] at h1
  exact h1.trans (Real.exp_le_exp.mpr ((Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.erase_subset m _) fun _ _ _ ↦ by positivity).trans hsum2))

private lemma prod_cube_ratio_below_le {m : ℕ} (hm : 1 ≤ m) :
    (∏ k ∈ Finset.Icc 1 (m - 1), ((k : ℝ) ^ 3 / |(k : ℝ) ^ 3 - (m : ℝ) ^ 3|)) ≤
      (1 / 3 : ℝ) ^ (m - 1) := by
  have hle : (∏ k ∈ Finset.Icc 1 (m - 1), ((k : ℝ) ^ 3 / |(k : ℝ) ^ 3 - (m : ℝ) ^ 3|)) ≤
      ∏ k ∈ Finset.Icc 1 (m - 1), (((k : ℝ) / ((m : ℝ) - (k : ℝ))) * (1 / 3 : ℝ)) := by
    gcongr with k hk; simp only [Finset.mem_Icc] at hk
    have hkm : (k : ℝ) < (m : ℝ) := by exact_mod_cast (show k < m by omega)
    have hsub : 0 < (m : ℝ) - (k : ℝ) := sub_pos.mpr hkm
    have hcube : (k : ℝ) ^ 3 < (m : ℝ) ^ 3 := pow_lt_pow_left₀ hkm (by positivity) (by norm_num)
    rw [abs_of_neg (sub_neg.mpr hcube), neg_sub, mul_one_div, div_div,
      div_le_div_iff₀ (sub_pos.mpr hcube) (by positivity)]
    have hf : (k : ℝ) * ((m : ℝ) ^ 3 - (k : ℝ) ^ 3) - (k : ℝ) ^ 3 * (((m : ℝ) - (k : ℝ)) * 3) =
        (k : ℝ) * ((m : ℝ) - (k : ℝ)) ^ 2 * ((m : ℝ) + 2 * (k : ℝ)) := by ring
    linarith [show 0 ≤ (k : ℝ) * ((m : ℝ) - (k : ℝ)) ^ 2 * ((m : ℝ) + 2 * (k : ℝ)) by positivity]
  have himg : (Finset.Icc 1 (m - 1)).image (fun k ↦ m - k) = Finset.Icc 1 (m - 1) := by
    ext x; simp only [Finset.mem_image, Finset.mem_Icc]
    exact ⟨by rintro ⟨k, hk, rfl⟩; omega, fun hx ↦ ⟨m - x, by omega, by omega⟩⟩
  have hrev : (∏ k ∈ Finset.Icc 1 (m - 1), ((m : ℝ) - (k : ℝ))) =
      ∏ k ∈ Finset.Icc 1 (m - 1), (k : ℝ) := by
    conv_rhs => rw [← himg]
    rw [Finset.prod_image (fun a ha b hb _ ↦ by
      simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb; omega)]
    exact Finset.prod_congr rfl fun k hk ↦ (Nat.cast_sub (by
      simp only [Finset.mem_Icc] at hk; omega)).symm
  have hdiv1 : (∏ k ∈ Finset.Icc 1 (m - 1), ((k : ℝ) / ((m : ℝ) - (k : ℝ)))) = 1 := by
    rw [Finset.prod_div_distrib, hrev]
    refine div_self (Finset.prod_ne_zero_iff.mpr fun k hk ↦ ?_)
    simp only [Finset.mem_Icc] at hk; exact_mod_cast (by omega : k ≠ 0)
  refine hle.trans_eq ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, hdiv1, one_mul, Nat.card_Icc,
    show m - 1 + 1 - 1 = m - 1 by omega]

private lemma prod_cube_ratio_mid_le {ℓ m : ℕ} (hmℓ : m ≤ ℓ) :
    (∏ k ∈ Finset.Icc (m + 1) (min ℓ (2 * m)), ((k : ℝ) ^ 3 / |(k : ℝ) ^ 3 - (m : ℝ) ^ 3|)) ≤
      (2 : ℝ) ^ (m + (min ℓ (2 * m) - m)) * (4 / 7 : ℝ) ^ (min ℓ (2 * m) - m) := by
  set s : ℕ := min ℓ (2 * m) - m
  have hmin : m ≤ min ℓ (2 * m) := le_min hmℓ (by omega)
  have hs_le : s ≤ m := by omega
  have himg : (Finset.Icc 1 s).image (fun r ↦ m + r) = Finset.Icc (m + 1) (min ℓ (2 * m)) := by
    ext x; simp only [Finset.mem_image, Finset.mem_Icc]
    exact ⟨by rintro ⟨r, hr, rfl⟩; omega, fun hx ↦ ⟨x - m, by omega, by omega⟩⟩
  rw [← himg, Finset.prod_image (fun a _ b _ h ↦ by omega)]
  have hle : (∏ r ∈ Finset.Icc 1 s,
        (((m + r : ℕ) : ℝ) ^ 3 / |((m + r : ℕ) : ℝ) ^ 3 - (m : ℝ) ^ 3|)) ≤
      ∏ r ∈ Finset.Icc 1 s, ((((m : ℝ) + (r : ℝ)) / (r : ℝ)) * (4 / 7 : ℝ)) := by
    gcongr with r hr; simp only [Finset.mem_Icc] at hr; push_cast
    have hr_pos : 0 < (r : ℝ) := by exact_mod_cast hr.1
    have hmr : 0 ≤ (m : ℝ) - (r : ℝ) := sub_nonneg.mpr (by exact_mod_cast hr.2.trans hs_le)
    have hcube : (m : ℝ) ^ 3 < ((m : ℝ) + (r : ℝ)) ^ 3 :=
      pow_lt_pow_left₀ (by linarith) (by positivity) (by norm_num)
    rw [abs_of_pos (sub_pos.mpr hcube),
      show (((m : ℝ) + (r : ℝ)) / (r : ℝ)) * (4 / 7 : ℝ) =
        (4 * ((m : ℝ) + (r : ℝ))) / (7 * (r : ℝ)) by ring,
      div_le_div_iff₀ (sub_pos.mpr hcube) (by positivity)]
    have hf : 4 * ((m : ℝ) + (r : ℝ)) * (((m : ℝ) + (r : ℝ)) ^ 3 - (m : ℝ) ^ 3) -
        ((m : ℝ) + (r : ℝ)) ^ 3 * (7 * (r : ℝ)) =
        (r : ℝ) * ((m : ℝ) + (r : ℝ)) * ((m : ℝ) - (r : ℝ)) *
          (5 * (m : ℝ) + 3 * (r : ℝ)) := by ring
    linarith [show 0 ≤ (r : ℝ) * ((m : ℝ) + (r : ℝ)) * ((m : ℝ) - (r : ℝ)) *
      (5 * (m : ℝ) + 3 * (r : ℝ)) by positivity]
  have hchoose : ∀ t : ℕ,
      (∏ r ∈ Finset.Icc 1 t, (((m : ℝ) + (r : ℝ)) / (r : ℝ))) = (Nat.choose (m + t) t : ℝ) := by
    intro t; induction t with
    | zero => simp
    | succ t ih =>
      rw [show Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.prod_insert (by simp), ih]
      have hch := Nat.add_one_mul_choose_eq (m + t) t
      rw [show m + t + 1 = m + (t + 1) by omega] at hch
      rw [div_mul_eq_mul_div, div_eq_iff (by positivity)]; exact_mod_cast hch
  refine hle.trans ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, hchoose s, Nat.card_Icc,
    show s + 1 - 1 = s by omega]
  have hch_le : (Nat.choose (m + s) s : ℝ) ≤ (2 : ℝ) ^ (m + s) := by
    exact_mod_cast (Nat.sum_range_choose (m + s) ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_range.mpr (by omega)))
  exact mul_le_mul_of_nonneg_right hch_le (by positivity)

private lemma prod_cube_ratio_tail_le {ℓ m : ℕ} (hm : 1 ≤ m) :
    (∏ k ∈ Finset.Icc (2 * m + 1) ℓ, ((k : ℝ) ^ 3 / |(k : ℝ) ^ 3 - (m : ℝ) ^ 3|)) ≤
      (7 / 6 : ℝ) ^ m := by
  have hm_pos : 0 < (m : ℝ) := by exact_mod_cast hm
  have h1 : (∏ k ∈ Finset.Icc (2 * m + 1) ℓ, ((k : ℝ) ^ 3 / |(k : ℝ) ^ 3 - (m : ℝ) ^ 3|)) ≤
      ∏ k ∈ Finset.Icc (2 * m + 1) ℓ,
        Real.exp ((8 / 7 : ℝ) * (m : ℝ) ^ 3 * (1 / (k : ℝ) ^ 3)) := by
    gcongr with k hk; simp only [Finset.mem_Icc] at hk
    have h2m : 2 * (m : ℝ) < (k : ℝ) := by exact_mod_cast (show 2 * m < k by omega)
    have hk_pos : 0 < (k : ℝ) ^ 3 := pow_pos (by linarith) 3
    have hcube8 : 8 * (m : ℝ) ^ 3 < (k : ℝ) ^ 3 := by
      have hp := pow_lt_pow_left₀ h2m (by positivity) (show 3 ≠ 0 by norm_num)
      linarith [show (2 * (m : ℝ)) ^ 3 = 8 * (m : ℝ) ^ 3 by ring]
    have hsub : (7 / 8 : ℝ) * (k : ℝ) ^ 3 < (k : ℝ) ^ 3 - (m : ℝ) ^ 3 := by linarith
    rw [abs_of_pos (by linarith)]
    have heq : (k : ℝ) ^ 3 / ((k : ℝ) ^ 3 - (m : ℝ) ^ 3) =
        1 + (m : ℝ) ^ 3 / ((k : ℝ) ^ 3 - (m : ℝ) ^ 3) := by
      have hne : (k : ℝ) ^ 3 - (m : ℝ) ^ 3 ≠ 0 := by linarith
      field_simp; ring
    have hdiv := div_le_div_of_nonneg_left (show 0 ≤ (m : ℝ) ^ 3 by positivity)
      (by positivity : 0 < (7 / 8 : ℝ) * (k : ℝ) ^ 3) hsub.le
    have hexp := Real.add_one_le_exp ((8 / 7 : ℝ) * (m : ℝ) ^ 3 * (1 / (k : ℝ) ^ 3))
    linarith [show (m : ℝ) ^ 3 / ((7 / 8 : ℝ) * (k : ℝ) ^ 3) =
      (8 / 7 : ℝ) * (m : ℝ) ^ 3 * (1 / (k : ℝ) ^ 3) by ring]
  rw [← Real.exp_sum, ← Finset.mul_sum] at h1
  have htail :
      ∑ k ∈ Finset.Icc (2 * m + 1) ℓ, (1 / (k : ℝ) ^ 3) ≤ 1 / (2 * (2 * (m : ℝ)) ^ 2) := by
    set a := 2 * m
    rw [show 2 * (m : ℝ) = (a : ℝ) by push_cast [a]; ring]
    rcases le_or_gt ℓ a with hba | hab
    · rw [show Finset.Icc (a + 1) ℓ = ∅ by
        ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega, Finset.sum_empty]
      positivity
    · rw [show ℓ = a + (ℓ - a) from (Nat.add_sub_of_le hab.le).symm]
      set d := ℓ - a
      suffices ∑ k ∈ Finset.Icc (a + 1) (a + d), (1 / (k : ℝ) ^ 3) ≤
          (1 / 2 : ℝ) * (1 / (a : ℝ) ^ 2 - 1 / ((a + d : ℕ) : ℝ) ^ 2) by
        have h0 : 0 ≤ 1 / ((a + d : ℕ) : ℝ) ^ 2 := by positivity
        linarith [show (1 / 2 : ℝ) * (1 / (a : ℝ) ^ 2) = 1 / (2 * (a : ℝ) ^ 2) by ring]
      induction d with
      | zero => simp
      | succ n ih =>
        rw [show Finset.Icc (a + 1) (a + (n + 1)) =
            insert (a + n + 1) (Finset.Icc (a + 1) (a + n)) by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.sum_insert (by simp)]
        have hx : (1 : ℝ) ≤ ((a + n : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ a + n by omega)
        rw [show ((a + n + 1 : ℕ) : ℝ) = ((a + n : ℕ) : ℝ) + 1 by push_cast; ring,
          show ((a + (n + 1) : ℕ) : ℝ) = ((a + n : ℕ) : ℝ) + 1 by push_cast; ring]
        set x : ℝ := ((a + n : ℕ) : ℝ)
        have hdiff : (1 / 2 : ℝ) * (1 / x ^ 2 - 1 / (x + 1) ^ 2) - 1 / (x + 1) ^ 3 =
            (3 * x + 1) / (2 * x ^ 2 * (x + 1) ^ 3) := by field_simp; ring
        linarith [show 0 ≤ (3 * x + 1) / (2 * x ^ 2 * (x + 1) ^ 3) by positivity]
  have hexp_m : Real.exp ((8 / 7 : ℝ) * (m : ℝ) ^ 3 *
      ∑ k ∈ Finset.Icc (2 * m + 1) ℓ, (1 / (k : ℝ) ^ 3)) ≤ (Real.exp (1 / 7 : ℝ)) ^ m := by
    rw [← Real.exp_nat_mul]; refine Real.exp_le_exp.mpr ?_
    have hmul := mul_le_mul_of_nonneg_left htail
      (show 0 ≤ (8 / 7 : ℝ) * (m : ℝ) ^ 3 by positivity)
    have hsimp : (8 / 7 : ℝ) * (m : ℝ) ^ 3 * (1 / (2 * (2 * (m : ℝ)) ^ 2)) =
        (m : ℝ) * (1 / 7 : ℝ) := by field_simp [hm_pos.ne']; ring
    linarith
  have hexp17 : Real.exp (1 / 7 : ℝ) ≤ 7 / 6 := by
    have hexp_pos : 0 < Real.exp (1 / 7 : ℝ) := Real.exp_pos _
    have hinv : (6 / 7 : ℝ) ≤ (Real.exp (1 / 7 : ℝ))⁻¹ := by
      rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-(1 / 7 : ℝ))]
    have hmul := mul_le_mul_of_nonneg_right hinv hexp_pos.le
    rw [inv_mul_cancel₀ hexp_pos.ne'] at hmul; linarith
  exact (h1.trans hexp_m).trans (pow_le_pow_left₀ (Real.exp_nonneg _) hexp17 m)

/-- Explicit closed-form uniform $\ell_1$-norm upper bound $1 + 24 e^2$ for `momentSystemVec`. -/
noncomputable def momentSystemL1Bound : ℝ := 1 + 24 * Real.exp 2

/-- Unfolding formula for `momentSystemL1Bound`. -/
lemma momentSystemL1Bound_def : momentSystemL1Bound = 1 + 24 * Real.exp 2 := by rfl

/-- `momentSystemL1Bound` is at least $1$. -/
lemma one_le_momentSystemL1Bound : 1 ≤ momentSystemL1Bound := by
  rw [momentSystemL1Bound_def]; linarith [Real.exp_pos 2]

/-- Exponential geometric decay bound on each coordinate `momentSystemVec ℓ i.succ`. -/
theorem abs_momentSystemVec_succ_le (ℓ : ℕ) (i : Fin ℓ) :
    |momentSystemVec ℓ i.succ| ≤ 3 * Real.exp 2 * (8 / 9 : ℝ) ^ (i.1 + 1) := by
  set m : ℕ := i.1 + 1
  have hm1 : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le _)
  have habs : |momentSystemVec ℓ i.succ| =
      (∏ k ∈ (Finset.Icc 1 ℓ).erase m, (1 + 1 / (k : ℝ) ^ 3)) *
        (∏ k ∈ (Finset.Icc 1 ℓ).erase m, ((k : ℝ) ^ 3 / |(k : ℝ) ^ 3 - (m : ℝ) ^ 3|)) := by
    rw [momentSystemVec_succ, abs_neg, Finset.abs_prod, ← Finset.prod_mul_distrib]
    have himg : ((Finset.univ : Finset (Fin ℓ)).erase i).image (fun j : Fin ℓ ↦ j.1 + 1) =
        (Finset.Icc 1 ℓ).erase m := by
      ext k
      simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_Icc]
      refine ⟨by rintro ⟨j, hj, rfl⟩; exact ⟨fun h ↦ hj (Fin.ext (by omega)), by omega, by omega⟩,
        fun ⟨hkne, hk1, hkℓ⟩ ↦ ⟨⟨k - 1, by omega⟩, fun h ↦ ?_, by dsimp; omega⟩⟩
      have hv := congr_arg Fin.val h; dsimp at hv; omega
    rw [← himg, Finset.prod_image (fun a _ b _ h ↦ Fin.ext (by omega)),
      show (m : ℝ) = (i.1 : ℝ) + 1 by push_cast [m]; ring]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [abs_div]; have hj_pos : 0 < ((j.1 : ℝ) + 1) ^ 3 := by positivity
    push_cast
    rw [abs_of_neg (by linarith : (-1 : ℝ) - ((j.1 : ℝ) + 1) ^ 3 < 0),
      abs_sub_comm (((i.1 : ℝ) + 1) ^ 3) (((j.1 : ℝ) + 1) ^ 3)]
    field_simp [hj_pos.ne']; ring
  rw [habs]
  have hpart : (Finset.Icc 1 ℓ).erase m =
      Finset.Icc 1 (m - 1) ∪ (Finset.Icc (m + 1) (min ℓ (2 * m)) ∪ Finset.Icc (2 * m + 1) ℓ) := by
    ext k; simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_union]; omega
  have hd1 : Disjoint (Finset.Icc 1 (m - 1))
      (Finset.Icc (m + 1) (min ℓ (2 * m)) ∪ Finset.Icc (2 * m + 1) ℓ) := by
    rw [Finset.disjoint_left]; intro k h1 h2
    simp only [Finset.mem_Icc, Finset.mem_union] at h1 h2; omega
  have hd2 : Disjoint (Finset.Icc (m + 1) (min ℓ (2 * m))) (Finset.Icc (2 * m + 1) ℓ) := by
    rw [Finset.disjoint_left]; intro k h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  set s : ℕ := min ℓ (2 * m) - m
  have hs_le : s ≤ m := by omega
  have hp12 : (1 / 3 : ℝ) ^ (m - 1) * ((2 : ℝ) ^ (m + s) * (4 / 7 : ℝ) ^ s) ≤
      3 * (16 / 21 : ℝ) ^ m := by
    obtain ⟨d, hmd⟩ := Nat.exists_eq_add_of_le' hm1
    rw [hmd] at hs_le ⊢
    rw [show d + 1 - 1 = d by omega, pow_add (2 : ℝ) (d + 1) s, pow_succ (2 : ℝ) d]
    have h23 : (1 / 3 : ℝ) ^ d * (2 : ℝ) ^ d = (2 / 3 : ℝ) ^ d := by rw [← mul_pow]; norm_num
    have h87 : (2 : ℝ) ^ s * (4 / 7 : ℝ) ^ s = (8 / 7 : ℝ) ^ s := by rw [← mul_pow]; norm_num
    have heq : (1 / 3 : ℝ) ^ d * ((2 : ℝ) ^ d * 2 * (2 : ℝ) ^ s * (4 / 7 : ℝ) ^ s) =
        3 * (2 / 3 : ℝ) ^ (d + 1) * (8 / 7 : ℝ) ^ s := by
      rw [pow_succ (2 / 3 : ℝ) d]
      calc (1 / 3 : ℝ) ^ d * ((2 : ℝ) ^ d * 2 * (2 : ℝ) ^ s * (4 / 7 : ℝ) ^ s)
        = 2 * ((1 / 3 : ℝ) ^ d * (2 : ℝ) ^ d) * ((2 : ℝ) ^ s * (4 / 7 : ℝ) ^ s) := by ring
        _ = 2 * (2 / 3 : ℝ) ^ d * (8 / 7 : ℝ) ^ s := by rw [h23, h87]
        _ = 3 * ((2 / 3 : ℝ) ^ d * (2 / 3 : ℝ)) * (8 / 7 : ℝ) ^ s := by ring
    rw [heq]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hs_le)
      (by positivity)).trans_eq ?_
    rw [mul_assoc, ← mul_pow]; norm_num
  have hp123 : (∏ k ∈ (Finset.Icc 1 ℓ).erase m, ((k : ℝ) ^ 3 / |(k : ℝ) ^ 3 - (m : ℝ) ^ 3|)) ≤
      3 * (8 / 9 : ℝ) ^ m := by
    rw [hpart, Finset.prod_union hd1, Finset.prod_union hd2]
    refine (mul_le_mul (prod_cube_ratio_below_le hm1)
      (mul_le_mul (prod_cube_ratio_mid_le i.isLt) (prod_cube_ratio_tail_le hm1)
        (by positivity) (by positivity)) (by positivity) (by positivity)).trans ?_
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_right hp12 (by positivity)).trans_eq ?_
    rw [mul_assoc, ← mul_pow]; norm_num
  exact (mul_le_mul (prod_one_add_inv_cube_erase_le ℓ m) hp123
    (by positivity) (Real.exp_nonneg 2)).trans_eq (by ring)

/-- The $\ell_1$-norm of `momentSystemVec ℓ` is bounded above by `momentSystemL1Bound`. -/
theorem sum_abs_momentSystemVec_le (ℓ : ℕ) :
    (∑ idx : Fin (ℓ + 1), |momentSystemVec ℓ idx|) ≤ momentSystemL1Bound := by
  rw [Fin.sum_univ_succ, momentSystemVec_zero, abs_one, momentSystemL1Bound_def]
  have hsum : (∑ i : Fin ℓ, |momentSystemVec ℓ i.succ|) ≤
      ∑ i : Fin ℓ, (8 / 3 : ℝ) * Real.exp 2 * (8 / 9 : ℝ) ^ (i : ℕ) :=
    Finset.sum_le_sum fun i _ ↦ (abs_momentSystemVec_succ_le ℓ i).trans_eq (by rw [pow_succ]; ring)
  have hgeom : (∑ i : Fin ℓ, (8 / 9 : ℝ) ^ (i : ℕ)) ≤ 9 := by
    rw [Fin.sum_univ_eq_sum_range, geom_sum_eq (by norm_num)]
    have hpow : 0 ≤ (8 / 9 : ℝ) ^ ℓ := by positivity
    linarith [show ((8 / 9 : ℝ) ^ ℓ - 1) / ((8 / 9 : ℝ) - 1) = 9 * (1 - (8 / 9 : ℝ) ^ ℓ) by ring]
  rw [← Finset.mul_sum] at hsum
  linarith [mul_le_mul_of_nonneg_left hgeom (show 0 ≤ (8 / 3 : ℝ) * Real.exp 2 by positivity)]

/-- Uniform $\ell_1$-norm bound on `momentSystemVec` across all $\ell \in \mathbb{N}$. -/
theorem exists_momentSystemVec_l1_bound :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ ℓ : ℕ, (∑ idx : Fin (ℓ + 1), |momentSystemVec ℓ idx|) ≤ C :=
  ⟨momentSystemL1Bound, one_le_momentSystemL1Bound, sum_abs_momentSystemVec_le⟩

end L1Bound

end Papers.arxiv_2502_16355
