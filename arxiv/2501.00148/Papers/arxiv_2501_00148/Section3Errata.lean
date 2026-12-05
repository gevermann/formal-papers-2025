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
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3 Source Discrepancy Counterexamples (`arXiv:2501.00148v1`)

This module formalizes explicit counterexamples to the four Section 3 scalar prefactor and
normalization discrepancies in Natig Atakishiyev's `arXiv:2501.00148v1`:

* `Papers.arxiv_2501_00148.f₄PaperRaw`, `Papers.arxiv_2501_00148.errata_f4_paper_norm`:
  Eq. `(\ref{f4})` omits a factor of $4$ in the denominator (`‖f₄PaperRaw‖² = 16 ≠ 1`).
* `Papers.arxiv_2501_00148.errata_f03_paper_norms`:
  Remark 1 Eq. `(\ref{f0-3})` omits factors of $4, 2, 4, 2$ in the denominators of $f_0, f_1,
  f_2, f_3$ (`‖f_k‖² = 16, 4, 16, 4 ≠ 1`) and reverses the overall sign of $f_2$.
* `Papers.arxiv_2501_00148.errata_A5_transpose_f3_prefactor`:
  Eq. `(\ref{A(int)f3F})` writes $(2 c_1 s_2 \sqrt{2\lambda_3})^{-1}$ instead of
  $(4 c_1 s_2 \sqrt{\lambda_3})^{-1}$, yielding $\sqrt{2}\,v \ne v$.
* `Papers.arxiv_2501_00148.errata_A5_v_prefactor`:
  Eqs. `(\ref{A5g2})` and `(\ref{lambda4})` write $2^{-1/2}(7 - c_1 - c_1 s_2) = \sqrt{2}\,
  \lambda_4 \ne \lambda_4$.

## Main declarations

* `Papers.arxiv_2501_00148.f₄PaperRaw`, `Papers.arxiv_2501_00148.errata_f4_paper_norm`,
  `Papers.arxiv_2501_00148.errata_f03_paper_norms`,
  `Papers.arxiv_2501_00148.errata_A5_transpose_f3_prefactor`,
  `Papers.arxiv_2501_00148.errata_A5_v_prefactor`.

## Source correspondence

* Section 3, Step $5^\circ$ and Remark 1: counterexamples corresponding to items 1--4 of
  `README.md#formalization-notes`.

## Formalization Notes

See `README.md#formalization-notes`, items 1--4.
-/

@[expose] public section

namespace Papers.arxiv_2501_00148

open Complex Matrix
open scoped Matrix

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

/-! ### Compiled-source discrepancy counterexamples (Section 3, `arXiv:2501.00148v1`) -/

/-- The unnormalized vector written in Eq. `(\ref{f4})` of `arXiv:2501.00148v1` (with prefactor
$(\lambda_2 \lambda_4)^{-1/2}$ instead of $(4\sqrt{\lambda_2 \lambda_4})^{-1}$). -/
noncomputable def f₄PaperRaw : Fin 5 → ℂ :=
  ((Real.sqrt (eigval 2 * eigval 4) : ℂ)⁻¹) •
    ![2, (c 2 - 2 * s 1 : ℂ), (2 * s 1 - c 2 + 2 * c 1 : ℂ),
      (2 * s 1 - c 2 + 2 * c 1 : ℂ), (c 2 - 2 * s 1 : ℂ)]

/-- Counterexample to unit normalization in Eq. `(\ref{f4})` of `arXiv:2501.00148v1`:
`f₄PaperRaw = 4 • f₄` has squared Euclidean norm `16` (`‖f₄PaperRaw‖ = 4 ≠ 1`). -/
theorem errata_f4_paper_norm :
    f₄PaperRaw = (4 : ℂ) • f₄ ∧ star f₄PaperRaw ⬝ᵥ f₄PaperRaw = 16 := by
  have hrel : f₄PaperRaw = (4 : ℂ) • f₄ := by
    ext k
    fin_cases k <;>
      (simp only [f₄PaperRaw, f₄_def, Pi.smul_apply, smul_eq_mul];
       rw [mul_inv];
       ring)
  refine ⟨hrel, ?_⟩
  rw [hrel]
  have h1 := inner_f₄_f₄
  simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul, star_ofNat] at h1 ⊢
  calc
    ∑ i : Fin 5, star (f₄ i) * 4 * (4 * f₄ i)
        = 16 * ∑ i : Fin 5, star (f₄ i) * f₄ i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ = 16 := by rw [h1]; ring

/-- Counterexample to unit normalization (and $f_2$ overall sign) in Remark 1 Eq. `(\ref{f0-3})` of
`arXiv:2501.00148v1`: the four prefactors $2(\lambda_2 \lambda_4)^{-1/2}, (2\lambda_2)^{-1/2},
(\lambda_2 \lambda_3)^{-1/2}, (2\lambda_3)^{-1/2}$ yield vectors of squared norms $16, 4, 16, 4$
(norms $4, 2, 4, 2 \ne 1$). -/
theorem errata_f03_paper_norms :
    let f₀Paper : Fin 5 → ℂ := (2 * (Real.sqrt (eigval 2 * eigval 4) : ℂ)⁻¹) •
      ![(s 1 - 2 * c 2 : ℂ), (1 + s 2 : ℂ), 1, 1, (1 + s 2 : ℂ)]
    let f₁Paper : Fin 5 → ℂ := ((Real.sqrt (2 * eigval 2) : ℂ)⁻¹) •
      ![0, (s 1 - c 2 : ℂ), 1, -1, (c 2 - s 1 : ℂ)]
    let f₂Paper : Fin 5 → ℂ := ((Real.sqrt (eigval 2 * eigval 3) : ℂ)⁻¹) •
      ![2, (c 2 : ℂ), (c 2 : ℂ), (c 2 : ℂ), (c 2 : ℂ)]
    let f₃Paper : Fin 5 → ℂ := ((Real.sqrt (2 * eigval 3) : ℂ)⁻¹) •
      ![0, -(s 1 + c 2 : ℂ), 1, -1, (s 1 + c 2 : ℂ)]
    star f₀Paper ⬝ᵥ f₀Paper = 16 ∧ star f₁Paper ⬝ᵥ f₁Paper = 4 ∧
      star f₂Paper ⬝ᵥ f₂Paper = 16 ∧ star f₃Paper ⬝ᵥ f₃Paper = 4 ∧
      f₂Paper = (-4 : ℂ) • f₂ := by
  dsimp only
  have h0 : (2 * (Real.sqrt (eigval 2 * eigval 4) : ℂ)⁻¹) •
      ![(s 1 - 2 * c 2 : ℂ), (1 + s 2 : ℂ), 1, 1, (1 + s 2 : ℂ)] = (4 : ℂ) • f₀ := by
    ext k; simp only [f₀_def, Pi.smul_apply, smul_eq_mul]; rw [mul_inv]; ring
  have h1 : ((Real.sqrt (2 * eigval 2) : ℂ)⁻¹) •
      ![0, (s 1 - c 2 : ℂ), 1, -1, (c 2 - s 1 : ℂ)] = (2 : ℂ) • f₁ := by
    rw [f₁_eq_eigval_form]; ext k; simp only [Pi.smul_apply, smul_eq_mul]; rw [mul_inv]; ring
  have h2 : ((Real.sqrt (eigval 2 * eigval 3) : ℂ)⁻¹) •
      ![2, (c 2 : ℂ), (c 2 : ℂ), (c 2 : ℂ), (c 2 : ℂ)] = (-4 : ℂ) • f₂ := by
    rw [f₂_eq_eigval_form]; ext k; simp only [Pi.smul_apply, smul_eq_mul]; rw [mul_inv]; ring
  have h3 : ((Real.sqrt (2 * eigval 3) : ℂ)⁻¹) •
      ![0, -(s 1 + c 2 : ℂ), 1, -1, (s 1 + c 2 : ℂ)] = (2 : ℂ) • f₃ := by
    rw [f₃_eq_eigval_form]; ext k; simp only [Pi.smul_apply, smul_eq_mul]; rw [mul_inv]; ring
  rw [h0, h1, h2, h3]
  refine ⟨?_, ?_, ?_, ?_, rfl⟩
  · have := inner_f₀_f₀
    simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul, star_ofNat]
      at this ⊢
    calc ∑ i : Fin 5, star (f₀ i) * 4 * (4 * f₀ i)
        = 16 * ∑ i : Fin 5, star (f₀ i) * f₀ i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ = 16 := by rw [this]; ring
  · have := inner_f₁_f₁
    simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul, star_ofNat]
      at this ⊢
    calc ∑ i : Fin 5, star (f₁ i) * 2 * (2 * f₁ i)
        = 4 * ∑ i : Fin 5, star (f₁ i) * f₁ i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ = 4 := by rw [this]; ring
  · have := inner_f₂_f₂
    simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul, star_neg,
      star_ofNat] at this ⊢
    calc ∑ i : Fin 5, star (f₂ i) * -4 * (-4 * f₂ i)
        = 16 * ∑ i : Fin 5, star (f₂ i) * f₂ i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ = 16 := by rw [this]; ring
  · have := inner_f₃_f₃
    simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul, star_ofNat]
      at this ⊢
    calc ∑ i : Fin 5, star (f₃ i) * 2 * (2 * f₃ i)
        = 4 * ∑ i : Fin 5, star (f₃ i) * f₃ i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ = 4 := by rw [this]; ring

/-- Counterexample to both discrepancies in Eq. `(\ref{A(int)f3F})` of `arXiv:2501.00148v1`:
1. The printed $5 \times 5$ matrix has entry $(4, 3)$ equal to $-1$ (instead of $+1$ from
   $\mathcal{B}^{(a)}_{4,3} = 1$ in Eq. `(\ref{macABa})`), so the printed expression is not
   $P_d$-symmetric and hence cannot equal $v$.
2. Even after correcting entry $(4, 3)$ from $-1$ to $+1$, using the printed scalar prefactor
   $(2 c_1 s_2 \sqrt{2 \lambda_3})^{-1}$ instead of $(4 c_1 s_2 \sqrt{\lambda_3})^{-1}$ produces
   $\sqrt{2}\,v \ne v$. -/
theorem errata_A5_transpose_f3_prefactor :
    let u : Fin 5 → ℂ := ![0, (1 - s 2 : ℂ), (c 1 : ℂ), -(c 1 : ℂ), (s 2 - 1 : ℂ)]
    let prePaper : ℂ := (2 * c 1 * s 2 * Real.sqrt (2 * eigval 3) : ℂ)⁻¹
    let MPaper : Matrix (Fin 5) (Fin 5) ℂ := Matrix.of ![
      ![0, 2, 2 * (c 1 : ℂ), 0, 0],
      ![0, 3 * (c 1 : ℂ) + 1, -1, 0, 0],
      ![0, (c 2 : ℂ), 3 - 2 * (c 1 : ℂ), 0, 0],
      ![0, 0, 0, 2 * (c 1 : ℂ) - 3, -(c 2 : ℂ)],
      ![0, 0, 0, -1, -(3 * (c 1 : ℂ) + 1)]]
    let MTrue : Matrix (Fin 5) (Fin 5) ℂ := Matrix.of ![
      ![0, 2, 2 * (c 1 : ℂ), 0, 0],
      ![0, 3 * (c 1 : ℂ) + 1, -1, 0, 0],
      ![0, (c 2 : ℂ), 3 - 2 * (c 1 : ℂ), 0, 0],
      ![0, 0, 0, 2 * (c 1 : ℂ) - 3, -(c 2 : ℂ)],
      ![0, 0, 0, 1, -(3 * (c 1 : ℂ) + 1)]]
    ¬ IsPdSymmetric (prePaper • MPaper.mulVec u) ∧
      prePaper • MPaper.mulVec u ≠ vVec ∧
      prePaper • MTrue.mulVec u = (Real.sqrt 2 : ℂ) • vVec ∧
      (Real.sqrt 2 : ℂ) • vVec ≠ vVec := by
  dsimp only
  have hpre_ne : (2 * (c 1 : ℂ) * (s 2 : ℂ) * (Real.sqrt (2 * eigval 3) : ℂ))⁻¹ ≠ 0 := by
    refine inv_ne_zero ?_
    exact_mod_cast (mul_pos (mul_pos (mul_pos two_pos c_one_pos) s_two_pos)
      (Real.sqrt_pos.mpr (mul_pos two_pos eigval_three_pos))).ne'
  have hnot_sym : ¬ IsPdSymmetric
      (((2 * c 1 * s 2 * Real.sqrt (2 * eigval 3) : ℂ)⁻¹) •
        (Matrix.of ![
          ![0, 2, 2 * (c 1 : ℂ), 0, 0],
          ![0, 3 * (c 1 : ℂ) + 1, -1, 0, 0],
          ![0, (c 2 : ℂ), 3 - 2 * (c 1 : ℂ), 0, 0],
          ![0, 0, 0, 2 * (c 1 : ℂ) - 3, -(c 2 : ℂ)],
          ![0, 0, 0, -1, -(3 * (c 1 : ℂ) + 1)]]).mulVec
            ![0, (1 - s 2 : ℂ), (c 1 : ℂ), -(c 1 : ℂ), (s 2 - 1 : ℂ)]) := by
    intro hsym
    obtain ⟨_, h41⟩ := (isPdSymmetric_iff _).mp hsym
    simp only [Pi.smul_apply, smul_eq_mul] at h41
    have h41' := mul_left_cancel₀ hpre_ne h41
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons] at h41'
    have hc1_zero : 2 * (c 1 : ℂ) = 0 := by linear_combination h41'
    have hc1R : 2 * c 1 = 0 := by exact_mod_cast hc1_zero
    linarith [c_one_pos]
  refine ⟨hnot_sym, fun hv ↦ hnot_sym (hv ▸ isPdSymmetric_vVec), ?_, ?_⟩
  · have h1 : (s 2 : ℂ) • (X₅ + ((s 2 : ℂ)⁻¹) • ℬ_anti) =
        Matrix.of ![
          ![0, 2, 2 * (c 1 : ℂ), 0, 0],
          ![0, 3 * (c 1 : ℂ) + 1, -1, 0, 0],
          ![0, (c 2 : ℂ), 3 - 2 * (c 1 : ℂ), 0, 0],
          ![0, 0, 0, 2 * (c 1 : ℂ) - 3, -(c 2 : ℂ)],
          ![0, 0, 0, 1, -(3 * (c 1 : ℂ) + 1)]
        ] := by
      have hs2ne : (s 2 : ℂ) ≠ 0 := by exact_mod_cast s_two_pos.ne'
      have hd1 : (s 2 : ℂ) * (s 1 : ℂ) + (c 1 : ℂ) = 3 * (c 1 : ℂ) + 1 := by
        exact_mod_cast (by
          linear_combination s_one_mul_s_two_eq_c_sub - c_one_add_c_two :
            s 2 * s 1 + c 1 = 3 * c 1 + 1)
      have hd2 : (s 2 : ℂ) ^ 2 + (c 1 : ℂ) ^ 2 = 3 - 2 * (c 1 : ℂ) := by
        exact_mod_cast
          (by linear_combination s_two_sq + c_one_sq : s 2 ^ 2 + c 1 ^ 2 = 3 - 2 * c 1)
      rw [smul_add, smul_smul, mul_inv_cancel₀ hs2ne, one_smul]
      ext k l
      fin_cases k <;> fin_cases l <;>
        (simp only [Matrix.add_apply, Matrix.smul_apply, X₅_apply, Matrix.of_apply, smul_eq_mul,
           Fin.zero_eta, Fin.val_zero, s_zero];
         rw [ℬ_anti_def];
         norm_num;
         first
         | done
         | (try rw [s_three_eq_neg_s_two];
            try rw [s_four_eq_neg_s_one];
            push_cast;
            first
            | linear_combination hd1
            | linear_combination -hd1
            | linear_combination hd2
            | linear_combination -hd2))
    rw [← h1, Matrix.smul_mulVec]
    have h2 : A₅ᵀ.mulVec f₃ =
        (((Real.sqrt 2 : ℂ)⁻¹) * ((2 * Real.sqrt (s 2 * (s 2 - 1)) : ℂ)⁻¹)) •
          (X₅ + ((s 2 : ℂ)⁻¹) • ℬ_anti).mulVec
            ![0, (1 - s 2 : ℂ), (c 1 : ℂ), -(c 1 : ℂ), (s 2 - 1 : ℂ)] := by
      rw [A₅_transpose_mulVec_of_isPdAntisymmetric_of_Φ₅_neg_I isPdAntisymmetric_f₃ Φ₅_mulVec_f₃,
        f₃_def, Matrix.mulVec_smul, smul_smul]
    rw [A₅_transpose_mulVec_f₃] at h2
    have hrelC : 2 * (Real.sqrt (s 2 * (s 2 - 1)) : ℂ) =
        2 * (Real.sqrt 2 : ℂ) * (c 1 : ℂ) * (Real.sqrt (eigval 3) : ℂ) := by
      exact_mod_cast two_mul_sqrt_s_two_mul_s_two_sub_one
    have hsq2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      exact_mod_cast Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 2)
    have hrt : (Real.sqrt (2 * eigval 3) : ℂ) =
        (Real.sqrt 2 : ℂ) * (Real.sqrt (eigval 3) : ℂ) := by
      exact_mod_cast Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2) (eigval 3)
    rw [smul_smul]
    have hsc :
        ((2 * (c 1 : ℂ) * (s 2 : ℂ) * (Real.sqrt (2 * eigval 3) : ℂ))⁻¹) * (s 2 : ℂ) =
          (Real.sqrt 2 : ℂ) *
            (((Real.sqrt 2 : ℂ)⁻¹) * ((2 * Real.sqrt (s 2 * (s 2 - 1)) : ℂ)⁻¹)) := by
      have hpos : 0 < s 2 * (s 2 - 1) := mul_pos s_two_pos (sub_pos.mpr one_lt_s_two)
      have hden1 : 2 * (c 1 : ℂ) * (s 2 : ℂ) * (Real.sqrt (2 * eigval 3) : ℂ) ≠ 0 := by
        exact_mod_cast (mul_pos (mul_pos (mul_pos two_pos c_one_pos) s_two_pos)
          (Real.sqrt_pos.mpr (mul_pos two_pos eigval_three_pos))).ne'
      have hden2 : (Real.sqrt 2 : ℂ) * (2 * Real.sqrt (s 2 * (s 2 - 1)) : ℂ) ≠ 0 := by
        exact_mod_cast (mul_pos (Real.sqrt_pos.mpr two_pos)
          (mul_pos two_pos (Real.sqrt_pos.mpr hpos))).ne'
      have hinv1 : (2 * (c 1 : ℂ) * (s 2 : ℂ) * (Real.sqrt (2 * eigval 3) : ℂ)) *
          (2 * (c 1 : ℂ) * (s 2 : ℂ) * (Real.sqrt (2 * eigval 3) : ℂ))⁻¹ = 1 :=
        mul_inv_cancel₀ hden1
      have hinv2 : ((Real.sqrt 2 : ℂ) * (2 * Real.sqrt (s 2 * (s 2 - 1)) : ℂ)) *
          ((Real.sqrt 2 : ℂ) * (2 * Real.sqrt (s 2 * (s 2 - 1)) : ℂ))⁻¹ = 1 :=
        mul_inv_cancel₀ hden2
      refine mul_left_cancel₀ (mul_ne_zero hden1 hden2) ?_
      calc
        (2 * (c 1 : ℂ) * (s 2 : ℂ) * (Real.sqrt (2 * eigval 3) : ℂ) *
            ((Real.sqrt 2 : ℂ) * (2 * Real.sqrt (s 2 * (s 2 - 1)) : ℂ))) *
            (((2 * (c 1 : ℂ) * (s 2 : ℂ) * (Real.sqrt (2 * eigval 3) : ℂ))⁻¹) * (s 2 : ℂ))
            = ((2 * (c 1 : ℂ) * (s 2 : ℂ) * (Real.sqrt (2 * eigval 3) : ℂ)) *
                (2 * (c 1 : ℂ) * (s 2 : ℂ) * (Real.sqrt (2 * eigval 3) : ℂ))⁻¹) *
                ((s 2 : ℂ) * ((Real.sqrt 2 : ℂ) * (2 * Real.sqrt (s 2 * (s 2 - 1)) : ℂ))) := by
                ring
        _ = 1 * ((s 2 : ℂ) *
              ((Real.sqrt 2 : ℂ) * (2 * (Real.sqrt 2 : ℂ) * (c 1 : ℂ) *
                (Real.sqrt (eigval 3) : ℂ)))) := by rw [hinv1, hrelC]
        _ = ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) *
              (2 * (c 1 : ℂ) * (s 2 : ℂ) * (Real.sqrt (eigval 3) : ℂ)) := by
              linear_combination
        _ = 2 * (2 * (c 1 : ℂ) * (s 2 : ℂ) * (Real.sqrt (eigval 3) : ℂ)) := by rw [hsq2]
        _ = 1 * ((Real.sqrt 2 : ℂ) *
              (2 * (c 1 : ℂ) * (s 2 : ℂ) * ((Real.sqrt 2 : ℂ) * (Real.sqrt (eigval 3) : ℂ)))) := by
              linear_combination 2 * (c 1 : ℂ) * (s 2 : ℂ) * (Real.sqrt (eigval 3) : ℂ) * hsq2.symm
        _ = (((Real.sqrt 2 : ℂ) * (2 * Real.sqrt (s 2 * (s 2 - 1)) : ℂ)) *
              ((Real.sqrt 2 : ℂ) * (2 * Real.sqrt (s 2 * (s 2 - 1)) : ℂ))⁻¹) *
              ((Real.sqrt 2 : ℂ) *
                (2 * (c 1 : ℂ) * (s 2 : ℂ) * (Real.sqrt (2 * eigval 3) : ℂ))) := by
              rw [hinv2, ← hrt]
        _ = (2 * (c 1 : ℂ) * (s 2 : ℂ) * (Real.sqrt (2 * eigval 3) : ℂ) *
              ((Real.sqrt 2 : ℂ) * (2 * Real.sqrt (s 2 * (s 2 - 1)) : ℂ))) *
              ((Real.sqrt 2 : ℂ) *
                (((Real.sqrt 2 : ℂ)⁻¹) * ((2 * Real.sqrt (s 2 * (s 2 - 1)) : ℂ)⁻¹))) := by
              rw [mul_inv]; ring
    rw [hsc, ← smul_smul, ← h2]
  · intro hv
    rw [vVec_eq_sqrt_eigval_four_smul_f₄, smul_smul] at hv
    have hdot : star f₄ ⬝ᵥ (((Real.sqrt 2 : ℂ) * (Real.sqrt (eigval 4) : ℂ)) • f₄) =
        star f₄ ⬝ᵥ ((Real.sqrt (eigval 4) : ℂ) • f₄) := congrArg (star f₄ ⬝ᵥ ·) hv
    simp only [dotProduct_smul, inner_f₄_f₄, smul_eq_mul, mul_one] at hdot
    have hreal : Real.sqrt 2 * Real.sqrt (eigval 4) = Real.sqrt (eigval 4) := by
      exact_mod_cast hdot
    have he4 : 0 < Real.sqrt (eigval 4) := Real.sqrt_pos.mpr eigval_four_pos
    have hrt2 : Real.sqrt 2 = 1 := mul_right_cancel₀ he4.ne' (by linarith)
    have hsq2 : (Real.sqrt 2) ^ 2 = 1 ^ 2 := by rw [hrt2]
    rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)] at hsq2
    norm_num at hsq2

/-- Counterexample to the intermediate scalar prefactor in Eqs. `(\ref{A5g2})` and `(\ref{lambda4})`
of `arXiv:2501.00148v1`: $2^{-1/2}(7 - c_1 - c_1 s_2) = \sqrt{2}\,\lambda_4 \ne \lambda_4$. -/
theorem errata_A5_v_prefactor :
    ((Real.sqrt 2 : ℝ)⁻¹) * (7 - c 1 - c 1 * s 2) = Real.sqrt 2 * eigval 4 ∧
      ((Real.sqrt 2 : ℝ)⁻¹) * (7 - c 1 - c 1 * s 2) ≠ eigval 4 := by
  have heq : ((Real.sqrt 2 : ℝ)⁻¹) * (7 - c 1 - c 1 * s 2) = Real.sqrt 2 * eigval 4 := by
    rw [eigval_four]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 2)
    have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2)).ne'
    field_simp [hne]
    rw [sq, hsq]
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  intro h
  have hrt2 : Real.sqrt 2 = 1 := mul_right_cancel₀ eigval_four_pos.ne' (by linarith)
  have hsq2 : (Real.sqrt 2) ^ 2 = 1 ^ 2 := by rw [hrt2]
  rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)] at hsq2
  norm_num at hsq2

end Papers.arxiv_2501_00148
