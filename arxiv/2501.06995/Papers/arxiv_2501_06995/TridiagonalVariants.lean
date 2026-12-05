module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyajit Sahoo, Narayan Behera,
   "Generalized numerical radius inequalities for certain operator matrices",
   arXiv:2501.06995 (v1), https://arxiv.org/abs/2501.06995. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_06995.Tridiagonal

import Mathlib.Analysis.Complex.Trigonometric

/-!
# `q`-Numerical Radius Inequalities for Phase-Twisted and Anti-Tridiagonal Operator Matrices

This module formalizes Sections 3.5–3.6 (lines 420–560) of Satyajit Sahoo and Narayan Behera,
*Generalized numerical radius inequalities for certain operator matrices* (`arXiv:2501.06995v1`),
under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2501.06995».qNumericalRadius_tridiagOp_rootOfI_bounds`,
  `Papers.«arxiv-2501.06995».numericalRadius_tridiagOp_rootOfI_eq_sup'`,
  `Papers.«arxiv-2501.06995».qNumericalRadius_tridiagOp_rootsOfUnity_bounds`,
  `Papers.«arxiv-2501.06995».numericalRadius_tridiagOp_rootsOfUnity_eq_sup'`: Theorems 3.6
  (`\label{tridiagonalmatrix1}`) and 3.7 (`\label{tridiagonalmatrix2}`) and their classical
  `q = 1` equality remarks (line 558).
- `Papers.«arxiv-2501.06995».erratum_theorem_3_6_counterexample`: counterexample showing that
  Theorem 3.6 requires subdiagonal `i S = α^n S` rather than `S`.
- `Papers.«arxiv-2501.06995».revPermMatrix`,
  `Papers.«arxiv-2501.06995».revPermMatrix_mul_self`,
  `Papers.«arxiv-2501.06995».revPermMatrix_mem_unitary`,
  `Papers.«arxiv-2501.06995».antiTridiagOp_eq_symTridiagOp_comp_revPermMatrix`,
  `Papers.«arxiv-2501.06995».sineTransformMatrix_mul_revPermMatrix`,
  `Papers.«arxiv-2501.06995».antiTridiagOp_unitary_conj`,
  `Papers.«arxiv-2501.06995».qNumericalRadius_antiTridiagOp_signed_bounds`,
  `Papers.«arxiv-2501.06995».qNumericalRadius_antiTridiagOp_bounds`,
  `Papers.«arxiv-2501.06995».numericalRadius_antiTridiagOp_eq_sup'`: Theorem 3.8
  (`\label{antitridiagonalmatrix}`) and its classical `q = 1` equality remark.
- `Papers.«arxiv-2501.06995».qNumericalRadius_antiTridiagOp_zero_left_bounds`,
  `Papers.«arxiv-2501.06995».qNumericalRadius_antiTridiagOp_zero_right_bounds`,
  `Papers.«arxiv-2501.06995».qNumericalRadius_antiTridiagOp_self_bounds`,
  `Papers.«arxiv-2501.06995».qNumericalRadius_antiTridiagOp_I_smul_bounds`,
  `Papers.«arxiv-2501.06995».erratum_remark_3_8_ii_counterexample`: Remarks (i)–(iv) after
  Theorem 3.8 (lines 532–553) and the counterexample for Remark (ii).

## Source correspondence

- `main.tex`, Section 3 (lines 420–560): Theorem 3.6
  (`\label{tridiagonalmatrix1}`), Theorem 3.7 (`\label{tridiagonalmatrix2}`), Theorem 3.8
  (`\label{antitridiagonalmatrix}`), and subsequent remarks.

## Formalization notes

1. **Theorem 3.2 (lines 420–459)**: Conjugating by
   $U = \mathrm{diag}(1, \alpha, \dots, \alpha^{n-1})$ with $\alpha = e^{\pi i/(2n)}$ turns a
   subdiagonal entry $B$ into $\bar{\alpha} B = \alpha^{-1} B$; obtaining $\alpha^{n-1} S$ requires
   $B = \alpha^n S = i S$ rather than $B = S$ (see `erratum_theorem_3_6_counterexample`).
2. **Remark 3.6(ii) after Theorem 3.4 (lines 541–544)**: When $S = 0$, the bounds involve $w_q(T)$
   rather than $w_q(S) = 0$ (see `erratum_remark_3_8_ii_counterexample`).
-/

public section

open scoped InnerProductSpace ComplexConjugate Matrix

namespace Papers.arxiv_2501_06995

/-! ### Section 3.5: Phase-Twisted Tridiagonal Operator Matrices (Theorems 3.6 & 3.7) -/

section Theorems3_6And3_7

private lemma diagPhase_mem_unitary (n : ℕ) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    Matrix.diagonal (fun j : Fin n ↦ ζ ^ j.1) ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Unitary.mem_iff]
  have hsz : star ζ * ζ = 1 := by
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, hζ, one_pow, Complex.ofReal_one]
  have hzs : ζ * star ζ = 1 := by rw [mul_comm]; exact hsz
  have hstar_diag : (Matrix.diagonal (fun j : Fin n ↦ ζ ^ j.1))ᴴ =
      Matrix.diagonal (fun j : Fin n ↦ (star ζ) ^ j.1) := by
    ext i j
    rw [Matrix.conjTranspose_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  refine ⟨?_, ?_⟩
  · change (Matrix.diagonal (fun j : Fin n ↦ ζ ^ j.1))ᴴ *
        Matrix.diagonal (fun j : Fin n ↦ ζ ^ j.1) = 1
    rw [hstar_diag, Matrix.diagonal_mul_diagonal]
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with hij
    · subst hij; rw [← mul_pow, hsz, one_pow]
    · rfl
  · change Matrix.diagonal (fun j : Fin n ↦ ζ ^ j.1) *
        (Matrix.diagonal (fun j : Fin n ↦ ζ ^ j.1))ᴴ = 1
    rw [hstar_diag, Matrix.diagonal_mul_diagonal]
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with hij
    · subst hij; rw [← mul_pow, hzs, one_pow]
    · rfl

private lemma diagPhase_conj_tridiagOp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (n : ℕ) {ζ : ℂ} (hζ : ‖ζ‖ = 1)
    (T A B : H →L[ℂ] H) :
    let U : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun j : Fin n ↦ ζ ^ j.1
    star (scalarOpMatrix U) ∘L tridiagOp n T A B ∘L scalarOpMatrix U =
      tridiagOp n T (ζ • A) (star ζ • B) := by
  intro U
  have hsz : star ζ * ζ = 1 := by
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, hζ, one_pow, Complex.ofReal_one]
  have hzs : ζ * star ζ = 1 := by rw [mul_comm]; exact hsz
  rw [star_scalarOpMatrix, ← ContinuousLinearMap.comp_assoc, tridiagOp_def, tridiagOp_def,
    scalarOpMatrix_comp_opMatrix, opMatrix_comp_scalarOpMatrix]
  refine opMatrix_inj.mpr (funext fun i ↦ funext fun k ↦ ?_)
  rw [Finset.sum_eq_single k, Finset.sum_eq_single i]
  · simp only [U, Matrix.diagonal_apply, ↓reduceIte, Matrix.conjTranspose_apply, star_pow,
      smul_smul]
    by_cases hik : i = k
    · subst hik
      simp only [↓reduceIte]
      rw [← mul_pow, hzs, one_pow, one_smul]
    · by_cases hsup : i.1 + 1 = k.1
      · have hk_pow : ζ ^ k.1 = ζ * ζ ^ i.1 := by rw [← hsup, pow_succ']
        rw [hk_pow, mul_assoc ζ, ← mul_pow, hzs, one_pow, mul_one]
        simp [hik, hsup]
      · by_cases hsub : k.1 + 1 = i.1
        · have hi_pow : (star ζ) ^ i.1 = star ζ * (star ζ) ^ k.1 := by rw [← hsub, pow_succ']
          rw [hi_pow, mul_comm (star ζ), ← mul_assoc, ← mul_pow, hzs, one_pow, one_mul]
          simp [hik, hsup, hsub]
        · simp [hik, hsup, hsub]
  · intro j _ hji; simp [U, Matrix.conjTranspose_apply, hji]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))
  · intro j _ hjk; simp [U, Matrix.diagonal_apply, hjk]
  · intro hk; exact False.elim (hk (Finset.mem_univ k))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **Theorem 3.6** (`\label{tridiagonalmatrix1}`, repaired subdiagonal `i S = α^n S`):
for `α = exp(π i / (2n))` and `1 ≤ n`, conjugating `tridiagOp n T ((α ^ ((n : ℤ) - 2)) • S)
(Complex.I • S)` by `diag(1, α, ..., α^{n-1})` yields `symTridiagOp n T ((α ^ (n - 1)) • S)`,
establishing the two-sided `q`-numerical radius bounds for `q ∈ (0, 1]`. -/
theorem qNumericalRadius_tridiagOp_rootOfI_bounds {n : ℕ} (hn : 1 ≤ n) [CompleteSpace H]
    (hH : 1 < Module.rank ℂ H) {q : ℝ} (hq : q ∈ Set.Ioc 0 1) (T S : H →L[ℂ] H) :
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
    let α : ℂ := Complex.exp ((Real.pi : ℂ) * Complex.I / (2 * (n : ℂ)))
    Finset.univ.sup' Finset.univ_nonempty (fun k : Fin n ↦
        qNumericalRadius (q : ℂ)
          (T + ((2 * (α ^ (n - 1)) *
            Real.cos (((k.1 + 1 : ℝ) * Real.pi) / (n + 1 : ℝ))) • S))) ≤
      qNumericalRadius (q : ℂ)
        (tridiagOp n T ((α ^ ((n : ℤ) - 2)) • S) (Complex.I • S)) ∧
    qNumericalRadius (q : ℂ)
        (tridiagOp n T ((α ^ ((n : ℤ) - 2)) • S) (Complex.I • S)) ≤
      ((q + 2 * Real.sqrt (1 - q ^ 2)) / q) *
        Finset.univ.sup' Finset.univ_nonempty (fun k : Fin n ↦
          qNumericalRadius (q : ℂ)
            (T + ((2 * (α ^ (n - 1)) *
              Real.cos (((k.1 + 1 : ℝ) * Real.pi) / (n + 1 : ℝ))) • S))) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  dsimp only
  set α : ℂ := Complex.exp ((Real.pi : ℂ) * Complex.I / (2 * (n : ℂ)))
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hα_norm : ‖α‖ = 1 := by
    have hα_eq : α = Complex.exp (((Real.pi / (2 * (n : ℝ)) : ℝ) : ℂ) * Complex.I) := by
      dsimp [α]; congr 1; push_cast; ring
    rw [hα_eq]; exact Complex.norm_exp_ofReal_mul_I _
  have hα_ne : α ≠ 0 := norm_ne_zero_iff.mp (by rw [hα_norm]; norm_num)
  have hα_pow_n : α ^ n = Complex.I := by
    dsimp [α]; rw [← Complex.exp_nat_mul]
    have harg : (n : ℂ) * ((Real.pi : ℂ) * Complex.I / (2 * (n : ℂ))) =
        (Real.pi / 2 : ℝ) * Complex.I := by push_cast; field_simp [hn_ne]
    rw [harg, Complex.exp_ofReal_mul_I]
    simp
  have hsup_eq : α * (α ^ ((n : ℤ) - 2)) = α ^ (n - 1) := by
    have h1 : α * (α ^ ((n : ℤ) - 2)) = α ^ ((n : ℤ) - 1) := by
      rw [← zpow_one_add₀ hα_ne]; congr 1; omega
    have h2 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := Int.ofNat_sub hn
    rw [h1, ← h2, zpow_natCast]
  have hsub_eq : star α * Complex.I = α ^ (n - 1) := by
    have hsz : star α * α = 1 := by
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, hα_norm, one_pow,
        Complex.ofReal_one]
    have hdecomp : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
    rw [← hα_pow_n]
    conv_lhs => rw [hdecomp, pow_succ', ← mul_assoc, hsz, one_mul]
  have hU := scalarOpMatrix_mem_unitary (H := H) (diagPhase_mem_unitary n hα_norm)
  rw [← qNumericalRadius_unitary_conj hU (q : ℂ) _, diagPhase_conj_tridiagOp n hα_norm,
    smul_smul, smul_smul, hsup_eq, hsub_eq, ← symTridiagOp_def]
  have hthm := qNumericalRadius_symTridiagOp_bounds hn hH hq T ((α ^ (n - 1)) • S)
  have hsmul : ∀ k : Fin n,
      T + ((2 * Real.cos (((k.1 + 1 : ℝ) * Real.pi) / (n + 1 : ℝ)) : ℝ) : ℂ) •
          ((α ^ (n - 1)) • S) =
        T + (2 * (α ^ (n - 1)) * Real.cos (((k.1 + 1 : ℝ) * Real.pi) / (n + 1 : ℝ))) • S := by
    intro k; rw [smul_smul]; congr 2; push_cast; ring
  simp only [hsmul] at hthm
  exact hthm

/-- Classical `q = 1` equality in Theorem 3.6 (Remark at line 558). -/
theorem numericalRadius_tridiagOp_rootOfI_eq_sup' {n : ℕ} (hn : 1 ≤ n) [CompleteSpace H]
    (T S : H →L[ℂ] H) :
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
    let α : ℂ := Complex.exp ((Real.pi : ℂ) * Complex.I / (2 * (n : ℂ)))
    (tridiagOp n T ((α ^ ((n : ℤ) - 2)) • S) (Complex.I • S)).numericalRadius =
      Finset.univ.sup' Finset.univ_nonempty (fun k : Fin n ↦
        (T + ((2 * (α ^ (n - 1)) *
          Real.cos (((k.1 + 1 : ℝ) * Real.pi) / (n + 1 : ℝ))) • S)).numericalRadius) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  dsimp only
  set α : ℂ := Complex.exp ((Real.pi : ℂ) * Complex.I / (2 * (n : ℂ)))
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hα_norm : ‖α‖ = 1 := by
    have hα_eq : α = Complex.exp (((Real.pi / (2 * (n : ℝ)) : ℝ) : ℂ) * Complex.I) := by
      dsimp [α]; congr 1; push_cast; ring
    rw [hα_eq]; exact Complex.norm_exp_ofReal_mul_I _
  have hα_ne : α ≠ 0 := norm_ne_zero_iff.mp (by rw [hα_norm]; norm_num)
  have hα_pow_n : α ^ n = Complex.I := by
    dsimp [α]; rw [← Complex.exp_nat_mul]
    have harg : (n : ℂ) * ((Real.pi : ℂ) * Complex.I / (2 * (n : ℂ))) =
        (Real.pi / 2 : ℝ) * Complex.I := by push_cast; field_simp [hn_ne]
    rw [harg, Complex.exp_ofReal_mul_I]
    simp
  have hsup_eq : α * (α ^ ((n : ℤ) - 2)) = α ^ (n - 1) := by
    have h1 : α * (α ^ ((n : ℤ) - 2)) = α ^ ((n : ℤ) - 1) := by
      rw [← zpow_one_add₀ hα_ne]; congr 1; omega
    have h2 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := Int.ofNat_sub hn
    rw [h1, ← h2, zpow_natCast]
  have hsub_eq : star α * Complex.I = α ^ (n - 1) := by
    have hsz : star α * α = 1 := by
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, hα_norm, one_pow,
        Complex.ofReal_one]
    have hdecomp : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
    rw [← hα_pow_n]
    conv_lhs => rw [hdecomp, pow_succ', ← mul_assoc, hsz, one_mul]
  have hU := scalarOpMatrix_mem_unitary (H := H) (diagPhase_mem_unitary n hα_norm)
  rw [← qNumericalRadius_one, ← qNumericalRadius_unitary_conj hU 1 _,
    diagPhase_conj_tridiagOp n hα_norm, smul_smul, smul_smul, hsup_eq, hsub_eq,
    ← symTridiagOp_def, qNumericalRadius_one, numericalRadius_symTridiagOp_eq_sup' hn]
  refine Finset.sup'_congr Finset.univ_nonempty rfl fun k _ ↦ ?_
  congr 1; rw [smul_smul]; congr 2; push_cast; ring

/-- **Erratum #1 counterexample** to Theorem 3.6 (`\label{tridiagonalmatrix1}`, lines 420–459):
with subdiagonal `S` (as printed) rather than `i S`, at `n = 2`, `H = EuclideanSpace ℂ (Fin 2)`,
`T = 1`, `S = 1`, and `q = 1`, we have `w_1(tridiagOp 2 1 (α^0 • 1) 1) = 2`, whereas
`max_{k ∈ {1, 2}} w_1(1 + 2 α cos(kπ/3) • 1) = √(2 + √2) < 2`. -/
theorem erratum_theorem_3_6_counterexample :
    let H := EuclideanSpace ℂ (Fin 2)
    let α : ℂ := Complex.exp ((Real.pi : ℂ) * Complex.I / (2 * (2 : ℂ)))
    qNumericalRadius 1
        (tridiagOp 2 (1 : H →L[ℂ] H) ((α ^ ((2 : ℤ) - 2)) • 1) 1) = 2 ∧
      Finset.univ.sup' Finset.univ_nonempty (fun k : Fin 2 ↦
        qNumericalRadius 1
          ((1 : H →L[ℂ] H) + ((2 * (α ^ (2 - 1)) *
            Real.cos (((k.1 + 1 : ℝ) * Real.pi) / (2 + 1 : ℝ))) • 1))) <
        qNumericalRadius 1
          (tridiagOp 2 (1 : H →L[ℂ] H) ((α ^ ((2 : ℤ) - 2)) • 1) 1) := by
  intro H α
  have hH : 1 < Module.rank ℂ H := one_lt_rank_euclideanSpace_of_two_le le_rfl
  have hlhs : qNumericalRadius 1
      (tridiagOp 2 (1 : H →L[ℂ] H) ((α ^ ((2 : ℤ) - 2)) • 1) 1) = 2 := by
    have hop : tridiagOp 2 (1 : H →L[ℂ] H) ((α ^ ((2 : ℤ) - 2)) • 1) 1 =
        symTridiagOp 2 (1 : H →L[ℂ] H) 1 := by simp [symTridiagOp_def]
    have hblock :
        (ContinuousLinearMap.blockOp (1 : H →L[ℂ] H) (1 : H →L[ℂ] H) 1 1).numericalRadius = 2 := by
      rw [numericalRadius_blockOp_symm_eq, sub_self, ContinuousLinearMap.numericalRadius_zero,
        ← qNumericalRadius_one,
        show (1 : H →L[ℂ] H) + 1 = (2 : ℂ) • (1 : H →L[ℂ] H) by module,
        qNumericalRadius_smul_one hH (q := 1) (by norm_num)]
      norm_num
    rw [hop, qNumericalRadius_one, ← qNumericalRadius_one,
      ← qNumericalRadius_linearIsometryEquiv_conj 1 (piLpFinTwoEquiv H) (symTridiagOp 2 1 1),
      piLpFinTwoEquiv_conj_symTridiagOp, qNumericalRadius_one]
    exact hblock
  have hα_val : α = ((Real.sqrt 2 / 2 : ℝ) : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I := by
    have harg : (Real.pi : ℂ) * Complex.I / (2 * (2 : ℂ)) =
        ((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    dsimp [α]; rw [harg, Complex.exp_ofReal_mul_I, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hsqrt2_lt : Real.sqrt 2 < 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hnorm_plus : ‖(1 : ℂ) + α‖ < 2 := by
    have hsq : ‖(1 : ℂ) + α‖ ^ 2 < 2 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hα_val]
      simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
        Complex.one_im, Complex.mul_im, zero_add]
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    nlinarith [norm_nonneg ((1 : ℂ) + α)]
  have hnorm_minus : ‖(1 : ℂ) - α‖ < 2 := by
    have hsq : ‖(1 : ℂ) - α‖ ^ 2 < 2 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hα_val]
      simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
        sub_self, add_zero, Complex.sub_im, Complex.one_im, Complex.add_im, Complex.mul_im,
        zero_add]
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    nlinarith [norm_nonneg ((1 : ℂ) - α)]
  refine ⟨hlhs, ?_⟩
  rw [hlhs, Finset.sup'_lt_iff]
  intro k _
  fin_cases k
  · have hk0 : (1 : H →L[ℂ] H) + ((2 * (α ^ (2 - 1)) *
        Real.cos (((0 + 1 : ℝ) * Real.pi) / (2 + 1 : ℝ))) • (1 : H →L[ℂ] H)) =
        ((1 : ℂ) + α) • (1 : H →L[ℂ] H) := by
      have hcos : (Real.cos (((0 + 1 : ℝ) * Real.pi) / (2 + 1 : ℝ)) : ℂ) = 1 / 2 := by
        rw [show ((0 + 1 : ℝ) * Real.pi) / (2 + 1 : ℝ) = Real.pi / 3 by ring,
          Real.cos_pi_div_three]; push_cast; ring
      simp only [Nat.reduceSub, pow_one, hcos]
      rw [show (2 : ℂ) * α * (1 / 2) = α by ring]; module
    simp only [Nat.cast_zero, hk0, qNumericalRadius_smul_one hH (q := 1) (by norm_num),
      norm_one, mul_one]
    exact hnorm_plus
  · have hk1 : (1 : H →L[ℂ] H) + ((2 * (α ^ (2 - 1)) *
        Real.cos (((1 + 1 : ℝ) * Real.pi) / (2 + 1 : ℝ))) • (1 : H →L[ℂ] H)) =
        ((1 : ℂ) - α) • (1 : H →L[ℂ] H) := by
      have hcos : (Real.cos (((1 + 1 : ℝ) * Real.pi) / (2 + 1 : ℝ)) : ℂ) = -(1 / 2) := by
        rw [show ((1 + 1 : ℝ) * Real.pi) / (2 + 1 : ℝ) = Real.pi - Real.pi / 3 by ring,
          Real.cos_pi_sub, Real.cos_pi_div_three]; push_cast; ring
      simp only [Nat.reduceSub, pow_one, hcos]
      rw [show (2 : ℂ) * α * (-(1 / 2)) = -α by ring]; module
    simp only [Nat.cast_one, hk1, qNumericalRadius_smul_one hH (q := 1) (by norm_num),
      norm_one, mul_one]
    exact hnorm_minus

/-- **Theorem 3.7** (`\label{tridiagonalmatrix2}`): for `ω = exp(2π i / n)` and `1 ≤ n`,
conjugating `tridiagOp n T ((ω ^ (n - 1)) • S) (ω • S)` by `diag(1, ω, ..., ω^{n-1})` yields
`symTridiagOp n T S`, establishing the two-sided `q`-numerical radius bounds for `q ∈ (0, 1]`. -/
theorem qNumericalRadius_tridiagOp_rootsOfUnity_bounds {n : ℕ} (hn : 1 ≤ n) [CompleteSpace H]
    (hH : 1 < Module.rank ℂ H) {q : ℝ} (hq : q ∈ Set.Ioc 0 1) (T S : H →L[ℂ] H) :
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
    let ω : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (n : ℂ))
    Finset.univ.sup' Finset.univ_nonempty (fun k : Fin n ↦
        qNumericalRadius (q : ℂ)
          (T + ((2 * Real.cos (((k.1 + 1 : ℝ) * Real.pi) / (n + 1 : ℝ)) : ℝ) : ℂ) • S)) ≤
      qNumericalRadius (q : ℂ)
        (tridiagOp n T ((ω ^ (n - 1)) • S) (ω • S)) ∧
    qNumericalRadius (q : ℂ)
        (tridiagOp n T ((ω ^ (n - 1)) • S) (ω • S)) ≤
      ((q + 2 * Real.sqrt (1 - q ^ 2)) / q) *
        Finset.univ.sup' Finset.univ_nonempty (fun k : Fin n ↦
          qNumericalRadius (q : ℂ)
            (T + ((2 * Real.cos (((k.1 + 1 : ℝ) * Real.pi) / (n + 1 : ℝ)) : ℝ) : ℂ) • S)) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  dsimp only
  set ω : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (n : ℂ))
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hω_norm : ‖ω‖ = 1 := by
    have hω_eq : ω = Complex.exp (((2 * Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I) := by
      dsimp [ω]; congr 1; push_cast; ring
    rw [hω_eq]; exact Complex.norm_exp_ofReal_mul_I _
  have hω_pow_n : ω ^ n = 1 := by
    dsimp [ω]; rw [← Complex.exp_nat_mul]
    have harg : (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / (n : ℂ)) =
        2 * Real.pi * Complex.I := by
      field_simp [hn_ne]
    rw [harg, Complex.exp_two_pi_mul_I]
  have hsup_eq : ω * ω ^ (n - 1) = 1 := by
    rw [← pow_succ', Nat.sub_add_cancel hn, hω_pow_n]
  have hsub_eq : star ω * ω = 1 := by
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, hω_norm, one_pow,
      Complex.ofReal_one]
  have hU := scalarOpMatrix_mem_unitary (H := H) (diagPhase_mem_unitary n hω_norm)
  rw [← qNumericalRadius_unitary_conj hU (q : ℂ) _, diagPhase_conj_tridiagOp n hω_norm,
    smul_smul, smul_smul, hsup_eq, hsub_eq, one_smul, ← symTridiagOp_def]
  exact qNumericalRadius_symTridiagOp_bounds hn hH hq T S

/-- Classical `q = 1` equality in Theorem 3.7 (Remark at line 558). -/
theorem numericalRadius_tridiagOp_rootsOfUnity_eq_sup' {n : ℕ} (hn : 1 ≤ n) [CompleteSpace H]
    (T S : H →L[ℂ] H) :
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
    let ω : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (n : ℂ))
    (tridiagOp n T ((ω ^ (n - 1)) • S) (ω • S)).numericalRadius =
      Finset.univ.sup' Finset.univ_nonempty (fun k : Fin n ↦
        ContinuousLinearMap.numericalRadius
          (T + ((2 * Real.cos (((k.1 + 1 : ℝ) * Real.pi) / (n + 1 : ℝ)) : ℝ) : ℂ) • S)) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  dsimp only
  set ω : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (n : ℂ))
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hω_norm : ‖ω‖ = 1 := by
    have hω_eq : ω = Complex.exp (((2 * Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I) := by
      dsimp [ω]; congr 1; push_cast; ring
    rw [hω_eq]; exact Complex.norm_exp_ofReal_mul_I _
  have hω_pow_n : ω ^ n = 1 := by
    dsimp [ω]; rw [← Complex.exp_nat_mul]
    have harg : (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / (n : ℂ)) =
        2 * Real.pi * Complex.I := by
      field_simp [hn_ne]
    rw [harg, Complex.exp_two_pi_mul_I]
  have hsup_eq : ω * ω ^ (n - 1) = 1 := by
    rw [← pow_succ', Nat.sub_add_cancel hn, hω_pow_n]
  have hsub_eq : star ω * ω = 1 := by
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, hω_norm, one_pow,
      Complex.ofReal_one]
  have hU := scalarOpMatrix_mem_unitary (H := H) (diagPhase_mem_unitary n hω_norm)
  rw [← qNumericalRadius_one, ← qNumericalRadius_unitary_conj hU 1 _,
    diagPhase_conj_tridiagOp n hω_norm, smul_smul, smul_smul, hsup_eq, hsub_eq, one_smul,
    ← symTridiagOp_def, qNumericalRadius_one, numericalRadius_symTridiagOp_eq_sup' hn]

end Theorems3_6And3_7

/-! ### Section 3.6: Anti-Tridiagonal Operator Matrices (Theorem 3.8), Remarks & Erratum #2b -/

section Theorem3_8

/-- The `n × n` reversal (exchange) permutation matrix with `(i, j)`-entry `1` if `i + j + 1 = n`
and `0` otherwise. -/
@[expose] def revPermMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j : Fin n ↦ if i.1 + j.1 + 1 = n then 1 else 0

theorem revPermMatrix_def (n : ℕ) :
    revPermMatrix n = Matrix.of fun i j : Fin n ↦ if i.1 + j.1 + 1 = n then 1 else 0 :=
  rfl

@[simp, grind =]
theorem revPermMatrix_apply (n : ℕ) (i j : Fin n) :
    revPermMatrix n i j = if i.1 + j.1 + 1 = n then 1 else 0 :=
  rfl

@[simp, grind =]
theorem revPermMatrix_transpose (n : ℕ) :
    (revPermMatrix n).transpose = revPermMatrix n := by
  ext i j
  simp only [Matrix.transpose_apply, revPermMatrix_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exfalso; apply h2; omega
  · exfalso; apply h1; omega
  · rfl

@[simp, grind =]
theorem revPermMatrix_conjTranspose (n : ℕ) :
    (revPermMatrix n)ᴴ = revPermMatrix n := by
  ext i j
  simp only [Matrix.conjTranspose_apply, revPermMatrix_apply]
  split_ifs with h1 h2 h2
  · simp
  · exfalso; apply h2; omega
  · exfalso; apply h1; omega
  · simp

/-- The `n × n` reversal permutation matrix is an involution (`J * J = 1`). -/
theorem revPermMatrix_mul_self (n : ℕ) :
    revPermMatrix n * revPermMatrix n = 1 := by
  ext i k
  rw [Matrix.mul_apply, Matrix.one_apply]
  let j₀ : Fin n := ⟨n - 1 - i.1, by omega⟩
  rw [Finset.sum_eq_single j₀]
  · have h1 : i.1 + j₀.1 + 1 = n := by dsimp [j₀]; omega
    simp only [revPermMatrix_apply, h1, ↓reduceIte, one_mul]
    by_cases hik : i = k
    · subst hik
      have h2 : j₀.1 + i.1 + 1 = n := by omega
      simp [h2]
    · have h2 : ¬ (j₀.1 + k.1 + 1 = n) := fun h ↦ hik (Fin.ext (by dsimp [j₀] at h; omega))
      simp [hik, h2]
  · intro j _ hne
    have h1 : ¬ (i.1 + j.1 + 1 = n) := fun h ↦ hne (Fin.ext (by dsimp [j₀]; omega))
    simp [revPermMatrix_apply, h1]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ j₀))

/-- The `n × n` reversal permutation matrix is unitary. -/
theorem revPermMatrix_mem_unitary (n : ℕ) :
    revPermMatrix n ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Unitary.mem_iff]
  refine ⟨?_, ?_⟩
  · simpa [Matrix.star_eq_conjTranspose, revPermMatrix_conjTranspose] using revPermMatrix_mul_self n
  · simpa [Matrix.star_eq_conjTranspose, revPermMatrix_conjTranspose] using revPermMatrix_mul_self n

/-- Factoring the `n × n` anti-tridiagonal operator matrix as
`symTridiagOp n T S ∘L scalarOpMatrix (revPermMatrix n)`. -/
theorem antiTridiagOp_eq_symTridiagOp_comp_revPermMatrix
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (n : ℕ) (T S : H →L[ℂ] H) :
    antiTridiagOp n T S = symTridiagOp n T S ∘L scalarOpMatrix (revPermMatrix n) := by
  rw [antiTridiagOp_def, symTridiagOp_def, tridiagOp_def, opMatrix_comp_scalarOpMatrix]
  refine opMatrix_inj.mpr (funext fun i ↦ funext fun k ↦ ?_)
  let j₀ : Fin n := ⟨n - 1 - k.1, by omega⟩
  rw [Finset.sum_eq_single j₀]
  · have hrev : j₀.1 + k.1 + 1 = n := by dsimp [j₀]; omega
    simp only [revPermMatrix_apply, hrev, ↓reduceIte, one_smul]
    by_cases hmain : i.1 + k.1 + 1 = n
    · have hij : i = j₀ := by ext; dsimp [j₀]; omega
      simp [hij, hrev]
    · have hij : i ≠ j₀ :=
        fun h ↦ hmain (by have := congrArg Fin.val h; dsimp [j₀] at this; omega)
      by_cases hadj : i.1 + k.1 + 2 = n ∨ i.1 + k.1 = n
      · simp only [hmain, ↓reduceIte, hadj, hij]
        rcases hadj with h1 | h2
        · have hsup : i.1 + 1 = j₀.1 := by dsimp [j₀]; omega
          simp [hsup]
        · have hsub : j₀.1 + 1 = i.1 := by dsimp [j₀]; omega
          have hsup : ¬ (i.1 + 1 = j₀.1) := by omega
          simp [hsup, hsub]
      · have hsup : ¬ (i.1 + 1 = j₀.1) := by dsimp [j₀]; omega
        have hsub : ¬ (j₀.1 + 1 = i.1) := by dsimp [j₀]; omega
        simp [hmain, hadj, hij, hsup, hsub]
  · intro j _ hne
    have hrev : ¬ (j.1 + k.1 + 1 = n) := fun h ↦ hne (Fin.ext (by dsimp [j₀]; omega))
    simp [revPermMatrix_apply, hrev]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ j₀))

/-- Right-multiplying `sineTransformMatrix n` by `revPermMatrix n` multiplies row `k` by
`(-1) ^ k`. -/
theorem sineTransformMatrix_mul_revPermMatrix (n : ℕ) :
    sineTransformMatrix n * revPermMatrix n =
      Matrix.diagonal (fun k : Fin n ↦ ((-1 : ℂ) ^ k.1)) * sineTransformMatrix n := by
  ext i k
  rw [Matrix.mul_apply, Matrix.diagonal_mul]
  let j₀ : Fin n := ⟨n - 1 - k.1, by omega⟩
  rw [Finset.sum_eq_single j₀]
  · have hrev : j₀.1 + k.1 + 1 = n := by dsimp [j₀]; omega
    simp only [revPermMatrix_apply, hrev, ↓reduceIte, mul_one, sineTransformMatrix_apply]
    have hreal :
        Real.sin (((i.1 + 1 : ℝ) * (j₀.1 + 1 : ℝ) * Real.pi) / (n + 1 : ℝ)) =
          (-1 : ℝ) ^ i.1 *
            Real.sin (((i.1 + 1 : ℝ) * (k.1 + 1 : ℝ) * Real.pi) / (n + 1 : ℝ)) := by
      have hj_real : (j₀.1 + 1 : ℝ) = (n + 1 : ℝ) - (k.1 + 1 : ℝ) := by
        have hk := k.2
        dsimp [j₀]
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
        ring
      have harg : ((i.1 + 1 : ℝ) * (j₀.1 + 1 : ℝ) * Real.pi) / (n + 1 : ℝ) =
          ((i.1 + 1 : ℕ) : ℝ) * Real.pi -
            ((i.1 + 1 : ℝ) * (k.1 + 1 : ℝ) * Real.pi) / (n + 1 : ℝ) := by
        have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
        rw [hj_real]; push_cast; field_simp [hn1]
      rw [harg, Real.sin_nat_mul_pi_sub, pow_succ]
      ring
    have hcomplex := congrArg (fun r : ℝ ↦ ((Real.sqrt (2 / (n + 1 : ℝ)) * r : ℝ) : ℂ)) hreal
    simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg,
      Complex.ofReal_one] at hcomplex
    simpa [mul_left_comm] using hcomplex
  · intro j _ hne
    have hrev : ¬ (j.1 + k.1 + 1 = n) := fun h ↦ hne (Fin.ext (by dsimp [j₀]; omega))
    simp [revPermMatrix_apply, hrev]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ j₀))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **Unitary diagonalization in Theorem 3.8**: conjugating the `n × n` anti-tridiagonal operator
matrix `antiTridiagOp n T S` by `scalarOpMatrix (sineTransformMatrix n)` yields
`blockDiagOp (fun k ↦ (-1)^k • (T + (2 * cos((k + 1)π / (n + 1))) • S))`. -/
theorem antiTridiagOp_unitary_conj [CompleteSpace H] (n : ℕ) (T S : H →L[ℂ] H) :
    scalarOpMatrix (sineTransformMatrix n) ∘L antiTridiagOp n T S ∘L
        star (scalarOpMatrix (sineTransformMatrix n)) =
      blockDiagOp (fun k : Fin n ↦
        ((-1 : ℂ) ^ k.1) •
          (T + ((2 * Real.cos (((k.1 + 1 : ℝ) * Real.pi) / (n + 1 : ℝ)) : ℝ) : ℂ) • S)) := by
  have hU_mem := scalarOpMatrix_mem_unitary (H := H) (sineTransformMatrix_mem_unitary n)
  have hU_inv : star (scalarOpMatrix (H := H) (sineTransformMatrix n)) ∘L
      scalarOpMatrix (sineTransformMatrix n) = 1 :=
    Unitary.coe_star_mul_self ⟨scalarOpMatrix (sineTransformMatrix n), hU_mem⟩
  have hfactor :
      scalarOpMatrix (H := H) (sineTransformMatrix n) ∘L antiTridiagOp n T S ∘L
          star (scalarOpMatrix (sineTransformMatrix n)) =
        (scalarOpMatrix (sineTransformMatrix n) ∘L symTridiagOp n T S ∘L
            star (scalarOpMatrix (sineTransformMatrix n))) ∘L
          (scalarOpMatrix (sineTransformMatrix n) ∘L scalarOpMatrix (revPermMatrix n) ∘L
            star (scalarOpMatrix (sineTransformMatrix n))) := by
    calc scalarOpMatrix (H := H) (sineTransformMatrix n) ∘L antiTridiagOp n T S ∘L
            star (scalarOpMatrix (sineTransformMatrix n))
        = ((scalarOpMatrix (sineTransformMatrix n) ∘L symTridiagOp n T S) ∘L 1) ∘L
            (scalarOpMatrix (revPermMatrix n) ∘L
              star (scalarOpMatrix (sineTransformMatrix n))) := by
          simp only [antiTridiagOp_eq_symTridiagOp_comp_revPermMatrix,
            ContinuousLinearMap.comp_assoc]
          rfl
      _ = ((scalarOpMatrix (sineTransformMatrix n) ∘L symTridiagOp n T S) ∘L
            (star (scalarOpMatrix (sineTransformMatrix n)) ∘L
              scalarOpMatrix (sineTransformMatrix n))) ∘L
            (scalarOpMatrix (revPermMatrix n) ∘L
              star (scalarOpMatrix (sineTransformMatrix n))) := by
          rw [hU_inv]
      _ = (scalarOpMatrix (sineTransformMatrix n) ∘L symTridiagOp n T S ∘L
            star (scalarOpMatrix (sineTransformMatrix n))) ∘L
          (scalarOpMatrix (sineTransformMatrix n) ∘L scalarOpMatrix (revPermMatrix n) ∘L
            star (scalarOpMatrix (sineTransformMatrix n))) := by
          simp only [ContinuousLinearMap.comp_assoc]
  have hJ :
      scalarOpMatrix (H := H) (sineTransformMatrix n) ∘L scalarOpMatrix (revPermMatrix n) ∘L
          star (scalarOpMatrix (sineTransformMatrix n)) =
        blockDiagOp (fun k : Fin n ↦ ((-1 : ℂ) ^ k.1) • (1 : H →L[ℂ] H)) := by
    rw [star_scalarOpMatrix, ← ContinuousLinearMap.comp_assoc, ← scalarOpMatrix_mul,
      ← scalarOpMatrix_mul, sineTransformMatrix_mul_revPermMatrix, Matrix.mul_assoc,
      sineTransformMatrix_conjTranspose, sineTransformMatrix_mul_self, Matrix.mul_one,
      scalarOpMatrix_diagonal]
  rw [hfactor, symTridiagOp_unitary_conj, hJ, blockDiagOp_comp]
  congr 1; funext k; ext v
  simp [smul_comm ((-1 : ℂ) ^ k.1)]

/-- **Theorem 3.8** (`\label{antitridiagonalmatrix}`, signed form): two-sided `q`-numerical
radius bounds for `antiTridiagOp n T S` with explicit `(-1)^k` alternating signs (`1 ≤ n`,
`1 < Module.rank ℂ H`, `q ∈ (0, 1]`). -/
theorem qNumericalRadius_antiTridiagOp_signed_bounds {n : ℕ} (hn : 1 ≤ n) [CompleteSpace H]
    (hH : 1 < Module.rank ℂ H) {q : ℝ} (hq : q ∈ Set.Ioc 0 1) (T S : H →L[ℂ] H) :
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
    Finset.univ.sup' Finset.univ_nonempty (fun k : Fin n ↦
        qNumericalRadius (q : ℂ)
          (((-1 : ℂ) ^ k.1) •
            (T + ((2 * Real.cos (((k.1 + 1 : ℝ) * Real.pi) / (n + 1 : ℝ)) : ℝ) : ℂ) • S))) ≤
      qNumericalRadius (q : ℂ) (antiTridiagOp n T S) ∧
    qNumericalRadius (q : ℂ) (antiTridiagOp n T S) ≤
      ((q + 2 * Real.sqrt (1 - q ^ 2)) / q) *
        Finset.univ.sup' Finset.univ_nonempty (fun k : Fin n ↦
          qNumericalRadius (q : ℂ)
            (((-1 : ℂ) ^ k.1) •
              (T + ((2 * Real.cos (((k.1 + 1 : ℝ) * Real.pi) / (n + 1 : ℝ)) : ℝ) : ℂ) • S))) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  have hU := scalarOpMatrix_mem_unitary (H := H) (sineTransformMatrix_mem_unitary n)
  rw [← qNumericalRadius_unitary_conj' hU (q : ℂ) (antiTridiagOp n T S), antiTridiagOp_unitary_conj]
  exact qNumericalRadius_blockDiagOp_bounds (fun _ ↦ hH) hq _

/-- **Theorem 3.8** (`\label{antitridiagonalmatrix}`, simplified unsigned form): since
`w_q((-1)^k • A) = w_q(A)`, `antiTridiagOp n T S` satisfies the exact same two-sided bounds as
`symTridiagOp n T S`. -/
theorem qNumericalRadius_antiTridiagOp_bounds {n : ℕ} (hn : 1 ≤ n) [CompleteSpace H]
    (hH : 1 < Module.rank ℂ H) {q : ℝ} (hq : q ∈ Set.Ioc 0 1) (T S : H →L[ℂ] H) :
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
    Finset.univ.sup' Finset.univ_nonempty (fun k : Fin n ↦
        qNumericalRadius (q : ℂ)
          (T + ((2 * Real.cos (((k.1 + 1 : ℝ) * Real.pi) / (n + 1 : ℝ)) : ℝ) : ℂ) • S)) ≤
      qNumericalRadius (q : ℂ) (antiTridiagOp n T S) ∧
    qNumericalRadius (q : ℂ) (antiTridiagOp n T S) ≤
      ((q + 2 * Real.sqrt (1 - q ^ 2)) / q) *
        Finset.univ.sup' Finset.univ_nonempty (fun k : Fin n ↦
          qNumericalRadius (q : ℂ)
            (T + ((2 * Real.cos (((k.1 + 1 : ℝ) * Real.pi) / (n + 1 : ℝ)) : ℝ) : ℂ) • S)) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  have h := qNumericalRadius_antiTridiagOp_signed_bounds hn hH hq T S
  simp only [qNumericalRadius_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul] at h
  exact h

/-- Classical `q = 1` equality in Theorem 3.8 (Remark at line 558):
`w(antiTridiagOp n T S) = max_{1 ≤ k ≤ n} w(T + (2 cos(kπ/(n+1))) S)`. -/
theorem numericalRadius_antiTridiagOp_eq_sup' {n : ℕ} (hn : 1 ≤ n) [CompleteSpace H]
    (T S : H →L[ℂ] H) :
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
    (antiTridiagOp n T S).numericalRadius =
      Finset.univ.sup' Finset.univ_nonempty (fun k : Fin n ↦
        ContinuousLinearMap.numericalRadius
          (T + ((2 * Real.cos (((k.1 + 1 : ℝ) * Real.pi) / (n + 1 : ℝ)) : ℝ) : ℂ) • S)) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  have hU := scalarOpMatrix_mem_unitary (H := H) (sineTransformMatrix_mem_unitary n)
  rw [← qNumericalRadius_one, ← qNumericalRadius_unitary_conj' hU 1 (antiTridiagOp n T S),
    antiTridiagOp_unitary_conj, qNumericalRadius_one, numericalRadius_blockDiagOp_eq_sup']
  refine Finset.sup'_congr Finset.univ_nonempty rfl fun k _ ↦ ?_
  rw [← qNumericalRadius_one, qNumericalRadius_smul, norm_pow, norm_neg, norm_one, one_pow,
    one_mul, qNumericalRadius_one]

/-- **Remark (i) after Theorem 3.8** (lines 532–540): special case `T = 0` of Theorem 3.8. -/
theorem qNumericalRadius_antiTridiagOp_zero_left_bounds {n : ℕ} (hn : 1 ≤ n) [CompleteSpace H]
    (hH : 1 < Module.rank ℂ H) {q : ℝ} (hq : q ∈ Set.Ioc 0 1) (S : H →L[ℂ] H) :
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
    Finset.univ.sup' Finset.univ_nonempty (fun k : Fin n ↦
        (2 * |Real.cos (((k.1 + 1 : ℝ) * Real.pi) / (n + 1 : ℝ))|) *
          qNumericalRadius (q : ℂ) S) ≤
      qNumericalRadius (q : ℂ) (antiTridiagOp n 0 S) ∧
    qNumericalRadius (q : ℂ) (antiTridiagOp n 0 S) ≤
      ((q + 2 * Real.sqrt (1 - q ^ 2)) / q) *
        Finset.univ.sup' Finset.univ_nonempty (fun k : Fin n ↦
          (2 * |Real.cos (((k.1 + 1 : ℝ) * Real.pi) / (n + 1 : ℝ))|) *
            qNumericalRadius (q : ℂ) S) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  have h := qNumericalRadius_antiTridiagOp_bounds hn hH hq (0 : H →L[ℂ] H) S
  have hterm : ∀ k : Fin n,
      qNumericalRadius (q : ℂ)
          ((0 : H →L[ℂ] H) +
            ((2 * Real.cos (((k.1 + 1 : ℝ) * Real.pi) / (n + 1 : ℝ)) : ℝ) : ℂ) • S) =
        (2 * |Real.cos (((k.1 + 1 : ℝ) * Real.pi) / (n + 1 : ℝ))|) *
          qNumericalRadius (q : ℂ) S := by
    intro k
    rw [zero_add, qNumericalRadius_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by norm_num)]
  simp only [hterm] at h
  exact h

/-- **Remark (ii) after Theorem 3.8** (lines 541–544, repaired): when `S = 0`,
`antiTridiagOp n T 0` is unitarily equivalent to `blockDiagOp (fun k ↦ (-1)^k • T)`, so its
bounds are governed by `w_q(T)` (rather than `w_q(S)`). -/
theorem qNumericalRadius_antiTridiagOp_zero_right_bounds {n : ℕ} (hn : 1 ≤ n) [CompleteSpace H]
    (hH : 1 < Module.rank ℂ H) {q : ℝ} (hq : q ∈ Set.Ioc 0 1) (T : H →L[ℂ] H) :
    qNumericalRadius (q : ℂ) T ≤ qNumericalRadius (q : ℂ) (antiTridiagOp n T 0) ∧
      qNumericalRadius (q : ℂ) (antiTridiagOp n T 0) ≤
        ((q + 2 * Real.sqrt (1 - q ^ 2)) / q) * qNumericalRadius (q : ℂ) T := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  have h := qNumericalRadius_antiTridiagOp_bounds hn hH hq T (0 : H →L[ℂ] H)
  simp only [smul_zero, add_zero, Finset.sup'_const] at h
  exact h

/-- **Erratum #2b counterexample** to Remark (ii) after Theorem 3.8 (lines 541–544):
for `n = 2`, `H = EuclideanSpace ℂ (Fin 2)`, `T = 1`, `S = 0`, and `q = 1 / 2`, we have
`w_{1/2}(antiTridiagOp 2 1 0) = 1`, whereas the printed upper bound
`((q + 2√(1 - q²)) / q) * w_q(S)` evaluates to `0`. -/
theorem erratum_remark_3_8_ii_counterexample :
    let H := EuclideanSpace ℂ (Fin 2)
    qNumericalRadius ((1 / 2 : ℝ) : ℂ) (antiTridiagOp 2 (1 : H →L[ℂ] H) 0) = 1 ∧
      (((1 / 2 : ℝ) + 2 * Real.sqrt (1 - (1 / 2 : ℝ) ^ 2)) / (1 / 2 : ℝ)) *
          qNumericalRadius ((1 / 2 : ℝ) : ℂ) (0 : H →L[ℂ] H) = 0 ∧
      ¬ (qNumericalRadius ((1 / 2 : ℝ) : ℂ) (antiTridiagOp 2 (1 : H →L[ℂ] H) 0) ≤
          (((1 / 2 : ℝ) + 2 * Real.sqrt (1 - (1 / 2 : ℝ) ^ 2)) / (1 / 2 : ℝ)) *
            qNumericalRadius ((1 / 2 : ℝ) : ℂ) (0 : H →L[ℂ] H)) := by
  intro H
  let e₀ : H := EuclideanSpace.single 0 (1 : ℂ)
  have he₀ : ‖e₀‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp [e₀]
  let a : ℝ := (Real.sqrt 3 + 1) / (2 * Real.sqrt 2)
  let b : ℝ := (Real.sqrt 3 - 1) / (2 * Real.sqrt 2)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hab_sq : a ^ 2 + b ^ 2 = 1 := by
    dsimp [a, b]; field_simp [show Real.sqrt 2 ≠ 0 by positivity]; nlinarith
  have hab_prod : a * b + b * a = 1 / 2 := by
    dsimp [a, b]; field_simp [show Real.sqrt 2 ≠ 0 by positivity]; nlinarith
  let x : PiLp 2 (fun _ : Fin 2 ↦ H) := WithLp.toLp 2 ![(a : ℂ) • e₀, (b : ℂ) • e₀]
  let y : PiLp 2 (fun _ : Fin 2 ↦ H) := WithLp.toLp 2 ![(b : ℂ) • e₀, (a : ℂ) • e₀]
  have hx : ‖x‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, norm_smul,
      Complex.norm_real, Real.norm_eq_abs, he₀, mul_one, sq_abs, one_pow]
    linarith
  have hy : ‖y‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp only [y, Matrix.cons_val_zero, Matrix.cons_val_one, norm_smul,
      Complex.norm_real, Real.norm_eq_abs, he₀, mul_one, sq_abs, one_pow]
    linarith
  have hxy : ⟪y, x⟫_ℂ = ((1 / 2 : ℝ) : ℂ) := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [x, y, Matrix.cons_val_zero, Matrix.cons_val_one, inner_smul_left,
      inner_smul_right, inner_self_eq_norm_sq_to_K, he₀, RCLike.ofReal_one, one_pow, mul_one,
      Complex.conj_ofReal]
    exact_mod_cast hab_prod
  have hval : ⟪y, antiTridiagOp 2 (1 : H →L[ℂ] H) 0 x⟫_ℂ = 1 := by
    have hx0 : antiTridiagOp 2 (1 : H →L[ℂ] H) 0 x 0 = (b : ℂ) • e₀ := by
      simp [antiTridiagOp_def, x, Fin.sum_univ_two]
    have hx1 : antiTridiagOp 2 (1 : H →L[ℂ] H) 0 x 1 = (a : ℂ) • e₀ := by
      simp [antiTridiagOp_def, x, Fin.sum_univ_two]
    rw [PiLp.inner_apply, Fin.sum_univ_two, hx0, hx1]
    simp only [y, Matrix.cons_val_zero, Matrix.cons_val_one, inner_smul_left,
      inner_smul_right, Complex.conj_ofReal]
    simp only [inner_self_eq_norm_sq_to_K, he₀, RCLike.ofReal_one, one_pow, mul_one]
    have hba : ((b : ℂ) * (b : ℂ) + (a : ℂ) * (a : ℂ)) = ((b ^ 2 + a ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hba]
    exact_mod_cast (show b ^ 2 + a ^ 2 = 1 by linarith)
  have hge : 1 ≤ qNumericalRadius ((1 / 2 : ℝ) : ℂ) (antiTridiagOp 2 (1 : H →L[ℂ] H) 0) := by
    simpa [hval] using norm_inner_le_qNumericalRadius (antiTridiagOp 2 (1 : H →L[ℂ] H) 0) hx hy hxy
  have hle : qNumericalRadius ((1 / 2 : ℝ) : ℂ) (antiTridiagOp 2 (1 : H →L[ℂ] H) 0) ≤ 1 := by
    refine (qNumericalRadius_le_opNorm _ _).trans ?_
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
      PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
    have hz0 : antiTridiagOp 2 (1 : H →L[ℂ] H) 0 z 0 = z 1 := by
      simp [antiTridiagOp_def, Fin.sum_univ_two]
    have hz1 : antiTridiagOp 2 (1 : H →L[ℂ] H) 0 z 1 = z 0 := by
      simp [antiTridiagOp_def, Fin.sum_univ_two]
    rw [hz0, hz1, add_comm]
  have heq : qNumericalRadius ((1 / 2 : ℝ) : ℂ) (antiTridiagOp 2 (1 : H →L[ℂ] H) 0) = 1 :=
    le_antisymm hle hge
  refine ⟨heq, by simp, ?_⟩
  rw [heq]
  norm_num

/-- **Remark (iii) after Theorem 3.8** (lines 545–548): special case `T = S` of Theorem 3.8. -/
theorem qNumericalRadius_antiTridiagOp_self_bounds {n : ℕ} (hn : 1 ≤ n) [CompleteSpace H]
    (hH : 1 < Module.rank ℂ H) {q : ℝ} (hq : q ∈ Set.Ioc 0 1) (T : H →L[ℂ] H) :
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
    Finset.univ.sup' Finset.univ_nonempty (fun k : Fin n ↦
        |1 + 2 * Real.cos (((k.1 + 1 : ℝ) * Real.pi) / (n + 1 : ℝ))| *
          qNumericalRadius (q : ℂ) T) ≤
      qNumericalRadius (q : ℂ) (antiTridiagOp n T T) ∧
    qNumericalRadius (q : ℂ) (antiTridiagOp n T T) ≤
      ((q + 2 * Real.sqrt (1 - q ^ 2)) / q) *
        Finset.univ.sup' Finset.univ_nonempty (fun k : Fin n ↦
          |1 + 2 * Real.cos (((k.1 + 1 : ℝ) * Real.pi) / (n + 1 : ℝ))| *
            qNumericalRadius (q : ℂ) T) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  have h := qNumericalRadius_antiTridiagOp_bounds hn hH hq T T
  have hterm : ∀ k : Fin n,
      qNumericalRadius (q : ℂ)
          (T + ((2 * Real.cos (((k.1 + 1 : ℝ) * Real.pi) / (n + 1 : ℝ)) : ℝ) : ℂ) • T) =
        |1 + 2 * Real.cos (((k.1 + 1 : ℝ) * Real.pi) / (n + 1 : ℝ))| *
          qNumericalRadius (q : ℂ) T := by
    intro k
    have hsum : T + ((2 * Real.cos (((k.1 + 1 : ℝ) * Real.pi) / (n + 1 : ℝ)) : ℝ) : ℂ) • T =
        ((1 + 2 * Real.cos (((k.1 + 1 : ℝ) * Real.pi) / (n + 1 : ℝ)) : ℝ) : ℂ) • T := by
      push_cast; module
    rw [hsum, qNumericalRadius_smul, Complex.norm_real, Real.norm_eq_abs]
  simp only [hterm] at h
  exact h

/-- **Remark (iv) after Theorem 3.8** (lines 549–553): special case `S = Complex.I • T` of
Theorem 3.8. -/
theorem qNumericalRadius_antiTridiagOp_I_smul_bounds {n : ℕ} (hn : 1 ≤ n) [CompleteSpace H]
    (hH : 1 < Module.rank ℂ H) {q : ℝ} (hq : q ∈ Set.Ioc 0 1) (T : H →L[ℂ] H) :
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
    Finset.univ.sup' Finset.univ_nonempty (fun k : Fin n ↦
        qNumericalRadius (q : ℂ)
          ((1 + ((2 * Real.cos (((k.1 + 1 : ℝ) * Real.pi) / (n + 1 : ℝ)) : ℝ) : ℂ) *
            Complex.I) • T)) ≤
      qNumericalRadius (q : ℂ) (antiTridiagOp n T (Complex.I • T)) ∧
    qNumericalRadius (q : ℂ) (antiTridiagOp n T (Complex.I • T)) ≤
      ((q + 2 * Real.sqrt (1 - q ^ 2)) / q) *
        Finset.univ.sup' Finset.univ_nonempty (fun k : Fin n ↦
          qNumericalRadius (q : ℂ)
            ((1 + ((2 * Real.cos (((k.1 + 1 : ℝ) * Real.pi) / (n + 1 : ℝ)) : ℝ) : ℂ) *
              Complex.I) • T)) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  have h := qNumericalRadius_antiTridiagOp_bounds hn hH hq T (Complex.I • T)
  have hterm : ∀ k : Fin n,
      T + ((2 * Real.cos (((k.1 + 1 : ℝ) * Real.pi) / (n + 1 : ℝ)) : ℝ) : ℂ) • (Complex.I • T) =
        (1 + ((2 * Real.cos (((k.1 + 1 : ℝ) * Real.pi) / (n + 1 : ℝ)) : ℝ) : ℂ) *
          Complex.I) • T := by
    intro k; rw [smul_smul, add_smul, one_smul]
  simp only [hterm] at h
  exact h

end Theorem3_8

end Papers.arxiv_2501_06995
