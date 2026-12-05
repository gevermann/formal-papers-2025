module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Ye and Yisheng Song,
   "Positive Definiteness and Stability of Interval Tensors", arXiv:2509.11540 (v1),
   https://arxiv.org/abs/2509.11540v1. Original paper copyright (c) 2025 Li Ye and Yisheng Song,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5, Disclaimer of Warranties and Limitation of Liability; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   licensors is implied. See README.md.
-/

public import Papers.arxiv_2509_11540.PositiveDefinite

import Mathlib.Analysis.Complex.Basic

/-!
# Hurwitz Stability and Z-Hurwitz Stability of Interval Tensors

Formalization of Section 4 ("Stability of interval tensors") of Li Ye and Yisheng Song,
"Positive Definiteness and Stability of Interval Tensors", `arXiv:2509.11540v1`.

All paper-specific definitions and theorems reside in `namespace Papers.arxiv_2509_11540`. We
establish
Bendixson-type eigenvalue bounds, negation duality between Hurwitz stability and interval positive
definiteness, finite `2 ^ (n - 1)` dual auxiliary sign-tensor criteria via `tildeAuxTensor I z`,
sufficient conditions deducing stability of an interval tensor `I` from stability of its associated
symmetric interval tensor `symmetrizeInterval I`, Rohn's order-2 non-converse matrix witness,
non-degenerate multi-vertex stability witnesses, and order-4 counterexamples delineating complex
E-eigenvalues from real Z-eigenvalues.

## Main declarations

* Bendixson-type bounds and single-tensor Hurwitz criteria:
  `Papers.arxiv_2509_11540.minZEigenvalue_symmetrize_le_of_isZEigenvalue`,
  `Papers.arxiv_2509_11540.le_maxZEigenvalue_symmetrize_of_isZEigenvalue`,
  `Papers.arxiv_2509_11540.bendixson_bounds_of_isZEigenvalue`,
  `Papers.arxiv_2509_11540.isZHurwitzStable_of_isPosDef_neg`,
  `Papers.arxiv_2509_11540.isZHurwitzStable_of_symmetrize`,
  `Papers.arxiv_2509_11540.bendixson_bounds_of_isComplexEigenvalue`,
  `Papers.arxiv_2509_11540.bendixson_bounds_of_isEEigenvalue`,
  `Papers.arxiv_2509_11540.isHurwitzStable_two_iff_isZHurwitzStable`,
  `Papers.arxiv_2509_11540.isHurwitzStable_two_iff_isPosDef_neg`,
  `Papers.arxiv_2509_11540.isHurwitzStable_two_iff_maxZEigenvalue_neg`,
  `Papers.arxiv_2509_11540.isHurwitzStable_two_of_symmetrize`,
  `Papers.arxiv_2509_11540.isHurwitzStable_two_of_isPosDef_neg`.
* Single-tensor counterexamples, `-identity 4 2` E-spectrum, and Rohn's matrix witness:
  `Papers.arxiv_2509_11540.bendixsonCounterexample`,
  `Papers.arxiv_2509_11540.isSymmetric_bendixsonCounterexample`,
  `Papers.arxiv_2509_11540.isPosDef_neg_bendixsonCounterexample`,
  `Papers.arxiv_2509_11540.maxZEigenvalue_bendixsonCounterexample`,
  `Papers.arxiv_2509_11540.maxZEigenvalue_bendixsonCounterexample_le`,
  `Papers.arxiv_2509_11540.isZHurwitzStable_bendixsonCounterexample`,
  `Papers.arxiv_2509_11540.isEEigenpair_bendixsonCounterexample`,
  `Papers.arxiv_2509_11540.maxZEigenvalue_symmetrize_lt_re_bendixsonCounterexample`,
  `Papers.arxiv_2509_11540.not_isHurwitzStable_bendixsonCounterexample`,
  `Papers.arxiv_2509_11540.eq_neg_one_or_neg_half_of_isEEigenvalue_neg_identity_four_two`,
  `Papers.arxiv_2509_11540.isHurwitzStable_neg_identity_four_two`,
  `symmetrizeHurwitzCounterexample`, `rohnMatrixWitness`.
* Interval Hurwitz and Z-Hurwitz stability:
  `Papers.arxiv_2509_11540.symmetrizeInterval_pure`,
  `Papers.arxiv_2509_11540.image_tildeAuxTensor_signSet_eq_halfSignSet`,
  `Papers.arxiv_2509_11540.isIntervalZHurwitzStable_of_isIntervalPosDef_neg`,
  `Papers.arxiv_2509_11540.IsSymmetricTensor.isIntervalZHurwitzStable_iff_isIntervalPosDef_neg`,
  `Papers.arxiv_2509_11540.IsSymmetricTensor.isIntervalPosDef_neg_of_isIntervalHurwitzStable`,
  `Papers.arxiv_2509_11540.isIntervalHurwitzStable_two_of_isIntervalPosDef_neg`,
  `Papers.arxiv_2509_11540.IsSymmetricTensor.isIntervalHurwitzStable_two_iff_isIntervalPosDef_neg`,
  `Papers.arxiv_2509_11540.IsIntervalHurwitzStable.forall_tildeAuxTensor`,
  `Papers.arxiv_2509_11540.IsSymmetricTensor.isIntervalZHurwitzStable_iff_forall_tildeAuxTensor`,
  `Papers.arxiv_2509_11540.IsSymmetricTensor
    .isIntervalZHurwitzStable_iff_forall_halfSignSet_tildeAuxTensor`,
  `Papers.arxiv_2509_11540.IsSymmetricTensor.isIntervalHurwitzStable_two_iff_forall_tildeAuxTensor`,
  `Papers.arxiv_2509_11540.IsSymmetricTensor
    .isIntervalHurwitzStable_two_iff_forall_halfSignSet_tildeAuxTensor`,
  `Papers.arxiv_2509_11540.isIntervalZHurwitzStable_symmetrizeInterval_iff_isIntervalPosDef_neg`,
  `Papers.arxiv_2509_11540.isIntervalZHurwitzStable_of_symmetrizeInterval`,
  `Papers.arxiv_2509_11540.isIntervalHurwitzStable_two_of_symmetrizeInterval`,
  `lemmaStaCounterexample`, `tildeAuxHurwitzCounterexample`,
  `Papers.arxiv_2509_11540.isIntervalZHurwitzStable_neg_posDefIntervalWitness`,
  `Papers.arxiv_2509_11540.hurwitzMatrixIntervalWitness`,
  `Papers.arxiv_2509_11540.isIntervalHurwitzStable_hurwitzMatrixIntervalWitness`.

## Source correspondence

* `Positive-Definite-Interval_0914.tex` (`arXiv:2509.11540v1`),
  Section 4 (lines 344–383):
  - Eq. (4): `Papers.arxiv_2509_11540.bendixson_bounds_of_isZEigenvalue`,
    `Papers.arxiv_2509_11540.bendixson_bounds_of_isComplexEigenvalue`,
    `Papers.arxiv_2509_11540.bendixson_bounds_of_isEEigenvalue`, and order-4 counterexample
    `Papers.arxiv_2509_11540.bendixsonCounterexample`.
  - Lemma 4.1:
    `Papers.arxiv_2509_11540.IsSymmetricTensor.isIntervalPosDef_neg_of_isIntervalHurwitzStable`,
    `IsSymmetricTensor.isIntervalHurwitzStable_two_iff_isIntervalPosDef_neg`,
    `IsSymmetricTensor.isIntervalZHurwitzStable_iff_isIntervalPosDef_neg`, and
    order-4 non-singleton counterexample `Papers.arxiv_2509_11540.lemmaStaCounterexample`.
  - Theorem 4.1: `Papers.arxiv_2509_11540.IsIntervalHurwitzStable.forall_tildeAuxTensor`,
    `IsSymmetricTensor.isIntervalHurwitzStable_two_iff_forall_tildeAuxTensor`,
    `Papers.arxiv_2509_11540.IsSymmetricTensor
      .isIntervalHurwitzStable_two_iff_forall_halfSignSet_tildeAuxTensor`,
    `Papers.arxiv_2509_11540.IsSymmetricTensor.isIntervalZHurwitzStable_iff_forall_tildeAuxTensor`,
    `Papers.arxiv_2509_11540.IsSymmetricTensor
      .isIntervalZHurwitzStable_iff_forall_halfSignSet_tildeAuxTensor`,
    and order-4 non-singleton counterexample
    `Papers.arxiv_2509_11540.tildeAuxHurwitzCounterexample`.
  - Theorem 4.2 and Rohn's $m = 2$ non-converse remark (line 382):
    `Papers.arxiv_2509_11540.isIntervalHurwitzStable_two_of_symmetrizeInterval`,
    `Papers.arxiv_2509_11540.isIntervalZHurwitzStable_of_symmetrizeInterval`, order-4 counterexample
    `Papers.arxiv_2509_11540.symmetrizeHurwitzCounterexample`, and order-2 witness
    `Papers.arxiv_2509_11540.rohnMatrixWitness`.
  (See `README.md#formalization-notes` for details on complex E-eigenvalues vs. real Z-eigenvalues
  at even orders $m \ge 4$.)
-/

@[expose] public section

namespace Papers.arxiv_2509_11540

open scoped Matrix
open CubicTensor

/-! ### Section 1: Bendixson-type eigenvalue bounds and single-tensor Hurwitz criteria -/

section BendixsonBounds
variable {m n : ℕ}

/-- Lower Bendixson bound for real Z-eigenvalues (`Even m`, `2 ≤ m`, `0 < n`): every real
Z-eigenvalue `lam` of `A` satisfies `A.symmetrize.minZEigenvalue ≤ lam`. -/
theorem minZEigenvalue_symmetrize_le_of_isZEigenvalue (hm_even : Even m) (hm : 2 ≤ m)
    (hn : 0 < n) {A : CubicTensor m n ℝ} {lam : ℝ} (hlam : A.IsZEigenvalue lam) :
    A.symmetrize.minZEigenvalue ≤ lam := by
  rcases (isZEigenvalue_iff A lam).mp hlam with ⟨x, hx⟩
  have hle := minZEigenvalue_mul_dotProduct_pow_le hm_even hm hn (isSymmetric_symmetrize A) x
  rwa [hx.dotProduct_eq_one, one_pow, mul_one, homogForm_symmetrize,
    hx.homogForm_eq (Nat.zero_lt_two.trans_le hm)] at hle

/-- Upper Bendixson bound for real Z-eigenvalues (`Even m`, `2 ≤ m`, `0 < n`): every real
Z-eigenvalue `lam` of `A` satisfies `lam ≤ A.symmetrize.maxZEigenvalue`. -/
theorem le_maxZEigenvalue_symmetrize_of_isZEigenvalue (hm_even : Even m) (hm : 2 ≤ m)
    (hn : 0 < n) {A : CubicTensor m n ℝ} {lam : ℝ} (hlam : A.IsZEigenvalue lam) :
    lam ≤ A.symmetrize.maxZEigenvalue := by
  rcases (isZEigenvalue_iff A lam).mp hlam with ⟨x, hx⟩
  have hle := homogForm_le_maxZEigenvalue_mul_dotProduct_pow hm_even hm hn
    (isSymmetric_symmetrize A) x
  rwa [hx.dotProduct_eq_one, one_pow, mul_one, homogForm_symmetrize,
    hx.homogForm_eq (Nat.zero_lt_two.trans_le hm)] at hle

/-- Two-sided Bendixson bound for real Z-eigenvalues of a real cubic tensor (`Even m`, `2 ≤ m`,
`0 < n`): `A.symmetrize.minZEigenvalue ≤ lam ∧ lam ≤ A.symmetrize.maxZEigenvalue`. -/
theorem bendixson_bounds_of_isZEigenvalue (hm_even : Even m) (hm : 2 ≤ m) (hn : 0 < n)
    {A : CubicTensor m n ℝ} {lam : ℝ} (hlam : A.IsZEigenvalue lam) :
    A.symmetrize.minZEigenvalue ≤ lam ∧ lam ≤ A.symmetrize.maxZEigenvalue :=
  ⟨minZEigenvalue_symmetrize_le_of_isZEigenvalue hm_even hm hn hlam,
    le_maxZEigenvalue_symmetrize_of_isZEigenvalue hm_even hm hn hlam⟩

/-- For positive order `0 < m`, if `-A` is positive definite (without assuming `A` is symmetric),
then `A` is Z-Hurwitz stable. -/
theorem isZHurwitzStable_of_isPosDef_neg (hm : 0 < m) {A : CubicTensor m n ℝ}
    (hA : (-A).IsPosDef) : IsZHurwitzStable A := by
  rw [isZHurwitzStable_iff]; intro lam hlam
  rcases (isZEigenvalue_iff A lam).mp hlam with ⟨x, hx⟩
  have hpos : 0 < (-A).homogForm x := (isPosDef_iff (-A)).mp hA x hx.ne_zero
  rw [homogForm_neg, hx.homogForm_eq hm] at hpos; linarith

/-- For even order `m ≥ 2` and positive dimension `0 < n`, if `A.symmetrize` is Z-Hurwitz stable,
then `A` is Z-Hurwitz stable. -/
theorem isZHurwitzStable_of_symmetrize (hm_even : Even m) (hm : 2 ≤ m) (hn : 0 < n)
    {A : CubicTensor m n ℝ} (hAs : IsZHurwitzStable A.symmetrize) : IsZHurwitzStable A := by
  have hmax : A.symmetrize.maxZEigenvalue < 0 :=
    (isZHurwitzStable_iff_maxZEigenvalue_neg hm_even hm hn (isSymmetric_symmetrize A)).mp hAs
  rw [isZHurwitzStable_iff]
  exact fun lam hlam ↦
    lt_of_le_of_lt (le_maxZEigenvalue_symmetrize_of_isZEigenvalue hm_even hm hn hlam) hmax

private lemma re_star_dotProduct_self (z : Fin n → ℂ) :
    (star z ⬝ᵥ z).re = (fun i ↦ (z i).re) ⬝ᵥ (fun i ↦ (z i).re) +
      (fun i ↦ (z i).im) ⬝ᵥ (fun i ↦ (z i).im) := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring

private lemma im_star_dotProduct_self (z : Fin n → ℂ) : (star z ⬝ᵥ z).im = 0 := by
  simp only [dotProduct, Pi.star_apply, Complex.im_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [RCLike.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring

private lemma re_im_dot_pos_of_ne_zero {z : Fin n → ℂ} (hz : z ≠ 0) :
    0 < (fun i ↦ (z i).re) ⬝ᵥ (fun i ↦ (z i).re) +
      (fun i ↦ (z i).im) ⬝ᵥ (fun i ↦ (z i).im) := by
  have ⟨i₀, hi₀⟩ : ∃ i : Fin n, z i ≠ 0 := by
    by_contra hall; push Not at hall; exact hz (funext hall)
  simp only [dotProduct, ← Finset.sum_add_distrib]
  refine Finset.sum_pos' (fun _ _ ↦ add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
    ⟨i₀, Finset.mem_univ i₀, ?_⟩
  by_cases hre : (z i₀).re = 0
  · exact add_pos_of_nonneg_of_pos (mul_self_nonneg _)
      (mul_self_pos.mpr fun him ↦ hi₀ (Complex.ext hre him))
  · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr hre) (mul_self_nonneg _)

private lemma re_star_dotProduct_vecContract_two (A : CubicTensor 2 n ℝ) (z : Fin n → ℂ) :
    (star z ⬝ᵥ A.toComplex.vecContract z).re =
      A.homogForm (fun i ↦ (z i).re) + A.homogForm (fun i ↦ (z i).im) := by
  rw [vecContract_two_eq_mulVec, homogForm_two_eq_dotProduct_mulVec,
    homogForm_two_eq_dotProduct_mulVec]
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, toMatrix_apply, toComplex_apply,
    Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show star (z i) * ((A ![i, j] : ℂ) * z j) = (A ![i, j] : ℂ) * (star (z i) * z j) by ring,
    Complex.re_ofReal_mul, RCLike.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- Matrix Bendixson theorem on `CubicTensor 2 n ℝ` (`0 < n`): every complex eigenvalue `lam` of an
order-2 real tensor `A` satisfies
`A.symmetrize.minZEigenvalue ≤ lam.re ∧ lam.re ≤ A.symmetrize.maxZEigenvalue`. -/
theorem bendixson_bounds_of_isComplexEigenvalue (hn : 0 < n) {A : CubicTensor 2 n ℝ} {lam : ℂ}
    (hlam : A.IsComplexEigenvalue lam) :
    A.symmetrize.minZEigenvalue ≤ lam.re ∧ lam.re ≤ A.symmetrize.maxZEigenvalue := by
  rcases (isComplexEigenvalue_iff A lam).mp hlam with ⟨z, hz0, hvec⟩
  rw [show (2 : ℕ) - 1 = 1 by decide, powVec_one_exp] at hvec
  set u : Fin n → ℝ := fun i ↦ (z i).re; set v : Fin n → ℝ := fun i ↦ (z i).im
  have hpos : 0 < u ⬝ᵥ u + v ⬝ᵥ v := re_im_dot_pos_of_ne_zero hz0
  have hlhs : (star z ⬝ᵥ A.toComplex.vecContract z).re = lam.re * (u ⬝ᵥ u + v ⬝ᵥ v) := by
    rw [hvec, dotProduct_smul, smul_eq_mul, Complex.mul_re, re_star_dotProduct_self,
      im_star_dotProduct_self, mul_zero, sub_zero]
  have hrhs : (star z ⬝ᵥ A.toComplex.vecContract z).re =
      A.symmetrize.homogForm u + A.symmetrize.homogForm v := by
    rw [re_star_dotProduct_vecContract_two, homogForm_symmetrize, homogForm_symmetrize]
  have heq := hlhs.symm.trans hrhs
  have hmin_u := minZEigenvalue_mul_dotProduct_pow_le (by decide) (by decide) hn
    (isSymmetric_symmetrize A) u
  have hmin_v := minZEigenvalue_mul_dotProduct_pow_le (by decide) (by decide) hn
    (isSymmetric_symmetrize A) v
  have hmax_u := homogForm_le_maxZEigenvalue_mul_dotProduct_pow (by decide) (by decide) hn
    (isSymmetric_symmetrize A) u
  have hmax_v := homogForm_le_maxZEigenvalue_mul_dotProduct_pow (by decide) (by decide) hn
    (isSymmetric_symmetrize A) v
  simp only [show (2 : ℕ) / 2 = 1 by decide, pow_one] at hmin_u hmin_v hmax_u hmax_v
  exact ⟨le_of_mul_le_mul_right (by linarith) hpos, le_of_mul_le_mul_right (by linarith) hpos⟩

/-- Matrix Bendixson theorem for complex E-eigenvalues on `CubicTensor 2 n ℝ` (`0 < n`): every
complex E-eigenvalue `lam` of `A` satisfies
`A.symmetrize.minZEigenvalue ≤ lam.re ∧ lam.re ≤ A.symmetrize.maxZEigenvalue`. -/
theorem bendixson_bounds_of_isEEigenvalue (hn : 0 < n) {A : CubicTensor 2 n ℝ} {lam : ℂ}
    (hlam : A.IsEEigenvalue lam) :
    A.symmetrize.minZEigenvalue ≤ lam.re ∧ lam.re ≤ A.symmetrize.maxZEigenvalue := by
  rcases (isEEigenvalue_iff A lam).mp hlam with ⟨x, hx⟩
  exact bendixson_bounds_of_isComplexEigenvalue hn
    ((isComplexEigenvalue_iff A lam).mpr ⟨x, isEEigenpair_two_imp_isComplexEigenpair hx⟩)

/-- For a symmetric order-2 real cubic tensor in positive dimension (`0 < n`), Hurwitz stability
and Z-Hurwitz stability are equivalent. -/
theorem isHurwitzStable_two_iff_isZHurwitzStable (hn : 0 < n) {A : CubicTensor 2 n ℝ}
    (hA : A.IsSymmetric) : IsHurwitzStable A ↔ IsZHurwitzStable A := by
  refine ⟨IsHurwitzStable.isZHurwitzStable, fun hZ ↦ ?_⟩
  have hmax : A.symmetrize.maxZEigenvalue < 0 := by
    rw [hA.symmetrize_eq]
    exact (isZHurwitzStable_iff_maxZEigenvalue_neg (by decide) (by decide) hn hA).mp hZ
  rw [isHurwitzStable_iff]
  exact fun lam hlam ↦ lt_of_le_of_lt (bendixson_bounds_of_isEEigenvalue hn hlam).2 hmax

/-- For a symmetric order-2 real cubic tensor in positive dimension (`0 < n`), `A` is Hurwitz
stable if and only if `-A` is positive definite. -/
theorem isHurwitzStable_two_iff_isPosDef_neg (hn : 0 < n) {A : CubicTensor 2 n ℝ}
    (hA : A.IsSymmetric) : IsHurwitzStable A ↔ (-A).IsPosDef :=
  (isHurwitzStable_two_iff_isZHurwitzStable hn hA).trans
    (isZHurwitzStable_iff_isPosDef_neg (by decide) (by decide) hn hA)

/-- For a symmetric order-2 real cubic tensor in positive dimension (`0 < n`), `A` is Hurwitz
stable if and only if `A.maxZEigenvalue < 0`. -/
theorem isHurwitzStable_two_iff_maxZEigenvalue_neg (hn : 0 < n)
    {A : CubicTensor 2 n ℝ} (hA : A.IsSymmetric) : IsHurwitzStable A ↔ A.maxZEigenvalue < 0 :=
  (isHurwitzStable_two_iff_isZHurwitzStable hn hA).trans
    (isZHurwitzStable_iff_maxZEigenvalue_neg (by decide) (by decide) hn hA)

/-- For an order-2 real cubic tensor in positive dimension (`0 < n`), if `A.symmetrize` is Hurwitz
stable, then `A` is Hurwitz stable. -/
theorem isHurwitzStable_two_of_symmetrize (hn : 0 < n) {A : CubicTensor 2 n ℝ}
    (hAs : IsHurwitzStable A.symmetrize) : IsHurwitzStable A := by
  have hmax : A.symmetrize.maxZEigenvalue < 0 :=
    (isHurwitzStable_two_iff_maxZEigenvalue_neg hn (isSymmetric_symmetrize A)).mp hAs
  rw [isHurwitzStable_iff]
  exact fun lam hlam ↦ lt_of_le_of_lt (bendixson_bounds_of_isEEigenvalue hn hlam).2 hmax

/-- For an order-2 real cubic tensor in positive dimension (`0 < n`), if `-A` is positive definite
(without assuming `A` is symmetric), then `A` is Hurwitz stable. -/
theorem isHurwitzStable_two_of_isPosDef_neg (hn : 0 < n) {A : CubicTensor 2 n ℝ}
    (hA : (-A).IsPosDef) : IsHurwitzStable A := by
  refine isHurwitzStable_two_of_symmetrize hn ?_
  rwa [isHurwitzStable_two_iff_isPosDef_neg hn (isSymmetric_symmetrize A), ← symmetrize_neg,
    isPosDef_symmetrize_iff]

end BendixsonBounds

/-! ### Section 2: Single-tensor order-4 counterexamples and Rohn's order-2 witness -/

section SingleTensorWitnesses

private def finFourTwoEquiv : (Fin 2 × Fin 2 × Fin 2 × Fin 2) ≃ (Fin 4 → Fin 2) where
  toFun q := ![q.1, q.2.1, q.2.2.1, q.2.2.2]
  invFun idx := (idx 0, idx 1, idx 2, idx 3)
  left_inv _ := rfl
  right_inv idx := funext fun k ↦ by fin_cases k <;> rfl

private lemma sum_fin_four_two {R : Type*} [AddCommMonoid R] (f : (Fin 4 → Fin 2) → R) :
    (∑ idx : Fin 4 → Fin 2, f idx) =
      ∑ i₀ : Fin 2, ∑ i₁ : Fin 2, ∑ i₂ : Fin 2, ∑ i₃ : Fin 2, f ![i₀, i₁, i₂, i₃] := by
  rw [← Equiv.sum_comp finFourTwoEquiv]; simp_rw [Fintype.sum_prod_type]; rfl

private lemma vecContract_four_two {R : Type*} [CommSemiring R] (A : CubicTensor 4 2 R)
    (x : Fin 2 → R) (i : Fin 2) :
    A.vecContract x i =
      ∑ i₁ : Fin 2, ∑ i₂ : Fin 2, ∑ i₃ : Fin 2, A ![i, i₁, i₂, i₃] * (x i₁ * x i₂ * x i₃) := by
  rw [vecContract_apply_of_pos (by decide : 0 < 4), sum_fin_four_two]
  have herase : (Finset.univ : Finset (Fin 4)).erase ⟨0, by decide⟩ = {1, 2, 3} := by decide
  rw [herase, Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦
      Finset.sum_congr rfl fun i₃ _ ↦ ?_
    simp only [Fin.zero_eta, Matrix.cons_val_zero, ↓reduceIte]; congr 1
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    simp [mul_assoc]
  · intro i₀ _ hne; simp [Fin.zero_eta, Matrix.cons_val_zero, hne]
  · exact fun h ↦ absurd (Finset.mem_univ i) h

private lemma add_sq_pos_of_ne_zero {x : Fin 2 → ℝ} (hx : x ≠ 0) : 0 < x 0 ^ 2 + x 1 ^ 2 := by
  by_cases h0 : x 0 = 0
  · have h1 : x 1 ≠ 0 := fun h1 ↦ hx (funext fun i ↦ by fin_cases i <;> assumption)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1)
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (sq_nonneg _)

/-- Symmetric 4th-order, 2-dimensional real cubic tensor whose negation is positive definite
(`maxZEigenvalue = -3`), yet which admits the complex E-eigenpair
`(33 / 16, ![5 / 4, (3 / 4) * I])` with strictly positive real part. -/
def bendixsonCounterexample : CubicTensor 4 2 ℝ := fun idx ↦
  if countModeIdx idx 0 = 4 then -3 else if countModeIdx idx 0 = 2 then -4
  else if countModeIdx idx 0 = 0 then -37 else 0

theorem bendixsonCounterexample_def : bendixsonCounterexample = fun idx ↦
    if countModeIdx idx 0 = 4 then -3 else if countModeIdx idx 0 = 2 then -4
    else if countModeIdx idx 0 = 0 then -37 else 0 := rfl

@[simp, grind =] theorem bendixsonCounterexample_apply (idx : Fin 4 → Fin 2) :
    bendixsonCounterexample idx =
      if countModeIdx idx 0 = 4 then -3 else if countModeIdx idx 0 = 2 then -4
      else if countModeIdx idx 0 = 0 then -37 else 0 := rfl

/-- `bendixsonCounterexample` is a symmetric 4th-order real cubic tensor. -/
theorem isSymmetric_bendixsonCounterexample : bendixsonCounterexample.IsSymmetric := by
  rw [isSymmetric_iff]; intro π idx
  simp only [bendixsonCounterexample_apply, countModeIdx_comp_perm]

/-- Explicit quartic polynomial form of `-bendixsonCounterexample`:
`3 * x 0 ^ 4 + 24 * x 0 ^ 2 * x 1 ^ 2 + 37 * x 1 ^ 4`. -/
theorem homogForm_neg_bendixsonCounterexample (x : Fin 2 → ℝ) :
    (-bendixsonCounterexample).homogForm x =
      3 * x 0 ^ 4 + 24 * x 0 ^ 2 * x 1 ^ 2 + 37 * x 1 ^ 4 := by
  rw [homogForm_neg, homogForm_def, sum_fin_four_two]
  simp only [Fin.sum_univ_two, Fin.prod_univ_four, bendixsonCounterexample_apply,
    countModeIdx_def, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Fin.isValue]
  norm_num; ring

/-- `-bendixsonCounterexample` is positive definite. -/
theorem isPosDef_neg_bendixsonCounterexample : (-bendixsonCounterexample).IsPosDef := by
  rw [isPosDef_iff]; intro x hx; rw [homogForm_neg_bendixsonCounterexample]
  rw [show 3 * x 0 ^ 4 + 24 * x 0 ^ 2 * x 1 ^ 2 + 37 * x 1 ^ 4 =
    3 * (x 0 ^ 2 + x 1 ^ 2) ^ 2 + 18 * (x 0 * x 1) ^ 2 + 34 * (x 1 ^ 2) ^ 2 by ring]
  nlinarith [sq_pos_of_pos (add_sq_pos_of_ne_zero hx), sq_nonneg (x 0 * x 1), sq_nonneg (x 1 ^ 2)]

/-- `(-3, ![1, 0])` is a real Z-eigenpair of `bendixsonCounterexample`. -/
theorem isZEigenpair_bendixsonCounterexample :
    bendixsonCounterexample.IsZEigenpair (-3) ![1, 0] := by
  rw [isZEigenpair_iff]
  refine ⟨by norm_num [dotProduct, Fin.sum_univ_two], funext fun i ↦ ?_⟩
  rw [vecContract_four_two]
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Fin.sum_univ_two, bendixsonCounterexample_apply,
      countModeIdx_def, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Pi.smul_apply, smul_eq_mul]; norm_num
  · simp only [Fin.mk_one, Fin.isValue, Fin.sum_univ_two, bendixsonCounterexample_apply,
      countModeIdx_def, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Pi.smul_apply, smul_eq_mul]; norm_num

/-- The maximum real Z-eigenvalue of `bendixsonCounterexample` equals `-3`. -/
theorem maxZEigenvalue_bendixsonCounterexample :
    bendixsonCounterexample.maxZEigenvalue = -3 := by
  apply le_antisymm
  · have hmin : 3 ≤ (-bendixsonCounterexample).minZEigenvalue := by
      rw [minZEigenvalue_eq_sInf_l2UnitSphere (by decide) (by decide) (by decide)
        (isSymmetric_neg isSymmetric_bendixsonCounterexample)]
      refine le_csInf ((nonempty_l2UnitSphere (by decide)).image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      have hdot : x 0 ^ 2 + x 1 ^ 2 = 1 := by
        simpa [dotProduct, Fin.sum_univ_two, sq] using mem_l2UnitSphere_iff.mp hx
      rw [homogForm_neg_bendixsonCounterexample]
      nlinarith [sq_nonneg (x 0 * x 1), sq_nonneg (x 1 ^ 2)]
    rw [minZEigenvalue_neg] at hmin; linarith
  · exact le_maxZEigenvalue_of_isZEigenvalue (by decide)
      ((isZEigenvalue_iff _ _).mpr ⟨![1, 0], isZEigenpair_bendixsonCounterexample⟩)

/-- Upper bound `bendixsonCounterexample.maxZEigenvalue ≤ -3` on the real Z-spectrum. -/
theorem maxZEigenvalue_bendixsonCounterexample_le :
    bendixsonCounterexample.maxZEigenvalue ≤ -3 :=
  maxZEigenvalue_bendixsonCounterexample.le

/-- `bendixsonCounterexample` is Z-Hurwitz stable (all real Z-eigenvalues are strictly negative). -/
theorem isZHurwitzStable_bendixsonCounterexample : IsZHurwitzStable bendixsonCounterexample :=
  (isZHurwitzStable_iff_isPosDef_neg (by decide) (by decide) (by decide)
    isSymmetric_bendixsonCounterexample).mpr isPosDef_neg_bendixsonCounterexample

/-- `(33 / 16, ![5 / 4, (3 / 4) * Complex.I])` is a complex E-eigenpair of
`bendixsonCounterexample`. -/
theorem isEEigenpair_bendixsonCounterexample :
    bendixsonCounterexample.IsEEigenpair (33 / 16 : ℂ) ![5 / 4, (3 / 4) * Complex.I] := by
  rw [isEEigenpair_iff]
  refine ⟨?_, funext fun i ↦ ?_⟩
  · simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [Complex.ext_iff]; norm_num [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
  · rw [vecContract_four_two]
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Fin.sum_univ_two, toComplex_apply,
        bendixsonCounterexample_apply, countModeIdx_def, Fin.sum_univ_four, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Pi.smul_apply, smul_eq_mul]
      rw [Complex.ext_iff]
      norm_num [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
    · simp only [Fin.mk_one, Fin.isValue, Fin.sum_univ_two, toComplex_apply,
        bendixsonCounterexample_apply, countModeIdx_def, Fin.sum_univ_four, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Pi.smul_apply, smul_eq_mul]
      rw [Complex.ext_iff]
      norm_num [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]

/-- `(33 / 16 : ℂ)` is a complex E-eigenvalue of `bendixsonCounterexample`. -/
theorem isEEigenvalue_bendixsonCounterexample :
    bendixsonCounterexample.IsEEigenvalue (33 / 16 : ℂ) :=
  (isEEigenvalue_iff _ _).mpr ⟨_, isEEigenpair_bendixsonCounterexample⟩

/-- Strict violation of the Bendixson upper bound for complex E-eigenvalues at `m = 4, n = 2`:
`bendixsonCounterexample` has complex E-eigenvalue `33 / 16` whose real part exceeds
`bendixsonCounterexample.symmetrize.maxZEigenvalue = -3`. -/
theorem maxZEigenvalue_symmetrize_lt_re_bendixsonCounterexample :
    bendixsonCounterexample.symmetrize.maxZEigenvalue < (33 / 16 : ℂ).re := by
  rw [isSymmetric_bendixsonCounterexample.symmetrize_eq, maxZEigenvalue_bendixsonCounterexample]
  norm_num

/-- `bendixsonCounterexample` is not Hurwitz stable with respect to complex E-eigenvalues. -/
theorem not_isHurwitzStable_bendixsonCounterexample :
    ¬ IsHurwitzStable bendixsonCounterexample := by
  rw [isHurwitzStable_iff]; intro h
  have hlt := h (33 / 16 : ℂ) isEEigenvalue_bendixsonCounterexample; norm_num at hlt

/-- Every complex E-eigenvalue of `-identity 4 2 : CubicTensor 4 2 ℝ` equals `-1` or `-1 / 2`. -/
theorem eq_neg_one_or_neg_half_of_isEEigenvalue_neg_identity_four_two {lam : ℂ}
    (hlam : (-identity 4 2 : CubicTensor 4 2 ℝ).IsEEigenvalue lam) :
    lam = -1 ∨ lam = -1 / 2 := by
  rcases (isEEigenvalue_iff _ _).mp hlam with ⟨x, hx⟩
  rcases (isEEigenpair_iff _ _ _).mp hx with ⟨hdot, hvec⟩
  have hdot' : x 0 ^ 2 + x 1 ^ 2 = 1 := by simpa [dotProduct, Fin.sum_univ_two, sq] using hdot
  have htc : (-identity 4 2 : CubicTensor 4 2 ℝ).toComplex =
      -(identity 4 2 : CubicTensor 4 2 ℂ) := by
    funext idx; simp only [Pi.neg_apply, toComplex_apply, identity_apply]; split_ifs <;> simp
  rw [htc, vecContract_neg, vecContract_identity (by decide : 0 < 4)] at hvec
  have h0 : -(x 0 ^ 3) = lam * x 0 := by
    simpa [powVec_apply, show (4 : ℕ) - 1 = 3 by decide] using congrFun hvec 0
  have h1 : -(x 1 ^ 3) = lam * x 1 := by
    simpa [powVec_apply, show (4 : ℕ) - 1 = 3 by decide] using congrFun hvec 1
  by_cases hx0 : x 0 = 0
  · rw [hx0] at hdot'; have hx1_sq : x 1 ^ 2 = 1 := by linear_combination hdot'
    have hx1 : x 1 ≠ 0 := fun hzero ↦ by rw [hzero] at hx1_sq; norm_num at hx1_sq
    have hfac : x 1 * (lam + 1) = 0 := by linear_combination -h1 - x 1 * hx1_sq
    exact Or.inl (by linear_combination (mul_eq_zero.mp hfac).resolve_left hx1)
  · by_cases hx1 : x 1 = 0
    · rw [hx1] at hdot'; have hx0_sq : x 0 ^ 2 = 1 := by linear_combination hdot'
      have hfac : x 0 * (lam + 1) = 0 := by linear_combination -h0 - x 0 * hx0_sq
      exact Or.inl (by linear_combination (mul_eq_zero.mp hfac).resolve_left hx0)
    · have hsq0 : x 0 ^ 2 + lam = 0 :=
        (mul_eq_zero.mp (show x 0 * (x 0 ^ 2 + lam) = 0 by linear_combination -h0)).resolve_left hx0
      have hsq1 : x 1 ^ 2 + lam = 0 :=
        (mul_eq_zero.mp (show x 1 * (x 1 ^ 2 + lam) = 0 by linear_combination -h1)).resolve_left hx1
      exact Or.inr (by linear_combination (hsq0 + hsq1 - hdot') / 2)

/-- The negated 4th-order, 2-dimensional identity tensor `-identity 4 2` is Hurwitz stable. -/
theorem isHurwitzStable_neg_identity_four_two :
    IsHurwitzStable (-identity 4 2 : CubicTensor 4 2 ℝ) := by
  rw [isHurwitzStable_iff]; intro lam hlam
  rcases eq_neg_one_or_neg_half_of_isEEigenvalue_neg_identity_four_two hlam with rfl | rfl <;>
    norm_num

/-- Non-symmetric 4th-order, 2-dimensional real cubic tensor whose symmetrization equals
`-identity 4 2` (Hurwitz stable), yet which possesses the complex E-eigenvalue `3713 / 512 > 0`. -/
noncomputable def symmetrizeHurwitzCounterexample : CubicTensor 4 2 ℝ := fun idx ↦
  if countModeIdx idx 0 = 4 then -1
  else if countModeIdx idx 0 = 3 then (if idx 0 = 0 then 65 / 48 else -(65 / 16))
  else if countModeIdx idx 0 = 2 then (if idx 0 = 0 then -(1 / 3) else 1 / 3)
  else if countModeIdx idx 0 = 0 then -1 else 0

theorem symmetrizeHurwitzCounterexample_def : symmetrizeHurwitzCounterexample = fun idx ↦
    if countModeIdx idx 0 = 4 then -1
    else if countModeIdx idx 0 = 3 then (if idx 0 = 0 then 65 / 48 else -(65 / 16))
    else if countModeIdx idx 0 = 2 then (if idx 0 = 0 then -(1 / 3) else 1 / 3)
    else if countModeIdx idx 0 = 0 then -1 else 0 := rfl

@[simp, grind =] theorem symmetrizeHurwitzCounterexample_apply (idx : Fin 4 → Fin 2) :
    symmetrizeHurwitzCounterexample idx =
      if countModeIdx idx 0 = 4 then -1
      else if countModeIdx idx 0 = 3 then (if idx 0 = 0 then 65 / 48 else -(65 / 16))
      else if countModeIdx idx 0 = 2 then (if idx 0 = 0 then -(1 / 3) else 1 / 3)
      else if countModeIdx idx 0 = 0 then -1 else 0 := rfl

/-- The symmetrization of `symmetrizeHurwitzCounterexample` equals `-identity 4 2`. -/
theorem symmetrize_symmetrizeHurwitzCounterexample :
    symmetrizeHurwitzCounterexample.symmetrize = -identity 4 2 := by
  refine (eq_symmetrize_of_isSymmetric_of_forall_homogForm_eq
    (isSymmetric_neg (isDiagonal_identity 4 2).isSymmetric) fun x ↦ ?_).symm
  rw [homogForm_neg, identity_def, homogForm_diagonal (by decide : 0 < 4), Fin.sum_univ_two,
    one_mul, one_mul, homogForm_def, sum_fin_four_two]
  simp only [Fin.sum_univ_two, Fin.prod_univ_four, symmetrizeHurwitzCounterexample_apply,
    countModeIdx_def, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Fin.isValue]
  norm_num; ring

/-- `(3713 / 512, ![(9 + 7 * I) / 8, (9 - 7 * I) / 8])` is a complex E-eigenpair of
`symmetrizeHurwitzCounterexample`. -/
theorem isEEigenpair_symmetrizeHurwitzCounterexample :
    symmetrizeHurwitzCounterexample.IsEEigenpair (3713 / 512 : ℂ)
      ![(9 + 7 * Complex.I) / 8, (9 - 7 * Complex.I) / 8] := by
  rw [isEEigenpair_iff]
  refine ⟨?_, funext fun i ↦ ?_⟩
  · simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [Complex.ext_iff]
    norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
  · rw [vecContract_four_two]
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Fin.sum_univ_two, toComplex_apply,
        symmetrizeHurwitzCounterexample_apply, countModeIdx_def, Fin.sum_univ_four,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Pi.smul_apply, smul_eq_mul]
      rw [Complex.ext_iff]
      norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
    · simp only [Fin.mk_one, Fin.isValue, Fin.sum_univ_two, toComplex_apply,
        symmetrizeHurwitzCounterexample_apply, countModeIdx_def, Fin.sum_univ_four,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Pi.smul_apply, smul_eq_mul]
      rw [Complex.ext_iff]
      norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im]

/-- `symmetrizeHurwitzCounterexample` is not Hurwitz stable over `ℂ`. -/
theorem not_isHurwitzStable_symmetrizeHurwitzCounterexample :
    ¬ IsHurwitzStable symmetrizeHurwitzCounterexample := by
  rw [isHurwitzStable_iff]; intro h
  have hlt := h (3713 / 512 : ℂ)
    ((isEEigenvalue_iff _ _).mpr ⟨_, isEEigenpair_symmetrizeHurwitzCounterexample⟩)
  norm_num at hlt

/-- Rohn's (1994) `2 × 2` real matrix `[[1, 4], [-4, -5]]` viewed as an order-2 cubic tensor,
which is Hurwitz stable (`lam.re = -2 < 0` for all complex eigenvalues) while its symmetrization
`diagonal ![1, -5]` has positive Z-eigenvalue `1`. -/
def rohnMatrixWitness : CubicTensor 2 2 ℝ := ofMatrix (Matrix.of ![![1, 4], ![-4, -5]])

theorem rohnMatrixWitness_def :
    rohnMatrixWitness = ofMatrix (Matrix.of ![![1, 4], ![-4, -5]]) := rfl

@[simp, grind =] theorem rohnMatrixWitness_apply (idx : Fin 2 → Fin 2) :
    rohnMatrixWitness idx = (![![(1 : ℝ), 4], ![-4, -5]]) (idx 0) (idx 1) := rfl

/-- Every complex eigenvalue `lam` of `rohnMatrixWitness` has real part `-2`. -/
theorem re_eq_neg_two_of_isComplexEigenvalue_rohnMatrixWitness {lam : ℂ}
    (hlam : rohnMatrixWitness.IsComplexEigenvalue lam) : lam.re = -2 := by
  rcases (isComplexEigenvalue_iff _ _).mp hlam with ⟨x, hx0, hvec⟩
  have h0 := congrFun hvec 0; have h1 := congrFun hvec 1
  simp only [vecContract_two_eq_mulVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    toMatrix_apply, toComplex_apply, rohnMatrixWitness_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.smul_apply, smul_eq_mul, powVec_apply,
    Nat.reduceSub, pow_one] at h0 h1
  norm_num at h0 h1
  have hchar : (lam + 2) ^ 2 + 7 = 0 := by
    by_cases hx0_zero : x 0 = 0
    · have hx1_ne : x 1 ≠ 0 := fun hx1_zero ↦
        hx0 (funext fun i ↦ by fin_cases i <;> assumption)
      exact (mul_eq_zero.mp (show ((lam + 2) ^ 2 + 7) * x 1 = 0 by
        linear_combination 4 * h0 + (1 - lam) * h1)).resolve_right hx1_ne
    · exact (mul_eq_zero.mp (show ((lam + 2) ^ 2 + 7) * x 0 = 0 by
        linear_combination -(5 + lam) * h0 - 4 * h1)).resolve_right hx0_zero
  have hsq : (lam + 2) ^ 2 = (-7 : ℂ) := by linear_combination hchar
  have hre : (lam.re + 2) ^ 2 - lam.im ^ 2 = -7 := by
    simpa [sq, Complex.mul_re, Complex.add_re] using congrArg Complex.re hsq
  have him : 2 * (lam.re + 2) * lam.im = 0 := by
    have h' : (lam.re + 2) * lam.im + lam.im * (lam.re + 2) = 0 := by
      simpa [sq, Complex.mul_im, Complex.add_re, Complex.add_im] using congrArg Complex.im hsq
    linarith
  rcases mul_eq_zero.mp him with h2a | hb
  · linarith [(mul_eq_zero.mp h2a).resolve_left (by norm_num : (2 : ℝ) ≠ 0)]
  · exfalso; rw [hb] at hre; nlinarith [sq_nonneg (lam.re + 2)]

/-- `rohnMatrixWitness` is Hurwitz stable over `ℂ`. -/
theorem isHurwitzStable_rohnMatrixWitness : IsHurwitzStable rohnMatrixWitness := by
  rw [isHurwitzStable_iff]; intro lam hlam
  rcases (isEEigenvalue_iff _ _).mp hlam with ⟨x, hx⟩
  linarith [re_eq_neg_two_of_isComplexEigenvalue_rohnMatrixWitness
    ((isComplexEigenvalue_iff _ _).mpr ⟨x, isEEigenpair_two_imp_isComplexEigenpair hx⟩)]

/-- The symmetrization of `rohnMatrixWitness` equals `diagonal ![1, -5]`. -/
theorem symmetrize_rohnMatrixWitness :
    rohnMatrixWitness.symmetrize = diagonal (m := 2) ![(1 : ℝ), -5] := by
  rw [← ofMatrix_toMatrix rohnMatrixWitness.symmetrize,
    ← ofMatrix_toMatrix (diagonal (m := 2) ![(1 : ℝ), -5])]; congr 1
  rw [symmetrize_two_toMatrix, rohnMatrixWitness_def, toMatrix_ofMatrix]
  have hswap : (Matrix.of ![![(1 : ℝ), 4], ![-4, -5]])ᵀ = Matrix.of ![![1, -4], ![4, -5]] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [hswap]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [toMatrix_apply, diagonal_apply] <;> norm_num

/-- `(1, ![1, 0])` is a real Z-eigenpair of `rohnMatrixWitness.symmetrize`. -/
theorem isZEigenpair_symmetrize_rohnMatrixWitness :
    rohnMatrixWitness.symmetrize.IsZEigenpair 1 ![1, 0] := by
  rw [symmetrize_rohnMatrixWitness, isZEigenpair_iff]
  refine ⟨by norm_num [dotProduct, Fin.sum_univ_two], funext fun i ↦ ?_⟩
  rw [vecContract_diagonal (by decide : 0 < 2)]; fin_cases i <;> norm_num

/-- `rohnMatrixWitness.symmetrize` is not Z-Hurwitz stable. -/
theorem not_isZHurwitzStable_symmetrize_rohnMatrixWitness :
    ¬ IsZHurwitzStable rohnMatrixWitness.symmetrize := by
  rw [isZHurwitzStable_iff]; intro h
  linarith [h 1 ((isZEigenvalue_iff _ _).mpr ⟨![1, 0], isZEigenpair_symmetrize_rohnMatrixWitness⟩)]

end SingleTensorWitnesses

/-! ### Section 3: Interval Hurwitz and Z-Hurwitz stability characterizations -/

section IntervalStability
variable {m n : ℕ}

/-- Symmetrizing a singleton interval tensor `pure A` yields `pure A.symmetrize`. -/
@[simp] theorem symmetrizeInterval_pure (A : CubicTensor m n ℝ) :
    symmetrizeInterval (NonemptyInterval.pure A) = NonemptyInterval.pure A.symmetrize :=
  NonemptyInterval.ext (Prod.ext (fst_symmetrizeInterval _) (snd_symmetrizeInterval _))

/-- For even order `m` and positive dimension `0 < n`, the image of `signSet n` under
`tildeAuxTensor I` coincides with the image of `halfSignSet n hn`. -/
theorem image_tildeAuxTensor_signSet_eq_halfSignSet (hm : Even m) (hn : 0 < n)
    (I : IntervalTensor m n) :
    tildeAuxTensor I '' signSet n = tildeAuxTensor I '' halfSignSet n hn := by
  refine Set.Subset.antisymm ?_ (Set.image_mono (halfSignSet_subset_signSet n hn))
  rintro _ ⟨z, hz, rfl⟩
  rcases mem_signSet_iff_eq_one_or_neg_one.mp hz ⟨0, hn⟩ with h1 | hm1
  · exact ⟨z, ⟨hz, h1⟩, rfl⟩
  · refine ⟨-z, ⟨neg_mem_signSet hz, ?_⟩, tildeAuxTensor_neg_sign_of_even hm I z⟩
    simp only [Pi.neg_apply, hm1, neg_neg]

/-- For positive order `0 < m`, if `-I` is positive definite (without assuming `I` is symmetric),
then `I` is Z-Hurwitz stable. -/
theorem isIntervalZHurwitzStable_of_isIntervalPosDef_neg (hm : 0 < m) {I : IntervalTensor m n}
    (hpd : IsIntervalPosDef (-I)) : IsIntervalZHurwitzStable I := by
  rw [isIntervalZHurwitzStable_iff]; intro A hA
  exact isZHurwitzStable_of_isPosDef_neg hm
    ((isIntervalPosDef_iff (-I)).mp hpd (-A) (mem_neg_iff.mpr (by simpa only [neg_neg] using hA)))

/-- Symmetric interval Z-Hurwitz negation duality (`Even m`, `2 ≤ m`, `0 < n`): a symmetric
interval tensor `I` is Z-Hurwitz stable if and only if `-I` is positive definite. -/
theorem IsSymmetricTensor.isIntervalZHurwitzStable_iff_isIntervalPosDef_neg
    (hm_even : Even m) (hm : 2 ≤ m) (hn : 0 < n) {I : IntervalTensor m n}
    (hI : IsSymmetricTensor I) :
    IsIntervalZHurwitzStable I ↔ IsIntervalPosDef (-I) := by
  refine ⟨fun hstab ↦ ?_,
    isIntervalZHurwitzStable_of_isIntervalPosDef_neg (Nat.zero_lt_two.trans_le hm)⟩
  rw [isIntervalPosDef_iff_forall_auxTensor hm_even hm hn (-I)]; intro z hz
  rw [← neg_tildeAuxTensor_eq_auxTensor_neg I z]
  exact (isZHurwitzStable_iff_isPosDef_neg hm_even hm hn
    (hI.isSymmetric_tildeAuxTensor z)).mp
    ((isIntervalZHurwitzStable_iff I).mp hstab (tildeAuxTensor I z) (tildeAuxTensor_mem I hz))

/-- Necessity direction of negation duality for complex E-eigenvalue Hurwitz stability (`Even m`,
`2 ≤ m`, `0 < n`): if a symmetric interval tensor `I` is Hurwitz stable, then `-I` is positive
definite. -/
theorem IsSymmetricTensor.isIntervalPosDef_neg_of_isIntervalHurwitzStable
    (hm_even : Even m) (hm : 2 ≤ m) (hn : 0 < n) {I : IntervalTensor m n}
    (hI : IsSymmetricTensor I) (hstab : IsIntervalHurwitzStable I) :
    IsIntervalPosDef (-I) :=
  (hI.isIntervalZHurwitzStable_iff_isIntervalPosDef_neg hm_even hm hn).mp
    hstab.isIntervalZHurwitzStable

/-- For an order-2 interval tensor in positive dimension (`0 < n`), if `-I` is positive definite
(without assuming `I` is symmetric), then `I` is Hurwitz stable. -/
theorem isIntervalHurwitzStable_two_of_isIntervalPosDef_neg (hn : 0 < n) {I : IntervalTensor 2 n}
    (hpd : IsIntervalPosDef (-I)) : IsIntervalHurwitzStable I := by
  rw [isIntervalHurwitzStable_iff]; intro A hA
  exact isHurwitzStable_two_of_isPosDef_neg hn
    ((isIntervalPosDef_iff (-I)).mp hpd (-A) (mem_neg_iff.mpr (by simpa only [neg_neg] using hA)))

/-- Order-2 symmetric interval Hurwitz negation duality (`0 < n`): a symmetric order-2 interval
tensor `I` is Hurwitz stable if and only if `-I` is positive definite. -/
theorem IsSymmetricTensor.isIntervalHurwitzStable_two_iff_isIntervalPosDef_neg (hn : 0 < n)
    {I : IntervalTensor 2 n} (hI : IsSymmetricTensor I) :
    IsIntervalHurwitzStable I ↔ IsIntervalPosDef (-I) :=
  ⟨hI.isIntervalPosDef_neg_of_isIntervalHurwitzStable (by decide) (by decide) hn,
    isIntervalHurwitzStable_two_of_isIntervalPosDef_neg hn⟩

/-- For a symmetric order-2 interval tensor in positive dimension (`0 < n`), Hurwitz stability and
Z-Hurwitz stability coincide. -/
theorem IsSymmetricTensor.isIntervalHurwitzStable_two_iff_isIntervalZHurwitzStable (hn : 0 < n)
    {I : IntervalTensor 2 n} (hI : IsSymmetricTensor I) :
    IsIntervalHurwitzStable I ↔ IsIntervalZHurwitzStable I :=
  (hI.isIntervalHurwitzStable_two_iff_isIntervalPosDef_neg hn).trans
    (hI.isIntervalZHurwitzStable_iff_isIntervalPosDef_neg (by decide) (by decide) hn).symm

/-- Every dual auxiliary tensor `tildeAuxTensor I z` (`z ∈ signSet n`) of a Hurwitz stable interval
tensor `I` is Hurwitz stable. -/
theorem IsIntervalHurwitzStable.forall_tildeAuxTensor {I : IntervalTensor m n}
    (hI : IsIntervalHurwitzStable I) :
    ∀ z ∈ signSet n, IsHurwitzStable (tildeAuxTensor I z) :=
  fun z hz ↦ (isIntervalHurwitzStable_iff I).mp hI (tildeAuxTensor I z) (tildeAuxTensor_mem I hz)

/-- Every dual auxiliary tensor `tildeAuxTensor I z` (`z ∈ signSet n`) of a Z-Hurwitz stable
interval tensor `I` is Z-Hurwitz stable. -/
theorem IsIntervalZHurwitzStable.forall_tildeAuxTensor {I : IntervalTensor m n}
    (hI : IsIntervalZHurwitzStable I) :
    ∀ z ∈ signSet n, IsZHurwitzStable (tildeAuxTensor I z) :=
  fun z hz ↦ (isIntervalZHurwitzStable_iff I).mp hI (tildeAuxTensor I z) (tildeAuxTensor_mem I hz)

/-- Dual auxiliary sign-tensor characterization of Z-Hurwitz stability (`Even m`, `2 ≤ m`,
`0 < n`): a symmetric interval tensor `I` is Z-Hurwitz stable if and only if `tildeAuxTensor I z`
is Z-Hurwitz stable for every `z ∈ signSet n`. -/
theorem IsSymmetricTensor.isIntervalZHurwitzStable_iff_forall_tildeAuxTensor
    (hm_even : Even m) (hm : 2 ≤ m) (hn : 0 < n) {I : IntervalTensor m n}
    (hI : IsSymmetricTensor I) :
    IsIntervalZHurwitzStable I ↔
      ∀ z ∈ signSet n, IsZHurwitzStable (tildeAuxTensor I z) := by
  refine ⟨IsIntervalZHurwitzStable.forall_tildeAuxTensor, fun hall ↦ ?_⟩
  rw [hI.isIntervalZHurwitzStable_iff_isIntervalPosDef_neg hm_even hm hn,
    isIntervalPosDef_iff_forall_auxTensor hm_even hm hn (-I)]; intro z hz
  rw [← neg_tildeAuxTensor_eq_auxTensor_neg I z]
  exact (isZHurwitzStable_iff_isPosDef_neg hm_even hm hn
    (hI.isSymmetric_tildeAuxTensor z)).mp (hall z hz)

/-- `2 ^ (n - 1)`-tensor criterion for Z-Hurwitz stability of a symmetric interval tensor
(`Even m`, `2 ≤ m`, `0 < n`): `I` is Z-Hurwitz stable if and only if `tildeAuxTensor I z` is
Z-Hurwitz stable for all `z ∈ halfSignSet n hn`. -/
theorem IsSymmetricTensor.isIntervalZHurwitzStable_iff_forall_halfSignSet_tildeAuxTensor
    (hm_even : Even m) (hm : 2 ≤ m) (hn : 0 < n) {I : IntervalTensor m n}
    (hI : IsSymmetricTensor I) :
    IsIntervalZHurwitzStable I ↔
      ∀ z ∈ halfSignSet n hn, IsZHurwitzStable (tildeAuxTensor I z) := by
  rw [hI.isIntervalZHurwitzStable_iff_forall_tildeAuxTensor hm_even hm hn]
  refine ⟨fun h z hz ↦ h z (halfSignSet_subset_signSet n hn hz), fun h z hz ↦ ?_⟩
  have hmem : tildeAuxTensor I z ∈ tildeAuxTensor I '' halfSignSet n hn :=
    image_tildeAuxTensor_signSet_eq_halfSignSet hm_even hn I ▸ ⟨z, hz, rfl⟩
  rcases hmem with ⟨w, hw, hwz⟩; exact hwz ▸ h w hw

/-- Order-2 dual auxiliary sign-tensor characterization of Hurwitz stability (`0 < n`): a symmetric
order-2 interval tensor `I` is Hurwitz stable if and only if `tildeAuxTensor I z` is Hurwitz
stable for every `z ∈ signSet n`. -/
theorem IsSymmetricTensor.isIntervalHurwitzStable_two_iff_forall_tildeAuxTensor (hn : 0 < n)
    {I : IntervalTensor 2 n} (hI : IsSymmetricTensor I) :
    IsIntervalHurwitzStable I ↔
      ∀ z ∈ signSet n, IsHurwitzStable (tildeAuxTensor I z) := by
  refine ⟨IsIntervalHurwitzStable.forall_tildeAuxTensor, fun hall ↦ ?_⟩
  rw [hI.isIntervalHurwitzStable_two_iff_isIntervalZHurwitzStable hn,
    hI.isIntervalZHurwitzStable_iff_forall_tildeAuxTensor (by decide) (by decide) hn]
  exact fun z hz ↦ (hall z hz).isZHurwitzStable

/-- `2 ^ (n - 1)`-tensor criterion for Hurwitz stability of a symmetric order-2 interval tensor
(`0 < n`): `I` is Hurwitz stable if and only if `tildeAuxTensor I z` is Hurwitz stable for all
`z ∈ halfSignSet n hn`. -/
theorem IsSymmetricTensor.isIntervalHurwitzStable_two_iff_forall_halfSignSet_tildeAuxTensor
    (hn : 0 < n) {I : IntervalTensor 2 n} (hI : IsSymmetricTensor I) :
    IsIntervalHurwitzStable I ↔
      ∀ z ∈ halfSignSet n hn, IsHurwitzStable (tildeAuxTensor I z) := by
  rw [hI.isIntervalHurwitzStable_two_iff_forall_tildeAuxTensor hn]
  refine ⟨fun h z hz ↦ h z (halfSignSet_subset_signSet n hn hz), fun h z hz ↦ ?_⟩
  have hmem : tildeAuxTensor I z ∈ tildeAuxTensor I '' halfSignSet n hn :=
    image_tildeAuxTensor_signSet_eq_halfSignSet (by decide) hn I ▸ ⟨z, hz, rfl⟩
  rcases hmem with ⟨w, hw, hwz⟩; exact hwz ▸ h w hw

/-- For any (not necessarily symmetric) interval tensor `I` (`Even m`, `2 ≤ m`, `0 < n`), its
associated symmetric interval tensor `symmetrizeInterval I` is Z-Hurwitz stable if and only if `-I`
is positive definite. -/
theorem isIntervalZHurwitzStable_symmetrizeInterval_iff_isIntervalPosDef_neg
    (hm_even : Even m) (hm : 2 ≤ m) (hn : 0 < n) (I : IntervalTensor m n) :
    IsIntervalZHurwitzStable (symmetrizeInterval I) ↔ IsIntervalPosDef (-I) := by
  rw [(isSymmetricTensor_symmetrizeInterval I).isIntervalZHurwitzStable_iff_isIntervalPosDef_neg
      hm_even hm hn,
    ← symmetrizeInterval_neg, ← isIntervalPosDef_iff_symmetrizeInterval hm_even hm hn (-I)]

/-- For any (not necessarily symmetric) order-2 interval tensor `I` (`0 < n`), its associated
symmetric interval tensor `symmetrizeInterval I` is Hurwitz stable if and only if `-I` is positive
definite. -/
theorem isIntervalHurwitzStable_two_symmetrizeInterval_iff_isIntervalPosDef_neg
    (hn : 0 < n) (I : IntervalTensor 2 n) :
    IsIntervalHurwitzStable (symmetrizeInterval I) ↔ IsIntervalPosDef (-I) := by
  rw [(isSymmetricTensor_symmetrizeInterval I).isIntervalHurwitzStable_two_iff_isIntervalPosDef_neg
      hn,
    ← symmetrizeInterval_neg, ← isIntervalPosDef_iff_symmetrizeInterval (by decide) (by decide) hn]

/-- For even order `m ≥ 2` and positive dimension `0 < n`, if the associated symmetric interval
tensor `symmetrizeInterval I` is Z-Hurwitz stable, then `I` is Z-Hurwitz stable. -/
theorem isIntervalZHurwitzStable_of_symmetrizeInterval (hm_even : Even m) (hm : 2 ≤ m)
    (hn : 0 < n) {I : IntervalTensor m n} (hIs : IsIntervalZHurwitzStable (symmetrizeInterval I)) :
    IsIntervalZHurwitzStable I := by
  rw [isIntervalZHurwitzStable_iff]; intro A hA
  exact isZHurwitzStable_of_symmetrize hm_even hm hn
    ((isIntervalZHurwitzStable_iff _).mp hIs A.symmetrize (symmetrize_mem_symmetrizeInterval hA))

/-- For order `m = 2` and positive dimension `0 < n`, if the associated symmetric interval tensor
`symmetrizeInterval I` is Hurwitz stable, then `I` is Hurwitz stable. -/
theorem isIntervalHurwitzStable_two_of_symmetrizeInterval (hn : 0 < n) {I : IntervalTensor 2 n}
    (hIs : IsIntervalHurwitzStable (symmetrizeInterval I)) :
    IsIntervalHurwitzStable I := by
  rw [isIntervalHurwitzStable_iff]; intro A hA
  exact isHurwitzStable_two_of_symmetrize hn
    ((isIntervalHurwitzStable_iff _).mp hIs A.symmetrize (symmetrize_mem_symmetrizeInterval hA))

end IntervalStability

/-! ### Section 4: Interval counterexamples, Rohn's non-converse witness, and positive witnesses -/

section IntervalWitnesses

private lemma homogForm_const_four_two (c : ℝ) (y : Fin 2 → ℝ) :
    homogForm (fun _ : Fin 4 → Fin 2 ↦ c) y = c * (y 0 + y 1) ^ 4 := by
  rw [homogForm_def, ← Finset.mul_sum]; congr 1
  have hprod : (∏ _k : Fin 4, ∑ j : Fin 2, y j) =
      ∑ idx : Fin 4 → Fin 2, ∏ k : Fin 4, y (idx k) := by
    simpa [Fintype.piFinset_univ] using Fintype.prod_sum fun (_ : Fin 4) (j : Fin 2) ↦ y j
  rw [← hprod, Fin.sum_univ_two, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma bendixsonCounterexample_le_neg_identity (idx : Fin 4 → Fin 2) :
    bendixsonCounterexample idx ≤ (-identity 4 2 : CubicTensor 4 2 ℝ) idx := by
  have hall : (∀ k : Fin 4, idx k = idx ⟨0, by decide⟩) ↔
      (idx 1 = idx 0 ∧ idx 2 = idx 0 ∧ idx 3 = idx 0) :=
    ⟨fun h ↦ ⟨h 1, h 2, h 3⟩, fun h k ↦ by fin_cases k <;> simp [h]⟩
  simp only [bendixsonCounterexample_apply, countModeIdx_def, Fin.sum_univ_four, Pi.neg_apply,
    identity_apply, show 0 < 4 by decide, ↓reduceDIte, hall]
  have h0 := (idx 0).isLt; have h1 := (idx 1).isLt
  have h2 := (idx 2).isLt; have h3 := (idx 3).isLt
  rcases (by omega : idx 0 = 0 ∨ idx 0 = 1) with v0 | v0 <;>
  rcases (by omega : idx 1 = 0 ∨ idx 1 = 1) with v1 | v1 <;>
  rcases (by omega : idx 2 = 0 ∨ idx 2 = 1) with v2 | v2 <;>
  rcases (by omega : idx 3 = 0 ∨ idx 3 = 1) with v3 | v3 <;> simp [v0, v1, v2, v3]

/-- Non-singleton symmetric 4th-order, 2-dimensional interval tensor centered at
`bendixsonCounterexample` with uniform entrywise radius `1 / 16`, whose negation is interval
positive definite yet which is not Hurwitz stable over `ℂ`. -/
noncomputable def lemmaStaCounterexample : IntervalTensor 4 2 :=
  ofCenterRadius bendixsonCounterexample (fun _ ↦ (1 / 16 : ℝ)) (fun _ ↦ by norm_num)

theorem lemmaStaCounterexample_def : lemmaStaCounterexample =
    ofCenterRadius bendixsonCounterexample (fun _ ↦ (1 / 16 : ℝ)) (fun _ ↦ by norm_num) := rfl

/-- `lemmaStaCounterexample` is a symmetric interval tensor. -/
theorem isSymmetricTensor_lemmaStaCounterexample :
    IsSymmetricTensor lemmaStaCounterexample := by
  rw [lemmaStaCounterexample_def, isSymmetricTensor_ofCenterRadius_iff]
  exact ⟨isSymmetric_bendixsonCounterexample, (isSymmetric_iff _).mpr fun _ _ ↦ rfl⟩

/-- `lemmaStaCounterexample` has strictly non-degenerate entrywise intervals (`fst < snd`). -/
theorem fst_lt_snd_lemmaStaCounterexample (idx : Fin 4 → Fin 2) :
    lemmaStaCounterexample.fst idx < lemmaStaCounterexample.snd idx := by
  rw [lemmaStaCounterexample_def, fst_ofCenterRadius, snd_ofCenterRadius, Pi.sub_apply,
    Pi.add_apply]; linarith

/-- `lemmaStaCounterexample` is a genuine non-singleton interval tensor (`fst ≠ snd`). -/
theorem fst_ne_snd_lemmaStaCounterexample :
    lemmaStaCounterexample.fst ≠ lemmaStaCounterexample.snd := fun h ↦
  (fst_lt_snd_lemmaStaCounterexample (fun _ ↦ 0)).ne (congrFun h (fun _ ↦ 0))

/-- `-lemmaStaCounterexample` is interval positive definite. -/
theorem isIntervalPosDef_neg_lemmaStaCounterexample :
    IsIntervalPosDef (-lemmaStaCounterexample) := by
  rw [isIntervalPosDef_iff_forall_halfSignSet (by decide) (by decide) (by decide)]
  intro z hz; rw [isPosDef_iff]; intro x hx
  rw [auxTensor_def, lemmaStaCounterexample_def, neg_ofCenterRadius, center_ofCenterRadius,
    radius_ofCenterRadius, homogForm_sub, homogForm_neg_bendixsonCounterexample,
    homogForm_allModeMatrixProd, homogForm_const_four_two]
  set y : Fin 2 → ℝ := (signDiag z)ᵀ *ᵥ x with hy_def
  have hy_pow (i : Fin 2) : y i ^ 4 = x i ^ 4 := by
    have hy_coord : y i = z i * x i := by
      rw [hy_def, signDiag_transpose, signDiag_def, Matrix.mulVec_diagonal]
    have hz2 : z i ^ 2 = 1 := by rw [sq, mul_self_of_mem_signSet hz.1 i]
    have hz4 : z i ^ 4 = 1 := by linear_combination (z i ^ 2 + 1) * hz2
    rw [hy_coord, mul_pow, hz4, one_mul]
  have hquartic : (y 0 + y 1) ^ 4 ≤ 8 * (x 0 ^ 4 + x 1 ^ 4) := by
    rw [← hy_pow 0, ← hy_pow 1]
    linarith [sq_nonneg ((y 0 - y 1) ^ 2), sq_nonneg (y 0 ^ 2 - y 1 ^ 2),
      show 8 * (y 0 ^ 4 + y 1 ^ 4) - (y 0 + y 1) ^ 4 =
        ((y 0 - y 1) ^ 2) ^ 2 + 6 * (y 0 ^ 2 - y 1 ^ 2) ^ 2 by ring]
  have hsum_pos : 0 < x 0 ^ 4 + x 1 ^ 4 := by
    by_cases h0 : x 0 = 0
    · have h1 : x 1 ≠ 0 := fun h1 ↦ hx (funext fun i ↦ by fin_cases i <;> assumption)
      exact add_pos_of_nonneg_of_pos (by positivity) (Even.pow_pos (by decide) h1)
    · exact add_pos_of_pos_of_nonneg (Even.pow_pos (by decide) h0) (by positivity)
  nlinarith [sq_nonneg (x 0 * x 1)]

/-- `lemmaStaCounterexample` is interval Z-Hurwitz stable. -/
theorem isIntervalZHurwitzStable_lemmaStaCounterexample :
    IsIntervalZHurwitzStable lemmaStaCounterexample :=
  isIntervalZHurwitzStable_of_isIntervalPosDef_neg (by decide)
    isIntervalPosDef_neg_lemmaStaCounterexample

/-- `lemmaStaCounterexample` is not interval Hurwitz stable over `ℂ`, refuting the sufficiency
direction of negation duality for complex E-eigenvalues at `m = 4`. -/
theorem not_isIntervalHurwitzStable_lemmaStaCounterexample :
    ¬ IsIntervalHurwitzStable lemmaStaCounterexample := by
  rw [isIntervalHurwitzStable_iff]; intro h
  have hc : bendixsonCounterexample ∈ lemmaStaCounterexample := by
    have hmem := center_mem lemmaStaCounterexample
    rwa [lemmaStaCounterexample_def, center_ofCenterRadius] at hmem
  exact not_isHurwitzStable_bendixsonCounterexample (h bendixsonCounterexample hc)

/-- Non-singleton symmetric 4th-order, 2-dimensional interval tensor `[bendixsonCounterexample,
-identity 4 2]`, whose dual auxiliary tensors `tildeAuxTensor _ z` for `z ∈ signSet 2` all equal
`-identity 4 2` (and hence are Hurwitz stable) while the interval tensor itself is not Hurwitz
stable. -/
def tildeAuxHurwitzCounterexample : IntervalTensor 4 2 :=
  ⟨(bendixsonCounterexample, -identity 4 2), by exact bendixsonCounterexample_le_neg_identity⟩

theorem tildeAuxHurwitzCounterexample_def :
    tildeAuxHurwitzCounterexample.fst = bendixsonCounterexample ∧
      tildeAuxHurwitzCounterexample.snd = -identity 4 2 := ⟨rfl, rfl⟩

@[simp, grind =] theorem fst_tildeAuxHurwitzCounterexample :
    tildeAuxHurwitzCounterexample.fst = bendixsonCounterexample := rfl

@[simp, grind =] theorem snd_tildeAuxHurwitzCounterexample :
    tildeAuxHurwitzCounterexample.snd = -identity 4 2 := rfl

/-- `tildeAuxHurwitzCounterexample` is a symmetric interval tensor. -/
theorem isSymmetricTensor_tildeAuxHurwitzCounterexample :
    IsSymmetricTensor tildeAuxHurwitzCounterexample := by
  rw [isSymmetricTensor_iff_endpoints, fst_tildeAuxHurwitzCounterexample,
    snd_tildeAuxHurwitzCounterexample]
  exact ⟨isSymmetric_bendixsonCounterexample, isSymmetric_neg (isDiagonal_identity 4 2).isSymmetric⟩

/-- `tildeAuxHurwitzCounterexample` is a genuine non-singleton interval tensor (`fst ≠ snd`). -/
theorem fst_ne_snd_tildeAuxHurwitzCounterexample :
    tildeAuxHurwitzCounterexample.fst ≠ tildeAuxHurwitzCounterexample.snd := by
  intro h; have h0 := congrFun h (fun _ ↦ 0)
  simp only [fst_tildeAuxHurwitzCounterexample, snd_tildeAuxHurwitzCounterexample,
    bendixsonCounterexample_apply, countModeIdx_const, ↓reduceIte, Pi.neg_apply,
    identity_apply_const (by decide : 0 < 4)] at h0
  norm_num at h0

/-- For every sign vector `z ∈ signSet 2`, the dual auxiliary tensor
`tildeAuxTensor tildeAuxHurwitzCounterexample z` equals `-identity 4 2`. -/
theorem tildeAuxTensor_tildeAuxHurwitzCounterexample {z : Fin 2 → ℝ} (hz : z ∈ signSet 2) :
    tildeAuxTensor tildeAuxHurwitzCounterexample z = -identity 4 2 := by
  funext idx
  have hz0 := mem_signSet_iff_eq_one_or_neg_one.mp hz 0
  have hz1 := mem_signSet_iff_eq_one_or_neg_one.mp hz 1
  have hall : (∀ k : Fin 4, idx k = idx ⟨0, by decide⟩) ↔
      (idx 1 = idx 0 ∧ idx 2 = idx 0 ∧ idx 3 = idx 0) :=
    ⟨fun h ↦ ⟨h 1, h 2, h 3⟩, fun h k ↦ by fin_cases k <;> simp [h]⟩
  rw [tildeAuxTensor_apply, center_apply, radius_apply, fst_tildeAuxHurwitzCounterexample,
    snd_tildeAuxHurwitzCounterexample, bendixsonCounterexample_apply, countModeIdx_def,
    Fin.sum_univ_four, Fin.prod_univ_four, Pi.neg_apply, identity_apply]
  simp only [show 0 < 4 by decide, ↓reduceDIte, hall]
  have h0 := (idx 0).isLt; have h1 := (idx 1).isLt
  have h2 := (idx 2).isLt; have h3 := (idx 3).isLt
  rcases (by omega : idx 0 = 0 ∨ idx 0 = 1) with v0 | v0 <;>
  rcases (by omega : idx 1 = 0 ∨ idx 1 = 1) with v1 | v1 <;>
  rcases (by omega : idx 2 = 0 ∨ idx 2 = 1) with v2 | v2 <;>
  rcases (by omega : idx 3 = 0 ∨ idx 3 = 1) with v3 | v3 <;>
  rcases hz0 with z0 | z0 <;> rcases hz1 with z1 | z1 <;>
  simp [v0, v1, v2, v3, z0, z1] <;> norm_num

/-- Every dual auxiliary tensor `tildeAuxTensor tildeAuxHurwitzCounterexample z` (`z ∈ signSet 2`)
is Hurwitz stable over `ℂ`. -/
theorem forall_signSet_isHurwitzStable_tildeAuxHurwitzCounterexample :
    ∀ z ∈ signSet 2, IsHurwitzStable (tildeAuxTensor tildeAuxHurwitzCounterexample z) := by
  intro z hz; rw [tildeAuxTensor_tildeAuxHurwitzCounterexample hz]
  exact isHurwitzStable_neg_identity_four_two

/-- `tildeAuxHurwitzCounterexample` is not interval Hurwitz stable over `ℂ`, refuting the
sufficiency direction of the dual auxiliary-tensor criterion for complex E-eigenvalues at
`m = 4`. -/
theorem not_isIntervalHurwitzStable_tildeAuxHurwitzCounterexample :
    ¬ IsIntervalHurwitzStable tildeAuxHurwitzCounterexample := by
  rw [isIntervalHurwitzStable_iff]; intro h
  exact not_isHurwitzStable_bendixsonCounterexample
    (h bendixsonCounterexample (fst_mem tildeAuxHurwitzCounterexample))

/-- The symmetrized singleton interval `symmetrizeInterval (pure symmetrizeHurwitzCounterexample)`
is Hurwitz stable over `ℂ`. -/
theorem isIntervalHurwitzStable_symmetrizeInterval_symmetrizeHurwitzCounterexample :
    IsIntervalHurwitzStable (symmetrizeInterval (NonemptyInterval.pure
      symmetrizeHurwitzCounterexample)) := by
  rw [symmetrizeInterval_pure, symmetrize_symmetrizeHurwitzCounterexample,
    isIntervalHurwitzStable_pure_iff]
  exact isHurwitzStable_neg_identity_four_two

/-- `pure symmetrizeHurwitzCounterexample` is not interval Hurwitz stable over `ℂ`, showing that
symmetrized interval Hurwitz stability does not imply interval Hurwitz stability for complex
E-eigenvalues at `m = 4`. -/
theorem not_isIntervalHurwitzStable_pure_symmetrizeHurwitzCounterexample :
    ¬ IsIntervalHurwitzStable (NonemptyInterval.pure symmetrizeHurwitzCounterexample) := by
  rw [isIntervalHurwitzStable_pure_iff]; exact not_isHurwitzStable_symmetrizeHurwitzCounterexample

/-- Rohn's singleton order-2 interval matrix `pure rohnMatrixWitness` is interval Hurwitz stable. -/
theorem isIntervalHurwitzStable_pure_rohnMatrixWitness :
    IsIntervalHurwitzStable (NonemptyInterval.pure rohnMatrixWitness) :=
  (isIntervalHurwitzStable_pure_iff rohnMatrixWitness).mpr isHurwitzStable_rohnMatrixWitness

/-- The symmetrized order-2 interval matrix `symmetrizeInterval (pure rohnMatrixWitness)` is not
interval Z-Hurwitz stable. -/
theorem not_isIntervalZHurwitzStable_symmetrizeInterval_pure_rohnMatrixWitness :
    ¬ IsIntervalZHurwitzStable (symmetrizeInterval (NonemptyInterval.pure rohnMatrixWitness)) := by
  rw [symmetrizeInterval_pure, isIntervalZHurwitzStable_pure_iff]
  exact not_isZHurwitzStable_symmetrize_rohnMatrixWitness

/-- Rohn's order-2 non-converse witness: `pure rohnMatrixWitness` is interval Hurwitz stable, yet
its associated symmetric interval tensor `symmetrizeInterval (pure rohnMatrixWitness)` is not
interval Hurwitz stable. -/
theorem not_isIntervalHurwitzStable_symmetrizeInterval_pure_rohnMatrixWitness :
    ¬ IsIntervalHurwitzStable (symmetrizeInterval (NonemptyInterval.pure rohnMatrixWitness)) :=
  fun h ↦ not_isIntervalZHurwitzStable_symmetrizeInterval_pure_rohnMatrixWitness
    h.isIntervalZHurwitzStable

/-- `-posDefIntervalWitness` is a symmetric 4th-order, 2-dimensional interval tensor. -/
theorem isSymmetricTensor_neg_posDefIntervalWitness :
    IsSymmetricTensor (-posDefIntervalWitness) := by
  rw [isSymmetricTensor_neg_iff, posDefIntervalWitness_def, isSymmetricTensor_ofCenterRadius_iff]
  exact ⟨(isDiagonal_identity 4 2).isSymmetric, (isSymmetric_iff _).mpr fun _ _ ↦ rfl⟩

/-- Entrywise strict inequality `fst < snd` for `-posDefIntervalWitness`. -/
theorem fst_lt_snd_neg_posDefIntervalWitness (idx : Fin 4 → Fin 2) :
    (-posDefIntervalWitness).fst idx < (-posDefIntervalWitness).snd idx := by
  rw [NonemptyInterval.fst_neg, NonemptyInterval.snd_neg, Pi.neg_apply, Pi.neg_apply,
    neg_lt_neg_iff]
  exact fst_lt_snd_posDefIntervalWitness idx

/-- The vertex set of `-posDefIntervalWitness` contains `65536` extreme 4th-order tensors. -/
theorem natCard_vertexSet_neg_posDefIntervalWitness :
    Nat.card (vertexSet (-posDefIntervalWitness)) = 65536 := by
  rw [natCard_vertexSet_eq_of_lt fst_lt_snd_neg_posDefIntervalWitness]; norm_num

/-- Non-degenerate 4th-order, 2-dimensional Z-Hurwitz stable interval tensor witness with `65536`
extreme vertices. -/
theorem isIntervalZHurwitzStable_neg_posDefIntervalWitness :
    IsIntervalZHurwitzStable (-posDefIntervalWitness) :=
  isIntervalZHurwitzStable_of_isIntervalPosDef_neg (by decide)
    (by simpa only [neg_neg] using isIntervalPosDef_posDefIntervalWitness)

/-- Concrete non-singleton symmetric order-2, dimension-2 interval tensor centered at
`-identity 2 2` with uniform entrywise radius `1 / 4`. -/
noncomputable def hurwitzMatrixIntervalWitness : IntervalTensor 2 2 :=
  ofCenterRadius (-identity 2 2) (fun _ ↦ (1 / 4 : ℝ)) (fun _ ↦ by norm_num)

theorem hurwitzMatrixIntervalWitness_def : hurwitzMatrixIntervalWitness =
    ofCenterRadius (-identity 2 2) (fun _ ↦ (1 / 4 : ℝ)) (fun _ ↦ by norm_num) := rfl

/-- `hurwitzMatrixIntervalWitness` is a symmetric order-2 interval tensor. -/
theorem isSymmetricTensor_hurwitzMatrixIntervalWitness :
    IsSymmetricTensor hurwitzMatrixIntervalWitness := by
  rw [hurwitzMatrixIntervalWitness_def, isSymmetricTensor_ofCenterRadius_iff]
  exact ⟨isSymmetric_neg (isDiagonal_identity 2 2).isSymmetric,
    (isSymmetric_iff _).mpr fun _ _ ↦ rfl⟩

/-- Every entrywise interval of `hurwitzMatrixIntervalWitness` is strictly non-degenerate
(`fst < snd`). -/
theorem fst_lt_snd_hurwitzMatrixIntervalWitness (idx : Fin 2 → Fin 2) :
    hurwitzMatrixIntervalWitness.fst idx < hurwitzMatrixIntervalWitness.snd idx := by
  rw [hurwitzMatrixIntervalWitness_def, fst_ofCenterRadius, snd_ofCenterRadius, Pi.sub_apply,
    Pi.add_apply]; linarith

/-- `hurwitzMatrixIntervalWitness` is a genuine non-singleton interval tensor (`fst ≠ snd`). -/
theorem fst_ne_snd_hurwitzMatrixIntervalWitness :
    hurwitzMatrixIntervalWitness.fst ≠ hurwitzMatrixIntervalWitness.snd := fun h ↦
  (fst_lt_snd_hurwitzMatrixIntervalWitness (fun _ ↦ 0)).ne (congrFun h (fun _ ↦ 0))

/-- Verification that the non-singleton symmetric interval matrix `hurwitzMatrixIntervalWitness` is
Hurwitz stable over `ℂ` by checking its `2 ^ (2 - 1) = 2` dual auxiliary tensors indexed by
`halfSignSet 2`. -/
theorem isIntervalHurwitzStable_hurwitzMatrixIntervalWitness :
    IsIntervalHurwitzStable hurwitzMatrixIntervalWitness := by
  have hsym := isSymmetricTensor_hurwitzMatrixIntervalWitness
  rw [hsym.isIntervalHurwitzStable_two_iff_forall_halfSignSet_tildeAuxTensor (by decide)]
  intro z hz
  rw [isHurwitzStable_two_iff_isPosDef_neg (by decide) (hsym.isSymmetric_tildeAuxTensor z),
    isPosDef_iff]; intro x hx
  rw [tildeAuxTensor_def, hurwitzMatrixIntervalWitness_def, center_ofCenterRadius,
    radius_ofCenterRadius, neg_add_rev, neg_neg, add_comm, ← sub_eq_add_neg, homogForm_sub,
    identity_def, homogForm_diagonal (by decide : 0 < 2), Fin.sum_univ_two, one_mul, one_mul,
    homogForm_allModeMatrixProd]
  set y : Fin 2 → ℝ := (signDiag z)ᵀ *ᵥ x with hy_def
  have hconst : homogForm (fun _ : Fin 2 → Fin 2 ↦ (1 / 4 : ℝ)) y = (1 / 4) * (y 0 + y 1) ^ 2 := by
    rw [homogForm_two_eq_dotProduct_mulVec]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, toMatrix_apply]; ring
  rw [hconst]
  have hy_sq (i : Fin 2) : y i ^ 2 = x i ^ 2 := by
    have hy_coord : y i = z i * x i := by
      rw [hy_def, signDiag_transpose, signDiag_def, Matrix.mulVec_diagonal]
    rw [hy_coord, mul_pow, sq (z i), mul_self_of_mem_signSet hz.1 i, one_mul]
  have hquad : (y 0 + y 1) ^ 2 ≤ 2 * (x 0 ^ 2 + x 1 ^ 2) := by
    rw [← hy_sq 0, ← hy_sq 1]; nlinarith [sq_nonneg (y 0 - y 1)]
  linarith [add_sq_pos_of_ne_zero hx]

end IntervalWitnesses

end Papers.arxiv_2509_11540
