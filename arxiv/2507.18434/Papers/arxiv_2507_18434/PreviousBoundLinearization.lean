module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro González Nevado, "Guessing
   sequences of eigenvectors for LMPs defining spectrahedral relaxations of Eulerian rigidly
   convex sets", arXiv:2507.18434v1, https://arxiv.org/abs/2507.18434. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Papers.arxiv_2507_18434.BoundExpressions
public import Papers.arxiv_2507_18434.RelaxationAndLForms

import PaperLib.Optimization.Conic.RealZeroStability
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Univariate Spectrahedral Root Bound and Previous Guess Vector Linearization

Formalization of the Worpitzky closed-form coefficients of `eulerianUnivariate` up to degree $3$,
the univariate $2 \times 2$ spectrahedral relaxation bound `univariateRelaxationBound n` for the
extreme Eulerian roots, and Lemma 9.1 (the explicit diagonal quadratic-form identities `prevD n y`
and `prevN n y` for the previous sign-pattern guess vector `prevGuessVector n y` and the resulting
root bounds) from Alejandro González Nevado, *Guessing sequences of eigenvectors for LMPs defining
spectrahedral relaxations of Eulerian rigidly convex sets* (`arXiv:2507.18434v1`), under standard
Lean axioms.

## Main declarations

* **Univariate Worpitzky coefficients and relaxation root bound**:
  `coeff_eulerianUnivariate_one`, `coeff_eulerianUnivariate_two`, `coeff_eulerianUnivariate_three`,
  `finOneEulerianUnivariate`, `isRealZero_finOne_eulerianUnivariate`,
  `rightmostEulerianRoot_mem_rigidlyConvexSet_finOne`, `dotProduct_schweighoferConstMatrix_finOne`,
  `dotProduct_schweighoferCoordMatrix_finOne`, `univariateRelaxationBound_pos`,
  `univariateRelaxationBound_le_abs_leftmostEulerianRoot`,
  `neg_inv_univariateRelaxationBound_le_rightmostEulerianRoot`.
* **Lemma 9.1 quadratic forms and previous linearized root bound**:
  `dotProduct_prevGuessVector_constMatrix`, `dotProduct_prevGuessVector_diagCoordMatrix`,
  `prevD_pos_of_prevN_pos`, `neg_prevD_div_prevN_le_rightmostEulerianRoot`,
  `prevN_div_prevD_le_abs_leftmostEulerianRoot`.

## Source correspondence

* `main.tex:475–482` (Section 9, Lemma 9.1):
  `dotProduct_prevGuessVector_constMatrix`, `dotProduct_prevGuessVector_diagCoordMatrix`,
  `neg_prevD_div_prevN_le_rightmostEulerianRoot`, `prevN_div_prevD_le_abs_leftmostEulerianRoot`.
* `main.tex:484` & Sections 12--13: `coeff_eulerianUnivariate_one`,
  `coeff_eulerianUnivariate_two`, `coeff_eulerianUnivariate_three`,
  `univariateRelaxationBound_le_abs_leftmostEulerianRoot`,
  `neg_inv_univariateRelaxationBound_le_rightmostEulerianRoot`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_18434

open scoped Matrix

/-! ### 1. Worpitzky Closed Forms for Coefficients 1..3 and Univariate Root Bound -/

section UnivariateRelaxationBound

/-- Worpitzky closed form for the linear coefficient `(eulerianUnivariate n).coeff 1`. -/
theorem coeff_eulerianUnivariate_one (n : ℕ) :
    (eulerianUnivariate n).coeff 1 = univEulerianCoeff1 n := by
  rw [coeff_eulerianUnivariate, univEulerianCoeff1_apply]
  induction n with
  | zero =>
    rw [Nat.eulerianNumber_eq_zero_of_le (by decide) (by decide)]
    norm_num
  | succ n ih =>
    rw [Nat.eulerianNumber_succ_succ (n + 1) 0, Nat.eulerianNumber_succ_zero]
    push_cast
    rw [ih, pow_succ']
    ring

/-- Worpitzky closed form for the quadratic coefficient `(eulerianUnivariate n).coeff 2`. -/
theorem coeff_eulerianUnivariate_two (n : ℕ) :
    (eulerianUnivariate n).coeff 2 = univEulerianCoeff2 n := by
  rw [coeff_eulerianUnivariate, univEulerianCoeff2_apply]
  induction n with
  | zero =>
    rw [Nat.eulerianNumber_eq_zero_of_le (by decide) (by decide)]
    norm_num
  | succ n ih =>
    have h1 := coeff_eulerianUnivariate_one n
    rw [coeff_eulerianUnivariate, univEulerianCoeff1_apply] at h1
    rw [Nat.eulerianNumber_succ_succ (n + 1) 1, Nat.add_sub_cancel]
    push_cast
    rw [ih, h1, pow_succ', pow_succ']
    ring

/-- Worpitzky closed form for the cubic coefficient `(eulerianUnivariate n).coeff 3`. -/
theorem coeff_eulerianUnivariate_three (n : ℕ) :
    (eulerianUnivariate n).coeff 3 = univEulerianCoeff3 n := by
  rw [coeff_eulerianUnivariate, univEulerianCoeff3_apply]
  induction n with
  | zero =>
    rw [Nat.eulerianNumber_eq_zero_of_le (by decide) (by decide)]
    norm_num
  | succ n ih =>
    rcases n with _ | m
    · rw [Nat.eulerianNumber_eq_zero_of_le (by decide) (by decide)]
      norm_num
    · have h2 := coeff_eulerianUnivariate_two (m + 1)
      rw [coeff_eulerianUnivariate, univEulerianCoeff2_apply] at h2
      rw [Nat.eulerianNumber_succ_succ (m + 2) 2, Nat.add_sub_cancel]
      push_cast
      rw [ih, h2]
      push_cast
      simp only [pow_succ']
      ring

/-- The univariate Eulerian polynomial `eulerianUnivariate n` viewed in `MvPolynomial (Fin 1) ℝ`.
-/
noncomputable def finOneEulerianUnivariate (n : ℕ) : MvPolynomial (Fin 1) ℝ :=
  (MvPolynomial.uniqueAlgEquiv ℝ (Fin 1)).symm (eulerianUnivariate n)

/-- Definitional formula for `finOneEulerianUnivariate`. -/
theorem finOneEulerianUnivariate_def (n : ℕ) :
    finOneEulerianUnivariate n =
      (MvPolynomial.uniqueAlgEquiv ℝ (Fin 1)).symm (eulerianUnivariate n) := by
  rfl

/-- Coefficient extraction on `finOneEulerianUnivariate n`. -/
theorem coeff_finOneEulerianUnivariate (n k : ℕ) :
    (finOneEulerianUnivariate n).coeff (Finsupp.single 0 k) =
      (eulerianUnivariate n).coeff k := by
  rw [finOneEulerianUnivariate_def, MvPolynomial.coeff_uniqueAlgEquiv_symm]
  simp

/-- Evaluation formula for `finOneEulerianUnivariate n` on `Fin 1 → ℝ`. -/
@[simp, grind =]
theorem eval_finOneEulerianUnivariate (n : ℕ) (a : Fin 1 → ℝ) :
    MvPolynomial.eval a (finOneEulerianUnivariate n) = (eulerianUnivariate n).eval (a 0) := by
  rw [finOneEulerianUnivariate_def]
  exact MvPolynomial.eval₂_uniqueAlgEquiv_symm (φ := RingHom.id ℝ) (a := a)

private lemma aeval_complex_finOneEulerianUnivariate (n : ℕ) (a : Fin 1 → ℂ) :
    MvPolynomial.aeval a (finOneEulerianUnivariate n) =
      Polynomial.aeval (a 0) (eulerianUnivariate n) := by
  rw [finOneEulerianUnivariate_def, MvPolynomial.aeval_def,
    MvPolynomial.eval₂_uniqueAlgEquiv_symm, Polynomial.aeval_def]
  rfl

/-- Total degree of `finOneEulerianUnivariate n`. -/
@[simp, grind =]
theorem totalDegree_finOneEulerianUnivariate (n : ℕ) :
    (finOneEulerianUnivariate n).totalDegree = n := by
  classical
  apply le_antisymm
  · rw [MvPolynomial.totalDegree]
    refine Finset.sup_le fun d hd ↦ ?_
    rw [MvPolynomial.mem_support_iff,
      show d = Finsupp.single 0 (d 0) from Finsupp.unique_single d,
      coeff_finOneEulerianUnivariate] at hd
    have hdeg := (Polynomial.le_natDegree_of_ne_zero hd).trans_eq (natDegree_eulerianUnivariate n)
    conv_lhs => rw [Finsupp.unique_single d]
    simpa [Finsupp.sum_single_index] using hdeg
  · have hsupp : Finsupp.single (0 : Fin 1) n ∈ (finOneEulerianUnivariate n).support := by
      rw [MvPolynomial.mem_support_iff, coeff_finOneEulerianUnivariate,
        coeff_eulerianUnivariate_self]
      exact one_ne_zero
    simpa using MvPolynomial.le_totalDegree hsupp

/-- `finOneEulerianUnivariate n` is a real-zero polynomial in one variable. -/
theorem isRealZero_finOne_eulerianUnivariate (n : ℕ) :
    (finOneEulerianUnivariate n).IsRealZero := by
  rw [MvPolynomial.isRealZero_iff_forall_aeval_im_eq_zero]
  refine ⟨?_, ?_⟩
  · rw [eval_finOneEulerianUnivariate, Pi.zero_apply, eval_zero_eulerianUnivariate]
    exact one_pos
  intro a z hz
  rw [aeval_complex_finOneEulerianUnivariate] at hz
  by_cases ha0 : a 0 = 0
  · rw [ha0, Complex.ofReal_zero, mul_zero] at hz
    have h0 : Polynomial.aeval (0 : ℂ) (eulerianUnivariate n) = (1 : ℂ) := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero, coeff_eulerianUnivariate_zero, map_one]
    rw [h0] at hz
    exact absurd hz one_ne_zero
  · have hza_im : (z * (a 0 : ℂ)).im = 0 := by
      by_contra him
      have hhyp := isRealHyperbolic_eulerianUnivariate n
      have hne := eulerianUnivariate_ne_zero n
      rcases lt_or_gt_of_ne him with hneg | hpos
      · have hconj : Polynomial.aeval (star (z * (a 0 : ℂ))) (eulerianUnivariate n) = 0 := by
          rw [show star (z * (a 0 : ℂ)) = starRingEnd ℂ (z * (a 0 : ℂ)) from rfl,
            Polynomial.aeval_conj, hz, map_zero]
        have hconj_pos : 0 < (star (z * (a 0 : ℂ))).im := by
          simp only [Complex.star_def, Complex.conj_im]
          linarith
        exact hhyp.aeval_ne_zero_of_im_pos hne hconj_pos hconj
      · exact hhyp.aeval_ne_zero_of_im_pos hne hpos hz
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add] at hza_im
    exact (mul_eq_zero.mp hza_im).resolve_right ha0

/-- For `1 ≤ n`, `![rightmostEulerianRoot n]` belongs to the closed rigidly convex set of
`finOneEulerianUnivariate n`. -/
theorem rightmostEulerianRoot_mem_rigidlyConvexSet_finOne {n : ℕ} (hn : 1 ≤ n) :
    ![rightmostEulerianRoot n] ∈ (finOneEulerianUnivariate n).rigidlyConvexSet := by
  rw [← MvPolynomial.closure_openRigidlyConvexSet (isRealZero_finOne_eulerianUnivariate n)]
  let x₀ : ℝ := rightmostEulerianRoot n
  have hx₀_neg : x₀ < 0 := rightmostEulerianRoot_lt_zero hn
  let seq : ℕ → Fin 1 → ℝ := fun m _ ↦ (1 - ((m : ℝ) + 1)⁻¹) * x₀
  have hmem : ∀ m : ℕ, seq m ∈ (finOneEulerianUnivariate n).openRigidlyConvexSet := fun m ↦ by
    rw [MvPolynomial.mem_openRigidlyConvexSet_iff]
    intro r ⟨hr0, hr1⟩
    have hm_pos : (0 : ℝ) < ((m : ℝ) + 1)⁻¹ := by positivity
    have hm_le : ((m : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    rw [MvPolynomial.eval_rayPoly, eval_finOneEulerianUnivariate]
    simp only [Pi.smul_apply, smul_eq_mul]
    dsimp [seq]
    by_cases hr0' : r = 0
    · rw [hr0', zero_mul, eval_zero_eulerianUnivariate]
      exact one_ne_zero
    · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr0')
      have hcoef_lt : r * (1 - ((m : ℝ) + 1)⁻¹) < 1 := by
        have h1 : 1 - ((m : ℝ) + 1)⁻¹ < 1 := by linarith
        nlinarith
      intro hroot
      have hle := le_rightmostEulerianRoot_of_eval_eq_zero hn hroot
      have hgt : x₀ < r * ((1 - ((m : ℝ) + 1)⁻¹) * x₀) := by nlinarith
      exact absurd hle (not_le.mpr hgt)
  have hinv : Filter.Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) := by
    simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have htend : Filter.Tendsto seq Filter.atTop (nhds ![x₀]) := by
    rw [tendsto_pi_nhds]
    intro i
    have h1 : Filter.Tendsto (fun m : ℕ ↦ (1 - ((m : ℝ) + 1)⁻¹) * x₀) Filter.atTop
        (nhds ((1 - 0) * x₀)) :=
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).mul (tendsto_const_nhds (x := x₀))
    fin_cases i
    simpa [seq] using h1
  exact mem_closure_of_tendsto htend (Filter.Eventually.of_forall hmem)

private lemma eval_zero_finOneEulerianUnivariate (n : ℕ) :
    MvPolynomial.eval 0 (finOneEulerianUnivariate n) = 1 := by
  rw [eval_finOneEulerianUnivariate, Pi.zero_apply, eval_zero_eulerianUnivariate]

private lemma schweighoferLForm_finOne_X (n : ℕ) :
    MvPolynomial.schweighoferLForm (finOneEulerianUnivariate n) (MvPolynomial.X 0) = univL1 n := by
  rw [MvPolynomial.schweighoferLForm_X (eval_zero_finOneEulerianUnivariate n),
    coeff_finOneEulerianUnivariate, coeff_eulerianUnivariate_one, univL1_apply]

private lemma schweighoferLForm_finOne_X_sq (n : ℕ) :
    MvPolynomial.schweighoferLForm (finOneEulerianUnivariate n) (MvPolynomial.X 0 ^ 2) =
      univL2 n := by
  rw [MvPolynomial.schweighoferLForm_X_sq (eval_zero_finOneEulerianUnivariate n),
    coeff_finOneEulerianUnivariate, coeff_finOneEulerianUnivariate,
    coeff_eulerianUnivariate_two, coeff_eulerianUnivariate_one, univL2_apply]

private lemma schweighoferLForm_finOne_X_cube (n : ℕ) :
    MvPolynomial.schweighoferLForm (finOneEulerianUnivariate n) (MvPolynomial.X 0 ^ 3) =
      univL3 n := by
  rw [MvPolynomial.schweighoferLForm_X_cube (eval_zero_finOneEulerianUnivariate n),
    coeff_finOneEulerianUnivariate, coeff_finOneEulerianUnivariate,
    coeff_finOneEulerianUnivariate, coeff_eulerianUnivariate_three,
    coeff_eulerianUnivariate_two, coeff_eulerianUnivariate_one, univL3_apply]

/-- Quadratic evaluation of the constant matrix of Schweighofer's univariate relaxation of
`eulerianUnivariate n`. -/
theorem dotProduct_schweighoferConstMatrix_finOne (n : ℕ) (y : ℝ) :
    dotProduct (Option.elim' y fun _ ↦ 1)
        ((MvPolynomial.schweighoferConstMatrix (finOneEulerianUnivariate n)).mulVec
          (Option.elim' y fun _ ↦ 1)) =
      univL0 n * y ^ 2 + 2 * univL1 n * y + univL2 n := by
  have h := MvPolynomial.dotProduct_schweighoferPencil_mulVec (finOneEulerianUnivariate n) 0
    (Option.elim' y fun _ ↦ 1)
  rw [MvPolynomial.schweighoferPencil_zero] at h
  simp only [Fin.sum_univ_one, Fin.isValue, Option.elim'_none, Option.elim'_some, map_one,
    one_mul, Pi.zero_apply, map_zero, zero_mul, add_zero] at h
  have hexp : (MvPolynomial.C y + MvPolynomial.X (0 : Fin 1)) ^ 2 =
      MvPolynomial.C (y ^ 2) + (2 * y) • MvPolynomial.X 0 + MvPolynomial.X 0 ^ 2 := by
    simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_pow, map_mul, map_ofNat]
    ring
  rw [h, hexp, map_add, map_add, map_smul, smul_eq_mul, MvPolynomial.schweighoferLForm_C,
    totalDegree_finOneEulerianUnivariate, schweighoferLForm_finOne_X, schweighoferLForm_finOne_X_sq,
    univL0_apply]
  ring

/-- Quadratic evaluation of the coordinate matrix of Schweighofer's univariate relaxation of
`eulerianUnivariate n`. -/
theorem dotProduct_schweighoferCoordMatrix_finOne (n : ℕ) (y : ℝ) :
    dotProduct (Option.elim' y fun _ ↦ 1)
        ((MvPolynomial.schweighoferCoordMatrix (finOneEulerianUnivariate n) 0).mulVec
          (Option.elim' y fun _ ↦ 1)) =
      univL1 n * y ^ 2 + 2 * univL2 n * y + univL3 n := by
  let v : Option (Fin 1) → ℝ := Option.elim' y fun _ ↦ 1
  have h := MvPolynomial.dotProduct_schweighoferPencil_mulVec (finOneEulerianUnivariate n)
    (fun _ ↦ 1) v
  have hpencil : MvPolynomial.schweighoferPencil (finOneEulerianUnivariate n) (fun _ ↦ 1) =
      MvPolynomial.schweighoferConstMatrix (finOneEulerianUnivariate n) +
        MvPolynomial.schweighoferCoordMatrix (finOneEulerianUnivariate n) 0 := by
    rw [MvPolynomial.schweighoferPencil_def, Matrix.lmiEval_def, Fin.sum_univ_one, one_smul]
  rw [hpencil, Matrix.add_mulVec, dotProduct_add] at h
  simp only [v, Fin.sum_univ_one, Fin.isValue, Option.elim'_none, Option.elim'_some, map_one,
    one_mul] at h
  have hexp : (1 + MvPolynomial.X (0 : Fin 1)) * (MvPolynomial.C y + MvPolynomial.X 0) ^ 2 =
      (MvPolynomial.C y + MvPolynomial.X 0) ^ 2 +
        (y ^ 2 • MvPolynomial.X 0 + (2 * y) • MvPolynomial.X 0 ^ 2 + MvPolynomial.X 0 ^ 3) := by
    simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_pow, map_mul, map_ofNat]
    ring
  rw [hexp, map_add, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    schweighoferLForm_finOne_X, schweighoferLForm_finOne_X_sq,
    schweighoferLForm_finOne_X_cube] at h
  have hconst_lform :=
    MvPolynomial.dotProduct_schweighoferPencil_mulVec (finOneEulerianUnivariate n) 0 v
  rw [MvPolynomial.schweighoferPencil_zero] at hconst_lform
  simp only [v, Option.elim'_none, Option.elim'_some, Fin.sum_univ_one, Fin.isValue, map_one,
    one_mul, Pi.zero_apply, map_zero, zero_mul, add_zero] at hconst_lform
  linarith

private lemma univL1_pos {n : ℕ} (hn : 2 ≤ n) : 0 < univL1 n := by
  rw [univL1_apply, univEulerianCoeff1_apply]
  induction n with
  | zero => omega
  | succ m ih =>
    rcases m with _ | k
    · omega
    · rcases eq_or_lt_of_le hn with h | h
      · have hk : k = 0 := by omega
        subst hk
        norm_num
      · have ihk := ih (by omega)
        rw [pow_succ']
        push_cast at ihk ⊢
        linarith

/-- Strict positivity of `univariateRelaxationBound n` for `2 ≤ n`. -/
theorem univariateRelaxationBound_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < univariateRelaxationBound n := by
  have hL0 : 0 < univL0 n := by
    rw [univL0_apply]
    exact Nat.cast_pos.mpr (by omega)
  have hL1 : 0 < univL1 n := univL1_pos hn
  have hgreatest := isGreatest_univRayleigh_univariateRelaxationBound hn
  have hquad_nonneg : ∀ y : ℝ,
      0 ≤ (univariateRelaxationBound n * univL0 n - univL1 n) * y ^ 2 +
        2 * (univariateRelaxationBound n * univL1 n - univL2 n) * y +
        (univariateRelaxationBound n * univL2 n - univL3 n) := fun y ↦ by
    have hden := univDenom_pos hn y
    have hle := hgreatest.2 ⟨y, rfl⟩
    rw [div_le_iff₀ hden] at hle
    linarith
  by_contra hle0
  push Not at hle0
  have ha_neg : univariateRelaxationBound n * univL0 n - univL1 n < 0 := by nlinarith
  let a := univariateRelaxationBound n * univL0 n - univL1 n
  let b := 2 * (univariateRelaxationBound n * univL1 n - univL2 n)
  let c := univariateRelaxationBound n * univL2 n - univL3 n
  let y : ℝ := (|b| + |c| + 1) / (-a) + 1
  have hy1 : 1 ≤ y := by
    have hdiv : 0 ≤ (|b| + |c| + 1) / (-a) := div_nonneg (by positivity) (by linarith)
    change 1 ≤ (|b| + |c| + 1) / (-a) + 1
    linarith
  have hya : (-a) * y > |b| + |c| := by
    have hden : (-a) ≠ 0 := by linarith
    have hmul : (-a) * y = |b| + |c| + 1 + (-a) := by
      dsimp [y]
      rw [mul_add, mul_div_cancel₀ _ hden, mul_one]
    linarith
  have hy_sq : a * y ^ 2 + b * y + c < 0 := by
    have h1 : a * y ^ 2 ≤ a * y := by
      have hy_le : y ≤ y ^ 2 := by nlinarith
      nlinarith
    have h2 : b * y ≤ |b| * y := mul_le_mul_of_nonneg_right (le_abs_self b) (by linarith)
    have h3 : c ≤ |c| * y := (le_abs_self c).trans (le_mul_of_one_le_right (abs_nonneg c) hy1)
    nlinarith
  exact absurd (hquad_nonneg y) (not_le.mpr hy_sq)

/-- **Univariate Spectrahedral Leftmost Root Bound**: for `2 ≤ n`,
`univariateRelaxationBound n ≤ |leftmostEulerianRoot n|`. -/
theorem univariateRelaxationBound_le_abs_leftmostEulerianRoot {n : ℕ} (hn : 2 ≤ n) :
    univariateRelaxationBound n ≤ |leftmostEulerianRoot n| := by
  have hn1 : 1 ≤ n := by omega
  have hmem := (isRealZero_finOne_eulerianUnivariate n)
    |>.rigidlyConvexSet_subset_schweighoferSpectrahedron
    (rightmostEulerianRoot_mem_rigidlyConvexSet_finOne hn1)
  rw [MvPolynomial.mem_schweighoferSpectrahedron_iff, MvPolynomial.schweighoferPencil_def,
    Matrix.lmiEval_def, Fin.sum_univ_one, Matrix.cons_val_fin_one] at hmem
  rcases (isGreatest_univRayleigh_univariateRelaxationBound hn).1 with ⟨y0, hy0⟩
  dsimp only at hy0
  have hray := lmi_ray_quadratic_nonneg hmem (Option.elim' y0 fun _ ↦ 1)
  rw [dotProduct_schweighoferConstMatrix_finOne, dotProduct_schweighoferCoordMatrix_finOne] at hray
  set A := univL0 n * y0 ^ 2 + 2 * univL1 n * y0 + univL2 n
  set B := univL1 n * y0 ^ 2 + 2 * univL2 n * y0 + univL3 n
  have hA : 0 < A := univDenom_pos hn y0
  have hrm_neg : rightmostEulerianRoot n < 0 := rightmostEulerianRoot_lt_zero hn1
  have hlm_neg : leftmostEulerianRoot n < 0 := leftmostEulerianRoot_lt_zero hn1
  have hinv_rm : (-rightmostEulerianRoot n)⁻¹ = |leftmostEulerianRoot n| := by
    rw [inv_neg, ← leftmostEulerianRoot_eq_inv_rightmostEulerianRoot hn1, abs_of_neg hlm_neg]
  rw [← hy0, ← hinv_rm, inv_eq_one_div, div_le_div_iff₀ hA (by linarith)]
  nlinarith

/-- **Univariate Spectrahedral Rightmost Root Bound**: for `2 ≤ n`,
`-((univariateRelaxationBound n)⁻¹) ≤ rightmostEulerianRoot n`. -/
theorem neg_inv_univariateRelaxationBound_le_rightmostEulerianRoot {n : ℕ} (hn : 2 ≤ n) :
    -((univariateRelaxationBound n)⁻¹) ≤ rightmostEulerianRoot n := by
  have hn1 : 1 ≤ n := by omega
  have hpos := univariateRelaxationBound_pos hn
  have hle := univariateRelaxationBound_le_abs_leftmostEulerianRoot hn
  have hrm_neg : rightmostEulerianRoot n < 0 := rightmostEulerianRoot_lt_zero hn1
  have hlm_neg : leftmostEulerianRoot n < 0 := leftmostEulerianRoot_lt_zero hn1
  have hinv_rm : (-rightmostEulerianRoot n)⁻¹ = |leftmostEulerianRoot n| := by
    rw [inv_neg, ← leftmostEulerianRoot_eq_inv_rightmostEulerianRoot hn1, abs_of_neg hlm_neg]
  rw [← hinv_rm] at hle
  have hinv := inv_anti₀ hpos hle
  rw [inv_inv] at hinv
  linarith

end UnivariateRelaxationBound

/-! ### 2. Lemma 9.1 Quadratic Form Identities and Previous Linearized Bound -/

section PreviousGuessLinearization

private lemma sum_Ico_pow_succ {a b : ℕ} (hab : a ≤ b) (r : ℝ) (hr : r ≠ 1) :
    (∑ k ∈ Finset.Ico a b, r ^ (k + 1)) = (r ^ (b + 1) - r ^ (a + 1)) / (r - 1) := by
  have hr1 : r - 1 ≠ 0 := sub_ne_zero.mpr hr
  have h1 : (∑ k ∈ Finset.Ico a b, r ^ (k + 1)) = r * ∑ k ∈ Finset.Ico a b, r ^ k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ']
  rw [h1]
  have h2 := geom_sum_Ico_mul r hab
  apply eq_div_of_mul_eq hr1
  rw [mul_assoc, h2]
  ring

private lemma sum_Ico_pow_succ_zero (n : ℕ) (r : ℝ) (hr : r ≠ 1) :
    (∑ k ∈ Finset.Ico 0 n, r ^ (k + 1)) = (r ^ (n + 1) - r) / (r - 1) := by
  simpa using sum_Ico_pow_succ (Nat.zero_le n) r hr

private lemma pow_three_div_two_eq (k : ℕ) :
    (3 / 2 : ℝ) ^ k = (3 : ℝ) ^ k / (2 : ℝ) ^ k := by
  rw [div_pow]

private lemma pow_four_div_three_eq (k : ℕ) :
    (4 / 3 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 / (3 : ℝ) ^ k := by
  rw [div_pow, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm 2 k, pow_mul]

private lemma pow_four_eq (k : ℕ) : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by
  rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm 2 k, pow_mul]

private lemma pow_six_eq (k : ℕ) : (6 : ℝ) ^ k = (2 : ℝ) ^ k * (3 : ℝ) ^ k := by
  rw [← mul_pow]
  norm_num

private lemma pow_eight_eq (k : ℕ) : (8 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 3 := by
  rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_mul, mul_comm 3 k, pow_mul]

private lemma sum_eulerianLForm_X_mul_sum (n : ℕ) :
    (∑ i : Fin n, ∑ k : Fin n, eulerianLForm n (MvPolynomial.X i * MvPolynomial.X k)) =
      (2 : ℝ) ^ (2 * n + 2) - 2 * (3 : ℝ) ^ (n + 1) + 2 + (n : ℝ) := by
  simp_rw [sum_eulerianLForm_X_mul]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦
    (2 : ℝ) ^ (n + 1) * ((2 : ℝ) ^ (i + 1) - (3 / 2 : ℝ) ^ (i + 1)) -
      ((2 : ℝ) ^ (i + 1) - 1)),
    ← Nat.Ico_zero_eq_range]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Ico,
    tsub_zero, nsmul_eq_mul, mul_one,
    sum_Ico_pow_succ_zero n 2 (by norm_num),
    sum_Ico_pow_succ_zero n (3 / 2) (by norm_num)]
  simp only [pow_add, pow_mul', pow_three_div_two_eq]
  have h2ne : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp
  ring

private lemma sum_eulerianLForm_X_zero_mul_sq {n : ℕ} (hn : 1 ≤ n) :
    (∑ j : Fin n, ∑ k : Fin n,
        eulerianLForm n (MvPolynomial.X ⟨0, hn⟩ * MvPolynomial.X j * MvPolynomial.X k)) =
      2 * ((2 : ℝ) ^ n) ^ 2 - (2 : ℝ) ^ n - 2 * (3 : ℝ) ^ n + 1 := by
  let i0 : Fin n := ⟨0, hn⟩
  let g : ℕ → ℝ := fun j ↦
    if hj : j < n then
      ∑ k : Fin n, eulerianLForm n (MvPolynomial.X i0 * MvPolynomial.X ⟨j, hj⟩ * MvPolynomial.X k)
    else 0
  have hfin : (∑ j : Fin n, ∑ k : Fin n,
        eulerianLForm n (MvPolynomial.X i0 * MvPolynomial.X j * MvPolynomial.X k)) =
      ∑ j ∈ Finset.Ico 0 n, g j := by
    rw [Nat.Ico_zero_eq_range, ← Fin.sum_univ_eq_sum_range g]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [g, j.isLt]
  have hsplit : ∑ j ∈ Finset.Ico 0 n, g j = g 0 + ∑ j ∈ Finset.Ico 1 n, g j := by
    rw [← Finset.sum_Ico_consecutive g (Nat.zero_le 1) hn,
      show Finset.Ico 0 1 = ({0} : Finset ℕ) from rfl, Finset.sum_singleton]
  have hg0 : g 0 = (2 : ℝ) ^ n - 1 := by
    have h0 : 0 < n := hn
    simp only [g, h0, ↓reduceDIte]
    have hmul : ∀ k : Fin n,
        (MvPolynomial.X (R := ℝ) i0) * MvPolynomial.X (⟨0, h0⟩ : Fin n) * MvPolynomial.X k =
          MvPolynomial.X i0 ^ 2 * MvPolynomial.X k := fun k ↦ by
      dsimp [i0]
      ring
    rw [Finset.sum_congr rfl fun k _ ↦ by rw [hmul k], sum_eulerianLForm_X_sq_mul]
    simp only [i0, zero_add, pow_one]
    rw [pow_succ']
    ring
  have htail : (∑ j ∈ Finset.Ico 1 n, g j) =
      ∑ j ∈ Finset.Ico 1 n,
        (((2 * (2 : ℝ) ^ n - 1) / 2) * (2 : ℝ) ^ (j + 1) -
          (2 / 3 : ℝ) * (2 : ℝ) ^ n * (3 / 2 : ℝ) ^ (j + 1)) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    obtain ⟨hj1, hjn⟩ := Finset.mem_Ico.mp hj
    simp only [g, hjn, ↓reduceDIte]
    have hlt : i0 < (⟨j, hjn⟩ : Fin n) := hj1
    rw [sum_eulerianLForm_X_mul_X_mul n hlt, eulerianLForm_X_mul_X n hlt]
    simp only [i0, zero_add, Nat.sub_zero, pow_one, pow_add]
    ring
  rw [hfin, hsplit, hg0, htail, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_Ico_pow_succ hn 2 (by norm_num), sum_Ico_pow_succ hn (3 / 2) (by norm_num)]
  simp only [pow_add, pow_three_div_two_eq]
  have h2ne : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp
  ring

private lemma sum_eulerianLForm_X_sq_mul_sum (n : ℕ) :
    (∑ i : Fin n, ∑ k : Fin n, eulerianLForm n (MvPolynomial.X i ^ 2 * MvPolynomial.X k)) =
      (8 / 3 : ℝ) * ((2 : ℝ) ^ n) ^ 3 - (16 / 3 : ℝ) * ((2 : ℝ) ^ n) ^ 2 -
        3 * (2 : ℝ) ^ n * (3 : ℝ) ^ n + (7 / 3 : ℝ) * (2 : ℝ) ^ n + 6 * (3 : ℝ) ^ n -
        (n : ℝ) - 8 / 3 := by
  simp_rw [sum_eulerianLForm_X_sq_mul]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦
    ((2 : ℝ) ^ (i + 1) - 1) *
      ((2 : ℝ) ^ (n + 1) * ((2 : ℝ) ^ (i + 1) - (3 / 2 : ℝ) ^ (i + 1)) -
        ((2 : ℝ) ^ (i + 1) - 1))),
    ← Nat.Ico_zero_eq_range]
  have hexp : ∀ i : ℕ,
      ((2 : ℝ) ^ (i + 1) - 1) *
          ((2 : ℝ) ^ (n + 1) * ((2 : ℝ) ^ (i + 1) - (3 / 2 : ℝ) ^ (i + 1)) -
            ((2 : ℝ) ^ (i + 1) - 1)) =
        ((2 : ℝ) ^ (n + 1) - 1) * (4 : ℝ) ^ (i + 1) -
          ((2 : ℝ) ^ (n + 1) - 2) * (2 : ℝ) ^ (i + 1) -
          (2 : ℝ) ^ (n + 1) * (3 : ℝ) ^ (i + 1) +
          (2 : ℝ) ^ (n + 1) * (3 / 2 : ℝ) ^ (i + 1) - 1 := fun i ↦ by
    have h4i : (4 : ℝ) ^ (i + 1) = (2 : ℝ) ^ (i + 1) * (2 : ℝ) ^ (i + 1) := by
      rw [← mul_pow]; norm_num
    have h3i : (3 : ℝ) ^ (i + 1) = (2 : ℝ) ^ (i + 1) * (3 / 2 : ℝ) ^ (i + 1) := by
      rw [← mul_pow]; norm_num
    rw [h4i, h3i]
    ring
  rw [Finset.sum_congr rfl (fun i _ ↦ hexp i)]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Nat.card_Ico, tsub_zero, nsmul_eq_mul, mul_one,
    sum_Ico_pow_succ_zero n 4 (by norm_num),
    sum_Ico_pow_succ_zero n 2 (by norm_num),
    sum_Ico_pow_succ_zero n 3 (by norm_num),
    sum_Ico_pow_succ_zero n (3 / 2) (by norm_num)]
  simp only [pow_add, pow_four_eq, pow_three_div_two_eq]
  have h2ne : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp
  ring

private lemma sum_Ico_gt_eq_sum_fin {n : ℕ} (f : Fin n → Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, if i < j then f i j else 0) =
      ∑ i ∈ Finset.Ico 0 n, ∑ j ∈ Finset.Ico (i + 1) n,
        if hi : i < n then if hj : j < n then f ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0 := by
  let g : ℕ → ℕ → ℝ := fun a b ↦
    if ha : a < n then if hb : b < n then f ⟨a, ha⟩ ⟨b, hb⟩ else 0 else 0
  have h1 : (∑ i : Fin n, ∑ j : Fin n, if i < j then f i j else 0) =
      ∑ a ∈ Finset.Ico 0 n, ∑ b ∈ Finset.Ico 0 n, if a < b then g a b else 0 := by
    symm
    rw [Nat.Ico_zero_eq_range, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [g, i.isLt, j.isLt]
  rw [h1]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have han : a < n := (Finset.mem_Ico.mp ha).2
  rw [← Finset.sum_Ico_consecutive (fun b ↦ if a < b then g a b else 0) (Nat.zero_le _) han]
  have hzero : (∑ b ∈ Finset.Ico 0 (a + 1), if a < b then g a b else 0) = 0 :=
    Finset.sum_eq_zero fun b hb ↦ by
      have hba : b ≤ a := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hb).2
      exact ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt_of_ge hba)
  rw [hzero, zero_add]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  have hab : a < b := (Finset.mem_Ico.mp hb).1
  exact ite_eq_left_iff.mpr fun hnot ↦ absurd hab hnot

private lemma sum_eulerianLForm_X_lt_sum (n : ℕ) :
    (∑ i : Fin n, ∑ j : Fin n, if i < j then
        ∑ k : Fin n, eulerianLForm n (MvPolynomial.X i * MvPolynomial.X j * MvPolynomial.X k)
      else 0) =
      (8 / 3 : ℝ) * ((2 : ℝ) ^ n) ^ 3 + (26 / 3 : ℝ) * ((2 : ℝ) ^ n) ^ 2 -
        (15 / 2 : ℝ) * (2 : ℝ) ^ n * (3 : ℝ) ^ n - (7 / 6 : ℝ) * (2 : ℝ) ^ n -
        3 * (3 : ℝ) ^ n + 1 / 3 := by
  rw [sum_Ico_gt_eq_sum_fin]
  have hinner : ∀ a ∈ Finset.Ico 0 n,
      (∑ b ∈ Finset.Ico (a + 1) n,
        if ha : a < n then if hb : b < n then
          ∑ k : Fin n, eulerianLForm n
            (MvPolynomial.X ⟨a, ha⟩ * MvPolynomial.X ⟨b, hb⟩ * MvPolynomial.X k)
        else 0 else 0) =
      (2 * (2 : ℝ) ^ n - 1) * ((2 : ℝ) ^ (a + 1) - (3 / 2 : ℝ) ^ (a + 1)) *
          ((2 : ℝ) ^ (n + 1) - 2 * (2 : ℝ) ^ (a + 1)) -
        (2 : ℝ) ^ n * ((2 : ℝ) ^ (a + 1) - (4 / 3 : ℝ) ^ (a + 1)) *
          (2 * (3 / 2 : ℝ) ^ (n + 1) - 3 * (3 / 2 : ℝ) ^ (a + 1)) := by
    intro a ha
    have han : a < n := (Finset.mem_Ico.mp ha).2
    have hstep : ∀ b ∈ Finset.Ico (a + 1) n,
        (if ha' : a < n then if hb : b < n then
          ∑ k : Fin n, eulerianLForm n
            (MvPolynomial.X ⟨a, ha'⟩ * MvPolynomial.X ⟨b, hb⟩ * MvPolynomial.X k)
        else 0 else 0) =
        (2 * (2 : ℝ) ^ n - 1) * ((2 : ℝ) ^ (a + 1) - (3 / 2 : ℝ) ^ (a + 1)) *
            (2 : ℝ) ^ (b + 1) -
          (2 : ℝ) ^ n * ((2 : ℝ) ^ (a + 1) - (4 / 3 : ℝ) ^ (a + 1)) *
            (3 / 2 : ℝ) ^ (b + 1) := fun b hb ↦ by
      obtain ⟨hab, hbn⟩ := Finset.mem_Ico.mp hb
      simp only [han, hbn, ↓reduceDIte]
      have hlt : (⟨a, han⟩ : Fin n) < ⟨b, hbn⟩ := hab
      rw [sum_eulerianLForm_X_mul_X_mul n hlt, eulerianLForm_X_mul_X n hlt]
      have h32 : (3 / 2 : ℝ) ^ (a + 1) * (2 : ℝ) ^ (b + 1) =
          (2 : ℝ) ^ (b - a) * (3 : ℝ) ^ (a + 1) := by
        rw [div_pow, div_mul_eq_mul_div]
        apply div_eq_of_eq_mul (by positivity)
        have hba : a ≤ b := by omega
        have hpow : (2 : ℝ) ^ (b + 1) = (2 : ℝ) ^ (b - a) * (2 : ℝ) ^ (a + 1) := by
          rw [← pow_add, show b - a + (a + 1) = b + 1 by omega]
        rw [hpow]
        ring
      have h2ab : (2 : ℝ) ^ (a + 1 + (b + 1)) = (2 : ℝ) ^ (a + 1) * (2 : ℝ) ^ (b + 1) :=
        pow_add _ _ _
      rw [h2ab, ← h32]
      ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_Ico_pow_succ han 2 (by norm_num), sum_Ico_pow_succ han (3 / 2) (by norm_num),
      pow_succ' (2 : ℝ) (a + 1), pow_succ' (3 / 2 : ℝ) (a + 1)]
    have h2sub1 : (2 : ℝ) - 1 = 1 := by norm_num
    have h32sub1 : (3 / 2 : ℝ) - 1 = 1 / 2 := by norm_num
    rw [h2sub1, h32sub1]
    ring
  rw [Finset.sum_congr rfl hinner]
  have houter : ∀ a : ℕ,
      (2 * (2 : ℝ) ^ n - 1) * ((2 : ℝ) ^ (a + 1) - (3 / 2 : ℝ) ^ (a + 1)) *
          ((2 : ℝ) ^ (n + 1) - 2 * (2 : ℝ) ^ (a + 1)) -
        (2 : ℝ) ^ n * ((2 : ℝ) ^ (a + 1) - (4 / 3 : ℝ) ^ (a + 1)) *
          (2 * (3 / 2 : ℝ) ^ (n + 1) - 3 * (3 / 2 : ℝ) ^ (a + 1)) =
      ((2 * (2 : ℝ) ^ n - 1) * (2 : ℝ) ^ (n + 1) - 2 * (2 : ℝ) ^ n * (3 / 2 : ℝ) ^ (n + 1) -
          3 * (2 : ℝ) ^ n) * (2 : ℝ) ^ (a + 1) -
        (2 * (2 : ℝ) ^ n - 1) * (2 : ℝ) ^ (n + 1) * (3 / 2 : ℝ) ^ (a + 1) +
        2 * (2 : ℝ) ^ n * (3 / 2 : ℝ) ^ (n + 1) * (4 / 3 : ℝ) ^ (a + 1) -
        2 * (2 * (2 : ℝ) ^ n - 1) * (4 : ℝ) ^ (a + 1) +
        (2 * (2 * (2 : ℝ) ^ n - 1) + 3 * (2 : ℝ) ^ n) * (3 : ℝ) ^ (a + 1) := fun a ↦ by
    have h4a : (4 : ℝ) ^ (a + 1) = (2 : ℝ) ^ (a + 1) * (2 : ℝ) ^ (a + 1) := by
      rw [← mul_pow]; norm_num
    have h3a : (3 : ℝ) ^ (a + 1) = (3 / 2 : ℝ) ^ (a + 1) * (2 : ℝ) ^ (a + 1) := by
      rw [← mul_pow]; norm_num
    have h2a : (4 / 3 : ℝ) ^ (a + 1) * (3 / 2 : ℝ) ^ (a + 1) = (2 : ℝ) ^ (a + 1) := by
      rw [← mul_pow]; norm_num
    rw [h4a, h3a, ← h2a]
    ring
  rw [Finset.sum_congr rfl (fun a _ ↦ houter a)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_Ico_pow_succ_zero n 2 (by norm_num),
    sum_Ico_pow_succ_zero n (3 / 2) (by norm_num),
    sum_Ico_pow_succ_zero n (4 / 3) (by norm_num),
    sum_Ico_pow_succ_zero n 4 (by norm_num),
    sum_Ico_pow_succ_zero n 3 (by norm_num)]
  simp only [pow_add, pow_three_div_two_eq, pow_four_div_three_eq, pow_four_eq]
  have h2ne : (2 : ℝ) ^ n ≠ 0 := by positivity
  have h3ne : (3 : ℝ) ^ n ≠ 0 := by positivity
  field_simp
  ring

private lemma sum_eulerianLForm_cube_sum (n : ℕ) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        eulerianLForm n (MvPolynomial.X i * MvPolynomial.X j * MvPolynomial.X k)) =
      8 * ((2 : ℝ) ^ n) ^ 3 + 12 * ((2 : ℝ) ^ n) ^ 2 - 18 * (2 : ℝ) ^ n * (3 : ℝ) ^ n -
        (n : ℝ) - 2 := by
  let f : Fin n → Fin n → ℝ := fun i j ↦
    ∑ k : Fin n, eulerianLForm n (MvPolynomial.X i * MvPolynomial.X j * MvPolynomial.X k)
  have hsymm : ∀ i j : Fin n, f i j = f j i := fun i j ↦ by
    dsimp [f]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_comm (MvPolynomial.X i) (MvPolynomial.X j)]
  have hsplit : (∑ i : Fin n, ∑ j : Fin n, f i j) =
      (∑ i : Fin n, f i i) +
        (∑ i : Fin n, ∑ j : Fin n, if j < i then f i j else 0) +
        (∑ i : Fin n, ∑ j : Fin n, if i < j then f i j else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcol : (∑ j : Fin n, f i j) =
        f i i + (∑ j : Fin n, if j < i then f i j else 0) +
          (∑ j : Fin n, if i < j then f i j else 0) := by
      have hdiag : f i i = ∑ j : Fin n, if i = j then f i j else 0 := by
        simp
      rw [hdiag, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rcases lt_trichotomy i j with hij | rfl | hji
      · simp [hij, hij.ne, hij.not_gt]
      · simp
      · simp [hji, hji.ne', hji.not_gt]
    exact hcol
  have hswap : (∑ i : Fin n, ∑ j : Fin n, if j < i then f i j else 0) =
      ∑ i : Fin n, ∑ j : Fin n, if i < j then f i j else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hji : j < i
    · simp [hji, hsymm i j]
    · simp [hji]
  have hdiag : (∑ i : Fin n, f i i) =
      ∑ i : Fin n, ∑ k : Fin n, eulerianLForm n (MvPolynomial.X i ^ 2 * MvPolynomial.X k) := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [sq]
  change (∑ i : Fin n, ∑ j : Fin n, f i j) = _
  rw [hsplit, hswap, hdiag, sum_eulerianLForm_X_sq_mul_sum, sum_eulerianLForm_X_lt_sum]
  ring

private lemma prevGuessVector_lin_eq {n : ℕ} (hn : 1 ≤ n) (y : ℝ) :
    MvPolynomial.C (prevGuessVector n y none) +
        ∑ i : Fin n, MvPolynomial.C (prevGuessVector n y (some i)) * MvPolynomial.X i =
      MvPolynomial.C y + (2 : MvPolynomial (Fin n) ℝ) * MvPolynomial.X ⟨0, hn⟩ -
        ∑ i : Fin n, MvPolynomial.X i := by
  let i0 : Fin n := ⟨0, hn⟩
  have hterm : ∀ i : Fin n,
      MvPolynomial.C (prevGuessVector n y (some i)) * MvPolynomial.X i =
        (if i = i0 then (2 : MvPolynomial (Fin n) ℝ) * MvPolynomial.X i else 0) -
          MvPolynomial.X i := fun i ↦ by
    rw [prevGuessVector_some]
    by_cases hi : i = i0
    · subst hi
      simp [i0]
      ring
    · have hne : (i : ℕ) ≠ 0 := fun h0 ↦ hi (Fin.ext h0)
      simp [hi, hne]
  rw [prevGuessVector_none, Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_sub_distrib,
    Finset.sum_ite_eq' Finset.univ i0, ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ i0) h]
  ring

/-- **Lemma 9.1 (Denominator Quadratic Form)**: for `1 ≤ n` and `y : ℝ`, the constant-matrix
quadratic form evaluated on `prevGuessVector n y` equals `prevD n y`. -/
theorem dotProduct_prevGuessVector_constMatrix {n : ℕ} (hn : 1 ≤ n) (y : ℝ) :
    dotProduct (prevGuessVector n y)
        (eulerianSpectrahedralMatrix₀ n *ᵥ prevGuessVector n y) = prevD n y := by
  rw [dotProduct_eulerianSpectrahedralMatrix₀_mulVec, prevGuessVector_lin_eq hn y]
  let i0 : Fin n := ⟨0, hn⟩
  let S1 : MvPolynomial (Fin n) ℝ := ∑ i : Fin n, MvPolynomial.X i
  change eulerianLForm n ((MvPolynomial.C y + 2 * MvPolynomial.X i0 - S1) ^ 2) = prevD n y
  have hexp : (MvPolynomial.C y + 2 * MvPolynomial.X i0 - S1) ^ 2 =
      MvPolynomial.C (y ^ 2) + (4 * y) • MvPolynomial.X i0 - (2 * y) • S1 +
        (4 : ℝ) • (MvPolynomial.X i0 ^ 2) - (4 : ℝ) • (MvPolynomial.X i0 * S1) + S1 ^ 2 := by
    simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_pow, map_mul, map_ofNat]
    ring
  have h1 : eulerianLForm n (MvPolynomial.C (y ^ 2)) = y ^ 2 * (n : ℝ) := by
    rw [eulerianLForm_def, MvPolynomial.schweighoferLForm_C, totalDegree_eulerianMultivariate]
  have hX0 : eulerianLForm n (MvPolynomial.X i0) = 1 := by
    rw [eulerianLForm_X]
    simp [i0]
    norm_num
  have hS1 : eulerianLForm n S1 = (2 : ℝ) ^ (n + 1) - 2 - (n : ℝ) := by
    dsimp [S1]
    rw [map_sum, sum_eulerianLForm_X]
  have hX0_sq : eulerianLForm n (MvPolynomial.X i0 ^ 2) = 1 := by
    rw [eulerianLForm_X_sq]
    simp [i0]
    norm_num
  have hX0_S1 : eulerianLForm n (MvPolynomial.X i0 * S1) = (2 : ℝ) ^ n - 1 := by
    dsimp [S1]
    rw [Finset.mul_sum, map_sum, sum_eulerianLForm_X_mul]
    simp [i0, pow_succ']
    ring
  have hS1_sq : eulerianLForm n (S1 ^ 2) =
      (2 : ℝ) ^ (2 * n + 2) - 2 * (3 : ℝ) ^ (n + 1) + 2 + (n : ℝ) := by
    dsimp [S1]
    rw [sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [map_sum]
    simp_rw [map_sum]
    exact sum_eulerianLForm_X_mul_sum n
  rw [hexp, map_add, map_sub, map_add, map_sub, map_add, map_smul, map_smul, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, h1, hX0, hS1, hX0_sq, hX0_S1, hS1_sq,
    prevD_apply]
  simp only [pow_add, pow_mul']
  ring

/-- **Lemma 9.1 (Numerator Quadratic Form)**: for `1 ≤ n` and `y : ℝ`, the diagonal coordinate
matrix quadratic form evaluated on `prevGuessVector n y` equals `prevN n y`. -/
theorem dotProduct_prevGuessVector_diagCoordMatrix {n : ℕ} (hn : 1 ≤ n) (y : ℝ) :
    dotProduct (prevGuessVector n y)
        (eulerianDiagCoordMatrix n *ᵥ prevGuessVector n y) = prevN n y := by
  rw [dotProduct_eulerianDiagCoordMatrix_mulVec, prevGuessVector_lin_eq hn y]
  let i0 : Fin n := ⟨0, hn⟩
  let S1 : MvPolynomial (Fin n) ℝ := ∑ i : Fin n, MvPolynomial.X i
  change eulerianLForm n (S1 * (MvPolynomial.C y + 2 * MvPolynomial.X i0 - S1) ^ 2) = prevN n y
  have hexp : S1 * (MvPolynomial.C y + 2 * MvPolynomial.X i0 - S1) ^ 2 =
      (y ^ 2) • S1 + (4 * y) • (MvPolynomial.X i0 * S1) - (2 * y) • S1 ^ 2 +
        (4 : ℝ) • (MvPolynomial.X i0 ^ 2 * S1) - (4 : ℝ) • (MvPolynomial.X i0 * S1 ^ 2) +
        S1 ^ 3 := by
    simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_pow, map_mul, map_ofNat]
    ring
  have hS1 : eulerianLForm n S1 = (2 : ℝ) ^ (n + 1) - 2 - (n : ℝ) := by
    dsimp [S1]
    rw [map_sum, sum_eulerianLForm_X]
  have hX0_S1 : eulerianLForm n (MvPolynomial.X i0 * S1) = (2 : ℝ) ^ n - 1 := by
    dsimp [S1]
    rw [Finset.mul_sum, map_sum, sum_eulerianLForm_X_mul]
    simp [i0, pow_succ']
    ring
  have hS1_sq : eulerianLForm n (S1 ^ 2) =
      (2 : ℝ) ^ (2 * n + 2) - 2 * (3 : ℝ) ^ (n + 1) + 2 + (n : ℝ) := by
    dsimp [S1]
    rw [sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [map_sum]
    simp_rw [map_sum]
    exact sum_eulerianLForm_X_mul_sum n
  have hX0_sq_S1 : eulerianLForm n (MvPolynomial.X i0 ^ 2 * S1) = (2 : ℝ) ^ n - 1 := by
    dsimp [S1]
    rw [Finset.mul_sum, map_sum, sum_eulerianLForm_X_sq_mul]
    simp [i0, pow_succ']
    ring
  have hX0_S1_sq : eulerianLForm n (MvPolynomial.X i0 * S1 ^ 2) =
      2 * ((2 : ℝ) ^ n) ^ 2 - (2 : ℝ) ^ n - 2 * (3 : ℝ) ^ n + 1 := by
    dsimp [S1]
    rw [sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [map_sum]
    simp_rw [map_sum]
    exact sum_eulerianLForm_X_zero_mul_sq hn
  have hS1_cube : eulerianLForm n (S1 ^ 3) =
      8 * ((2 : ℝ) ^ n) ^ 3 + 12 * ((2 : ℝ) ^ n) ^ 2 - 18 * (2 : ℝ) ^ n * (3 : ℝ) ^ n -
        (n : ℝ) - 2 := by
    have hpoly : S1 ^ 3 = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        MvPolynomial.X i * MvPolynomial.X j * MvPolynomial.X k := by
      dsimp [S1]
      calc (∑ i : Fin n, MvPolynomial.X i) ^ 3
        _ = (∑ i : Fin n, MvPolynomial.X i) *
              ((∑ j : Fin n, MvPolynomial.X j) * (∑ k : Fin n, MvPolynomial.X k)) := pow_three _
        _ = ∑ i : Fin n, MvPolynomial.X i *
              ((∑ j : Fin n, MvPolynomial.X j) * (∑ k : Fin n, MvPolynomial.X k)) :=
            Finset.sum_mul _ _ _
        _ = ∑ i : Fin n, ∑ j : Fin n, MvPolynomial.X i *
              (MvPolynomial.X j * (∑ k : Fin n, MvPolynomial.X k)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_mul, Finset.mul_sum]
        _ = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
              MvPolynomial.X i * MvPolynomial.X j * MvPolynomial.X k := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [hpoly, map_sum]
    simp_rw [map_sum]
    exact sum_eulerianLForm_cube_sum n
  rw [hexp, map_add, map_sub, map_add, map_sub, map_add, map_smul, map_smul, map_smul, map_smul,
    map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hS1, hX0_S1, hS1_sq,
    hX0_sq_S1, hX0_S1_sq, hS1_cube, prevN_apply]
  simp only [pow_add, pow_mul', pow_four_eq, pow_six_eq, pow_eight_eq]
  ring

/-- Whenever `0 < prevN n y` (`1 ≤ n`), the denominator `prevD n y` is strictly positive. -/
theorem prevD_pos_of_prevN_pos {n : ℕ} (hn : 1 ≤ n) {y : ℝ} (hy : 0 < prevN n y) :
    0 < prevD n y := by
  rw [← dotProduct_prevGuessVector_constMatrix hn y]
  apply dotProduct_eulerianSpectrahedralMatrix₀_pos_of_diag_pos hn
  rwa [dotProduct_prevGuessVector_diagCoordMatrix hn y]

/-- **Previous Linearization Rightmost Root Bound**: for `1 ≤ n` and any `y : ℝ` with
`0 < prevN n y`, `-(prevD n y / prevN n y) ≤ rightmostEulerianRoot n`. -/
theorem neg_prevD_div_prevN_le_rightmostEulerianRoot {n : ℕ} (hn : 1 ≤ n) {y : ℝ}
    (hy : 0 < prevN n y) :
    -(prevD n y / prevN n y) ≤ rightmostEulerianRoot n := by
  rw [← dotProduct_prevGuessVector_constMatrix hn y,
    ← dotProduct_prevGuessVector_diagCoordMatrix hn y]
  exact neg_div_le_rightmostEulerianRoot hn
    ((dotProduct_prevGuessVector_diagCoordMatrix hn y).symm ▸ hy)

/-- **Previous Linearization Leftmost Root Bound**: for `1 ≤ n` and any `y : ℝ` with
`0 < prevN n y`, `prevN n y / prevD n y ≤ |leftmostEulerianRoot n|`. -/
theorem prevN_div_prevD_le_abs_leftmostEulerianRoot {n : ℕ} (hn : 1 ≤ n) {y : ℝ}
    (hy : 0 < prevN n y) :
    prevN n y / prevD n y ≤ |leftmostEulerianRoot n| := by
  rw [← dotProduct_prevGuessVector_constMatrix hn y,
    ← dotProduct_prevGuessVector_diagCoordMatrix hn y]
  exact div_le_abs_leftmostEulerianRoot hn
    ((dotProduct_prevGuessVector_diagCoordMatrix hn y).symm ▸ hy)

end PreviousGuessLinearization

end Papers.arxiv_2507_18434
