module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tsukasa Yoshida, Kazuho Watanabe,
   "Empirical Bayes Estimation for Lasso-Type Regularizers: Analysis of Automatic Relevance
   Determination", arXiv:2501.11280v2, https://arxiv.org/abs/2501.11280v2. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2501_11280.GeneralAsymptoticMoments

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# General Regularization Asymptotic Expansion, ARD Dichotomy, and Conjecture 1 Corollaries

Complete formalization of Proposition 5 (`\label{prop: Z asymptotic expansion}`, Appendix E),
Theorem 2 (`\label{theorem: EB regularized linear regression model}`, Section 3.2), and Section 4.1
conditional ARD dichotomies under Conjecture 1 (`\label{conj: Z quasiconcavity}`) of Yoshida and
Watanabe (`main.tex`).

## Main declarations

- `Papers.arxiv_2501_11280.marginalLikelihood_asymptotic_expansion` (Proposition 5,
  `\label{prop: Z asymptotic expansion}`, Appendix E): third-order asymptotic expansion of
  $Z(\lambda)$ as $\lambda \to +\infty$.
- `Papers.arxiv_2501_11280.eb_general_divergent_of_norm_lt`,
  `Papers.arxiv_2501_11280.eb_general_unique_maximizer_of_norm_gt`,
  `Papers.arxiv_2501_11280.eb_general_symm_dichotomy`: repaired Theorem 2
  (`\label{theorem: EB regularized linear regression model}`, Eq. (16)).
- `Papers.arxiv_2501_11280.eb_ridge_of_conjZQuasiconcavity`,
  `Papers.arxiv_2501_11280.eb_lasso_of_conjZQuasiconcavity`,
  `Papers.arxiv_2501_11280.eb_groupLasso_of_conjZQuasiconcavity`: Section 4.1 conditional
  empirical Bayes ARD dichotomies under `ConjZQuasiconcavity`.

## Source correspondence (`main.tex`)

- Proposition 5 (`\label{prop: Z asymptotic expansion}`, lines 394–415; Appendix E, lines 738–770):
  `marginalLikelihood_asymptotic_expansion`.
- Theorem 2 (`\label{theorem: EB regularized linear regression model}`, Eq. (16), lines 365–380):
  `eb_general_divergent_of_norm_lt`, `eb_general_unique_maximizer_of_norm_gt`,
  `eb_general_symm_dichotomy`.
- Section 4.1 / Conjecture 1 (`\label{conj: Z quasiconcavity}`, lines 489–495):
  `eb_ridge_of_conjZQuasiconcavity`, `eb_lasso_of_conjZQuasiconcavity`,
  `eb_groupLasso_of_conjZQuasiconcavity`.

## Formalization notes

- In Theorem 2 (Eq. (16)), the divergent branch is stated with `‖Φᵀ y‖_2 ≤ ‖Φ‖_F`. This fails both
  when `Φ = 0` (where `Z(λ)` is constant on `(0, ∞)` so neither `IsEBDivergentMax` nor
  `IsEBUniqueMaximizer` holds) and in general at equality `‖Φᵀ y‖_2 = ‖Φ‖_F` (where the `λ^(-2/κ)`
  term in Proposition 5 vanishes). We formalize the repaired strict dichotomy `‖Φᵀ y‖_2 < ‖Φ‖_F`
  versus `‖Φ‖_F < ‖Φᵀ y‖_2`.
- In Theorem 2, the paper writes `λ^*` is "the unique `λ` satisfying `dZ/dλ(λ^*) = 0`".
  Quasiconcavity together with real-analyticity and non-constancy guarantees a unique global
  maximizer `λ^*` with `deriv Z λ^* = 0`
  (`∃! lamStar, IsEBUniqueMaximizer Z lamStar ∧ deriv Z lamStar = 0`), whereas a strictly
  increasing inflection point on the rising branch of an arbitrary quasiconcave analytic function
  could also have zero derivative.
- Proposition 5 requires finite third polynomial moment (`Integrable (‖w‖^3 * exp (-h w))`) and
  evaluates `σ_w^2` at `λ = 1` (`priorSecondMoment h 1 = sigSq • 1`) rather than an arbitrary
  `λ`-independent constant (since `priorSecondMoment h λ = λ^(-2/κ) • priorSecondMoment h 1`,
  cf. Eq. (15)).
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Metric Set
open scoped BigOperators Matrix Matrix.Norms.Frobenius Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2501_11280

private lemma inner_toEuclideanLin_eq_transpose {n m : ℕ}
    (y : EuclideanSpace ℝ (Fin n)) (Phi : Matrix (Fin n) (Fin m) ℝ)
    (w : EuclideanSpace ℝ (Fin m)) :
    ⟪y, Matrix.toEuclideanLin Phi w⟫ = ⟪Matrix.toEuclideanLin Phiᵀ y, w⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma norm_toEuclideanLin_le {n m : ℕ} (Phi : Matrix (Fin n) (Fin m) ℝ)
    (w : EuclideanSpace ℝ (Fin m)) :
    ‖Matrix.toEuclideanLin Phi w‖ ≤ ‖Phi‖ * ‖w‖ := by
  have hsq : ‖Matrix.toEuclideanLin Phi w‖ ^ 2 ≤ (‖Phi‖ * ‖w‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, frobenius_norm_sq_eq_sum, PiLp.norm_sq_eq_of_L2,
      Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [Real.norm_eq_abs, sq_abs, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ Phi i j) (fun j ↦ w.ofLp j)
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq

private lemma toEuclideanLin_ne_zero_of_matrix_ne_zero {n m : ℕ}
    {Phi : Matrix (Fin n) (Fin m) ℝ} (hPhi : Phi ≠ 0) :
    Matrix.toEuclideanLin Phi ≠ 0 := by
  intro hzero; apply hPhi; ext i j
  let ej : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (Pi.single j (1 : ℝ))
  have hev := congr_arg (fun f : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) ↦
    (f ej).ofLp i) hzero
  simpa [ej, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Pi.single_apply] using hev

private lemma pos_dims_of_matrix_ne_zero {n m : ℕ}
    {Phi : Matrix (Fin n) (Fin m) ℝ} (hPhi : Phi ≠ 0) : 0 < n ∧ 0 < m :=
  ⟨by by_contra hn; obtain rfl := Nat.eq_zero_of_not_pos hn; exact hPhi (Subsingleton.elim Phi 0),
   by by_contra hm; obtain rfl := Nat.eq_zero_of_not_pos hm; exact hPhi (Subsingleton.elim Phi 0)⟩

private lemma matrix_ne_zero_of_norm_lt {n m : ℕ}
    {y : EuclideanSpace ℝ (Fin n)} {Phi : Matrix (Fin n) (Fin m) ℝ}
    (h : ‖Matrix.toEuclideanLin Phiᵀ y‖ < ‖Phi‖) : Phi ≠ 0 := by
  intro hzero; rw [hzero, norm_zero] at h; exact (norm_nonneg _).not_gt h

private lemma matrix_ne_zero_of_norm_gt {n m : ℕ}
    {y : EuclideanSpace ℝ (Fin n)} {Phi : Matrix (Fin n) (Fin m) ℝ}
    (h : ‖Phi‖ < ‖Matrix.toEuclideanLin Phiᵀ y‖) : Phi ≠ 0 := by
  intro hzero
  have hT : Phiᵀ = 0 := by simp [hzero]
  rw [hT, map_zero, LinearMap.zero_apply, norm_zero] at h
  exact (norm_nonneg _).not_gt h


/-! ### Proposition 5: third-order asymptotic expansion of `Z(λ)` (Appendix E) -/

private lemma exp_taylor_two_remainder {n m : ℕ}
    (y : EuclideanSpace ℝ (Fin n)) (Phi : Matrix (Fin n) (Fin m) ℝ)
    (w : EuclideanSpace ℝ (Fin m)) {t : ℝ} (ht : 0 < t) :
    let a : ℝ := ⟪y, Matrix.toEuclideanLin Phi w⟫
    let b : ℝ := ‖Matrix.toEuclideanLin Phi w‖
    |Real.exp (a * t - (1 / 2 : ℝ) * b ^ 2 * t ^ 2) -
        (1 + a * t + (1 / 2 : ℝ) * (a ^ 2 - b ^ 2) * t ^ 2)| ≤
      (6 * Real.exp ((1 / 2 : ℝ) * ‖y‖ ^ 2) * ‖Phi‖ ^ 3) * ‖w‖ ^ 3 * t ^ 3 := by
  intro a b
  let g₀ : ℝ → ℝ := fun s ↦ Real.exp (a * s - (1 / 2 : ℝ) * b ^ 2 * s ^ 2)
  let g₁ : ℝ → ℝ := fun s ↦ (a - b ^ 2 * s) * g₀ s
  let g₂ : ℝ → ℝ := fun s ↦ ((a - b ^ 2 * s) ^ 2 - b ^ 2) * g₀ s
  let g₃ : ℝ → ℝ := fun s ↦ ((a - b ^ 2 * s) ^ 3 - 3 * b ^ 2 * (a - b ^ 2 * s)) * g₀ s
  have hd_lin : ∀ s, HasDerivAt (fun x : ℝ ↦ a - b ^ 2 * x) (-b ^ 2) s := fun s ↦
    ((hasDerivAt_const s a).sub ((hasDerivAt_id s).const_mul (b ^ 2))).congr_deriv (by ring)
  have hd0 : ∀ s, HasDerivAt g₀ (g₁ s) s := fun s ↦ by
    have hu : HasDerivAt (fun x : ℝ ↦ a * x - (1 / 2 : ℝ) * b ^ 2 * x ^ 2) (a - b ^ 2 * s) s := by
      have hsq_id : (fun x : ℝ ↦ a * x - (1 / 2 : ℝ) * b ^ 2 * x ^ 2) =
          fun x ↦ a * x - (1 / 2 : ℝ) * b ^ 2 * (x * x) := by
        ext x; ring
      rw [hsq_id]
      have h1 := (hasDerivAt_id s).const_mul a
      have h2 := ((hasDerivAt_id s).mul (hasDerivAt_id s)).const_mul ((1 / 2 : ℝ) * b ^ 2)
      exact (h1.sub h2).congr_deriv (by simp only [id_eq]; ring)
    exact hu.exp.congr_deriv (by dsimp only [g₀, g₁]; ring)
  have hd1 : ∀ s, HasDerivAt g₁ (g₂ s) s := fun s ↦
    ((hd_lin s).mul (hd0 s)).congr_deriv (by dsimp only [g₁, g₂]; ring)
  have hd2 : ∀ s, HasDerivAt g₂ (g₃ s) s := fun s ↦ by
    have hsq : HasDerivAt (fun x : ℝ ↦ (a - b ^ 2 * x) ^ 2 - b ^ 2)
        (-2 * b ^ 2 * (a - b ^ 2 * s)) s := by
      have hsq_eq : (fun x : ℝ ↦ (a - b ^ 2 * x) ^ 2 - b ^ 2) =
          fun x : ℝ ↦ (a - b ^ 2 * x) * (a - b ^ 2 * x) - b ^ 2 := by
        ext x; ring
      rw [hsq_eq]
      exact (((hd_lin s).mul (hd_lin s)).sub (hasDerivAt_const s (b ^ 2))).congr_deriv (by ring)
    exact (hsq.mul (hd0 s)).congr_deriv (by dsimp only [g₁, g₂, g₃]; ring)
  have hg_smooth : ContDiff ℝ (2 + 1 : ℕ) g₀ := by
    change ContDiff ℝ (3 : ℕ) (fun s : ℝ ↦ Real.exp (a * s - (1 / 2 : ℝ) * b ^ 2 * s ^ 2))
    fun_prop
  have hid1 : iteratedDeriv 1 g₀ = g₁ := by
    ext s; rw [iteratedDeriv_one]; exact (hd0 s).deriv
  have hid2 : iteratedDeriv 2 g₀ = g₂ := by
    ext s; rw [iteratedDeriv_succ, hid1]; exact (hd1 s).deriv
  have hid3 : iteratedDeriv 3 g₀ = g₃ := by
    ext s; rw [iteratedDeriv_succ, hid2]; exact (hd2 s).deriv
  have hud : UniqueDiffOn ℝ (Icc 0 t) := uniqueDiffOn_Icc ht
  have htay_eval : taylorWithinEval g₀ 2 (Icc 0 t) 0 t =
      1 + a * t + (1 / 2 : ℝ) * (a ^ 2 - b ^ 2) * t ^ 2 := by
    rw [taylorWithinEval_succ, taylorWithinEval_succ, taylor_within_zero_eval]
    have h0mem : (0 : ℝ) ∈ Icc 0 t := left_mem_Icc.mpr ht.le
    rw [iteratedDerivWithin_eq_iteratedDeriv hud
        ((hg_smooth.of_le (by norm_num)).contDiffAt) h0mem,
      iteratedDerivWithin_eq_iteratedDeriv hud
        ((hg_smooth.of_le (by norm_num)).contDiffAt) h0mem,
      hid1, hid2]
    dsimp only [g₀, g₁, g₂]; norm_num [Real.exp_zero]; ring
  have hC_bound : ∀ ξ ∈ Icc (0 : ℝ) t,
      ‖iteratedDerivWithin 3 g₀ (Icc 0 t) ξ‖ ≤
        (12 * Real.exp ((1 / 2 : ℝ) * ‖y‖ ^ 2) * ‖Phi‖ ^ 3) * ‖w‖ ^ 3 := by
    intro ξ hξ
    rw [iteratedDerivWithin_eq_iteratedDeriv hud (hg_smooth.contDiffAt) hξ, hid3, Real.norm_eq_abs]
    let v : EuclideanSpace ℝ (Fin n) := y - ξ • Matrix.toEuclideanLin Phi w
    have hv_inner : a - b ^ 2 * ξ = ⟪v, Matrix.toEuclideanLin Phi w⟫ := by
      dsimp only [v, a, b]
      rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
      ring
    have hv_norm_sq : a * ξ - (1 / 2 : ℝ) * b ^ 2 * ξ ^ 2 =
        (1 / 2 : ℝ) * ‖y‖ ^ 2 - (1 / 2 : ℝ) * ‖v‖ ^ 2 := by
      dsimp only [v, a, b]
      rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    have hcs : |a - b ^ 2 * ξ| ≤ ‖v‖ * b := by
      rw [hv_inner]; exact abs_real_inner_le_norm v (Matrix.toEuclideanLin Phi w)
    have hpoly_bound : |(a - b ^ 2 * ξ) ^ 3 - 3 * b ^ 2 * (a - b ^ 2 * ξ)| ≤
        b ^ 3 * (‖v‖ ^ 3 + 3 * ‖v‖) := by
      calc
        |(a - b ^ 2 * ξ) ^ 3 - 3 * b ^ 2 * (a - b ^ 2 * ξ)|
            ≤ |(a - b ^ 2 * ξ) ^ 3| + |3 * b ^ 2 * (a - b ^ 2 * ξ)| := abs_sub _ _
        _ = |a - b ^ 2 * ξ| ^ 3 + 3 * b ^ 2 * |a - b ^ 2 * ξ| := by
            rw [abs_pow, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
              abs_of_nonneg (sq_nonneg b)]
        _ ≤ (‖v‖ * b) ^ 3 + 3 * b ^ 2 * (‖v‖ * b) := by gcongr
        _ = b ^ 3 * (‖v‖ ^ 3 + 3 * ‖v‖) := by ring
    have hr_bound : (‖v‖ ^ 3 + 3 * ‖v‖) * Real.exp (-(1 / 2 : ℝ) * ‖v‖ ^ 2) ≤ 12 := by
      set r : ℝ := ‖v‖
      have hr : 0 ≤ r := norm_nonneg v
      have hr1 : r ≤ 1 + r ^ 2 := by nlinarith [sq_nonneg (r - 1 / 2)]
      have hr3 : r ^ 3 ≤ 1 + r ^ 4 := by
        rcases le_or_gt r 1 with hle | hgt
        · nlinarith [sq_nonneg r, sq_nonneg (r ^ 2)]
        · have : r ^ 3 ≤ r ^ 4 := by nlinarith [pow_nonneg hr 3]
          linarith [pow_nonneg hr 4]
      set x : ℝ := (1 / 2 : ℝ) * r ^ 2
      have hexp_tay : 1 + x + x ^ 2 / 2 ≤ Real.exp x := by
        simpa [Finset.sum_range_succ, Nat.factorial] using
          Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ x) 3
      have hpoly : r ^ 3 + 3 * r ≤ 12 * (1 + x + x ^ 2 / 2) := by
        dsimp only [x]; nlinarith [hr1, hr3, sq_nonneg r]
      have hmul := mul_le_mul_of_nonneg_right
        (hpoly.trans (mul_le_mul_of_nonneg_left hexp_tay (by norm_num))) (Real.exp_pos (-x)).le
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hmul
      simpa [x] using hmul
    have hb_pow3 : b ^ 3 ≤ (‖Phi‖ * ‖w‖) ^ 3 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_toEuclideanLin_le Phi w) 3
    dsimp only [g₃, g₀]
    rw [abs_mul, abs_of_pos (Real.exp_pos _), hv_norm_sq,
      show (1 / 2 : ℝ) * ‖y‖ ^ 2 - (1 / 2 : ℝ) * ‖v‖ ^ 2 =
        (1 / 2 : ℝ) * ‖y‖ ^ 2 + -(1 / 2 : ℝ) * ‖v‖ ^ 2 by ring, Real.exp_add]
    calc
      |(a - b ^ 2 * ξ) ^ 3 - 3 * b ^ 2 * (a - b ^ 2 * ξ)| *
          (Real.exp ((1 / 2 : ℝ) * ‖y‖ ^ 2) * Real.exp (-(1 / 2 : ℝ) * ‖v‖ ^ 2))
          ≤ (b ^ 3 * (‖v‖ ^ 3 + 3 * ‖v‖)) *
              (Real.exp ((1 / 2 : ℝ) * ‖y‖ ^ 2) * Real.exp (-(1 / 2 : ℝ) * ‖v‖ ^ 2)) := by gcongr
      _ = b ^ 3 * Real.exp ((1 / 2 : ℝ) * ‖y‖ ^ 2) *
            ((‖v‖ ^ 3 + 3 * ‖v‖) * Real.exp (-(1 / 2 : ℝ) * ‖v‖ ^ 2)) := by ring
      _ ≤ (‖Phi‖ * ‖w‖) ^ 3 * Real.exp ((1 / 2 : ℝ) * ‖y‖ ^ 2) * 12 := by gcongr
      _ = (12 * Real.exp ((1 / 2 : ℝ) * ‖y‖ ^ 2) * ‖Phi‖ ^ 3) * ‖w‖ ^ 3 := by ring
  have hbound := taylor_mean_remainder_bound hg_smooth.contDiffOn
    (right_mem_Icc.mpr ht.le) hC_bound
  rw [htay_eval, Real.norm_eq_abs, sub_zero] at hbound
  refine hbound.trans ?_
  have hnn : 0 ≤ Real.exp ((1 / 2 : ℝ) * ‖y‖ ^ 2) * ‖Phi‖ ^ 3 * ‖w‖ ^ 3 * t ^ 3 := by positivity
  norm_num [Nat.factorial]
  ring_nf at hnn ⊢
  linarith [hnn]

/-- **Proposition 5** (`\label{prop: Z asymptotic expansion}`, Appendix E): under finite third
prior moment and `priorMean h 1 = 0`, `priorSecondMoment h 1 = sigSq • I_m`, `Z(λ)` admits the
third-order asymptotic expansion around `λ = +∞`. -/
theorem marginalLikelihood_asymptotic_expansion {n m : ℕ} {κ : ℝ}
    {h : EuclideanSpace ℝ (Fin m) → ℝ} (hh : IsHomogeneousReg κ h)
    (hmom : Integrable (fun w : EuclideanSpace ℝ (Fin m) ↦ ‖w‖ ^ 3 * Real.exp (-h w)) volume)
    {sigSq : ℝ} (hmean : priorMean h 1 = 0)
    (hcov : priorSecondMoment h 1 = sigSq • (1 : Matrix (Fin m) (Fin m) ℝ))
    (y : EuclideanSpace ℝ (Fin n)) (Phi : Matrix (Fin n) (Fin m) ℝ) :
    (fun lam : ℝ ↦
      marginalLikelihood y Phi h lam -
        (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2) *
          (1 + sigSq / 2 * (‖Matrix.toEuclideanLin Phiᵀ y‖ ^ 2 - ‖Phi‖ ^ 2) *
            lam ^ (-(2 : ℝ) / κ))) =O[atTop]
      fun lam : ℝ ↦ lam ^ (-(3 : ℝ) / κ) := by
  have hint0 : Integrable (priorDensity h 1) volume := hh.integrable_priorDensity one_pos
  have hint1 : Integrable (fun w : EuclideanSpace ℝ (Fin m) ↦ ‖w‖ * priorDensity h 1 w) volume := by
    simpa only [pow_one] using integrable_priorDensity_mul_pow hh hmom (by norm_num : 1 ≤ 3) one_pos
  have hint2 := integrable_priorDensity_mul_pow hh hmom (by norm_num : 2 ≤ 3) one_pos
  have hint3 := integrable_priorDensity_mul_pow hh hmom le_rfl one_pos
  let Llin : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
    (innerSL ℝ y).comp (Matrix.toEuclideanLin Phi).toContinuousLinearMap
  have h_mean_int :
      (∫ w : EuclideanSpace ℝ (Fin m), priorDensity h 1 w * ⟪y, Matrix.toEuclideanLin Phi w⟫) =
        0 := by
    have hsmul_int : Integrable (fun w : EuclideanSpace ℝ (Fin m) ↦ priorDensity h 1 w • w)
        volume := by
      refine hint1.mono'
        (hint0.aestronglyMeasurable.smul continuous_id.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun w ↦ ?_)
      rw [norm_smul, Real.norm_of_nonneg (hh.priorDensity_pos one_pos w).le, mul_comm]
    have hcomm := Llin.integral_comp_comm hsmul_int
    have hLlin_eq : (fun w : EuclideanSpace ℝ (Fin m) ↦ Llin (priorDensity h 1 w • w)) =
        fun w : EuclideanSpace ℝ (Fin m) ↦
          priorDensity h 1 w * ⟪y, Matrix.toEuclideanLin Phi w⟫ := by
      ext w; simp [Llin, map_smul, smul_eq_mul, innerSL_apply_apply]
    rw [hLlin_eq, ← priorMean_def, hmean, map_zero] at hcomm
    exact hcomm
  have hint_a : Integrable
      (fun w : EuclideanSpace ℝ (Fin m) ↦ priorDensity h 1 w * ⟪y, Matrix.toEuclideanLin Phi w⟫)
      volume := by
    refine (hint1.const_mul (‖y‖ * ‖Phi‖)).mono'
      (hint0.aestronglyMeasurable.mul Llin.continuous.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun w ↦ ?_)
    have hcs : |⟪y, Matrix.toEuclideanLin Phi w⟫| ≤ ‖y‖ * ‖Phi‖ * ‖w‖ := by
      calc
        |⟪y, Matrix.toEuclideanLin Phi w⟫| ≤ ‖y‖ * ‖Matrix.toEuclideanLin Phi w‖ :=
          abs_real_inner_le_norm _ _
        _ ≤ ‖y‖ * (‖Phi‖ * ‖w‖) :=
          mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le Phi w) (norm_nonneg _)
        _ = ‖y‖ * ‖Phi‖ * ‖w‖ := by ring
    rw [norm_mul, Real.norm_of_nonneg (hh.priorDensity_pos one_pos w).le, Real.norm_eq_abs]
    calc
      priorDensity h 1 w * |⟪y, Matrix.toEuclideanLin Phi w⟫|
          ≤ priorDensity h 1 w * (‖y‖ * ‖Phi‖ * ‖w‖) :=
        mul_le_mul_of_nonneg_left hcs (hh.priorDensity_pos one_pos w).le
      _ = ‖y‖ * ‖Phi‖ * (‖w‖ * priorDensity h 1 w) := by ring
  have hint_a2 : Integrable
      (fun w : EuclideanSpace ℝ (Fin m) ↦
        priorDensity h 1 w * ⟪y, Matrix.toEuclideanLin Phi w⟫ ^ 2) volume := by
    refine (hint2.const_mul ((‖y‖ * ‖Phi‖) ^ 2)).mono'
      (hint0.aestronglyMeasurable.mul (Llin.continuous.pow 2).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun w ↦ ?_)
    have hcs : ⟪y, Matrix.toEuclideanLin Phi w⟫ ^ 2 ≤ (‖y‖ * ‖Phi‖ * ‖w‖) ^ 2 := by
      rw [← sq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      calc
        |⟪y, Matrix.toEuclideanLin Phi w⟫| ≤ ‖y‖ * ‖Matrix.toEuclideanLin Phi w‖ :=
          abs_real_inner_le_norm _ _
        _ ≤ ‖y‖ * (‖Phi‖ * ‖w‖) :=
          mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le Phi w) (norm_nonneg _)
        _ = ‖y‖ * ‖Phi‖ * ‖w‖ := by ring
    rw [Real.norm_of_nonneg (mul_nonneg (hh.priorDensity_pos one_pos w).le (sq_nonneg _))]
    calc
      priorDensity h 1 w * ⟪y, Matrix.toEuclideanLin Phi w⟫ ^ 2
          ≤ priorDensity h 1 w * (‖y‖ * ‖Phi‖ * ‖w‖) ^ 2 :=
        mul_le_mul_of_nonneg_left hcs (hh.priorDensity_pos one_pos w).le
      _ = (‖y‖ * ‖Phi‖) ^ 2 * (‖w‖ ^ 2 * priorDensity h 1 w) := by ring
  have hint_b2 : Integrable
      (fun w : EuclideanSpace ℝ (Fin m) ↦
        priorDensity h 1 w * ‖Matrix.toEuclideanLin Phi w‖ ^ 2) volume := by
    have hcont : Continuous (fun w : EuclideanSpace ℝ (Fin m) ↦
        ‖(Matrix.toEuclideanLin Phi).toContinuousLinearMap w‖ ^ 2) := by fun_prop
    refine (hint2.const_mul (‖Phi‖ ^ 2)).mono'
      (hint0.aestronglyMeasurable.mul hcont.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun w ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hh.priorDensity_pos one_pos w).le (sq_nonneg _))]
    have hsq : ‖Matrix.toEuclideanLin Phi w‖ ^ 2 ≤ (‖Phi‖ * ‖w‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_toEuclideanLin_le Phi w) 2
    calc
      priorDensity h 1 w * ‖Matrix.toEuclideanLin Phi w‖ ^ 2
          ≤ priorDensity h 1 w * (‖Phi‖ * ‖w‖) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (hh.priorDensity_pos one_pos w).le
      _ = ‖Phi‖ ^ 2 * (‖w‖ ^ 2 * priorDensity h 1 w) := by ring
  have hint_ij := integrable_priorDensity_coord_sq hh
    (priorMoment_integrable_of_norm_pow_three hh hmom).2 one_pos
  have h_int_a2 :
      (∫ w : EuclideanSpace ℝ (Fin m),
        priorDensity h 1 w * ⟪y, Matrix.toEuclideanLin Phi w⟫ ^ 2) =
        sigSq * ‖Matrix.toEuclideanLin Phiᵀ y‖ ^ 2 := by
    set u : EuclideanSpace ℝ (Fin m) := Matrix.toEuclideanLin Phiᵀ y
    have hexp_fn : (fun w : EuclideanSpace ℝ (Fin m) ↦
        priorDensity h 1 w * ⟪y, Matrix.toEuclideanLin Phi w⟫ ^ 2) =
        fun w ↦ ∑ i : Fin m, ∑ j : Fin m,
          (u.ofLp i * u.ofLp j) * (priorDensity h 1 w * (w.ofLp i * w.ofLp j)) := by
      ext w
      rw [inner_toEuclideanLin_eq_transpose, PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial, u]
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hexp_fn, integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ (hint_ij i j).const_mul _]
    simp_rw [integral_finsetSum Finset.univ fun j _ ↦ (hint_ij _ j).const_mul _,
      MeasureTheory.integral_const_mul, ← priorSecondMoment_apply, hcov, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]; ring
  have h_int_b2 :
      (∫ w : EuclideanSpace ℝ (Fin m),
        priorDensity h 1 w * ‖Matrix.toEuclideanLin Phi w‖ ^ 2) =
        sigSq * ‖Phi‖ ^ 2 := by
    have hexp_fn : (fun w : EuclideanSpace ℝ (Fin m) ↦
        priorDensity h 1 w * ‖Matrix.toEuclideanLin Phi w‖ ^ 2) =
        fun w ↦ ∑ k : Fin n, ∑ i : Fin m, ∑ j : Fin m,
          (Phi k i * Phi k j) * (priorDensity h 1 w * (w.ofLp i * w.ofLp j)) := by
      ext w
      rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Real.norm_eq_abs, sq_abs, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct]
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hexp_fn, integral_finsetSum Finset.univ fun k _ ↦
      integrable_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ (hint_ij i j).const_mul _]
    simp_rw [integral_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ (hint_ij i j).const_mul _,
      integral_finsetSum Finset.univ fun j _ ↦ (hint_ij _ j).const_mul _,
      MeasureTheory.integral_const_mul, ← priorSecondMoment_apply, hcov, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    rw [frobenius_norm_sq_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
  let C0 : ℝ := (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2)
  let C_rem : ℝ := 6 * Real.exp ((1 / 2 : ℝ) * ‖y‖ ^ 2) * ‖Phi‖ ^ 3
  let M3 : ℝ := ∫ w : EuclideanSpace ℝ (Fin m), ‖w‖ ^ 3 * priorDensity h 1 w
  refine Asymptotics.isBigO_iff.mpr ⟨C0 * C_rem * M3, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  set t : ℝ := lam ^ (-(1 : ℝ) / κ)
  have ht : 0 < t := Real.rpow_pos_of_pos hlam _
  have ht2 : t ^ 2 = lam ^ (-(2 : ℝ) / κ) := by
    dsimp only [t]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hlam.le]; congr 1; ring
  have ht3 : t ^ 3 = lam ^ (-(3 : ℝ) / κ) := by
    dsimp only [t]; rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hlam.le]; congr 1; ring
  let g_exp : EuclideanSpace ℝ (Fin m) → ℝ := fun w ↦
    priorDensity h 1 w *
      Real.exp (t * ⟪y, Matrix.toEuclideanLin Phi w⟫ -
        (1 / 2 : ℝ) * t ^ 2 * ‖Matrix.toEuclideanLin Phi w‖ ^ 2)
  let g_quad : EuclideanSpace ℝ (Fin m) → ℝ := fun w ↦
    priorDensity h 1 w *
      (1 + ⟪y, Matrix.toEuclideanLin Phi w⟫ * t +
        (1 / 2 : ℝ) * (⟪y, Matrix.toEuclideanLin Phi w⟫ ^ 2 -
          ‖Matrix.toEuclideanLin Phi w‖ ^ 2) * t ^ 2)
  have hg_exp_int : Integrable g_exp volume := by
    refine (hint0.const_mul (Real.exp ((1 / 2 : ℝ) * ‖y‖ ^ 2))).mono' ?_
      (Filter.Eventually.of_forall fun w ↦ ?_)
    · have hcont : Continuous (fun w : EuclideanSpace ℝ (Fin m) ↦
          Real.exp (t * ⟪y, (Matrix.toEuclideanLin Phi).toContinuousLinearMap w⟫ -
            (1 / 2 : ℝ) * t ^ 2 * ‖(Matrix.toEuclideanLin Phi).toContinuousLinearMap w‖ ^ 2)) := by
        fun_prop
      exact hint0.aestronglyMeasurable.mul hcont.aestronglyMeasurable
    · have hexp_le : Real.exp (t * ⟪y, Matrix.toEuclideanLin Phi w⟫ -
          (1 / 2 : ℝ) * t ^ 2 * ‖Matrix.toEuclideanLin Phi w‖ ^ 2) ≤
          Real.exp ((1 / 2 : ℝ) * ‖y‖ ^ 2) := by
        rw [Real.exp_le_exp]
        have hsq : ‖y - t • Matrix.toEuclideanLin Phi w‖ ^ 2 =
            ‖y‖ ^ 2 - 2 * (t * ⟪y, Matrix.toEuclideanLin Phi w⟫) +
              t ^ 2 * ‖Matrix.toEuclideanLin Phi w‖ ^ 2 := by
          rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg ht.le, mul_pow]
        nlinarith [sq_nonneg ‖y - t • Matrix.toEuclideanLin Phi w‖]
      have hp : 0 ≤ priorDensity h 1 w := (hh.priorDensity_pos one_pos w).le
      rw [Real.norm_of_nonneg (mul_nonneg hp (Real.exp_pos _).le)]
      nlinarith
  have hg_quad_eq : g_quad = fun w ↦
      priorDensity h 1 w + t • (priorDensity h 1 w * ⟪y, Matrix.toEuclideanLin Phi w⟫) +
        ((1 / 2 : ℝ) * t ^ 2) •
          (priorDensity h 1 w * ⟪y, Matrix.toEuclideanLin Phi w⟫ ^ 2 -
            priorDensity h 1 w * ‖Matrix.toEuclideanLin Phi w‖ ^ 2) := by
    ext w; dsimp only [g_quad]; simp only [smul_eq_mul]; ring
  have hg_quad_int : Integrable g_quad volume := by
    rw [hg_quad_eq]
    exact (hint0.add (hint_a.smul t)).add ((hint_a2.sub hint_b2).smul ((1 / 2 : ℝ) * t ^ 2))
  have hg_quad_val : (∫ w : EuclideanSpace ℝ (Fin m), g_quad w) =
      1 + sigSq / 2 * (‖Matrix.toEuclideanLin Phiᵀ y‖ ^ 2 - ‖Phi‖ ^ 2) *
        lam ^ (-(2 : ℝ) / κ) := by
    have hsplit : (∫ w : EuclideanSpace ℝ (Fin m), g_quad w) =
        (∫ w : EuclideanSpace ℝ (Fin m), priorDensity h 1 w) +
          t • (∫ w : EuclideanSpace ℝ (Fin m),
            priorDensity h 1 w * ⟪y, Matrix.toEuclideanLin Phi w⟫) +
          ((1 / 2 : ℝ) * t ^ 2) •
            ((∫ w : EuclideanSpace ℝ (Fin m),
                priorDensity h 1 w * ⟪y, Matrix.toEuclideanLin Phi w⟫ ^ 2) -
              (∫ w : EuclideanSpace ℝ (Fin m),
                priorDensity h 1 w * ‖Matrix.toEuclideanLin Phi w‖ ^ 2)) := by
      rw [hg_quad_eq]
      exact (MeasureTheory.integral_add (hint0.add (hint_a.smul t))
        ((hint_a2.sub hint_b2).smul ((1 / 2 : ℝ) * t ^ 2))).trans (by
          congr 1
          · exact (MeasureTheory.integral_add hint0 (hint_a.smul t)).trans
              (congrArg _ (MeasureTheory.integral_smul t _))
          · exact (MeasureTheory.integral_smul ((1 / 2 : ℝ) * t ^ 2) _).trans
              (congrArg _ (MeasureTheory.integral_sub hint_a2 hint_b2)))
    rw [hsplit, hh.integral_priorDensity one_pos, h_mean_int, smul_zero, add_zero,
      h_int_a2, h_int_b2, smul_eq_mul, ht2]
    ring
  have hZ_eq : marginalLikelihood y Phi h lam = C0 * ∫ w : EuclideanSpace ℝ (Fin m), g_exp w := by
    rw [iidGaussianLikelihood_mul_priorDensity_scaling hh y Phi hlam]
    dsimp only [C0, g_exp]; rw [← ht2]
  rw [hZ_eq, ← hg_quad_val, ← mul_sub, norm_mul,
    Real.norm_of_nonneg (by dsimp only [C0]; positivity), ← integral_sub hg_exp_int hg_quad_int]
  have h_diff_bound : ∀ w : EuclideanSpace ℝ (Fin m),
      ‖g_exp w - g_quad w‖ ≤ (C_rem * t ^ 3) * (‖w‖ ^ 3 * priorDensity h 1 w) := by
    intro w
    have hp_nn : 0 ≤ priorDensity h 1 w := (hh.priorDensity_pos one_pos w).le
    have hrem := exp_taylor_two_remainder y Phi w ht
    have hfact : g_exp w - g_quad w = priorDensity h 1 w *
        (Real.exp (⟪y, Matrix.toEuclideanLin Phi w⟫ * t -
            (1 / 2 : ℝ) * ‖Matrix.toEuclideanLin Phi w‖ ^ 2 * t ^ 2) -
          (1 + ⟪y, Matrix.toEuclideanLin Phi w⟫ * t +
            (1 / 2 : ℝ) * (⟪y, Matrix.toEuclideanLin Phi w⟫ ^ 2 -
              ‖Matrix.toEuclideanLin Phi w‖ ^ 2) * t ^ 2)) := by
      dsimp only [g_exp, g_quad]; ring
    rw [hfact, norm_mul, Real.norm_of_nonneg hp_nn, Real.norm_eq_abs]
    calc
      priorDensity h 1 w *
          |Real.exp (⟪y, Matrix.toEuclideanLin Phi w⟫ * t -
              (1 / 2 : ℝ) * ‖Matrix.toEuclideanLin Phi w‖ ^ 2 * t ^ 2) -
            (1 + ⟪y, Matrix.toEuclideanLin Phi w⟫ * t +
              (1 / 2 : ℝ) * (⟪y, Matrix.toEuclideanLin Phi w⟫ ^ 2 -
                ‖Matrix.toEuclideanLin Phi w‖ ^ 2) * t ^ 2)|
          ≤ priorDensity h 1 w * (C_rem * ‖w‖ ^ 3 * t ^ 3) :=
        mul_le_mul_of_nonneg_left hrem hp_nn
      _ = (C_rem * t ^ 3) * (‖w‖ ^ 3 * priorDensity h 1 w) := by ring
  have h_int_norm : ‖∫ w : EuclideanSpace ℝ (Fin m), (g_exp w - g_quad w)‖ ≤
      (C_rem * t ^ 3) * M3 :=
    (norm_integral_le_integral_norm _).trans
      ((integral_mono (hg_exp_int.sub hg_quad_int).norm (hint3.const_mul (C_rem * t ^ 3))
        h_diff_bound).trans_eq (MeasureTheory.integral_const_mul _ _))
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hlam.le _), ← ht3]
  calc
    C0 * ‖∫ w : EuclideanSpace ℝ (Fin m), (g_exp w - g_quad w)‖
        ≤ C0 * ((C_rem * t ^ 3) * M3) :=
      mul_le_mul_of_nonneg_left h_int_norm (by dsimp only [C0]; positivity)
    _ = C0 * C_rem * M3 * t ^ 3 := by ring

/-! ### Repaired Theorem 2: Empirical Bayes ARD dichotomy for general regularizers -/

private lemma sigSq_pos_of_pos_dim {m : ℕ} (hm : 0 < m) {κ : ℝ}
    {h : EuclideanSpace ℝ (Fin m) → ℝ} (hh : IsHomogeneousReg κ h)
    (hmom2 : Integrable (fun w : EuclideanSpace ℝ (Fin m) ↦ ‖w‖ ^ 2 * Real.exp (-h w)) volume)
    {sigSq : ℝ} (hcov : priorSecondMoment h 1 = sigSq • (1 : Matrix (Fin m) (Fin m) ℝ)) :
    0 < sigSq := by
  set i₀ : Fin m := ⟨0, hm⟩
  have hmat := congr_fun (congr_fun hcov i₀) i₀
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, mul_one] at hmat
  rw [← hmat]
  exact priorSecondMoment_diag_pos hh hmom2 one_pos i₀

private lemma quasiconcaveOn_Ioi_min_le {f : ℝ → ℝ}
    (hqc : QuasiconcaveOn ℝ (Ioi (0 : ℝ)) f) {x y t : ℝ}
    (hx : 0 < x) (hxt : x < t) (hty : t < y) :
    min (f x) (f y) ≤ f t := by
  set a : ℝ := (y - t) / (y - x)
  set b : ℝ := (t - x) / (y - x)
  have hden : 0 < y - x := by linarith
  have ha : 0 ≤ a := div_nonneg (by linarith) hden.le
  have hb : 0 ≤ b := div_nonneg (by linarith) hden.le
  have hab : a + b = 1 := by dsimp only [a, b]; field_simp [hden.ne']; ring
  have hcomb : a • x + b • y = t := by
    dsimp only [a, b]; rw [smul_eq_mul, smul_eq_mul]; field_simp [hden.ne']; ring
  have hmin := (quasiconcaveOn_iff_min_le.mp hqc).2 hx (hx.trans (hxt.trans hty)) ha hb hab
  rwa [hcomb] at hmin

/-- **Repaired Theorem 2** (`\label{theorem: EB regularized linear regression model}`, ARD branch
`‖Φᵀ y‖_2 < ‖Φ‖_F`): under finite third prior moment, zero mean, isotropic second moment, and
quasiconcavity of `Z`, `‖Φᵀ y‖_2 < ‖Φ‖_F` implies `IsEBDivergentMax Z` (`λ̂ = ∞`). -/
theorem eb_general_divergent_of_norm_lt {n m : ℕ} {κ : ℝ}
    {h : EuclideanSpace ℝ (Fin m) → ℝ} (hh : IsHomogeneousReg κ h)
    (hmom : Integrable (fun w : EuclideanSpace ℝ (Fin m) ↦ ‖w‖ ^ 3 * Real.exp (-h w)) volume)
    {sigSq : ℝ} (hmean : priorMean h 1 = 0)
    (hcov : priorSecondMoment h 1 = sigSq • (1 : Matrix (Fin m) (Fin m) ℝ))
    (y : EuclideanSpace ℝ (Fin n)) (Phi : Matrix (Fin n) (Fin m) ℝ)
    (hqc : QuasiconcaveOn ℝ (Ioi (0 : ℝ)) (marginalLikelihood y Phi h))
    (hnorm : ‖Matrix.toEuclideanLin Phiᵀ y‖ < ‖Phi‖) :
    IsEBDivergentMax (marginalLikelihood y Phi h) := by
  have hm : 0 < m := (pos_dims_of_matrix_ne_zero (matrix_ne_zero_of_norm_lt hnorm)).2
  have hsig : 0 < sigSq := sigSq_pos_of_pos_dim hm hh
    (priorMoment_integrable_of_norm_pow_three hh hmom).2 hcov
  have hκ : 0 < κ := hh.hom.kappa_pos
  let L : ℝ := (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2)
  have hL : 0 < L := by dsimp only [L]; positivity
  have hdiff_sq : 0 < ‖Phi‖ ^ 2 - ‖Matrix.toEuclideanLin Phiᵀ y‖ ^ 2 := by
    linarith [pow_lt_pow_left₀ hnorm (norm_nonneg _) two_ne_zero]
  let c₁ : ℝ := L * (sigSq / 2) * (‖Phi‖ ^ 2 - ‖Matrix.toEuclideanLin Phiᵀ y‖ ^ 2)
  have hc₁ : 0 < c₁ := by dsimp only [c₁]; positivity
  obtain ⟨C, _, hC_bound⟩ :=
    (marginalLikelihood_asymptotic_expansion hh hmom hmean hcov y Phi).exists_nonneg
  rw [Asymptotics.isBigOWith_iff] at hC_bound
  have hrpow_zero : Tendsto (fun lam : ℝ ↦ C * lam ^ (-(1 : ℝ) / κ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun lam : ℝ ↦ lam ^ (-(1 : ℝ) / κ)) atTop (𝓝 0) := by
      simpa [neg_div] using tendsto_rpow_neg_atTop (one_div_pos.mpr hκ)
    simpa using tendsto_const_nhds.mul h1
  have hev_small : ∀ᶠ lam : ℝ in atTop, C * lam ^ (-(1 : ℝ) / κ) ≤ c₁ / 2 :=
    hrpow_zero.eventually (eventually_le_nhds (by linarith))
  have hev_lt_L : ∀ᶠ lam : ℝ in atTop, marginalLikelihood y Phi h lam < L := by
    filter_upwards [hC_bound, hev_small, eventually_gt_atTop (0 : ℝ)] with lam hbound hsmall hlam
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hlam.le _)] at hbound
    have hle : marginalLikelihood y Phi h lam ≤
        L * (1 + sigSq / 2 * (‖Matrix.toEuclideanLin Phiᵀ y‖ ^ 2 - ‖Phi‖ ^ 2) *
          lam ^ (-(2 : ℝ) / κ)) + C * lam ^ (-(3 : ℝ) / κ) := by
      have h1 := (abs_le.mp hbound).2; dsimp only [L] at h1 ⊢; linarith
    have hr_split : lam ^ (-(3 : ℝ) / κ) = lam ^ (-(2 : ℝ) / κ) * lam ^ (-(1 : ℝ) / κ) := by
      rw [← Real.rpow_add hlam]; congr 1; ring
    have h_alg : L * (1 + sigSq / 2 * (‖Matrix.toEuclideanLin Phiᵀ y‖ ^ 2 - ‖Phi‖ ^ 2) *
          lam ^ (-(2 : ℝ) / κ)) + C * lam ^ (-(3 : ℝ) / κ) =
        L - (c₁ - C * lam ^ (-(1 : ℝ) / κ)) * lam ^ (-(2 : ℝ) / κ) := by
      rw [hr_split]; dsimp only [c₁]; ring
    rw [h_alg] at hle
    have h_pos_term : 0 < (c₁ - C * lam ^ (-(1 : ℝ) / κ)) * lam ^ (-(2 : ℝ) / κ) :=
      mul_pos (by linarith) (Real.rpow_pos_of_pos hlam _)
    linarith
  have hlim := tendsto_marginalLikelihood_atTop hh y Phi
  refine isEBDivergentMax_iff.mpr ⟨L, hlim, fun lam₁ hlam₁ ↦ ?_⟩
  by_contra hge
  push Not at hge
  obtain ⟨t₁, ht₁_gt, ht₁_lt_L⟩ := ((eventually_gt_atTop lam₁).and hev_lt_L).exists
  have hev_above : ∀ᶠ t : ℝ in atTop,
      marginalLikelihood y Phi h t₁ < marginalLikelihood y Phi h t :=
    hlim.eventually (eventually_gt_nhds ht₁_lt_L)
  obtain ⟨t₂, ht₂_gt, ht₂_val⟩ := ((eventually_gt_atTop t₁).and hev_above).exists
  have hmin := quasiconcaveOn_Ioi_min_le hqc hlam₁ ht₁_gt ht₂_gt
  rcases min_cases (marginalLikelihood y Phi h lam₁) (marginalLikelihood y Phi h t₂) with
      ⟨h_eq, _⟩ | ⟨h_eq, _⟩ <;> linarith

/-- **Repaired Theorem 2** (`\label{theorem: EB regularized linear regression model}`, finite
maximizer branch `‖Φ‖_F < ‖Φᵀ y‖_2`): under finite third prior moment, zero mean, isotropic second
moment, and quasiconcavity of `Z`, `‖Φ‖_F < ‖Φᵀ y‖_2` implies there is a unique global maximizer
`λ^* > 0` on `(0, ∞)` and `(dZ/dλ)(λ^*) = 0`. -/
theorem eb_general_unique_maximizer_of_norm_gt {n m : ℕ} {κ : ℝ}
    {h : EuclideanSpace ℝ (Fin m) → ℝ} (hh : IsHomogeneousReg κ h)
    (hmom : Integrable (fun w : EuclideanSpace ℝ (Fin m) ↦ ‖w‖ ^ 3 * Real.exp (-h w)) volume)
    {sigSq : ℝ} (hmean : priorMean h 1 = 0)
    (hcov : priorSecondMoment h 1 = sigSq • (1 : Matrix (Fin m) (Fin m) ℝ))
    (y : EuclideanSpace ℝ (Fin n)) (Phi : Matrix (Fin n) (Fin m) ℝ)
    (hqc : QuasiconcaveOn ℝ (Ioi (0 : ℝ)) (marginalLikelihood y Phi h))
    (hnorm : ‖Phi‖ < ‖Matrix.toEuclideanLin Phiᵀ y‖) :
    ∃! lamStar : ℝ, IsEBUniqueMaximizer (marginalLikelihood y Phi h) lamStar ∧
      deriv (marginalLikelihood y Phi h) lamStar = 0 := by
  have hPhi : Phi ≠ 0 := matrix_ne_zero_of_norm_gt hnorm
  have hm : 0 < m := (pos_dims_of_matrix_ne_zero hPhi).2
  have hsig : 0 < sigSq := sigSq_pos_of_pos_dim hm hh
    (priorMoment_integrable_of_norm_pow_three hh hmom).2 hcov
  have hκ : 0 < κ := hh.hom.kappa_pos
  let Z := marginalLikelihood y Phi h
  let L : ℝ := (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2)
  have hL : 0 < L := by dsimp only [L]; positivity
  have hdiff_sq : 0 < ‖Matrix.toEuclideanLin Phiᵀ y‖ ^ 2 - ‖Phi‖ ^ 2 := by
    linarith [pow_lt_pow_left₀ hnorm (norm_nonneg _) two_ne_zero]
  let c₁ : ℝ := L * (sigSq / 2) * (‖Matrix.toEuclideanLin Phiᵀ y‖ ^ 2 - ‖Phi‖ ^ 2)
  have hc₁ : 0 < c₁ := by dsimp only [c₁]; positivity
  obtain ⟨C, _, hC_bound⟩ :=
    (marginalLikelihood_asymptotic_expansion hh hmom hmean hcov y Phi).exists_nonneg
  rw [Asymptotics.isBigOWith_iff] at hC_bound
  have hrpow_zero : Tendsto (fun lam : ℝ ↦ C * lam ^ (-(1 : ℝ) / κ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun lam : ℝ ↦ lam ^ (-(1 : ℝ) / κ)) atTop (𝓝 0) := by
      simpa [neg_div] using tendsto_rpow_neg_atTop (one_div_pos.mpr hκ)
    simpa using tendsto_const_nhds.mul h1
  have hev_small : ∀ᶠ lam : ℝ in atTop, C * lam ^ (-(1 : ℝ) / κ) ≤ c₁ / 2 :=
    hrpow_zero.eventually (eventually_le_nhds (by linarith))
  have hev_gt_L : ∀ᶠ lam : ℝ in atTop, L < Z lam := by
    filter_upwards [hC_bound, hev_small, eventually_gt_atTop (0 : ℝ)] with lam hbound hsmall hlam
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hlam.le _)] at hbound
    have hge : L * (1 + sigSq / 2 * (‖Matrix.toEuclideanLin Phiᵀ y‖ ^ 2 - ‖Phi‖ ^ 2) *
          lam ^ (-(2 : ℝ) / κ)) - C * lam ^ (-(3 : ℝ) / κ) ≤ Z lam := by
      have h1 := (abs_le.mp hbound).1; dsimp only [Z, L] at h1 ⊢; linarith
    have hr_split : lam ^ (-(3 : ℝ) / κ) = lam ^ (-(2 : ℝ) / κ) * lam ^ (-(1 : ℝ) / κ) := by
      rw [← Real.rpow_add hlam]; congr 1; ring
    have h_alg : L * (1 + sigSq / 2 * (‖Matrix.toEuclideanLin Phiᵀ y‖ ^ 2 - ‖Phi‖ ^ 2) *
          lam ^ (-(2 : ℝ) / κ)) - C * lam ^ (-(3 : ℝ) / κ) =
        L + (c₁ - C * lam ^ (-(1 : ℝ) / κ)) * lam ^ (-(2 : ℝ) / κ) := by
      rw [hr_split]; dsimp only [c₁]; ring
    rw [h_alg] at hge
    have h_pos_term : 0 < (c₁ - C * lam ^ (-(1 : ℝ) / κ)) * lam ^ (-(2 : ℝ) / κ) :=
      mul_pos (by linarith) (Real.rpow_pos_of_pos hlam _)
    linarith
  obtain ⟨lam₀, hlam₀_pos, hZL⟩ := ((eventually_gt_atTop (0 : ℝ)).and hev_gt_L).exists
  have hZ0_pos : 0 < Z lam₀ := hL.trans hZL
  have hlim_top : Tendsto Z atTop (𝓝 L) := tendsto_marginalLikelihood_atTop hh y Phi
  obtain ⟨R, hR⟩ := eventually_atTop.mp (hlim_top.eventually (eventually_lt_nhds hZL))
  let B : ℝ := max R lam₀
  have hB_gt : ∀ lam : ℝ, B < lam → Z lam < Z lam₀ := fun lam hlam ↦
    hR lam ((le_max_left R lam₀).trans hlam.le)
  have hnhds_zero : ∀ᶠ lam in 𝓝[>] (0 : ℝ), Z lam < Z lam₀ :=
    (tendsto_marginalLikelihood_zero_right hh y hPhi).eventually (eventually_lt_nhds hZ0_pos)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hnhds_zero
  obtain ⟨δ, hδ_pos, hδ⟩ := hnhds_zero
  let A : ℝ := min (δ / 2) (lam₀ / 2)
  have hA_pos : 0 < A := lt_min (by positivity) (by positivity)
  have hA_lt_lam₀ : A < lam₀ := (min_le_right _ _).trans_lt (by linarith)
  have hA_lt : ∀ lam : ℝ, 0 < lam → lam < A → Z lam < Z lam₀ := fun lam h0 hA ↦
    hδ (by
      rw [dist_zero_right, Real.norm_of_nonneg h0.le]
      exact hA.trans ((min_le_left _ _).trans_lt (by linarith))) h0
  have hcont : ContinuousOn Z (Icc A B) :=
    (analyticOnNhd_marginalLikelihood hh y Phi).continuousOn.mono fun x hx ↦
      hA_pos.trans_le hx.1
  obtain ⟨lamStar, hstar_in, hstar_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨lam₀, hA_lt_lam₀.le, le_max_right R lam₀⟩ hcont
  have hstar_pos : 0 < lamStar := hA_pos.trans_le hstar_in.1
  have hZ_le_star : ∀ lam > 0, Z lam ≤ Z lamStar := fun lam hlam ↦ by
    have hlam₀_le : Z lam₀ ≤ Z lamStar := hstar_max ⟨hA_lt_lam₀.le, le_max_right R lam₀⟩
    rcases lt_or_ge lam A with h1 | h1
    · exact (hA_lt lam hlam h1).le.trans hlam₀_le
    · rcases le_or_gt lam B with h2 | h2
      · exact hstar_max ⟨h1, h2⟩
      · exact (hB_gt lam h2).le.trans hlam₀_le
  have hderiv : deriv Z lamStar = 0 :=
    IsLocalMax.deriv_eq_zero (eventually_of_mem (isOpen_Ioi.mem_nhds hstar_pos) fun lam hlam ↦
      hZ_le_star lam hlam)
  have huniq_max : ∀ lam > 0, Z lamStar ≤ Z lam → lam = lamStar := by
    intro lam hlam hge; by_contra hne
    have heq_val : Z lam = Z lamStar := le_antisymm (hZ_le_star lam hlam) hge
    set a : ℝ := min lam lamStar; set b : ℝ := max lam lamStar
    have ha_pos : 0 < a := lt_min hlam hstar_pos
    have hab : a < b := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simp [a, b, min_eq_left hlt.le, max_eq_right hlt.le, hlt]
      · simp [a, b, min_eq_right hgt.le, max_eq_left hgt.le, hgt]
    have hZa : Z a = Z lamStar := by
      dsimp only [a]; rcases min_cases lam lamStar with ⟨h_eq, _⟩ | ⟨h_eq, _⟩
      · rw [h_eq, heq_val]
      · rw [h_eq]
    have hZb : Z b = Z lamStar := by
      dsimp only [b]; rcases max_cases lam lamStar with ⟨h_eq, _⟩ | ⟨h_eq, _⟩
      · rw [h_eq, heq_val]
      · rw [h_eq]
    have hconst : EqOn Z (fun _ ↦ Z lamStar) (Ioo a b) := by
      intro t ht
      have hmin : min (Z a) (Z b) ≤ Z t := quasiconcaveOn_Ioi_min_le hqc ha_pos ht.1 ht.2
      rw [hZa, hZb, min_self] at hmin
      exact le_antisymm (hZ_le_star t (ha_pos.trans ht.1)) hmin
    exact not_constOn_marginalLikelihood hh y hPhi ha_pos.le hab hconst
  have hmax : IsEBUniqueMaximizer Z lamStar :=
    isEBUniqueMaximizer_iff.mpr ⟨hstar_pos, hZ_le_star, huniq_max⟩
  refine ⟨lamStar, ⟨hmax, hderiv⟩, fun z hz ↦ ?_⟩
  rcases isEBUniqueMaximizer_iff.mp hz.1 with ⟨hz_pos, hz_max, _⟩
  exact huniq_max z hz_pos (hz_max lamStar hstar_pos)

/-- **Repaired Theorem 2 (symmetric regularizers)**: combines Lemma 1 and Theorem 2 for any
`IsHomogeneousReg` regularizer with finite third moment that is invariant under `signFlip` and
`permVec`. -/
theorem eb_general_symm_dichotomy {n m : ℕ} {κ : ℝ}
    {h : EuclideanSpace ℝ (Fin m) → ℝ} (hh : IsHomogeneousReg κ h)
    (hmom : Integrable (fun w : EuclideanSpace ℝ (Fin m) ↦ ‖w‖ ^ 3 * Real.exp (-h w)) volume)
    (hsign : ∀ (s : Fin m → Bool) (w : EuclideanSpace ℝ (Fin m)), h (signFlip s w) = h w)
    (hperm : ∀ (π : Equiv.Perm (Fin m)) (w : EuclideanSpace ℝ (Fin m)), h (permVec π w) = h w)
    (y : EuclideanSpace ℝ (Fin n)) (Phi : Matrix (Fin n) (Fin m) ℝ)
    (hqc : QuasiconcaveOn ℝ (Ioi (0 : ℝ)) (marginalLikelihood y Phi h)) :
    (‖Matrix.toEuclideanLin Phiᵀ y‖ < ‖Phi‖ →
      IsEBDivergentMax (marginalLikelihood y Phi h)) ∧
    (‖Phi‖ < ‖Matrix.toEuclideanLin Phiᵀ y‖ →
      ∃! lamStar : ℝ, IsEBUniqueMaximizer (marginalLikelihood y Phi h) lamStar ∧
        deriv (marginalLikelihood y Phi h) lamStar = 0) := by
  have hmom2 := (priorMoment_integrable_of_norm_pow_three hh hmom).2
  obtain ⟨hmean, sigSq, _, _, hcov⟩ := lemma_prior_moments_one hh hmom2 hsign hperm
  exact ⟨fun hlt ↦ eb_general_divergent_of_norm_lt hh hmom hmean hcov y Phi hqc hlt,
    fun hgt ↦ eb_general_unique_maximizer_of_norm_gt hh hmom hmean hcov y Phi hqc hgt⟩

/-! ### Section 4.1: Conditional ARD dichotomies under Conjecture 1 (`ConjZQuasiconcavity`) -/

/-- Section 4.1 conditional corollary for **Ridge** under `ConjZQuasiconcavity`: without any
whitening assumption on `Phi`, `Z_ridge` satisfies the exact ARD dichotomy governed by
`‖Φᵀ y‖_2 < ‖Φ‖_F` versus `‖Φ‖_F < ‖Φᵀ y‖_2`. -/
theorem eb_ridge_of_conjZQuasiconcavity {n m : ℕ}
    (hConj : ConjZQuasiconcavity)
    (y : EuclideanSpace ℝ (Fin n)) (Phi : Matrix (Fin n) (Fin m) ℝ) :
    (‖Matrix.toEuclideanLin Phiᵀ y‖ < ‖Phi‖ →
      IsEBDivergentMax (marginalLikelihoodRidge y Phi)) ∧
    (‖Phi‖ < ‖Matrix.toEuclideanLin Phiᵀ y‖ →
      ∃! lamStar : ℝ, IsEBUniqueMaximizer (marginalLikelihoodRidge y Phi) lamStar ∧
        deriv (marginalLikelihoodRidge y Phi) lamStar = 0) := by
  have hRidge := (conjZQuasiconcavity_iff.mp hConj).1
  have hZ_eq : marginalLikelihoodRidge y Phi = marginalLikelihood y Phi ridgeReg :=
    funext (marginalLikelihoodRidge_def y Phi)
  rw [hZ_eq]
  refine ⟨fun hlt ↦ ?_, fun hgt ↦ ?_⟩
  · have hdims := pos_dims_of_matrix_ne_zero (matrix_ne_zero_of_norm_lt hlt)
    have hqc : QuasiconcaveOn ℝ (Ioi (0 : ℝ)) (marginalLikelihood y Phi ridgeReg) := by
      simpa [hZ_eq] using (conjQuasiconcavityRidge_iff.mp hRidge) n m hdims.1 hdims.2 y Phi
    exact (eb_general_symm_dichotomy (isHomogeneousReg_ridgeReg m)
      (integrable_norm_pow_mul_exp_neg_ridgeReg m 3)
      ridgeReg_signFlip ridgeReg_permVec y Phi hqc).1 hlt
  · have hdims := pos_dims_of_matrix_ne_zero (matrix_ne_zero_of_norm_gt hgt)
    have hqc : QuasiconcaveOn ℝ (Ioi (0 : ℝ)) (marginalLikelihood y Phi ridgeReg) := by
      simpa [hZ_eq] using (conjQuasiconcavityRidge_iff.mp hRidge) n m hdims.1 hdims.2 y Phi
    exact (eb_general_symm_dichotomy (isHomogeneousReg_ridgeReg m)
      (integrable_norm_pow_mul_exp_neg_ridgeReg m 3)
      ridgeReg_signFlip ridgeReg_permVec y Phi hqc).2 hgt

/-- Section 4.1 conditional corollary for **Lasso** under `ConjZQuasiconcavity`: without any
whitening assumption on `Phi`, `Z_lasso` satisfies the exact ARD dichotomy governed by
`‖Φᵀ y‖_2 < ‖Φ‖_F` versus `‖Φ‖_F < ‖Φᵀ y‖_2`. -/
theorem eb_lasso_of_conjZQuasiconcavity {n m : ℕ}
    (hConj : ConjZQuasiconcavity)
    (y : EuclideanSpace ℝ (Fin n)) (Phi : Matrix (Fin n) (Fin m) ℝ) :
    (‖Matrix.toEuclideanLin Phiᵀ y‖ < ‖Phi‖ →
      IsEBDivergentMax (marginalLikelihoodLasso y Phi)) ∧
    (‖Phi‖ < ‖Matrix.toEuclideanLin Phiᵀ y‖ →
      ∃! lamStar : ℝ, IsEBUniqueMaximizer (marginalLikelihoodLasso y Phi) lamStar ∧
        deriv (marginalLikelihoodLasso y Phi) lamStar = 0) := by
  have hLasso := (conjZQuasiconcavity_iff.mp hConj).2.1
  have hZ_eq : marginalLikelihoodLasso y Phi = marginalLikelihood y Phi lassoReg :=
    funext (marginalLikelihoodLasso_def y Phi)
  rw [hZ_eq]
  refine ⟨fun hlt ↦ ?_, fun hgt ↦ ?_⟩
  · have hdims := pos_dims_of_matrix_ne_zero (matrix_ne_zero_of_norm_lt hlt)
    have hqc : QuasiconcaveOn ℝ (Ioi (0 : ℝ)) (marginalLikelihood y Phi lassoReg) := by
      simpa [hZ_eq] using (conjQuasiconcavityLasso_iff.mp hLasso) n m hdims.1 hdims.2 y Phi
    exact (eb_general_symm_dichotomy (isHomogeneousReg_lassoReg m)
      (integrable_norm_pow_mul_exp_neg_lassoReg m 3)
      lassoReg_signFlip lassoReg_permVec y Phi hqc).1 hlt
  · have hdims := pos_dims_of_matrix_ne_zero (matrix_ne_zero_of_norm_gt hgt)
    have hqc : QuasiconcaveOn ℝ (Ioi (0 : ℝ)) (marginalLikelihood y Phi lassoReg) := by
      simpa [hZ_eq] using (conjQuasiconcavityLasso_iff.mp hLasso) n m hdims.1 hdims.2 y Phi
    exact (eb_general_symm_dichotomy (isHomogeneousReg_lassoReg m)
      (integrable_norm_pow_mul_exp_neg_lassoReg m 3)
      lassoReg_signFlip lassoReg_permVec y Phi hqc).2 hgt

/-- Section 4.1 conditional corollary for **Group Lasso** under `ConjZQuasiconcavity`: without
any whitening assumption on `Phi`, `Z_GL` satisfies the exact ARD dichotomy governed by
`‖Φᵀ y‖_2 < ‖Φ‖_F` versus `‖Φ‖_F < ‖Φᵀ y‖_2`. -/
theorem eb_groupLasso_of_conjZQuasiconcavity {n m : ℕ}
    (hConj : ConjZQuasiconcavity)
    (y : EuclideanSpace ℝ (Fin n)) (Phi : Matrix (Fin n) (Fin m) ℝ) :
    (‖Matrix.toEuclideanLin Phiᵀ y‖ < ‖Phi‖ →
      IsEBDivergentMax (marginalLikelihoodGL y Phi)) ∧
    (‖Phi‖ < ‖Matrix.toEuclideanLin Phiᵀ y‖ →
      ∃! lamStar : ℝ, IsEBUniqueMaximizer (marginalLikelihoodGL y Phi) lamStar ∧
        deriv (marginalLikelihoodGL y Phi) lamStar = 0) := by
  have hGL := (conjZQuasiconcavity_iff.mp hConj).2.2
  have hZ_eq : marginalLikelihoodGL y Phi = marginalLikelihood y Phi groupLassoReg :=
    funext (marginalLikelihoodGL_def y Phi)
  rw [hZ_eq]
  refine ⟨fun hlt ↦ ?_, fun hgt ↦ ?_⟩
  · have hdims := pos_dims_of_matrix_ne_zero (matrix_ne_zero_of_norm_lt hlt)
    have hqc : QuasiconcaveOn ℝ (Ioi (0 : ℝ)) (marginalLikelihood y Phi groupLassoReg) := by
      simpa [hZ_eq] using (conjQuasiconcavityGroupLasso_iff.mp hGL) n m hdims.1 hdims.2 y Phi
    exact (eb_general_symm_dichotomy (isHomogeneousReg_groupLassoReg m)
      (integrable_norm_pow_mul_exp_neg_groupLassoReg m 3)
      groupLassoReg_signFlip groupLassoReg_permVec y Phi hqc).1 hlt
  · have hdims := pos_dims_of_matrix_ne_zero (matrix_ne_zero_of_norm_gt hgt)
    have hqc : QuasiconcaveOn ℝ (Ioi (0 : ℝ)) (marginalLikelihood y Phi groupLassoReg) := by
      simpa [hZ_eq] using (conjQuasiconcavityGroupLasso_iff.mp hGL) n m hdims.1 hdims.2 y Phi
    exact (eb_general_symm_dichotomy (isHomogeneousReg_groupLassoReg m)
      (integrable_norm_pow_mul_exp_neg_groupLassoReg m 3)
      groupLassoReg_signFlip groupLassoReg_permVec y Phi hqc).2 hgt

end Papers.arxiv_2501_11280

end
