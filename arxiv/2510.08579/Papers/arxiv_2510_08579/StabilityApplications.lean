module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shih-Yu Chang, "Spectral and Nilpotent
   Matrix Orderings: Comparison and Applications in Dynamic Systems", arXiv:2510.08579 (v1),
   https://arxiv.org/abs/2510.08579v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_08579.TransientDominance
import PaperLib.LinearAlgebra.Matrix.ShiftMatrix.Basic
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# Transient Dominance Obstructions and Strict Stability Ordering Hierarchy

This module formalizes the four sharp counterexamples to the unguarded transient dominance claims
in Section `\label{sec:SNO Applications}` and the strict stability
ordering hierarchy of Shih-Yu Chang, *Spectral and Nilpotent Matrix
Orderings: Comparison and Applications in Dynamic Systems* (`arXiv:2510.08579v1`,
`OperatorCompare_SNO_v3.tex`, lines 1022–1198):

1. **Four sharp counterexamples isolating each hypothesis of transient dominance**:
   * `not_transient_dominance_of_subdominant_nilpotentLt`: $3 \times 3$ unitary-Jordan systems
     `diag(-1, -2, -2)` and `diag(-1, J₂(-2))` with equal spectra and `NilpotentLt A₁ A₂` at the
     subdominant eigenvalue `-2`, whose envelopes both equal $e^{-t}$ for all $t \ge 0$.
   * `not_transient_sup_lt_of_nonreactive_maxBlock_lt`: $2 \times 2$ unitary-Jordan systems
     `diag(-10, -10)` and `J₂(-10)` where every Jordan block of `A₁` has size $1 < 2$, yet non-
     reactivity forces $\sup_{t \ge 0} \Gamma_{A_1}(t) = 1 = \sup_{t \ge 0} \Gamma_{A_2}(t)$.
   * `not_transient_sup_lt_of_early_subdominant_spike`: $5 \times 5$ systems with equal spectra,
     `NilpotentLt A₁ A₂`, `StabLt A₁ A₂`, `IsUnitaryJordan A₂`, every block of `A₁` of size
     $\le 2 < 3 = \text{maxJordanBlockSizeAtAbscissa } A_2$, and
     $1 < \sup_{t \ge 0} \Gamma_{A_2}(t)$, where non-unitary similarity scaling on the subdominant
     block yields $\sup_{t \ge 0} \Gamma_{A_2}(t) < \sup_{t \ge 0} \Gamma_{A_1}(t)$
     (hence `¬ IsUnitaryJordan A₁`).
   * `not_transient_sup_lt_of_subdominant_large_jordanBlock`: $5 \times 5$ unitary-Jordan systems
     with equal spectra, `NilpotentLt A₁ A₂`, `StabLt A₁ A₂`, abscissa block sizes $1 < 2$, and
     $1 < \sup_{t \ge 0} \Gamma_{A_2}(t)$, where a $3 \times 3$ Jordan block of `A₁` at the nearby
     subdominant eigenvalue $-1/9$ produces $\sup_{t \ge 0} \Gamma_{A_2}(t) <
     \sup_{t \ge 0} \Gamma_{A_1}(t)$.
2. **Strict stability ordering hierarchy** (`stabLt_irrefl`, `stabLt_trans`, `stabLt_asymm`,
   `strict_stability_hierarchy`): strict partial order properties of $\prec_{\mathrm{Stab}}$ and
   the three-clause asymptotic, unitary-Jordan transient peak, and eventual dominance hierarchy.

## Main declarations

* `Papers.arxiv_2510_08579.not_transient_dominance_of_subdominant_nilpotentLt`
* `Papers.arxiv_2510_08579.not_transient_sup_lt_of_nonreactive_maxBlock_lt`
* `Papers.arxiv_2510_08579.not_transient_sup_lt_of_early_subdominant_spike`
* `Papers.arxiv_2510_08579.not_transient_sup_lt_of_subdominant_large_jordanBlock`
* `Papers.arxiv_2510_08579.stabLt_irrefl`
* `Papers.arxiv_2510_08579.stabLt_trans`
* `Papers.arxiv_2510_08579.stabLt_asymm`
* `Papers.arxiv_2510_08579.strict_stability_hierarchy`

## Source correspondence

Corresponds to `OperatorCompare_SNO_v3.tex`,
Section `\label{sec:SNO Applications}`:
* `\label{thm:transient}` (sharpness and counterexamples):
  `not_transient_dominance_of_subdominant_nilpotentLt`,
  `not_transient_sup_lt_of_nonreactive_maxBlock_lt`,
  `not_transient_sup_lt_of_early_subdominant_spike`,
  `not_transient_sup_lt_of_subdominant_large_jordanBlock`.
* `\label{thm:strict}`: `stabLt_irrefl`, `stabLt_trans`, `stabLt_asymm`,
  `strict_stability_hierarchy`.

## Formalization Notes

* In `\label{thm:transient}` (lines 1022–1143 of `OperatorCompare_SNO_v3.tex`), the four
  counterexamples in Section 1 demonstrate why eventual dominance requires strict abscissa
  Jordan-block inequality (`maxJordanBlockSizeAtAbscissa A₁ < maxJordanBlockSizeAtAbscissa A₂`)
  and global-in-time / peak supremum dominance additionally requires unitary Jordan normal form,
  reactivity ($1 < \sup_{t \ge 0} \Gamma_{A_2}(t)$), and control of subdominant Jordan block sizes
  as proved in `Papers.arxiv_2510_08579.transient_sup_lt_of_isUnitaryJordan`.
-/

public section

open Filter NormedSpace Set
open scoped Matrix Polynomial Topology

namespace Papers.arxiv_2510_08579

/-! ### 1. Sharp Counterexamples for Transient Dominance -/

private lemma exp_neg_one_ge_quarter : (1 : ℝ) / 4 ≤ Real.exp (-1) := by
  have hhalf : (1 : ℝ) / 2 ≤ Real.exp (-1 / 2) := by
    linarith [Real.add_one_le_exp (-1 / 2)]
  have hsq : Real.exp (-1) = Real.exp (-1 / 2) * Real.exp (-1 / 2) := by
    rw [← Real.exp_add]; ring_nf
  rw [hsq]
  nlinarith

private lemma exp_neg_two_ge_inv_sixteen : (1 : ℝ) / 16 ≤ Real.exp (-2) := by
  have h1 : (1 : ℝ) / 4 ≤ Real.exp (-1) := exp_neg_one_ge_quarter
  have hsq : Real.exp (-2) = Real.exp (-1) * Real.exp (-1) := by
    rw [← Real.exp_add]; ring_nf
  rw [hsq]
  nlinarith

private lemma l2OpNorm_exp_smul_upperJordanBlock_one (μ : ℂ) (t : ℝ) :
    Matrix.l2OpNorm (NormedSpace.exp (t • Matrix.upperJordanBlock 1 μ)) =
      Real.exp (t * μ.re) := by
  have hentry : ‖NormedSpace.exp (t • Matrix.upperJordanBlock 1 μ) 0 0‖ =
      Real.exp (t * μ.re) := by
    rw [exp_smul_upperJordanBlock_apply]
    simp only [Fin.val_zero, le_refl, ↓reduceIte, Nat.sub_self, pow_zero, Nat.factorial_zero,
      Nat.cast_one, mul_one, div_one, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  refine le_antisymm ?_ ?_
  · calc Matrix.l2OpNorm (NormedSpace.exp (t • Matrix.upperJordanBlock 1 μ))
      _ ≤ ∑ a : Fin 1, ∑ b : Fin 1,
          ‖NormedSpace.exp (t • Matrix.upperJordanBlock 1 μ) a b‖ :=
          l2OpNorm_le_sum_norm_entries _
      _ = Real.exp (t * μ.re) := by
          rw [Fin.sum_univ_one, Fin.sum_univ_one, hentry]
  · rw [← hentry]
    exact Matrix.norm_entry_le_l2OpNorm _ 0 0

private lemma l2OpNorm_exp_smul_upperJordanBlock_two_le (μ : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    Matrix.l2OpNorm (NormedSpace.exp (t • Matrix.upperJordanBlock 2 μ)) ≤
      Real.exp (t * μ.re) * (1 + t) := by
  let U : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j : Fin 2 ↦
      if i = j then 1 else if (i : ℕ) = 0 ∧ (j : ℕ) = 1 then (t : ℂ) else 0
  have hexp : NormedSpace.exp (t • Matrix.upperJordanBlock 2 μ) =
      Complex.exp ((t : ℂ) * μ) • U := by
    ext i j
    rw [exp_smul_upperJordanBlock_apply, Matrix.smul_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> simp [U]
  rw [hexp, Matrix.l2OpNorm_smul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rw [Matrix.l2OpNorm_def, LinearEquiv.trans_apply]
  set T := (Matrix.toEuclideanLin U).toContinuousLinearMap
  refine ContinuousLinearMap.opNorm_le_bound T (by linarith) fun x ↦ ?_
  have hsq : ‖T x‖ ^ 2 ≤ ((1 + t) * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp only [T, LinearMap.coe_toContinuousLinearMap', Matrix.toEuclideanLin,
      Matrix.toLpLin_apply]
    have hrow0 : (U *ᵥ x.ofLp) 0 = x.ofLp 0 + (t : ℂ) * x.ofLp 1 := by
      simp [U, Matrix.mulVec, dotProduct]
    have hrow1 : (U *ᵥ x.ofLp) 1 = x.ofLp 1 := by
      simp [U, Matrix.mulVec, dotProduct]
    rw [hrow0, hrow1]
    have htri : ‖x.ofLp 0 + (t : ℂ) * x.ofLp 1‖ ≤ ‖x.ofLp 0‖ + t * ‖x.ofLp 1‖ := by
      calc ‖x.ofLp 0 + (t : ℂ) * x.ofLp 1‖
        _ ≤ ‖x.ofLp 0‖ + ‖(t : ℂ) * x.ofLp 1‖ := norm_add_le _ _
        _ = ‖x.ofLp 0‖ + t * ‖x.ofLp 1‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht]
    have hsq0 : ‖x.ofLp 0 + (t : ℂ) * x.ofLp 1‖ ^ 2 ≤ (‖x.ofLp 0‖ + t * ‖x.ofLp 1‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have h2ab : 2 * ‖x.ofLp 0‖ * ‖x.ofLp 1‖ ≤ ‖x.ofLp 0‖ ^ 2 + ‖x.ofLp 1‖ ^ 2 := by
      nlinarith [sq_nonneg (‖x.ofLp 0‖ - ‖x.ofLp 1‖)]
    calc ‖x.ofLp 0 + (t : ℂ) * x.ofLp 1‖ ^ 2 + ‖x.ofLp 1‖ ^ 2
      _ ≤ (‖x.ofLp 0‖ + t * ‖x.ofLp 1‖) ^ 2 + ‖x.ofLp 1‖ ^ 2 := by linarith
      _ = ‖x.ofLp 0‖ ^ 2 + t * (2 * ‖x.ofLp 0‖ * ‖x.ofLp 1‖) +
          (1 + t ^ 2) * ‖x.ofLp 1‖ ^ 2 := by ring
      _ ≤ ‖x.ofLp 0‖ ^ 2 + t * (‖x.ofLp 0‖ ^ 2 + ‖x.ofLp 1‖ ^ 2) +
          (1 + t ^ 2) * ‖x.ofLp 1‖ ^ 2 := by linarith [mul_le_mul_of_nonneg_left h2ab ht]
      _ ≤ (1 + t) ^ 2 * (‖x.ofLp 0‖ ^ 2 + ‖x.ofLp 1‖ ^ 2) := by
          nlinarith [mul_nonneg ht (sq_nonneg ‖x.ofLp 0‖),
            mul_nonneg (sq_nonneg t) (sq_nonneg ‖x.ofLp 0‖),
            mul_nonneg ht (sq_nonneg ‖x.ofLp 1‖)]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by linarith) (norm_nonneg _))).mp hsq

private lemma l2OpNorm_exp_smul_upperJordanBlock_three_le (μ : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    Matrix.l2OpNorm (NormedSpace.exp (t • Matrix.upperJordanBlock 3 μ)) ≤
      Real.exp (t * μ.re) * (3 + 2 * t + t ^ 2 / 2) := by
  refine (l2OpNorm_le_sum_norm_entries _).trans ?_
  have hdiag : ∀ i : Fin 3,
      ‖NormedSpace.exp (t • Matrix.upperJordanBlock 3 μ) i i‖ = Real.exp (t * μ.re) := by
    intro i
    rw [exp_smul_upperJordanBlock_apply]
    simp [Complex.norm_exp]
  have hsup1 : ‖NormedSpace.exp (t • Matrix.upperJordanBlock 3 μ) 0 1‖ =
      Real.exp (t * μ.re) * t := by
    rw [exp_smul_upperJordanBlock_apply]
    simp [Complex.norm_exp, abs_of_nonneg ht]
  have hsup2 : ‖NormedSpace.exp (t • Matrix.upperJordanBlock 3 μ) 1 2‖ =
      Real.exp (t * μ.re) * t := by
    rw [exp_smul_upperJordanBlock_apply]
    simp [Complex.norm_exp, abs_of_nonneg ht]
  have hsup3 : ‖NormedSpace.exp (t • Matrix.upperJordanBlock 3 μ) 0 2‖ =
      Real.exp (t * μ.re) * t ^ 2 / 2 := by
    rw [exp_smul_upperJordanBlock_apply]
    simp [Complex.norm_exp, abs_of_nonneg ht]
  have hsub : ∀ i j : Fin 3, (j : ℕ) < i →
      ‖NormedSpace.exp (t • Matrix.upperJordanBlock 3 μ) i j‖ = 0 := by
    intro i j hij
    rw [exp_smul_upperJordanBlock_apply,
      ite_eq_right_iff.mpr (fun hle ↦ absurd hij (not_lt.mpr hle)), norm_zero]
  rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three,
    hdiag 0, hdiag 1, hdiag 2, hsup1, hsup2, hsup3,
    hsub 1 0 (by decide), hsub 2 0 (by decide), hsub 2 1 (by decide)]
  exact le_of_eq (by ring)

private lemma two_eigenvalue_specs {n k₁ k₂ : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) {μ₁ μ₂ : ℂ}
    (hn : 0 < n) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hre : μ₂.re < μ₁.re)
    (hroots : M.charpoly.roots = Multiset.replicate k₁ μ₁ + Multiset.replicate k₂ μ₂) :
    sortedEigenvalueList M = List.replicate k₁ μ₁ ++ List.replicate k₂ μ₂ ∧
      M.spectralAbscissa = μ₁.re ∧
      distinctEigenvalues M = [μ₁, μ₂] := by
  have hs : sortedEigenvalueList M = List.replicate k₁ μ₁ ++ List.replicate k₂ μ₂ := by
    refine (eq_sortedEigenvalueList_of_perm_roots M
      (List.replicate k₁ μ₁ ++ List.replicate k₂ μ₂) ?_ ?_).symm
    · rw [List.pairwise_append]
      refine ⟨List.pairwise_replicate.mpr (Or.inr (lexLe_refl μ₁)),
        List.pairwise_replicate.mpr (Or.inr (lexLe_refl μ₂)), fun a ha b hb ↦ ?_⟩
      rw [List.eq_of_mem_replicate ha, List.eq_of_mem_replicate hb]
      exact lexLe_iff.mpr (Or.inl hre)
    · have hrep : ∀ (k : ℕ) (μ : ℂ),
          (List.replicate k μ : Multiset ℂ) = Multiset.replicate k μ := by
        intro k μ
        induction k with
        | zero => rfl
        | succ k ih => rw [List.replicate_succ, Multiset.replicate_succ, ← ih]; rfl
      rw [hroots, ← Multiset.coe_add, hrep, hrep]
  have hα : M.spectralAbscissa = μ₁.re := by
    rw [← sortedEigenvalues_zero_re_eq_spectralAbscissa hn M]
    obtain ⟨m₁, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk₁.ne'
    have hget : sortedEigenvalues M ⟨0, hn⟩ = μ₁ := by
      rw [sortedEigenvalues_apply]
      simp [hs, List.replicate_succ]
    rw [hget]
  have hdist : distinctEigenvalues M = [μ₁, μ₂] := by
    refine (eq_distinctEigenvalues_of_pairwise_lexLt M [μ₁, μ₂] ?_ fun μ ↦ ?_).symm
    · rw [List.pairwise_pair]
      exact lexLt_iff.mpr (Or.inl hre)
    · rw [hroots, List.mem_cons, List.mem_singleton, Multiset.mem_add,
        Multiset.mem_replicate, Multiset.mem_replicate]
      exact ⟨fun h ↦ h.imp (fun h₁ ↦ ⟨hk₁.ne', h₁⟩) (fun h₂ ↦ ⟨hk₂.ne', h₂⟩),
        fun h ↦ h.imp And.right And.right⟩
  exact ⟨hs, hα, hdist⟩

private lemma sortedEigenvalues_eq_of_list_eq {n : ℕ} {A₁ A₂ : Matrix (Fin n) (Fin n) ℂ}
    (h : sortedEigenvalueList A₁ = sortedEigenvalueList A₂) :
    sortedEigenvalues A₁ = sortedEigenvalues A₂ := by
  ext i
  rw [sortedEigenvalues_apply, sortedEigenvalues_apply]
  simp [h]

private lemma l2OpNorm_exp_upperJordanBlock_congr {m₁ : ℕ} (m₂ : ℕ) {μ₁ : ℂ} (μ₂ : ℂ)
    (hm : m₁ = m₂) (hμ : μ₁ = μ₂) (t : ℝ) :
    Matrix.l2OpNorm (NormedSpace.exp (t • Matrix.upperJordanBlock m₁ μ₁)) =
      Matrix.l2OpNorm (NormedSpace.exp (t • Matrix.upperJordanBlock m₂ μ₂)) := by
  subst hm; subst hμ; rfl

/-- **Subdominant nilpotent dominance counterexample**: `A₁ = diag(-1, -2, -2)` and
`A₂ = diag(-1, J₂(-2))` in `Matrix (Fin 3) (Fin 3) ℂ` satisfy `InStabilityClass`,
`IsUnitaryJordan`, `sortedEigenvalues A₁ = sortedEigenvalues A₂`, `NilpotentLt A₁ A₂`, and
`StabLt A₁ A₂`, yet `solutionNormEnvelope A₁ t = Real.exp (-t) = solutionNormEnvelope A₂ t`
for all `t ≥ 0`. -/
theorem not_transient_dominance_of_subdominant_nilpotentLt :
    let A₁ : Matrix (Fin 3) (Fin 3) ℂ :=
      Matrix.jordanNormalMatrix ![1, 1, 1] ![-1, -2, -2] (by decide)
    let A₂ : Matrix (Fin 3) (Fin 3) ℂ :=
      Matrix.jordanNormalMatrix ![1, 2] ![-1, -2] (by decide)
    InStabilityClass A₁ ∧ InStabilityClass A₂ ∧
      IsUnitaryJordan A₁ ∧ IsUnitaryJordan A₂ ∧
      sortedEigenvalues A₁ = sortedEigenvalues A₂ ∧
      NilpotentLt A₁ A₂ ∧ StabLt A₁ A₂ ∧
      (∀ t : ℝ, 0 ≤ t → solutionNormEnvelope A₁ t = Real.exp (-t) ∧
        solutionNormEnvelope A₂ t = Real.exp (-t)) ∧
      ¬ (∃ T₁ > 0, ∀ t > T₁, solutionNormEnvelope A₁ t < solutionNormEnvelope A₂ t) := by
  intro A₁ A₂
  have hr₁ : ∀ i : Fin 3, 0 < (![1, 1, 1] : Fin 3 → ℕ) i := fun i ↦ by fin_cases i <;> decide
  have hr₂ : ∀ i : Fin 2, 0 < (![1, 2] : Fin 2 → ℕ) i := fun i ↦ by fin_cases i <;> decide
  have hU₁ : IsUnitaryJordan A₁ := isUnitaryJordan_jordanNormalMatrix _ _ _ hr₁
  have hU₂ : IsUnitaryJordan A₂ := isUnitaryJordan_jordanNormalMatrix _ _ _ hr₂
  have hroots₁ : A₁.charpoly.roots =
      Multiset.replicate 1 (-1 : ℂ) + Multiset.replicate 2 (-2 : ℂ) := by
    rw [charpoly_roots_jordanNormalMatrix, Fin.sum_univ_three]
    dsimp only [Matrix.cons_val]
    rw [add_assoc, ← Multiset.replicate_add]
  have hroots₂ : A₂.charpoly.roots =
      Multiset.replicate 1 (-1 : ℂ) + Multiset.replicate 2 (-2 : ℂ) := by
    rw [charpoly_roots_jordanNormalMatrix, Fin.sum_univ_two]
    dsimp only [Matrix.cons_val]
  obtain ⟨hs₁, hα₁, hdist₁⟩ := two_eigenvalue_specs A₁ (by decide) (by decide) (by decide)
    (by norm_num : (-2 : ℂ).re < (-1 : ℂ).re) hroots₁
  obtain ⟨hs₂, hα₂, hdist₂⟩ := two_eigenvalue_specs A₂ (by decide) (by decide) (by decide)
    (by norm_num : (-2 : ℂ).re < (-1 : ℂ).re) hroots₂
  have hspec : sortedEigenvalues A₁ = sortedEigenvalues A₂ :=
    sortedEigenvalues_eq_of_list_eq (hs₁.trans hs₂.symm)
  have hst₁ : InStabilityClass A₁ := by rw [inStabilityClass_iff, hα₁]; norm_num
  have hst₂ : InStabilityClass A₂ := by rw [inStabilityClass_iff, hα₂]; norm_num
  have hparts₁_m1 : (eigenJordanPartition A₁ (-1)).parts = ([1] : List ℕ) := by
    rw [eigenJordanPartition_parts_eq_sum_of_isSimilar_jordanNormalMatrix hr₁
      (Matrix.IsSimilar.refl A₁) (-1), Fin.sum_univ_three]
    dsimp only [Matrix.cons_val]; norm_num
  have hparts₂_m1 : (eigenJordanPartition A₂ (-1)).parts = ([1] : List ℕ) := by
    rw [eigenJordanPartition_parts_eq_sum_of_isSimilar_jordanNormalMatrix hr₂
      (Matrix.IsSimilar.refl A₂) (-1), Fin.sum_univ_two]
    dsimp only [Matrix.cons_val]; norm_num
  have hparts₁_m2 : (eigenJordanPartition A₁ (-2)).parts = ([1, 1] : List ℕ) := by
    rw [eigenJordanPartition_parts_eq_sum_of_isSimilar_jordanNormalMatrix hr₁
      (Matrix.IsSimilar.refl A₁) (-2), Fin.sum_univ_three]
    dsimp only [Matrix.cons_val]; norm_num; rfl
  have hparts₂_m2 : (eigenJordanPartition A₂ (-2)).parts = ([2] : List ℕ) := by
    rw [eigenJordanPartition_parts_eq_sum_of_isSimilar_jordanNormalMatrix hr₂
      (Matrix.IsSimilar.refl A₂) (-2), Fin.sum_univ_two]
    dsimp only [Matrix.cons_val]; norm_num
  have hnil : NilpotentLt A₁ A₂ := by
    refine nilpotentLt_of_distinctEigenvalues_eq [-1, -2] hdist₁ hdist₂
      (by simp : 1 < ([-1, -2] : List ℂ).length) [1, 1] [2]
      (fun j hj ↦ ?_) (by decide) (by decide) hparts₁_m2 hparts₂_m2
      (fun m ↦ ?_) (by decide)
    · interval_cases j
      exact hparts₁_m1.trans hparts₂_m1.symm
    · rcases m with _ | _ | m <;> simp
  have hstab : StabLt A₁ A₂ :=
    stabLt_iff.mpr ⟨hst₁, hst₂, snoLt_iff.mpr (Or.inr ⟨hspec, hnil⟩)⟩
  have henv : ∀ t : ℝ, 0 ≤ t → solutionNormEnvelope A₁ t = Real.exp (-t) ∧
      solutionNormEnvelope A₂ t = Real.exp (-t) := by
    intro t ht
    have hre1 : (-1 : ℂ).re = -1 := by norm_num
    have hre2 : (-2 : ℂ).re = -2 := by norm_num
    have h₁ : solutionNormEnvelope A₁ t = Real.exp (-t) := by
      rw [solutionNormEnvelope_def]
      dsimp only [A₁]
      rw [exp_smul_jordanNormalMatrix, l2OpNorm_sigmaBlockDiag (by decide : 0 < 3)]
      refine le_antisymm ?_ ?_
      · refine Finset.sup'_le _ _ fun i _ ↦ ?_
        fin_cases i
        · (rw [l2OpNorm_exp_upperJordanBlock_congr 1 (-1)] <;> try rfl)
          rw [l2OpNorm_exp_smul_upperJordanBlock_one, hre1]
          exact Real.exp_le_exp.mpr (by linarith)
        · (rw [l2OpNorm_exp_upperJordanBlock_congr 1 (-2)] <;> try rfl)
          rw [l2OpNorm_exp_smul_upperJordanBlock_one, hre2]
          exact Real.exp_le_exp.mpr (by linarith)
        · (rw [l2OpNorm_exp_upperJordanBlock_congr 1 (-2)] <;> try rfl)
          rw [l2OpNorm_exp_smul_upperJordanBlock_one, hre2]
          exact Real.exp_le_exp.mpr (by linarith)
      · have h0 := Finset.le_sup'
          (fun i : Fin 3 ↦ Matrix.l2OpNorm (NormedSpace.exp (t •
            Matrix.upperJordanBlock ((![1, 1, 1] : Fin 3 → ℕ) i)
              ((![-1, -2, -2] : Fin 3 → ℂ) i))))
          (Finset.mem_univ (0 : Fin 3))
        (rw [l2OpNorm_exp_upperJordanBlock_congr 1 (-1)] at h0 <;> try rfl)
        rw [l2OpNorm_exp_smul_upperJordanBlock_one, hre1, show t * -1 = -t by ring] at h0
        exact h0
    have h₂ : solutionNormEnvelope A₂ t = Real.exp (-t) := by
      rw [solutionNormEnvelope_def]
      dsimp only [A₂]
      rw [exp_smul_jordanNormalMatrix, l2OpNorm_sigmaBlockDiag (by decide : 0 < 2)]
      refine le_antisymm ?_ ?_
      · refine Finset.sup'_le _ _ fun i _ ↦ ?_
        fin_cases i
        · (rw [l2OpNorm_exp_upperJordanBlock_congr 1 (-1)] <;> try rfl)
          rw [l2OpNorm_exp_smul_upperJordanBlock_one, hre1]
          exact Real.exp_le_exp.mpr (by linarith)
        · (rw [l2OpNorm_exp_upperJordanBlock_congr 2 (-2)] <;> try rfl)
          refine (l2OpNorm_exp_smul_upperJordanBlock_two_le (-2) ht).trans ?_
          rw [hre2]
          have hadd1 : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
          calc Real.exp (t * -2) * (1 + t)
            _ ≤ Real.exp (t * -2) * Real.exp t :=
                mul_le_mul_of_nonneg_left hadd1 (Real.exp_pos _).le
            _ = Real.exp (-t) := by rw [← Real.exp_add]; congr 1; ring
      · have h0 := Finset.le_sup'
          (fun i : Fin 2 ↦ Matrix.l2OpNorm (NormedSpace.exp (t •
            Matrix.upperJordanBlock ((![1, 2] : Fin 2 → ℕ) i)
              ((![-1, -2] : Fin 2 → ℂ) i))))
          (Finset.mem_univ (0 : Fin 2))
        (rw [l2OpNorm_exp_upperJordanBlock_congr 1 (-1)] at h0 <;> try rfl)
        rw [l2OpNorm_exp_smul_upperJordanBlock_one, hre1, show t * -1 = -t by ring] at h0
        exact h0
    exact ⟨h₁, h₂⟩
  refine ⟨hst₁, hst₂, hU₁, hU₂, hspec, hnil, hstab, henv, ?_⟩
  rintro ⟨T₁, hT₁, hlt⟩
  have hgt := hlt (T₁ + 1) (by linarith)
  obtain ⟨he₁, he₂⟩ := henv (T₁ + 1) (by linarith)
  linarith

/-- **Non-reactive peak equality counterexample**: `A₁ = diag(-10, -10)` and
`A₂ = upperJordanBlock 2 (-10)` in `Matrix (Fin 2) (Fin 2) ℂ` satisfy `InStabilityClass`,
`IsUnitaryJordan`, `sortedEigenvalues A₁ = sortedEigenvalues A₂`, `NilpotentLt A₁ A₂`,
`StabLt A₁ A₂`, and every Jordan block size of `A₁` is `1 < 2 = maxJordanBlockSizeAtAbscissa A₂`,
yet both have peak transient supremum `1` over `t ≥ 0`. -/
theorem not_transient_sup_lt_of_nonreactive_maxBlock_lt :
    let A₁ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![-10, -10]
    let A₂ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.upperJordanBlock 2 (-10)
    InStabilityClass A₁ ∧ InStabilityClass A₂ ∧
      IsUnitaryJordan A₁ ∧ IsUnitaryJordan A₂ ∧
      sortedEigenvalues A₁ = sortedEigenvalues A₂ ∧
      NilpotentLt A₁ A₂ ∧ StabLt A₁ A₂ ∧
      (∀ μ ∈ A₁.charpoly.roots, ∀ m ∈ (eigenJordanPartition A₁ μ).parts,
        m < maxJordanBlockSizeAtAbscissa A₂) ∧
      maxJordanBlockSizeAtAbscissa A₁ = 1 ∧
      maxJordanBlockSizeAtAbscissa A₂ = 2 ∧
      sSup (Set.range fun t : Set.Ici (0 : ℝ) ↦ solutionNormEnvelope A₁ t) = 1 ∧
      sSup (Set.range fun t : Set.Ici (0 : ℝ) ↦ solutionNormEnvelope A₂ t) = 1 := by
  intro A₁ A₂
  have hr₁ : ∀ i : Fin 2, 0 < (![1, 1] : Fin 2 → ℕ) i := fun i ↦ by fin_cases i <;> decide
  have hr₂ : ∀ i : Fin 1, 0 < (![2] : Fin 1 → ℕ) i := fun i ↦ by fin_cases i; decide
  have hA₁_jnf : A₁ = Matrix.jordanNormalMatrix ![1, 1] ![-10, -10] (by decide) := by
    let eS : (Σ i : Fin 2, Fin ((![1, 1] : Fin 2 → ℕ) i)) ≃
        Fin (∑ i, (![1, 1] : Fin 2 → ℕ) i) := finSigmaFinEquiv
    have hc0 : (0 : Fin 2) = Fin.cast (by decide) (eS ⟨0, ⟨0, by decide⟩⟩) := by decide
    have hc1 : (1 : Fin 2) = Fin.cast (by decide) (eS ⟨1, ⟨0, by decide⟩⟩) := by decide
    ext i j
    fin_cases i <;> fin_cases j
    · change A₁ 0 0 = Matrix.jordanNormalMatrix ![1, 1] ![-10, -10] (by decide) 0 0
      conv_rhs => rw [hc0, Matrix.jordanNormalMatrix_def, Matrix.sigmaBlockDiag_apply_same]
      simp [A₁, Matrix.upperJordanBlock_apply]
    · change A₁ 0 1 = Matrix.jordanNormalMatrix ![1, 1] ![-10, -10] (by decide) 0 1
      conv_rhs =>
        rw [hc0, hc1, Matrix.jordanNormalMatrix_def,
          Matrix.sigmaBlockDiag_apply_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1)]
      simp [A₁]
    · change A₁ 1 0 = Matrix.jordanNormalMatrix ![1, 1] ![-10, -10] (by decide) 1 0
      conv_rhs =>
        rw [hc1, hc0, Matrix.jordanNormalMatrix_def,
          Matrix.sigmaBlockDiag_apply_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0)]
      simp [A₁]
    · change A₁ 1 1 = Matrix.jordanNormalMatrix ![1, 1] ![-10, -10] (by decide) 1 1
      conv_rhs => rw [hc1, Matrix.jordanNormalMatrix_def, Matrix.sigmaBlockDiag_apply_same]
      simp [A₁, Matrix.upperJordanBlock_apply]
  have hA₂_jnf : A₂ = Matrix.jordanNormalMatrix ![2] ![-10] (by decide) :=
    (Matrix.jordanNormalMatrix_fin_one ![2] ![-10] (by decide)).symm
  have hsim₁ : A₁.IsSimilar (Matrix.jordanNormalMatrix ![1, 1] ![-10, -10] (by decide)) := by
    rw [← hA₁_jnf]
  have hsim₂ : A₂.IsSimilar (Matrix.jordanNormalMatrix ![2] ![-10] (by decide)) := by
    rw [← hA₂_jnf]
  have hU₁ : IsUnitaryJordan A₁ := hA₁_jnf ▸ isUnitaryJordan_jordanNormalMatrix _ _ _ hr₁
  have hU₂ : IsUnitaryJordan A₂ := hA₂_jnf ▸ isUnitaryJordan_jordanNormalMatrix _ _ _ hr₂
  have hroots₁ : A₁.charpoly.roots = {-10, -10} := by
    rw [hA₁_jnf, charpoly_roots_jordanNormalMatrix, Fin.sum_univ_two]
    simp
  have hroots₂ : A₂.charpoly.roots = {-10, -10} := by
    rw [hA₂_jnf, charpoly_roots_jordanNormalMatrix, Fin.sum_univ_one]
    simp [Multiset.replicate_succ]
  have hs_list : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, M.charpoly.roots = {-10, -10} →
      sortedEigenvalueList M = [-10, -10] := by
    intro M hm
    refine (eq_sortedEigenvalueList_of_perm_roots M (List.replicate 2 (-10)) ?_ ?_).symm
    · exact List.pairwise_replicate.mpr (Or.inr (lexLe_refl (-10)))
    · rw [hm]; rfl
  have hs₁ : sortedEigenvalues A₁ = ![-10, -10] := by
    ext i; fin_cases i <;> simp [sortedEigenvalues_apply, hs_list A₁ hroots₁]
  have hs₂ : sortedEigenvalues A₂ = ![-10, -10] := by
    ext i; fin_cases i <;> simp [sortedEigenvalues_apply, hs_list A₂ hroots₂]
  have hspec : sortedEigenvalues A₁ = sortedEigenvalues A₂ := hs₁.trans hs₂.symm
  have hre10 : (-10 : ℂ).re = -10 := by norm_num
  have hα₁ : A₁.spectralAbscissa = -10 := by
    rw [← sortedEigenvalues_zero_re_eq_spectralAbscissa (by decide : 0 < 2) A₁, hs₁]
    exact hre10
  have hα₂ : A₂.spectralAbscissa = -10 := by
    rw [← sortedEigenvalues_zero_re_eq_spectralAbscissa (by decide : 0 < 2) A₂, hs₂]
    exact hre10
  have hst₁ : InStabilityClass A₁ := by rw [inStabilityClass_iff, hα₁]; norm_num
  have hst₂ : InStabilityClass A₂ := by rw [inStabilityClass_iff, hα₂]; norm_num
  have hdist₁ : distinctEigenvalues A₁ = [-10] := by
    refine (eq_distinctEigenvalues_of_pairwise_lexLt A₁ [-10] (List.pairwise_singleton _ _)
      fun μ ↦ ?_).symm
    rw [hroots₁]; simp
  have hdist₂ : distinctEigenvalues A₂ = [-10] := by
    refine (eq_distinctEigenvalues_of_pairwise_lexLt A₂ [-10] (List.pairwise_singleton _ _)
      fun μ ↦ ?_).symm
    rw [hroots₂]; simp
  have hparts₁ : (eigenJordanPartition A₁ (-10)).parts = ([1, 1] : List ℕ) := by
    rw [eigenJordanPartition_parts_eq_sum_of_isSimilar_jordanNormalMatrix hr₁ hsim₁ (-10),
      Fin.sum_univ_two]
    dsimp only [Matrix.cons_val]; norm_num; rfl
  have hparts₂ : (eigenJordanPartition A₂ (-10)).parts = ([2] : List ℕ) := by
    rw [eigenJordanPartition_parts_eq_sum_of_isSimilar_jordanNormalMatrix hr₂ hsim₂ (-10),
      Fin.sum_univ_one]
    simp
  have hnil : NilpotentLt A₁ A₂ := by
    refine nilpotentLt_of_distinctEigenvalues_eq [-10] hdist₁ hdist₂
      (by simp : 0 < ([-10] : List ℂ).length) [1, 1] [2]
      (fun j hj ↦ by omega) (by decide) (by decide) hparts₁ hparts₂
      (fun m ↦ ?_) (by decide)
    rcases m with _ | _ | m <;> simp
  have hstab : StabLt A₁ A₂ :=
    stabLt_iff.mpr ⟨hst₁, hst₂, snoLt_iff.mpr (Or.inr ⟨hspec, hnil⟩)⟩
  have hm₁ : maxJordanBlockSizeAtAbscissa A₁ = 1 := by
    rw [maxJordanBlockSizeAtAbscissa_of_isSimilar_jordanNormalMatrix hr₁ hsim₁, hα₁]
    have hfilt : (Finset.univ.filter fun i : Fin 2 ↦
        ((![-10, -10] : Fin 2 → ℂ) i).re = -10) = Finset.univ := by
      ext i; fin_cases i <;> norm_num
    rw [hfilt]; decide
  have hm₂ : maxJordanBlockSizeAtAbscissa A₂ = 2 := by
    rw [maxJordanBlockSizeAtAbscissa_of_isSimilar_jordanNormalMatrix hr₂ hsim₂, hα₂]
    have hfilt : (Finset.univ.filter fun i : Fin 1 ↦
        ((![-10] : Fin 1 → ℂ) i).re = -10) = Finset.univ := by
      ext i; fin_cases i; norm_num
    rw [hfilt]; decide
  have hblocks : ∀ μ ∈ A₁.charpoly.roots, ∀ m ∈ (eigenJordanPartition A₁ μ).parts,
      m < maxJordanBlockSizeAtAbscissa A₂ := by
    intro μ hμ m hm
    rw [hroots₁] at hμ
    have hμ_eq : μ = -10 := by simpa using hμ
    subst hμ_eq
    rw [hparts₁] at hm
    rw [hm₂]
    have hm_eq : m = 1 := by simpa using hm
    omega
  have hsup₁ : sSup (Set.range fun t : Set.Ici (0 : ℝ) ↦ solutionNormEnvelope A₁ t) = 1 := by
    have hub : ∀ t : ℝ, 0 ≤ t → solutionNormEnvelope A₁ t ≤ 1 := fun t ht ↦ by
      rw [solutionNormEnvelope_diagonal_two, hre10]
      exact max_le (Real.exp_le_one_iff.mpr (by linarith))
        (Real.exp_le_one_iff.mpr (by linarith))
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨1, ⟨⟨0, le_rfl⟩, solutionNormEnvelope_zero (by decide) A₁⟩⟩ ?_
      rintro _ ⟨⟨t, ht⟩, rfl⟩; exact hub t ht
    · refine le_csSup ⟨1, ?_⟩ ⟨⟨0, le_rfl⟩, solutionNormEnvelope_zero (by decide) A₁⟩
      rintro _ ⟨⟨t, ht⟩, rfl⟩; exact hub t ht
  have hsup₂ : sSup (Set.range fun t : Set.Ici (0 : ℝ) ↦ solutionNormEnvelope A₂ t) = 1 := by
    have hub : ∀ t : ℝ, 0 ≤ t → solutionNormEnvelope A₂ t ≤ 1 := fun t ht ↦ by
      rw [solutionNormEnvelope_def]
      refine (l2OpNorm_exp_smul_upperJordanBlock_two_le (-10) ht).trans ?_
      rw [hre10]
      have hadd1 : 1 + t ≤ Real.exp (10 * t) := by
        linarith [Real.add_one_le_exp (10 * t)]
      calc Real.exp (t * -10) * (1 + t)
        _ ≤ Real.exp (t * -10) * Real.exp (10 * t) :=
            mul_le_mul_of_nonneg_left hadd1 (Real.exp_pos _).le
        _ = 1 := by
            rw [← Real.exp_add]
            have h0 : t * -10 + 10 * t = 0 := by ring
            rw [h0, Real.exp_zero]
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨1, ⟨⟨0, le_rfl⟩, solutionNormEnvelope_zero (by decide) A₂⟩⟩ ?_
      rintro _ ⟨⟨t, ht⟩, rfl⟩; exact hub t ht
    · refine le_csSup ⟨1, ?_⟩ ⟨⟨0, le_rfl⟩, solutionNormEnvelope_zero (by decide) A₂⟩
      rintro _ ⟨⟨t, ht⟩, rfl⟩; exact hub t ht
  exact ⟨hst₁, hst₂, hU₁, hU₂, hspec, hnil, hstab, hblocks, hm₁, hm₂, hsup₁, hsup₂⟩

/-- **Early subdominant similarity-spike counterexample**: $5 \times 5$ matrices `A₁` and `A₂`
with equal sorted eigenvalues `[-1/10, -1/10, -1/10, -2, -2]`, `NilpotentLt A₁ A₂`,
`StabLt A₁ A₂`, `IsUnitaryJordan A₂`, every Jordan block of `A₁` of size
`≤ 2 < 3 = maxJordanBlockSizeAtAbscissa A₂`, and `1 < sSup_{t ≥ 0} Γ_{A₂}(t)`, where non-unitary
similarity scaling on the subdominant `-2` block produces
`sSup_{t ≥ 0} Γ_{A₂}(t) < sSup_{t ≥ 0} Γ_{A₁}(t)` (hence `¬ IsUnitaryJordan A₁`). -/
theorem not_transient_sup_lt_of_early_subdominant_spike :
    let B₁ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(-2 : ℂ), 10000], ![0, -2]]
    let A₁ : Matrix (Fin 5) (Fin 5) ℂ :=
      Matrix.sigmaBlockDiag ![1, 1, 1, 2] (by decide)
        (fun i ↦ match i with
          | ⟨0, _⟩ => Matrix.upperJordanBlock 1 (-1 / 10)
          | ⟨1, _⟩ => Matrix.upperJordanBlock 1 (-1 / 10)
          | ⟨2, _⟩ => Matrix.upperJordanBlock 1 (-1 / 10)
          | ⟨3, _⟩ => B₁)
    let A₂ : Matrix (Fin 5) (Fin 5) ℂ :=
      Matrix.jordanNormalMatrix ![3, 1, 1] ![-1 / 10, -2, -2] (by decide)
    InStabilityClass A₁ ∧ InStabilityClass A₂ ∧
      IsUnitaryJordan A₂ ∧ ¬ IsUnitaryJordan A₁ ∧
      sortedEigenvalues A₁ = sortedEigenvalues A₂ ∧
      NilpotentLt A₁ A₂ ∧ StabLt A₁ A₂ ∧
      (∀ μ ∈ A₁.charpoly.roots, ∀ m ∈ (eigenJordanPartition A₁ μ).parts,
        m < maxJordanBlockSizeAtAbscissa A₂) ∧
      maxJordanBlockSizeAtAbscissa A₁ = 1 ∧
      maxJordanBlockSizeAtAbscissa A₂ = 3 ∧
      1 < sSup (Set.range fun t : Set.Ici (0 : ℝ) ↦ solutionNormEnvelope A₂ t) ∧
      sSup (Set.range fun t : Set.Ici (0 : ℝ) ↦ solutionNormEnvelope A₂ t) <
        sSup (Set.range fun t : Set.Ici (0 : ℝ) ↦ solutionNormEnvelope A₁ t) := by
  intro B₁ A₁ A₂
  have hr₁ : ∀ i : Fin 4, 0 < (![1, 1, 1, 2] : Fin 4 → ℕ) i := fun i ↦ by fin_cases i <;> decide
  have hr₂ : ∀ i : Fin 3, 0 < (![3, 1, 1] : Fin 3 → ℕ) i := fun i ↦ by fin_cases i <;> decide
  have hU₂ : IsUnitaryJordan A₂ := isUnitaryJordan_jordanNormalMatrix _ _ _ hr₂
  have hB₁_sim : Matrix.IsSimilar B₁ (Matrix.upperJordanBlock 2 (-2)) := by
    refine Matrix.isSimilar_upperJordanBlock_of_superdiag_ne_zero B₁ ?_ (-2) 10000 ?_ ?_
      (by norm_num)
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp [B₁] at hij ⊢
    · intro i; fin_cases i <;> simp [B₁]
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp [B₁] at hij ⊢
  have hA₁_sim : Matrix.IsSimilar A₁
      (Matrix.jordanNormalMatrix ![1, 1, 1, 2] ![-1 / 10, -1 / 10, -1 / 10, -2]
        (by decide)) := by
    rw [Matrix.jordanNormalMatrix_def]
    refine Matrix.isSimilar_sigmaBlockDiag ![1, 1, 1, 2] (by decide) fun i ↦ ?_
    fin_cases i
    · exact Matrix.IsSimilar.refl _
    · exact Matrix.IsSimilar.refl _
    · exact Matrix.IsSimilar.refl _
    · exact hB₁_sim
  have hroots₁ : A₁.charpoly.roots =
      Multiset.replicate 3 (-1 / 10 : ℂ) + Multiset.replicate 2 (-2 : ℂ) := by
    rw [hA₁_sim.charpoly_eq, charpoly_roots_jordanNormalMatrix, Fin.sum_univ_four]
    dsimp only [Matrix.cons_val]
    rw [← Multiset.replicate_add, ← Multiset.replicate_add]
  have hroots₂ : A₂.charpoly.roots =
      Multiset.replicate 3 (-1 / 10 : ℂ) + Multiset.replicate 2 (-2 : ℂ) := by
    rw [charpoly_roots_jordanNormalMatrix, Fin.sum_univ_three]
    dsimp only [Matrix.cons_val]
    rw [add_assoc, ← Multiset.replicate_add]
  obtain ⟨hs₁, hα₁, hdist₁⟩ := two_eigenvalue_specs A₁ (by decide) (by decide) (by decide)
    (by norm_num : (-2 : ℂ).re < (-1 / 10 : ℂ).re) hroots₁
  obtain ⟨hs₂, hα₂, hdist₂⟩ := two_eigenvalue_specs A₂ (by decide) (by decide) (by decide)
    (by norm_num : (-2 : ℂ).re < (-1 / 10 : ℂ).re) hroots₂
  have hspec : sortedEigenvalues A₁ = sortedEigenvalues A₂ :=
    sortedEigenvalues_eq_of_list_eq (hs₁.trans hs₂.symm)
  have hst₁ : InStabilityClass A₁ := by rw [inStabilityClass_iff, hα₁]; norm_num
  have hst₂ : InStabilityClass A₂ := by rw [inStabilityClass_iff, hα₂]; norm_num
  have hparts₁_dom : (eigenJordanPartition A₁ (-1 / 10)).parts = ([1, 1, 1] : List ℕ) := by
    rw [eigenJordanPartition_parts_eq_sum_of_isSimilar_jordanNormalMatrix hr₁ hA₁_sim (-1 / 10),
      Fin.sum_univ_four]
    dsimp only [Matrix.cons_val]; norm_num; rfl
  have hparts₁_sub : (eigenJordanPartition A₁ (-2)).parts = ([2] : List ℕ) := by
    rw [eigenJordanPartition_parts_eq_sum_of_isSimilar_jordanNormalMatrix hr₁ hA₁_sim (-2),
      Fin.sum_univ_four]
    dsimp only [Matrix.cons_val]; norm_num
  have hparts₂_dom : (eigenJordanPartition A₂ (-1 / 10)).parts = ([3] : List ℕ) := by
    rw [eigenJordanPartition_parts_eq_sum_of_isSimilar_jordanNormalMatrix hr₂
      (Matrix.IsSimilar.refl A₂) (-1 / 10), Fin.sum_univ_three]
    dsimp only [Matrix.cons_val]; norm_num
  have hnil : NilpotentLt A₁ A₂ := by
    refine nilpotentLt_of_distinctEigenvalues_eq [-1 / 10, -2] hdist₁ hdist₂
      (by simp : 0 < ([-1 / 10, -2] : List ℂ).length) [1, 1, 1] [3]
      (fun j hj ↦ by omega) (by decide) (by decide) hparts₁_dom hparts₂_dom
      (fun m ↦ ?_) (by decide)
    rcases m with _ | _ | _ | m <;> simp
  have hstab : StabLt A₁ A₂ :=
    stabLt_iff.mpr ⟨hst₁, hst₂, snoLt_iff.mpr (Or.inr ⟨hspec, hnil⟩)⟩
  have hm₁ : maxJordanBlockSizeAtAbscissa A₁ = 1 := by
    rw [maxJordanBlockSizeAtAbscissa_of_isSimilar_jordanNormalMatrix hr₁ hA₁_sim, hα₁]
    have hfilt : (Finset.univ.filter fun i : Fin 4 ↦
        ((![-1 / 10, -1 / 10, -1 / 10, -2] : Fin 4 → ℂ) i).re = (-1 / 10 : ℂ).re) =
        {0, 1, 2} := by
      ext i; fin_cases i <;> norm_num
    rw [hfilt]; decide
  have hm₂ : maxJordanBlockSizeAtAbscissa A₂ = 3 := by
    rw [maxJordanBlockSizeAtAbscissa_of_isSimilar_jordanNormalMatrix hr₂
      (Matrix.IsSimilar.refl A₂), hα₂]
    have hfilt : (Finset.univ.filter fun i : Fin 3 ↦
        ((![-1 / 10, -2, -2] : Fin 3 → ℂ) i).re = (-1 / 10 : ℂ).re) = {0} := by
      ext i; fin_cases i <;> norm_num
    rw [hfilt]; decide
  have hblocks : ∀ μ ∈ A₁.charpoly.roots, ∀ m ∈ (eigenJordanPartition A₁ μ).parts,
      m < maxJordanBlockSizeAtAbscissa A₂ := by
    intro μ hμ m hm
    rw [hm₂]
    rw [hroots₁, Multiset.mem_add] at hμ
    rcases hμ with hμ1 | hμ2
    · rw [Multiset.eq_of_mem_replicate hμ1] at hm
      rw [hparts₁_dom] at hm
      have hm_eq : m = 1 := by simpa using hm
      omega
    · rw [Multiset.eq_of_mem_replicate hμ2] at hm
      rw [hparts₁_sub] at hm
      have hm_eq : m = 2 := by simpa using hm
      omega
  have hub₂ : ∀ t : ℝ, 0 ≤ t → solutionNormEnvelope A₂ t ≤ 200 := by
    intro t ht
    have hre10 : (-1 / 10 : ℂ).re = -1 / 10 := by norm_num
    have hre2 : (-2 : ℂ).re = -2 := by norm_num
    rw [solutionNormEnvelope_def]
    dsimp only [A₂]
    rw [exp_smul_jordanNormalMatrix, l2OpNorm_sigmaBlockDiag (by decide : 0 < 3)]
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    fin_cases i
    · (rw [l2OpNorm_exp_upperJordanBlock_congr 3 (-1 / 10)] <;> try rfl)
      refine (l2OpNorm_exp_smul_upperJordanBlock_three_le (-1 / 10) ht).trans ?_
      rw [hre10]
      have hu : 1 + t / 20 ≤ Real.exp (t / 20) := by linarith [Real.add_one_le_exp (t / 20)]
      have hu_sq : (1 + t / 20) ^ 2 ≤ Real.exp (t / 10) := by
        calc (1 + t / 20) ^ 2
          _ ≤ Real.exp (t / 20) ^ 2 := pow_le_pow_left₀ (by linarith) hu 2
          _ = Real.exp (t / 20) * Real.exp (t / 20) := sq _
          _ = Real.exp (t / 10) := by rw [← Real.exp_add]; congr 1; ring
      have hpoly : 3 + 2 * t + t ^ 2 / 2 ≤ 200 * Real.exp (t / 10) := by
        calc 3 + 2 * t + t ^ 2 / 2
          _ ≤ 200 * (1 + t / 20) ^ 2 := by nlinarith
          _ ≤ 200 * Real.exp (t / 10) := by linarith
      calc Real.exp (t * (-1 / 10)) * (3 + 2 * t + t ^ 2 / 2)
        _ ≤ Real.exp (t * (-1 / 10)) * (200 * Real.exp (t / 10)) :=
            mul_le_mul_of_nonneg_left hpoly (Real.exp_pos _).le
        _ = 200 * (Real.exp (t * (-1 / 10)) * Real.exp (t / 10)) := by ring
        _ = 200 := by
            rw [← Real.exp_add]
            have h0 : t * (-1 / 10) + t / 10 = 0 := by ring
            rw [h0, Real.exp_zero, mul_one]
    · (rw [l2OpNorm_exp_upperJordanBlock_congr 1 (-2)] <;> try rfl)
      rw [l2OpNorm_exp_smul_upperJordanBlock_one, hre2]
      exact (Real.exp_le_one_iff.mpr (by linarith)).trans (by norm_num)
    · (rw [l2OpNorm_exp_upperJordanBlock_congr 1 (-2)] <;> try rfl)
      rw [l2OpNorm_exp_smul_upperJordanBlock_one, hre2]
      exact (Real.exp_le_one_iff.mpr (by linarith)).trans (by norm_num)
  have hsup₂_le : sSup (Set.range fun t : Set.Ici (0 : ℝ) ↦ solutionNormEnvelope A₂ t) ≤ 200 := by
    refine csSup_le ⟨1, ⟨⟨0, le_rfl⟩, solutionNormEnvelope_zero (by decide) A₂⟩⟩ ?_
    rintro _ ⟨⟨t, ht⟩, rfl⟩; exact hub₂ t ht
  have hpeak₂ : 1 < sSup (Set.range fun t : Set.Ici (0 : ℝ) ↦ solutionNormEnvelope A₂ t) := by
    have hentry : ‖NormedSpace.exp ((10 : ℝ) • Matrix.upperJordanBlock 3 (-1 / 10 : ℂ)) 0 2‖ =
        50 * Real.exp (-1) := by
      rw [exp_smul_upperJordanBlock_apply]
      simp only [Fin.val_zero, Fin.val_two, zero_le, ↓reduceIte, Nat.sub_zero, norm_div,
        norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      norm_num; ring
    have h10_gt : 1 < solutionNormEnvelope A₂ 10 := by
      rw [solutionNormEnvelope_def]
      dsimp only [A₂]
      rw [exp_smul_jordanNormalMatrix, l2OpNorm_sigmaBlockDiag (by decide : 0 < 3)]
      have hle_sup := Finset.le_sup'
        (fun i : Fin 3 ↦ Matrix.l2OpNorm (NormedSpace.exp ((10 : ℝ) •
          Matrix.upperJordanBlock ((![3, 1, 1] : Fin 3 → ℕ) i)
            ((![-1 / 10, -2, -2] : Fin 3 → ℂ) i))))
        (Finset.mem_univ (0 : Fin 3))
      have hle_entry := Matrix.norm_entry_le_l2OpNorm
        (NormedSpace.exp ((10 : ℝ) • Matrix.upperJordanBlock 3 (-1 / 10 : ℂ))) 0 2
      have heq : Matrix.l2OpNorm
          (NormedSpace.exp ((10 : ℝ) • Matrix.upperJordanBlock 3 (-1 / 10 : ℂ))) =
          Matrix.l2OpNorm (NormedSpace.exp ((10 : ℝ) •
            Matrix.upperJordanBlock ((![3, 1, 1] : Fin 3 → ℕ) 0)
              ((![-1 / 10, -2, -2] : Fin 3 → ℂ) 0))) := rfl
      rw [hentry, heq] at hle_entry
      have he1 := exp_neg_one_ge_quarter
      linarith
    exact lt_of_lt_of_le h10_gt
      (le_csSup (bddAbove_range_solutionNormEnvelope_of_inStabilityClass hst₂)
        ⟨⟨10, by norm_num⟩, rfl⟩)
  have hspike₁ : 600 < sSup (Set.range fun t : Set.Ici (0 : ℝ) ↦ solutionNormEnvelope A₁ t) := by
    have hB₁_eq : B₁ = Matrix.upperJordanBlock 2 (-2) +
        (9999 : ℂ) • TauCeti.superdiagonalShift 2 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [B₁, Matrix.upperJordanBlock_apply, TauCeti.superdiagonalShift_apply]; norm_num
    let S₂ : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.superdiagonalShift 2
    have hcommB : Commute (Matrix.upperJordanBlock 2 (-2 : ℂ)) ((9999 : ℂ) • S₂) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [S₂, Matrix.upperJordanBlock_apply, TauCeti.superdiagonalShift_apply,
          Matrix.mul_apply, Fin.sum_univ_two]; ring
    have hN2_sq : ((9999 : ℂ) • S₂) ^ 2 = 0 := by
      have hS₂ : (TauCeti.superdiagonalShift 2 : Matrix (Fin 2) (Fin 2) ℂ) ^ 2 = 0 :=
        PaperLib.Matrix.superdiagonalShift_pow_self_eq_zero 2
      change ((9999 : ℂ) • (TauCeti.superdiagonalShift 2 : Matrix (Fin 2) (Fin 2) ℂ)) ^ 2 = 0
      rw [PaperLib.Matrix.smul_superdiagonalShift_pow 2 (9999 : ℂ) 2, hS₂, smul_zero]
    have hexpB₁ : NormedSpace.exp ((1 : ℝ) • B₁) =
        NormedSpace.exp ((1 : ℝ) • Matrix.upperJordanBlock 2 (-2 : ℂ)) *
          (1 + (9999 : ℂ) • S₂) := by
      rw [one_smul, hB₁_eq, Matrix.exp_add_of_commute _ _ hcommB, one_smul]
      congr 1
      rw [exp_eq_tsum (𝕂 := ℂ)]
      dsimp only
      rw [tsum_eq_sum (s := Finset.range 2)]
      · rw [Finset.sum_range_succ, Finset.sum_range_one]; simp
      · intro k hk
        rw [Finset.mem_range, not_lt] at hk
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
        rw [pow_add, hN2_sq, zero_mul, smul_zero]
    have hentryB₁ : ‖NormedSpace.exp ((1 : ℝ) • B₁) 0 1‖ = 10000 * Real.exp (-2) := by
      have hval : NormedSpace.exp ((1 : ℝ) • B₁) 0 1 = (10000 : ℂ) * Complex.exp (-2) := by
        rw [hexpB₁, Matrix.mul_apply, Fin.sum_univ_two, exp_smul_upperJordanBlock_apply,
          exp_smul_upperJordanBlock_apply]
        simp [S₂, TauCeti.superdiagonalShift_apply]; ring
      rw [hval, norm_mul, Complex.norm_exp]; norm_num
    have h1_gt : 600 < solutionNormEnvelope A₁ 1 := by
      rw [solutionNormEnvelope_def]
      dsimp only [A₁]
      rw [exp_smul_sigmaBlockDiag, l2OpNorm_sigmaBlockDiag (by decide : 0 < 4)]
      refine lt_of_lt_of_le ?_ (Finset.le_sup' _ (Finset.mem_univ (⟨3, by decide⟩ : Fin 4)))
      dsimp only
      have hle_entry := Matrix.norm_entry_le_l2OpNorm (NormedSpace.exp ((1 : ℝ) • B₁)) 0 1
      rw [hentryB₁] at hle_entry
      exact lt_of_lt_of_le (by linarith [exp_neg_two_ge_inv_sixteen]) hle_entry
    exact lt_of_lt_of_le h1_gt
      (le_csSup (bddAbove_range_solutionNormEnvelope_of_inStabilityClass hst₁)
        ⟨⟨1, zero_le_one⟩, rfl⟩)
  have hsup_gt : sSup (Set.range fun t : Set.Ici (0 : ℝ) ↦ solutionNormEnvelope A₂ t) <
      sSup (Set.range fun t : Set.Ici (0 : ℝ) ↦ solutionNormEnvelope A₁ t) := by linarith
  have hnotU₁ : ¬ IsUnitaryJordan A₁ := fun hU₁ ↦
    lt_asymm
      (transient_sup_lt_of_isUnitaryJordan hst₁ hst₂ hU₁ hU₂ (hα₁.trans hα₂.symm) hblocks
        hpeak₂).2
      hsup_gt
  exact ⟨hst₁, hst₂, hU₂, hnotU₁, hspec, hnil, hstab, hblocks, hm₁, hm₂, hpeak₂, hsup_gt⟩

/-- **Subdominant large-Jordan-block counterexample**: $5 \times 5$ unitary-Jordan matrices
`A₁ = diag(J₁(-1/10), J₁(-1/10), J₃(-1/9))` and
`A₂ = diag(J₂(-1/10), J₁(-1/9), J₁(-1/9), J₁(-1/9))` satisfy `InStabilityClass`,
`IsUnitaryJordan`, `sortedEigenvalues A₁ = sortedEigenvalues A₂`, `NilpotentLt A₁ A₂`,
`StabLt A₁ A₂`, `maxJordanBlockSizeAtAbscissa A₁ = 1 < 2 = maxJordanBlockSizeAtAbscissa A₂`,
and `1 < sSup_{t ≥ 0} Γ_{A₂}(t)`, yet the $3 \times 3$ Jordan block at the nearby subdominant
eigenvalue `-1/9` produces `sSup_{t ≥ 0} Γ_{A₂}(t) < sSup_{t ≥ 0} Γ_{A₁}(t)`. -/
theorem not_transient_sup_lt_of_subdominant_large_jordanBlock :
    let A₁ : Matrix (Fin 5) (Fin 5) ℂ :=
      Matrix.jordanNormalMatrix ![1, 1, 3] ![-1 / 10, -1 / 10, -1 / 9] (by decide)
    let A₂ : Matrix (Fin 5) (Fin 5) ℂ :=
      Matrix.jordanNormalMatrix ![2, 1, 1, 1] ![-1 / 10, -1 / 9, -1 / 9, -1 / 9] (by decide)
    InStabilityClass A₁ ∧ InStabilityClass A₂ ∧
      IsUnitaryJordan A₁ ∧ IsUnitaryJordan A₂ ∧
      sortedEigenvalues A₁ = sortedEigenvalues A₂ ∧
      NilpotentLt A₁ A₂ ∧ StabLt A₁ A₂ ∧
      maxJordanBlockSizeAtAbscissa A₁ = 1 ∧
      maxJordanBlockSizeAtAbscissa A₂ = 2 ∧
      1 < sSup (Set.range fun t : Set.Ici (0 : ℝ) ↦ solutionNormEnvelope A₂ t) ∧
      sSup (Set.range fun t : Set.Ici (0 : ℝ) ↦ solutionNormEnvelope A₂ t) <
        sSup (Set.range fun t : Set.Ici (0 : ℝ) ↦ solutionNormEnvelope A₁ t) := by
  intro A₁ A₂
  have hr₁ : ∀ i : Fin 3, 0 < (![1, 1, 3] : Fin 3 → ℕ) i := fun i ↦ by fin_cases i <;> decide
  have hr₂ : ∀ i : Fin 4, 0 < (![2, 1, 1, 1] : Fin 4 → ℕ) i := fun i ↦ by fin_cases i <;> decide
  have hU₁ : IsUnitaryJordan A₁ := isUnitaryJordan_jordanNormalMatrix _ _ _ hr₁
  have hU₂ : IsUnitaryJordan A₂ := isUnitaryJordan_jordanNormalMatrix _ _ _ hr₂
  have hroots₁ : A₁.charpoly.roots =
      Multiset.replicate 2 (-1 / 10 : ℂ) + Multiset.replicate 3 (-1 / 9 : ℂ) := by
    rw [charpoly_roots_jordanNormalMatrix, Fin.sum_univ_three]
    dsimp only [Matrix.cons_val]
    rw [← Multiset.replicate_add]
  have hroots₂ : A₂.charpoly.roots =
      Multiset.replicate 2 (-1 / 10 : ℂ) + Multiset.replicate 3 (-1 / 9 : ℂ) := by
    rw [charpoly_roots_jordanNormalMatrix, Fin.sum_univ_four]
    dsimp only [Matrix.cons_val]
    rw [add_assoc, add_assoc, ← Multiset.replicate_add, ← Multiset.replicate_add]
  obtain ⟨hs₁, hα₁, hdist₁⟩ := two_eigenvalue_specs A₁ (by decide) (by decide) (by decide)
    (by norm_num : (-1 / 9 : ℂ).re < (-1 / 10 : ℂ).re) hroots₁
  obtain ⟨hs₂, hα₂, hdist₂⟩ := two_eigenvalue_specs A₂ (by decide) (by decide) (by decide)
    (by norm_num : (-1 / 9 : ℂ).re < (-1 / 10 : ℂ).re) hroots₂
  have hspec : sortedEigenvalues A₁ = sortedEigenvalues A₂ :=
    sortedEigenvalues_eq_of_list_eq (hs₁.trans hs₂.symm)
  have hst₁ : InStabilityClass A₁ := by rw [inStabilityClass_iff, hα₁]; norm_num
  have hst₂ : InStabilityClass A₂ := by rw [inStabilityClass_iff, hα₂]; norm_num
  have hparts₁_dom : (eigenJordanPartition A₁ (-1 / 10)).parts = ([1, 1] : List ℕ) := by
    rw [eigenJordanPartition_parts_eq_sum_of_isSimilar_jordanNormalMatrix hr₁
      (Matrix.IsSimilar.refl A₁) (-1 / 10), Fin.sum_univ_three]
    dsimp only [Matrix.cons_val]; norm_num; rfl
  have hparts₂_dom : (eigenJordanPartition A₂ (-1 / 10)).parts = ([2] : List ℕ) := by
    rw [eigenJordanPartition_parts_eq_sum_of_isSimilar_jordanNormalMatrix hr₂
      (Matrix.IsSimilar.refl A₂) (-1 / 10), Fin.sum_univ_four]
    dsimp only [Matrix.cons_val]; norm_num
  have hnil : NilpotentLt A₁ A₂ := by
    refine nilpotentLt_of_distinctEigenvalues_eq [-1 / 10, -1 / 9] hdist₁ hdist₂
      (by simp : 0 < ([-1 / 10, -1 / 9] : List ℂ).length) [1, 1] [2]
      (fun j hj ↦ by omega) (by decide) (by decide) hparts₁_dom hparts₂_dom
      (fun m ↦ ?_) (by decide)
    rcases m with _ | _ | m <;> simp
  have hstab : StabLt A₁ A₂ :=
    stabLt_iff.mpr ⟨hst₁, hst₂, snoLt_iff.mpr (Or.inr ⟨hspec, hnil⟩)⟩
  have hm₁ : maxJordanBlockSizeAtAbscissa A₁ = 1 := by
    rw [maxJordanBlockSizeAtAbscissa_of_isSimilar_jordanNormalMatrix hr₁
      (Matrix.IsSimilar.refl A₁), hα₁]
    have hfilt : (Finset.univ.filter fun i : Fin 3 ↦
        ((![-1 / 10, -1 / 10, -1 / 9] : Fin 3 → ℂ) i).re = (-1 / 10 : ℂ).re) = {0, 1} := by
      ext i; fin_cases i <;> norm_num
    rw [hfilt]; decide
  have hm₂ : maxJordanBlockSizeAtAbscissa A₂ = 2 := by
    rw [maxJordanBlockSizeAtAbscissa_of_isSimilar_jordanNormalMatrix hr₂
      (Matrix.IsSimilar.refl A₂), hα₂]
    have hfilt : (Finset.univ.filter fun i : Fin 4 ↦
        ((![-1 / 10, -1 / 9, -1 / 9, -1 / 9] : Fin 4 → ℂ) i).re = (-1 / 10 : ℂ).re) = {0} := by
      ext i; fin_cases i <;> norm_num
    rw [hfilt]; decide
  have hub₂ : ∀ t : ℝ, 0 ≤ t → solutionNormEnvelope A₂ t ≤ 10 := by
    intro t ht
    have hre10 : (-1 / 10 : ℂ).re = -1 / 10 := by norm_num
    have hre9 : (-1 / 9 : ℂ).re = -1 / 9 := by norm_num
    rw [solutionNormEnvelope_def]
    dsimp only [A₂]
    rw [exp_smul_jordanNormalMatrix, l2OpNorm_sigmaBlockDiag (by decide : 0 < 4)]
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    fin_cases i
    · (rw [l2OpNorm_exp_upperJordanBlock_congr 2 (-1 / 10)] <;> try rfl)
      refine (l2OpNorm_exp_smul_upperJordanBlock_two_le (-1 / 10) ht).trans ?_
      rw [hre10]
      have hadd1 : 1 + t ≤ 10 * Real.exp (t / 10) := by
        linarith [Real.add_one_le_exp (t / 10)]
      calc Real.exp (t * (-1 / 10)) * (1 + t)
        _ ≤ Real.exp (t * (-1 / 10)) * (10 * Real.exp (t / 10)) :=
            mul_le_mul_of_nonneg_left hadd1 (Real.exp_pos _).le
        _ = 10 * (Real.exp (t * (-1 / 10)) * Real.exp (t / 10)) := by ring
        _ = 10 := by
            rw [← Real.exp_add]
            have h0 : t * (-1 / 10) + t / 10 = 0 := by ring
            rw [h0, Real.exp_zero, mul_one]
    · (rw [l2OpNorm_exp_upperJordanBlock_congr 1 (-1 / 9)] <;> try rfl)
      rw [l2OpNorm_exp_smul_upperJordanBlock_one, hre9]
      exact (Real.exp_le_one_iff.mpr (by linarith)).trans (by norm_num)
    · (rw [l2OpNorm_exp_upperJordanBlock_congr 1 (-1 / 9)] <;> try rfl)
      rw [l2OpNorm_exp_smul_upperJordanBlock_one, hre9]
      exact (Real.exp_le_one_iff.mpr (by linarith)).trans (by norm_num)
    · (rw [l2OpNorm_exp_upperJordanBlock_congr 1 (-1 / 9)] <;> try rfl)
      rw [l2OpNorm_exp_smul_upperJordanBlock_one, hre9]
      exact (Real.exp_le_one_iff.mpr (by linarith)).trans (by norm_num)
  have hsup₂_le : sSup (Set.range fun t : Set.Ici (0 : ℝ) ↦ solutionNormEnvelope A₂ t) ≤ 10 := by
    refine csSup_le ⟨1, ⟨⟨0, le_rfl⟩, solutionNormEnvelope_zero (by decide) A₂⟩⟩ ?_
    rintro _ ⟨⟨t, ht⟩, rfl⟩; exact hub₂ t ht
  have hpeak₂ : 1 < sSup (Set.range fun t : Set.Ici (0 : ℝ) ↦ solutionNormEnvelope A₂ t) := by
    have hentry : ‖NormedSpace.exp ((10 : ℝ) • Matrix.upperJordanBlock 2 (-1 / 10 : ℂ)) 0 1‖ =
        10 * Real.exp (-1) := by
      rw [exp_smul_upperJordanBlock_apply]
      simp only [Fin.val_zero, Fin.val_one, zero_le, ↓reduceIte, Nat.sub_zero, norm_div,
        norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      norm_num; ring
    have h10_gt : 1 < solutionNormEnvelope A₂ 10 := by
      rw [solutionNormEnvelope_def]
      dsimp only [A₂]
      rw [exp_smul_jordanNormalMatrix, l2OpNorm_sigmaBlockDiag (by decide : 0 < 4)]
      have hle_sup := Finset.le_sup'
        (fun i : Fin 4 ↦ Matrix.l2OpNorm (NormedSpace.exp ((10 : ℝ) •
          Matrix.upperJordanBlock ((![2, 1, 1, 1] : Fin 4 → ℕ) i)
            ((![-1 / 10, -1 / 9, -1 / 9, -1 / 9] : Fin 4 → ℂ) i))))
        (Finset.mem_univ (0 : Fin 4))
      have hle_entry := Matrix.norm_entry_le_l2OpNorm
        (NormedSpace.exp ((10 : ℝ) • Matrix.upperJordanBlock 2 (-1 / 10 : ℂ))) 0 1
      have heq : Matrix.l2OpNorm
          (NormedSpace.exp ((10 : ℝ) • Matrix.upperJordanBlock 2 (-1 / 10 : ℂ))) =
          Matrix.l2OpNorm (NormedSpace.exp ((10 : ℝ) •
            Matrix.upperJordanBlock ((![2, 1, 1, 1] : Fin 4 → ℕ) 0)
              ((![-1 / 10, -1 / 9, -1 / 9, -1 / 9] : Fin 4 → ℂ) 0))) := rfl
      rw [hentry, heq] at hle_entry
      have he1 := exp_neg_one_ge_quarter
      linarith
    exact lt_of_lt_of_le h10_gt
      (le_csSup (bddAbove_range_solutionNormEnvelope_of_inStabilityClass hst₂)
        ⟨⟨10, by norm_num⟩, rfl⟩)
  have hpeak₁ : 10 < sSup (Set.range fun t : Set.Ici (0 : ℝ) ↦ solutionNormEnvelope A₁ t) := by
    have hentry : ‖NormedSpace.exp ((9 : ℝ) • Matrix.upperJordanBlock 3 (-1 / 9 : ℂ)) 0 2‖ =
        (81 / 2) * Real.exp (-1) := by
      rw [exp_smul_upperJordanBlock_apply]
      simp only [Fin.val_zero, Fin.val_two, zero_le, ↓reduceIte, Nat.sub_zero, norm_div,
        norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      norm_num; ring
    have h9_gt : 10 < solutionNormEnvelope A₁ 9 := by
      rw [solutionNormEnvelope_def]
      dsimp only [A₁]
      rw [exp_smul_jordanNormalMatrix, l2OpNorm_sigmaBlockDiag (by decide : 0 < 3)]
      have hle_sup := Finset.le_sup'
        (fun i : Fin 3 ↦ Matrix.l2OpNorm (NormedSpace.exp ((9 : ℝ) •
          Matrix.upperJordanBlock ((![1, 1, 3] : Fin 3 → ℕ) i)
            ((![-1 / 10, -1 / 10, -1 / 9] : Fin 3 → ℂ) i))))
        (Finset.mem_univ (2 : Fin 3))
      have hle_entry := Matrix.norm_entry_le_l2OpNorm
        (NormedSpace.exp ((9 : ℝ) • Matrix.upperJordanBlock 3 (-1 / 9 : ℂ))) 0 2
      have heq : Matrix.l2OpNorm
          (NormedSpace.exp ((9 : ℝ) • Matrix.upperJordanBlock 3 (-1 / 9 : ℂ))) =
          Matrix.l2OpNorm (NormedSpace.exp ((9 : ℝ) •
            Matrix.upperJordanBlock ((![1, 1, 3] : Fin 3 → ℕ) 2)
              ((![-1 / 10, -1 / 10, -1 / 9] : Fin 3 → ℂ) 2))) := rfl
      rw [hentry, heq] at hle_entry
      have he1 := exp_neg_one_ge_quarter
      linarith
    exact lt_of_lt_of_le h9_gt
      (le_csSup (bddAbove_range_solutionNormEnvelope_of_inStabilityClass hst₁)
        ⟨⟨9, by norm_num⟩, rfl⟩)
  exact ⟨hst₁, hst₂, hU₁, hU₂, hspec, hnil, hstab, hm₁, hm₂, hpeak₂, by linarith⟩

/-! ### 2. Strict Stability Ordering Hierarchy -/

/-- `StabLt` is irreflexive. -/
@[simp]
theorem stabLt_irrefl {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : ¬ StabLt A A := by
  rw [stabLt_iff]
  rintro ⟨_, _, hsno⟩
  exact snoLt_irrefl A hsno

/-- `StabLt` is transitive. -/
theorem stabLt_trans {n : ℕ} {A B C : Matrix (Fin n) (Fin n) ℂ}
    (hAB : StabLt A B) (hBC : StabLt B C) : StabLt A C := by
  rw [stabLt_iff] at hAB hBC ⊢
  exact ⟨hAB.1, hBC.2.1, snoLt_trans hAB.2.2 hBC.2.2⟩

/-- `StabLt` is asymmetric. -/
theorem stabLt_asymm {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hAB : StabLt A B) : ¬ StabLt B A :=
  fun hBA ↦ stabLt_irrefl A (stabLt_trans hAB hBA)

/-- **Strict Stability Ordering Hierarchy**: if `StabLt A₁ A₂`, then:
1. `A₁.spectralAbscissa ≤ A₂.spectralAbscissa` (faster or equal asymptotic decay rate);
2. **Equal decay rate transient peak dominance**: when `A₁.spectralAbscissa = A₂.spectralAbscissa`,
   `IsUnitaryJordan A₁`, `IsUnitaryJordan A₂`, every Jordan block size of `A₁` is strictly smaller
   than `maxJordanBlockSizeAtAbscissa A₂`, and `1 < sSup_{t ≥ 0} Γ_{A₂}(t)`, both
   `Γ_{A₁}(t) < Γ_{A₂}(t)` for all `t > 0` and `sSup_{t ≥ 0} Γ_{A₁}(t) < sSup_{t ≥ 0} Γ_{A₂}(t)`
   hold;
3. **Eventual solution envelope dominance**: if `A₁.spectralAbscissa < A₂.spectralAbscissa` (or if
   `A₁.spectralAbscissa = A₂.spectralAbscissa` and
   `maxJordanBlockSizeAtAbscissa A₁ < maxJordanBlockSizeAtAbscissa A₂`), then
   `solutionNormEnvelope A₁ t < solutionNormEnvelope A₂ t` for all sufficiently large `t > 0`. -/
theorem strict_stability_hierarchy {n : ℕ} {A₁ A₂ : Matrix (Fin n) (Fin n) ℂ}
    (h : StabLt A₁ A₂) :
    A₁.spectralAbscissa ≤ A₂.spectralAbscissa ∧
      (A₁.spectralAbscissa = A₂.spectralAbscissa →
        IsUnitaryJordan A₁ → IsUnitaryJordan A₂ →
        (∀ μ ∈ A₁.charpoly.roots, ∀ m ∈ (eigenJordanPartition A₁ μ).parts,
          m < maxJordanBlockSizeAtAbscissa A₂) →
        1 < sSup (Set.range fun t : Set.Ici (0 : ℝ) ↦ solutionNormEnvelope A₂ t) →
        (∀ t > 0, solutionNormEnvelope A₁ t < solutionNormEnvelope A₂ t) ∧
          sSup (Set.range fun t : Set.Ici (0 : ℝ) ↦ solutionNormEnvelope A₁ t) <
            sSup (Set.range fun t : Set.Ici (0 : ℝ) ↦ solutionNormEnvelope A₂ t)) ∧
      ((A₁.spectralAbscissa < A₂.spectralAbscissa →
          ∃ T > 0, ∀ t > T, solutionNormEnvelope A₁ t < solutionNormEnvelope A₂ t) ∧
        (A₁.spectralAbscissa = A₂.spectralAbscissa →
          maxJordanBlockSizeAtAbscissa A₁ < maxJordanBlockSizeAtAbscissa A₂ →
          ∃ T₁ > 0, ∀ t > T₁, solutionNormEnvelope A₁ t < solutionNormEnvelope A₂ t)) := by
  obtain ⟨h₁, h₂, hsno⟩ := stabLt_iff.mp h
  have hn : 0 < n := pos_of_inStabilityClass h₁
  have hle : A₁.spectralAbscissa ≤ A₂.spectralAbscissa := by
    rcases snoLt_iff.mp hsno with hw | ⟨heq, _⟩
    · exact spectralAbscissa_le_of_spectralWeakLe hn
        (spectralWeakLe_iff.mpr (strictWeakMajorizes_iff.mp (spectralWeakLt_iff.mp hw)).1)
    · rw [← sortedEigenvalues_zero_re_eq_spectralAbscissa hn A₁,
        ← sortedEigenvalues_zero_re_eq_spectralAbscissa hn A₂, heq]
  exact ⟨hle,
    fun hα hU₁ hU₂ hm hpeak ↦
      transient_sup_lt_of_isUnitaryJordan h₁ h₂ hU₁ hU₂ hα hm hpeak,
    ⟨fun hα ↦ tendsto_solutionNormEnvelope_lt_of_spectralAbscissa_lt hn hα,
      fun hα hm ↦
        let ⟨T₁, hT₁, hall, _⟩ := transient_eventual_dominance_of_maxBlock_lt hn hα hm
        ⟨T₁, hT₁, hall⟩⟩⟩

end Papers.arxiv_2510_08579
