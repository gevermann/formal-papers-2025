module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Burer, Karthik Natarajan, Rick
   Willemsen, "On the Semidefinite Representability of Continuous Quadratic Submodular
   Minimization With Applications to Pricing and Moment Problems", arXiv:2504.03996v3,
   https://arxiv.org/abs/2504.03996. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_03996.DROTheorem

import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def

/-!
# Distributionally Robust Stratified Sampling Allocation

This module formalizes Section 5.3 (`\label{sec:allocation}`, `main1.tex:1699–1919`) of Burer,
Natarajan, and Willemsen (`arXiv:2504.03996v3`), including Equations
`\label{eq:known-distribution-allocation-1}` and `\label{eq:dro-distribution-allocation}` and the
three-stratum numerical comparison in Table `\ref{tab:ber}` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2504_03996.allocPiecesA`, `Papers.arxiv_2504_03996.allocPiecesB`,
  `Papers.arxiv_2504_03996.allocLoss`, `Papers.arxiv_2504_03996.allocLoss_eq_sup'`:
  Piecewise-quadratic representation of `\max_{k} \xi_k (1 - \xi_k) / m_k`.
- `Papers.arxiv_2504_03996.allocPiecesA_isSymm`,
  `Papers.arxiv_2504_03996.neg_allocPiecesA_isSubmodular`,
  `Papers.arxiv_2504_03996.neg_allocPiecesA_posSemidef`,
  `Papers.arxiv_2504_03996.allocDRO_eq_sdpOptVal_of_le_three`,
  `Papers.arxiv_2504_03996.allocDelageYe_le_sdpOptVal`:
  Exact inner SDP reformulation under `\mathcal{P}` for `n ≤ 3` and Delage–Ye weak duality.
- `Papers.arxiv_2504_03996.allocMu`, `Papers.arxiv_2504_03996.allocSigma`,
  `Papers.arxiv_2504_03996.allocMP`, `Papers.arxiv_2504_03996.allocMQ`,
  `Papers.arxiv_2504_03996.alloc_expected_cond_var`:
  Numerical instance data (`n = 3`, `B = 30`) and exact stratum expected conditional variances.
- `Papers.arxiv_2504_03996.dirac_allocMu_mem_allocQ`,
  `Papers.arxiv_2504_03996.nonempty_allocQ`, `Papers.arxiv_2504_03996.alloc_delageYe_exact`,
  `Papers.arxiv_2504_03996.alloc_delageYe_at_mP`,
  `Papers.arxiv_2504_03996.alloc_delageYe_at_mQ`,
  `Papers.arxiv_2504_03996.alloc_delageYe_mQ_optimal`:
  Exact Delage–Ye worst-case formula `\max_i 1 / (4 m_i)` and optimality of `m^*_{\mathcal{Q}}`.
- `Papers.arxiv_2504_03996.allocWitnessMeasure`,
  `Papers.arxiv_2504_03996.allocWitnessMeasure_mem_P`,
  `Papers.arxiv_2504_03996.alloc_P_at_mP`, `Papers.arxiv_2504_03996.alloc_P_sdpOptVal_at_mP`,
  `Papers.arxiv_2504_03996.alloc_P_at_mQ`, `Papers.arxiv_2504_03996.alloc_P_sdpOptVal_at_mQ`,
  `Papers.arxiv_2504_03996.alloc_P_mP_optimal`,
  `Papers.arxiv_2504_03996.alloc_P_mP_unique_optimal`:
  Exact Table `\ref{tab:ber}` values (`109 / 5200 ≈ 0.0210` and `1 / 40 = 0.0250`) and unique
  integer optimality of `m^*_{\mathcal{P}} = (4, 13, 13)` over all positive integer allocations
  with `m_1 + m_2 + m_3 ≤ 30`.
-/

@[expose] public section

namespace Papers.arxiv_2504_03996

open MeasureTheory
open scoped BigOperators Matrix

section StratifiedAllocationModel

/-- Quadratic matrix `A_k` for the `k`-th stratum conditional variance term
`\xi_k (1 - \xi_k) / m_k` in `\eqref{eq:dro-distribution-allocation}`: diagonal with `-(1 / m_k)`
at `(k, k)` and `0` elsewhere. -/
noncomputable def allocPiecesA {n : ℕ} (m : Fin n → ℝ) (k : Fin n) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i ↦ if i = k then -(1 / m k) else 0

theorem allocPiecesA_def {n : ℕ} (m : Fin n → ℝ) (k : Fin n) :
    allocPiecesA m k = Matrix.diagonal fun i ↦ if i = k then -(1 / m k) else 0 :=
  rfl

@[simp]
theorem allocPiecesA_apply {n : ℕ} (m : Fin n → ℝ) (k i j : Fin n) :
    allocPiecesA m k i j = if i = j then (if i = k then -(1 / m k) else 0) else 0 := by
  simp [allocPiecesA, Matrix.diagonal_apply]

/-- Linear coefficient vector `b_k` for the `k`-th stratum conditional variance term
`\xi_k (1 - \xi_k) / m_k` in `\eqref{eq:dro-distribution-allocation}`. -/
noncomputable def allocPiecesB {n : ℕ} (m : Fin n → ℝ) (k : Fin n) : Fin n → ℝ :=
  Pi.single k (1 / m k)

theorem allocPiecesB_def {n : ℕ} (m : Fin n → ℝ) (k : Fin n) :
    allocPiecesB m k = Pi.single k (1 / m k) :=
  rfl

@[simp]
theorem allocPiecesB_apply {n : ℕ} (m : Fin n → ℝ) (k i : Fin n) :
    allocPiecesB m k i = if i = k then 1 / m k else 0 := by
  simp [allocPiecesB, Pi.single_apply]

/-- Worst-stratum conditional variance loss `\max_{k} \xi_k (1 - \xi_k) / m_k` expressed as a
piecewise-quadratic cost (`Eq. \label{eq:dro-distribution-allocation}`). -/
noncomputable def allocLoss {n : ℕ} (m : Fin n → ℝ) (ξ : Fin n → ℝ) : ℝ :=
  piecewiseQuadCost (allocPiecesA m) (allocPiecesB m) (fun _ ↦ 0) ξ

theorem allocLoss_def {n : ℕ} (m : Fin n → ℝ) (ξ : Fin n → ℝ) :
    allocLoss m ξ = piecewiseQuadCost (allocPiecesA m) (allocPiecesB m) (fun _ ↦ 0) ξ :=
  rfl

/-- Each quadratic piece `quadFun (allocPiecesA m k) (allocPiecesB m k) 0 ξ` equals the `k`-th
stratum conditional variance `\xi_k (1 - \xi_k) / m_k`. -/
theorem quadFun_allocPieces {n : ℕ} (m : Fin n → ℝ) (k : Fin n) (ξ : Fin n → ℝ) :
    quadFun (allocPiecesA m k) (allocPiecesB m k) 0 ξ = ξ k * (1 - ξ k) / m k := by
  rw [quadFun_apply_sum]
  have hq : (∑ i : Fin n, ∑ j : Fin n, allocPiecesA m k i j * ξ i * ξ j) =
      -(1 / m k) * ξ k * ξ k := by
    have hinner : ∀ i : Fin n, (∑ j : Fin n, allocPiecesA m k i j * ξ i * ξ j) =
        if i = k then -(1 / m k) * ξ k * ξ k else 0 := by
      intro i
      have hite : (∑ j : Fin n, allocPiecesA m k i j * ξ i * ξ j) =
          ∑ j : Fin n, if j = i then (if i = k then -(1 / m k) else 0) * ξ i * ξ i else 0 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij, Ne.symm hij]
      rw [hite, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      split_ifs with hik
      · subst hik; rfl
      · ring
    simp_rw [hinner]
    rw [Finset.sum_ite_eq']
    simp
  have hl : (∑ i : Fin n, allocPiecesB m k i * ξ i) = (1 / m k) * ξ k := by
    have hite : (∑ i : Fin n, allocPiecesB m k i * ξ i) =
        ∑ i : Fin n, if i = k then (1 / m k) * ξ k else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hik : i = k
      · subst hik; simp
      · simp [hik]
    rw [hite, Finset.sum_ite_eq']
    simp
  rw [hq, hl]
  ring

/-- For `1 ≤ n`, `allocLoss m ξ` equals the finite maximum of `\xi_k (1 - \xi_k) / m_k` over all
strata `k : Fin n`. -/
theorem allocLoss_eq_sup' {n : ℕ} (hn : 1 ≤ n) (m : Fin n → ℝ) (ξ : Fin n → ℝ) :
    allocLoss m ξ =
      Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun k ↦ ξ k * (1 - ξ k) / m k := by
  rw [allocLoss_def, piecewiseQuadCost_of_pos hn]
  refine Finset.sup'_congr _ rfl fun k _ ↦ quadFun_allocPieces m k ξ

/-- Explicit three-stratum expansion of `allocLoss`. -/
theorem allocLoss_three_eq (m ξ : Fin 3 → ℝ) :
    allocLoss m ξ =
      max (ξ 0 * (1 - ξ 0) / m 0)
        (max (ξ 1 * (1 - ξ 1) / m 1) (ξ 2 * (1 - ξ 2) / m 2)) := by
  rw [allocLoss_eq_sup' (by norm_num : 1 ≤ 3)]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun k _ ↦ ?_
    fin_cases k
    · exact le_max_left _ _
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
  · exact max_le (Finset.le_sup' (fun k : Fin 3 ↦ ξ k * (1 - ξ k) / m k) (Finset.mem_univ 0))
      (max_le (Finset.le_sup' (fun k : Fin 3 ↦ ξ k * (1 - ξ k) / m k) (Finset.mem_univ 1))
        (Finset.le_sup' (fun k : Fin 3 ↦ ξ k * (1 - ξ k) / m k) (Finset.mem_univ 2)))

/-- Every quadratic piece matrix `allocPiecesA m k` is symmetric. -/
theorem allocPiecesA_isSymm {n : ℕ} (m : Fin n → ℝ) (k : Fin n) :
    (allocPiecesA m k).IsSymm :=
  Matrix.isSymm_diagonal _

/-- For every allocation `m` and stratum `k`, `-allocPiecesA m k` is a submodular matrix (its
off-diagonal entries are all `0`). -/
theorem neg_allocPiecesA_isSubmodular {n : ℕ} (m : Fin n → ℝ) (k : Fin n) :
    IsSubmodularMatrix (-allocPiecesA m k) := by
  intro i j hij
  simp [hij]

/-- For every strictly positive allocation `m` and stratum `k`, `-allocPiecesA m k` is positive
semidefinite. -/
theorem neg_allocPiecesA_posSemidef {n : ℕ} {m : Fin n → ℝ} (hm : ∀ k, 0 < m k) (k : Fin n) :
    (-allocPiecesA m k).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.neg_apply, allocPiecesA_apply]
    by_cases hij : i = j
    · subst hij; rfl
    · simp [hij, Ne.symm hij]
  · have hq : star v ⬝ᵥ ((-allocPiecesA m k) *ᵥ v) = (1 / m k) * v k ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.neg_apply, allocPiecesA_apply]
      have hinner : ∀ i : Fin n,
          (∑ j : Fin n, -(if i = j then (if i = k then -(1 / m k) else 0) else 0) * v j) =
            if i = k then (1 / m k) * v k else 0 := by
        intro i
        have hite : (∑ j : Fin n,
            -(if i = j then (if i = k then -(1 / m k) else 0) else 0) * v j) =
            ∑ j : Fin n, if j = i then (if i = k then (1 / m k) * v i else 0) else 0 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hij : i = j
          · subst hij
            by_cases hik : i = k <;> simp [hik]
          · simp [hij, Ne.symm hij]
        rw [hite, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
        split_ifs with hik
        · subst hik; rfl
        · rfl
      simp_rw [hinner]
      have houter : (∑ i : Fin n, v i * if i = k then (1 / m k) * v k else 0) =
          ∑ i : Fin n, if i = k then (1 / m k) * v k ^ 2 else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hik : i = k
        · subst hik; simp only [↓reduceIte]; ring
        · simp [hik]
      rw [houter, Finset.sum_ite_eq']
      simp
    rw [hq]
    exact mul_nonneg (div_nonneg zero_le_one (hm k).le) (sq_nonneg _)

/-- Exact SDP reformulation of the inner distributionally robust stratified sampling allocation
problem under `\mathcal{P}` for all `1 ≤ n ≤ 3` (`Section 5.3`, via `Proposition \ref{pr:dro}`
and `Theorem \ref{the:n=3}`). -/
theorem allocDRO_eq_sdpOptVal_of_le_three {n : ℕ} (hn : 1 ≤ n) (hn3 : n ≤ 3)
    (μ : Fin n → ℝ) {Sigma : Matrix (Fin n) (Fin n) ℝ} (hSigma : Sigma.IsSymm)
    (hP : (ambiguitySetP n μ Sigma).Nonempty) (m : Fin n → ℝ) :
    droInnerWorstCase μ Sigma (allocPiecesA m) (allocPiecesB m) 0 =
      droInnerSDPOptVal n n μ Sigma (allocPiecesA m) (allocPiecesB m) 0 :=
  dro_inner_eq_sdpOptVal_of_le_three hn3 hn μ hSigma hP (allocPiecesA m) (allocPiecesB m) 0
    (allocPiecesA_isSymm m) (neg_allocPiecesA_isSubmodular m)

/-- Delage–Ye weak SDP duality for the stratified sampling allocation problem whenever every
stratum sample size `m k` is positive (`Section 5.3`, via `\label{primal2momsdp}`). -/
theorem allocDelageYe_le_sdpOptVal {n : ℕ} (hn : 1 ≤ n)
    (μ : Fin n → ℝ) (Sigma : Matrix (Fin n) (Fin n) ℝ)
    {m : Fin n → ℝ} (hm : ∀ k, 0 < m k)
    (hQ : (delageYeAmbiguitySetQ n (unitBox n) μ Sigma).Nonempty) :
    delageYeInnerWorstCase μ Sigma (allocPiecesA m) (allocPiecesB m) 0 ≤
      delageYeInnerSDPOptVal n n μ Sigma (allocPiecesA m) (allocPiecesB m) 0 :=
  delageYe_dro_weak_duality hn μ Sigma (allocPiecesA m) (allocPiecesB m) 0
    (neg_allocPiecesA_posSemidef hm) hQ

end StratifiedAllocationModel

section ThreeStratumExample

/-- Mean vector `\mu = (0.5, 0.5, 0.5)^T` in the three-stratum numerical example
(`main1.tex:1799–1803`). -/
noncomputable def allocMu : Fin 3 → ℝ := ![1 / 2, 1 / 2, 1 / 2]

/-- Second-moment matrix `\Sigma` in the three-stratum numerical example
(`main1.tex:1805–1810`). -/
noncomputable def allocSigma : Matrix (Fin 3) (Fin 3) ℝ :=
  !![49 / 100, 1 / 4, 1 / 4; 1 / 4, 29 / 100, 1 / 4; 1 / 4, 1 / 4, 26 / 100]

/-- Optimal positive integer allocation `m^*_{\mathcal{P}} = (4, 13, 13)^T` under `\mathcal{P}`
(`main1.tex:1815–1819`). -/
def allocMP : Fin 3 → ℝ := ![4, 13, 13]

/-- Optimal positive integer allocation `m^*_{\mathcal{Q}} = (10, 10, 10)^T` under `\mathcal{Q}`
(`main1.tex:1821–1825`). -/
def allocMQ : Fin 3 → ℝ := ![10, 10, 10]

theorem allocSigma_isSymm : allocSigma.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [allocSigma]

private lemma integrable_of_unitBox_null {n : ℕ} {ℙ : Measure (Fin n → ℝ)} [IsFiniteMeasure ℙ]
    (hnull : ℙ (unitBox n)ᶜ = 0) {g : (Fin n → ℝ) → ℝ} (hg : Continuous g) :
    Integrable g ℙ := by
  rw [← Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hnull)]
  exact hg.continuousOn.integrableOn_compact (isCompact_unitBox n)

/-- Under `\mathcal{P}`, the expected conditional variance in each stratum is uniquely determined
by `\mu_i - \Sigma_{ii}` and equals `(0.01, 0.21, 0.24)` (`main1.tex:1859–1862`). -/
theorem alloc_expected_cond_var {ℙ : Measure (Fin 3 → ℝ)}
    (hℙ : ℙ ∈ ambiguitySetP 3 allocMu allocSigma) :
    (∫ ξ, ξ 0 * (1 - ξ 0) ∂ℙ = 1 / 100) ∧
      (∫ ξ, ξ 1 * (1 - ξ 1) ∂ℙ = 21 / 100) ∧
      (∫ ξ, ξ 2 * (1 - ξ 2) ∂ℙ = 24 / 100) := by
  obtain ⟨hprob, hnull, hmean, hdiag, _⟩ := hℙ
  have hcomp : ∀ i : Fin 3, ∫ ξ, ξ i * (1 - ξ i) ∂ℙ = allocMu i - allocSigma i i := by
    intro i
    have hfun : (fun ξ : Fin 3 → ℝ ↦ ξ i * (1 - ξ i)) = fun ξ ↦ ξ i - ξ i * ξ i := by
      ext ξ; ring
    have h1 : Integrable (fun ξ : Fin 3 → ℝ ↦ ξ i) ℙ :=
      integrable_of_unitBox_null hnull (continuous_apply i)
    have h2 : Integrable (fun ξ : Fin 3 → ℝ ↦ ξ i * ξ i) ℙ :=
      integrable_of_unitBox_null hnull ((continuous_apply i).mul (continuous_apply i))
    rw [hfun, integral_sub h1 h2, hmean i, hdiag i]
  refine ⟨?_, ?_, ?_⟩
  · rw [hcomp 0]; norm_num [allocMu, allocSigma]
  · rw [hcomp 1]; norm_num [allocMu, allocSigma]
  · rw [hcomp 2]; norm_num [allocMu, allocSigma]

/-- The point mass `\delta_{\mu}` at `(1/2, 1/2, 1/2)` belongs to the Delage–Ye ambiguity set
`\mathcal{Q}` (`main1.tex:1870–1875`), since `\Sigma - \frac{1}{4} ee^T` is positive diagonal. -/
theorem dirac_allocMu_mem_allocQ :
    Measure.dirac allocMu ∈ delageYeAmbiguitySetQ 3 (unitBox 3) allocMu allocSigma := by
  have hμ_box : allocMu ∈ unitBox 3 := by
    rw [mem_unitBox_iff]
    intro i
    fin_cases i <;> norm_num [allocMu]
  refine ⟨inferInstance, by simp [hμ_box], fun i ↦ integral_dirac _ _, ?_⟩
  have hmat : allocSigma - (Matrix.of fun i j : Fin 3 ↦ ∫ ξ, ξ i * ξ j ∂(Measure.dirac allocMu)) =
      Matrix.diagonal ![(24 / 100 : ℝ), 4 / 100, 1 / 100] := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.of_apply, integral_dirac, Matrix.diagonal_apply]
    fin_cases i <;> fin_cases j <;> norm_num [allocSigma, allocMu]
  rw [hmat, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isSymm_diagonal _, fun v ↦ ?_⟩
  simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.diagonal_apply, Fin.sum_univ_three,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, zero_ne_one, one_ne_zero, Fin.reduceEq,
    zero_mul, add_zero, zero_add]
  nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]

/-- Nonemptiness of the Delage–Ye ambiguity set `\mathcal{Q}` for the numerical example. -/
theorem nonempty_allocQ : (delageYeAmbiguitySetQ 3 (unitBox 3) allocMu allocSigma).Nonempty :=
  ⟨Measure.dirac allocMu, dirac_allocMu_mem_allocQ⟩

private lemma allocLoss_le_max_quarter {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i) (ξ : Fin 3 → ℝ) :
    allocLoss m ξ ≤ max (1 / (4 * m 0)) (max (1 / (4 * m 1)) (1 / (4 * m 2))) := by
  rw [allocLoss_three_eq]
  have hbound : ∀ i : Fin 3, ξ i * (1 - ξ i) / m i ≤ 1 / (4 * m i) := by
    intro i
    have hq : ξ i * (1 - ξ i) ≤ 1 / 4 := by nlinarith [sq_nonneg (ξ i - 1 / 2)]
    have hmi : 0 < m i := hm i
    rw [div_le_div_iff₀ hmi (by positivity)]
    nlinarith
  exact max_le (le_trans (hbound 0) (le_max_left _ _))
    (max_le (le_trans (hbound 1) (le_trans (le_max_left _ _) (le_max_right _ _)))
      (le_trans (hbound 2) (le_trans (le_max_right _ _) (le_max_right _ _))))

private lemma allocLoss_at_allocMu (m : Fin 3 → ℝ) :
    allocLoss m allocMu = max (1 / (4 * m 0)) (max (1 / (4 * m 1)) (1 / (4 * m 2))) := by
  rw [allocLoss_three_eq]
  have h0 : allocMu 0 * (1 - allocMu 0) / m 0 = 1 / (4 * m 0) := by
    have hv : allocMu 0 = 1 / 2 := by norm_num [allocMu]
    rw [hv]; ring
  have h1 : allocMu 1 * (1 - allocMu 1) / m 1 = 1 / (4 * m 1) := by
    have hv : allocMu 1 = 1 / 2 := by norm_num [allocMu]
    rw [hv]; ring
  have h2 : allocMu 2 * (1 - allocMu 2) / m 2 = 1 / (4 * m 2) := by
    have hv : allocMu 2 = 1 / 2 := by norm_num [allocMu]
    rw [hv]; ring
  rw [h0, h1, h2]

/-- Exact worst-case objective under the Delage–Ye ambiguity set `\mathcal{Q}` for every positive
allocation `m` (`main1.tex:1877–1879`): the deterministic point mass `\delta_\mu` attains the
universal pointwise upper bound `\max_i 1 / (4 m_i)`. -/
theorem alloc_delageYe_exact {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i) :
    delageYeInnerWorstCase allocMu allocSigma (allocPiecesA m) (allocPiecesB m) 0 =
      max (1 / (4 * m 0)) (max (1 / (4 * m 1)) (1 / (4 * m 2))) := by
  set U : ℝ := max (1 / (4 * m 0)) (max (1 / (4 * m 1)) (1 / (4 * m 2)))
  have hupper : ∀ ℙ ∈ delageYeAmbiguitySetQ 3 (unitBox 3) allocMu allocSigma,
      ∫ ξ, piecewiseQuadCost (allocPiecesA m) (allocPiecesB m) 0 ξ ∂ℙ ≤ U := by
    rintro ℙ ⟨hprob, hnull, _, _⟩
    have hint := integrable_of_unitBox_null hnull
      (continuous_piecewiseQuadCost (allocPiecesA m) (allocPiecesB m) 0)
    calc ∫ ξ, piecewiseQuadCost (allocPiecesA m) (allocPiecesB m) 0 ξ ∂ℙ
        ≤ ∫ _ : Fin 3 → ℝ, U ∂ℙ :=
          integral_mono_ae hint (integrable_const U)
            (Filter.Eventually.of_forall fun ξ ↦ allocLoss_le_max_quarter hm ξ)
      _ = U := by simp
  refine le_antisymm ?_ ?_
  · refine csSup_le (nonempty_allocQ.image _) ?_
    rintro _ ⟨ℙ, hℙ, rfl⟩
    exact hupper ℙ hℙ
  · have hbdd : BddAbove ((fun ℙ : Measure (Fin 3 → ℝ) ↦
        ∫ ξ, piecewiseQuadCost (allocPiecesA m) (allocPiecesB m) 0 ξ ∂ℙ) ''
        delageYeAmbiguitySetQ 3 (unitBox 3) allocMu allocSigma) :=
      ⟨U, by rintro _ ⟨ℙ, hℙ, rfl⟩; exact hupper ℙ hℙ⟩
    have hdirac : ∫ ξ, piecewiseQuadCost (allocPiecesA m) (allocPiecesB m) 0 ξ
        ∂(Measure.dirac allocMu) = U := by
      rw [integral_dirac]
      exact allocLoss_at_allocMu m
    rw [← hdirac]
    exact le_csSup hbdd ⟨Measure.dirac allocMu, dirac_allocMu_mem_allocQ, rfl⟩

/-- Table `\ref{tab:ber}`, row `\mathcal{Q}`, column `m^*_{\mathcal{P}}`: worst-case objective
equals `1 / 16 = 0.0625`. -/
theorem alloc_delageYe_at_mP :
    delageYeInnerWorstCase allocMu allocSigma (allocPiecesA allocMP) (allocPiecesB allocMP) 0 =
      1 / 16 := by
  rw [alloc_delageYe_exact (fun i ↦ by fin_cases i <;> norm_num [allocMP])]
  norm_num [allocMP]

/-- Table `\ref{tab:ber}`, row `\mathcal{Q}`, column `m^*_{\mathcal{Q}}`: worst-case objective
equals `1 / 40 = 0.0250`. -/
theorem alloc_delageYe_at_mQ :
    delageYeInnerWorstCase allocMu allocSigma (allocPiecesA allocMQ) (allocPiecesB allocMQ) 0 =
      1 / 40 := by
  rw [alloc_delageYe_exact (fun i ↦ by fin_cases i <;> norm_num [allocMQ])]
  norm_num [allocMQ]

/-- Optimality of the equal allocation `m^*_{\mathcal{Q}} = (10, 10, 10)` under `\mathcal{Q}`
over all positive real allocations with total budget `m_1 + m_2 + m_3 ≤ 30`
(`main1.tex:1875–1879`). -/
theorem alloc_delageYe_mQ_optimal {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i)
    (hB : m 0 + m 1 + m 2 ≤ 30) :
    1 / 40 ≤ delageYeInnerWorstCase allocMu allocSigma (allocPiecesA m) (allocPiecesB m) 0 := by
  rw [alloc_delageYe_exact hm]
  have hcase : m 0 ≤ 10 ∨ m 1 ≤ 10 ∨ m 2 ≤ 10 := by
    by_contra h
    push Not at h
    linarith
  rcases hcase with h0 | h1 | h2
  · refine le_trans ?_ (le_max_left _ _)
    rw [div_le_div_iff₀ (by norm_num) (by linarith [hm 0])]
    linarith
  · refine le_trans ?_ (le_trans (le_max_left _ _) (le_max_right _ _))
    rw [div_le_div_iff₀ (by norm_num) (by linarith [hm 1])]
    linarith
  · refine le_trans ?_ (le_trans (le_max_right _ _) (le_max_right _ _))
    rw [div_le_div_iff₀ (by norm_num) (by linarith [hm 2])]
    linarith

end ThreeStratumExample

section AmbiguitySetPAnalysis

/-- Support points of the explicit 6-point worst-case probability distribution in `\mathcal{P}`
for the three-stratum numerical example (`Table \ref{tab:ber}`). -/
noncomputable def allocWitnessPt : Fin 6 → Fin 3 → ℝ :=
  ![![0, 1 / 2, 1 / 2],
    ![1 / 2, 0, 0],
    ![1 / 2, 1 / 2, 1],
    ![1, 0, 1 / 2],
    ![1, 1 / 2, 1 / 2],
    ![1, 1, 1 / 2]]

/-- Probability weights of the explicit 6-point worst-case distribution in `\mathcal{P}`:
`(24, 1, 1, 3, 17, 4) / 50`. -/
noncomputable def allocWitnessWt : Fin 6 → ℝ :=
  ![24 / 50, 1 / 50, 1 / 50, 3 / 50, 17 / 50, 4 / 50]

/-- Explicit 6-point Borel probability measure on `[0, 1]^3` belonging to `\mathcal{P}` that
simultaneously attains the worst-case values `109 / 5200` at `m^*_{\mathcal{P}} = (4, 13, 13)`
and `1 / 40` at `m^*_{\mathcal{Q}} = (10, 10, 10)`. -/
noncomputable def allocWitnessMeasure : Measure (Fin 3 → ℝ) :=
  ∑ j : Fin 6, ENNReal.ofReal (allocWitnessWt j) • Measure.dirac (allocWitnessPt j)

private lemma allocWitnessWt_nonneg (j : Fin 6) : 0 ≤ allocWitnessWt j := by
  fin_cases j <;> norm_num [allocWitnessWt]

private lemma allocWitnessPt_mem_unitBox (j : Fin 6) : allocWitnessPt j ∈ unitBox 3 := by
  rw [mem_unitBox_iff]
  intro i
  fin_cases j <;> fin_cases i <;> norm_num [allocWitnessPt]

private lemma integral_allocWitnessMeasure (g : (Fin 3 → ℝ) → ℝ) :
    ∫ ξ, g ξ ∂allocWitnessMeasure = ∑ j : Fin 6, allocWitnessWt j * g (allocWitnessPt j) := by
  have h_ind : ∀ s : Finset (Fin 6),
      Integrable g (∑ j ∈ s, ENNReal.ofReal (allocWitnessWt j) • Measure.dirac (allocWitnessPt j)) ∧
        ∫ ξ, g ξ ∂(∑ j ∈ s, ENNReal.ofReal (allocWitnessWt j) • Measure.dirac (allocWitnessPt j)) =
          ∑ j ∈ s, allocWitnessWt j * g (allocWitnessPt j) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      have ha_int : Integrable g
          (ENNReal.ofReal (allocWitnessWt a) • Measure.dirac (allocWitnessPt a)) :=
        Integrable.smul_measure (integrable_dirac (by simp)) ENNReal.ofReal_ne_top
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      refine ⟨ha_int.add_measure ih.1, ?_⟩
      rw [integral_add_measure ha_int ih.1, integral_smul_measure, integral_dirac,
        ENNReal.toReal_ofReal (allocWitnessWt_nonneg a), smul_eq_mul, ih.2]
  exact (h_ind Finset.univ).2

/-- The explicit 6-point distribution `allocWitnessMeasure` belongs to the ambiguity set
`\mathcal{P}` for `(allocMu, allocSigma)`. -/
theorem allocWitnessMeasure_mem_P :
    allocWitnessMeasure ∈ ambiguitySetP 3 allocMu allocSigma := by
  have hbox_meas : MeasurableSet (unitBox 3) := (isCompact_unitBox 3).isClosed.measurableSet
  have hprob : IsProbabilityMeasure allocWitnessMeasure := ⟨by
    have hsum : (∑ j : Fin 6, allocWitnessWt j) = 1 := by
      simp only [Fin.sum_univ_six, allocWitnessWt]
      norm_num
    simp [allocWitnessMeasure, ← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ allocWitnessWt_nonneg j,
      hsum]⟩
  have hnull : allocWitnessMeasure (unitBox 3)ᶜ = 0 := by
    have hdir : ∀ j : Fin 6, Measure.dirac (allocWitnessPt j) (unitBox 3)ᶜ = 0 := fun j ↦ by
      rw [Measure.dirac_apply' (allocWitnessPt j) hbox_meas.compl]
      simp [allocWitnessPt_mem_unitBox j]
    simp [allocWitnessMeasure, hdir]
  refine ⟨hprob, hnull, fun i ↦ ?_, fun i ↦ ?_, fun i j ↦ ?_⟩
  · rw [integral_allocWitnessMeasure, Fin.sum_univ_six]
    fin_cases i <;> norm_num [allocWitnessWt, allocWitnessPt, allocMu]
  · rw [integral_allocWitnessMeasure, Fin.sum_univ_six]
    fin_cases i <;> norm_num [allocWitnessWt, allocWitnessPt, allocSigma]
  · rw [integral_allocWitnessMeasure, Fin.sum_univ_six]
    fin_cases i <;> fin_cases j <;> norm_num [allocWitnessWt, allocWitnessPt, allocSigma]

/-- Nonemptiness of the ambiguity set `\mathcal{P}` for the numerical example. -/
theorem nonempty_allocP : (ambiguitySetP 3 allocMu allocSigma).Nonempty :=
  ⟨allocWitnessMeasure, allocWitnessMeasure_mem_P⟩

/-- Pointwise quadratic upper bound certifying the exact worst-case objective at
`m^*_{\mathcal{P}} = (4, 13, 13)`: for every `\xi \in [0, 1]^3`,
`\max_k \xi_k (1 - \xi_k) / m^*_{\mathcal{P}, k} \le 1/52 + (9/52) \xi_0 (1 - \xi_0)`. -/
theorem allocLoss_mP_le_linear {ξ : Fin 3 → ℝ} (hξ : ξ ∈ unitBox 3) :
    allocLoss allocMP ξ ≤ 1 / 52 + (9 / 52) * (ξ 0 * (1 - ξ 0)) := by
  have h0 := mem_unitBox_iff.mp hξ 0
  have hq0 : 0 ≤ ξ 0 * (1 - ξ 0) := mul_nonneg h0.1 (by linarith)
  have hq0_ub : ξ 0 * (1 - ξ 0) ≤ 1 / 4 := by nlinarith [sq_nonneg (ξ 0 - 1 / 2)]
  have hq1_ub : ξ 1 * (1 - ξ 1) ≤ 1 / 4 := by nlinarith [sq_nonneg (ξ 1 - 1 / 2)]
  have hq2_ub : ξ 2 * (1 - ξ 2) ≤ 1 / 4 := by nlinarith [sq_nonneg (ξ 2 - 1 / 2)]
  have hm0 : allocMP 0 = 4 := by norm_num [allocMP]
  have hm1 : allocMP 1 = 13 := by norm_num [allocMP]
  have hm2 : allocMP 2 = 13 := by norm_num [allocMP]
  rw [allocLoss_three_eq, hm0, hm1, hm2]
  refine max_le (by linarith) (max_le (by linarith) (by linarith))

/-- The 6-point witness distribution achieves expected loss `109 / 5200` at `m^*_{\mathcal{P}}`. -/
theorem integral_allocLoss_mP_witness :
    ∫ ξ, allocLoss allocMP ξ ∂allocWitnessMeasure = 109 / 5200 := by
  rw [integral_allocWitnessMeasure, Fin.sum_univ_six]
  simp only [allocLoss_three_eq]
  norm_num [allocWitnessWt, allocWitnessPt, allocMP]

/-- Table `\ref{tab:ber}`, row `\mathcal{P}`, column `m^*_{\mathcal{P}}`: exact worst-case
expected maximum conditional variance equals `109 / 5200 ≈ 0.0209615` (reported as `0.0210`). -/
theorem alloc_P_at_mP :
    droInnerWorstCase allocMu allocSigma (allocPiecesA allocMP) (allocPiecesB allocMP) 0 =
      109 / 5200 := by
  have hupper : ∀ ℙ ∈ ambiguitySetP 3 allocMu allocSigma,
      ∫ ξ, piecewiseQuadCost (allocPiecesA allocMP) (allocPiecesB allocMP) 0 ξ ∂ℙ ≤ 109 / 5200 := by
    intro ℙ hℙ
    have hprob : IsProbabilityMeasure ℙ := hℙ.1
    have hnull : ℙ (unitBox 3)ᶜ = 0 := hℙ.2.1
    have hint1 := integrable_of_unitBox_null hnull
      (continuous_piecewiseQuadCost (allocPiecesA allocMP) (allocPiecesB allocMP) 0)
    have hint_v : Integrable (fun ξ : Fin 3 → ℝ ↦ ξ 0 * (1 - ξ 0)) ℙ :=
      integrable_of_unitBox_null hnull
        ((continuous_apply 0).mul (continuous_const.sub (continuous_apply 0)))
    have hint2 : Integrable (fun ξ : Fin 3 → ℝ ↦ (1 / 52 : ℝ) + (9 / 52) * (ξ 0 * (1 - ξ 0))) ℙ :=
      (integrable_const _).add (hint_v.const_mul _)
    have hae : ∀ᵐ ξ ∂ℙ,
        piecewiseQuadCost (allocPiecesA allocMP) (allocPiecesB allocMP) 0 ξ ≤
          (1 / 52 : ℝ) + (9 / 52) * (ξ 0 * (1 - ξ 0)) := by
      filter_upwards [ae_iff.mpr hnull] with ξ hξ
      exact allocLoss_mP_le_linear hξ
    have hle := integral_mono_ae hint1 hint2 hae
    rw [integral_add (integrable_const _) (hint_v.const_mul _), integral_const, probReal_univ,
      one_smul, integral_const_mul, (alloc_expected_cond_var hℙ).1] at hle
    linarith
  refine le_antisymm ?_ ?_
  · refine csSup_le (nonempty_allocP.image _) ?_
    rintro _ ⟨ℙ, hℙ, rfl⟩
    exact hupper ℙ hℙ
  · have hbdd : BddAbove ((fun ℙ : Measure (Fin 3 → ℝ) ↦
        ∫ ξ, piecewiseQuadCost (allocPiecesA allocMP) (allocPiecesB allocMP) 0 ξ ∂ℙ) ''
        ambiguitySetP 3 allocMu allocSigma) :=
      ⟨109 / 5200, by rintro _ ⟨ℙ, hℙ, rfl⟩; exact hupper ℙ hℙ⟩
    have hw : ∫ ξ, piecewiseQuadCost (allocPiecesA allocMP) (allocPiecesB allocMP) 0 ξ
        ∂allocWitnessMeasure = 109 / 5200 := integral_allocLoss_mP_witness
    rw [← hw]
    exact le_csSup hbdd ⟨allocWitnessMeasure, allocWitnessMeasure_mem_P, rfl⟩

/-- Exact inner SDP value at `m^*_{\mathcal{P}}` equals `109 / 5200`. -/
theorem alloc_P_sdpOptVal_at_mP :
    droInnerSDPOptVal 3 3 allocMu allocSigma (allocPiecesA allocMP) (allocPiecesB allocMP) 0 =
      109 / 5200 := by
  rw [← allocDRO_eq_sdpOptVal_of_le_three (by norm_num) le_rfl allocMu allocSigma_isSymm
    nonempty_allocP allocMP, alloc_P_at_mP]

/-- The 6-point witness distribution also achieves expected loss `1 / 40` at `m^*_{\mathcal{Q}}`,
since every support point has at least one coordinate equal to `1 / 2`. -/
theorem integral_allocLoss_mQ_witness :
    ∫ ξ, allocLoss allocMQ ξ ∂allocWitnessMeasure = 1 / 40 := by
  rw [integral_allocWitnessMeasure, Fin.sum_univ_six]
  simp only [allocLoss_three_eq]
  norm_num [allocWitnessWt, allocWitnessPt, allocMQ]

/-- Table `\ref{tab:ber}`, row `\mathcal{P}`, column `m^*_{\mathcal{Q}}`: exact worst-case
expected maximum conditional variance equals `1 / 40 = 0.0250`, agreeing with `\mathcal{Q}`
(`main1.tex:1883–1890`). -/
theorem alloc_P_at_mQ :
    droInnerWorstCase allocMu allocSigma (allocPiecesA allocMQ) (allocPiecesB allocMQ) 0 =
      1 / 40 := by
  have hmQ : ∀ i : Fin 3, 0 < allocMQ i := fun i ↦ by fin_cases i <;> norm_num [allocMQ]
  have hupper : ∀ ℙ ∈ ambiguitySetP 3 allocMu allocSigma,
      ∫ ξ, piecewiseQuadCost (allocPiecesA allocMQ) (allocPiecesB allocMQ) 0 ξ ∂ℙ ≤ 1 / 40 := by
    rintro ℙ ⟨hprob, hnull, _, _, _⟩
    have hint := integrable_of_unitBox_null hnull
      (continuous_piecewiseQuadCost (allocPiecesA allocMQ) (allocPiecesB allocMQ) 0)
    have hpt : ∀ ξ : Fin 3 → ℝ,
        piecewiseQuadCost (allocPiecesA allocMQ) (allocPiecesB allocMQ) 0 ξ ≤ 1 / 40 := by
      intro ξ
      have hle := allocLoss_le_max_quarter hmQ ξ
      have heq : max (1 / (4 * allocMQ 0))
          (max (1 / (4 * allocMQ 1)) (1 / (4 * allocMQ 2))) = 1 / 40 := by
        norm_num [allocMQ]
      rwa [heq] at hle
    calc ∫ ξ, piecewiseQuadCost (allocPiecesA allocMQ) (allocPiecesB allocMQ) 0 ξ ∂ℙ
        ≤ ∫ _ : Fin 3 → ℝ, (1 / 40 : ℝ) ∂ℙ :=
          integral_mono_ae hint (integrable_const _) (Filter.Eventually.of_forall hpt)
      _ = 1 / 40 := by simp
  refine le_antisymm ?_ ?_
  · refine csSup_le (nonempty_allocP.image _) ?_
    rintro _ ⟨ℙ, hℙ, rfl⟩
    exact hupper ℙ hℙ
  · have hbdd : BddAbove ((fun ℙ : Measure (Fin 3 → ℝ) ↦
        ∫ ξ, piecewiseQuadCost (allocPiecesA allocMQ) (allocPiecesB allocMQ) 0 ξ ∂ℙ) ''
        ambiguitySetP 3 allocMu allocSigma) :=
      ⟨1 / 40, by rintro _ ⟨ℙ, hℙ, rfl⟩; exact hupper ℙ hℙ⟩
    have hw : ∫ ξ, piecewiseQuadCost (allocPiecesA allocMQ) (allocPiecesB allocMQ) 0 ξ
        ∂allocWitnessMeasure = 1 / 40 := integral_allocLoss_mQ_witness
    rw [← hw]
    exact le_csSup hbdd ⟨allocWitnessMeasure, allocWitnessMeasure_mem_P, rfl⟩

/-- Exact inner SDP value at `m^*_{\mathcal{Q}}` equals `1 / 40`. -/
theorem alloc_P_sdpOptVal_at_mQ :
    droInnerSDPOptVal 3 3 allocMu allocSigma (allocPiecesA allocMQ) (allocPiecesB allocMQ) 0 =
      1 / 40 := by
  rw [← allocDRO_eq_sdpOptVal_of_le_three (by norm_num) le_rfl allocMu allocSigma_isSymm
    nonempty_allocP allocMQ, alloc_P_at_mQ]

private lemma bddAbove_allocP {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i) :
    BddAbove ((fun ℙ : Measure (Fin 3 → ℝ) ↦
      ∫ ξ, piecewiseQuadCost (allocPiecesA m) (allocPiecesB m) 0 ξ ∂ℙ) ''
      ambiguitySetP 3 allocMu allocSigma) := by
  set U : ℝ := max (1 / (4 * m 0)) (max (1 / (4 * m 1)) (1 / (4 * m 2)))
  refine ⟨U, ?_⟩
  rintro _ ⟨ℙ, ⟨hprob, hnull, _, _, _⟩, rfl⟩
  have hint := integrable_of_unitBox_null hnull
    (continuous_piecewiseQuadCost (allocPiecesA m) (allocPiecesB m) 0)
  calc ∫ ξ, piecewiseQuadCost (allocPiecesA m) (allocPiecesB m) 0 ξ ∂ℙ
      ≤ ∫ _ : Fin 3 → ℝ, U ∂ℙ :=
        integral_mono_ae hint (integrable_const U)
          (Filter.Eventually.of_forall fun ξ ↦ allocLoss_le_max_quarter hm ξ)
    _ = U := by simp

private lemma droInnerWorstCase_alloc_ge_stratum {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i) :
    (21 / 100 / m 1 ≤
      droInnerWorstCase allocMu allocSigma (allocPiecesA m) (allocPiecesB m) 0) ∧
    (24 / 100 / m 2 ≤
      droInnerWorstCase allocMu allocSigma (allocPiecesA m) (allocPiecesB m) 0) := by
  have hmem := allocWitnessMeasure_mem_P
  have hprob : IsProbabilityMeasure allocWitnessMeasure := hmem.1
  have hnull : allocWitnessMeasure (unitBox 3)ᶜ = 0 := hmem.2.1
  have hint_loss := integrable_of_unitBox_null hnull
    (continuous_piecewiseQuadCost (allocPiecesA m) (allocPiecesB m) 0)
  have h_stratum : ∀ k : Fin 3,
      (∫ ξ, ξ k * (1 - ξ k) ∂allocWitnessMeasure) / m k ≤
        droInnerWorstCase allocMu allocSigma (allocPiecesA m) (allocPiecesB m) 0 := by
    intro k
    have hint_k : Integrable (fun ξ : Fin 3 → ℝ ↦ ξ k * (1 - ξ k) / m k) allocWitnessMeasure :=
      integrable_of_unitBox_null hnull
        (((continuous_apply k).mul (continuous_const.sub (continuous_apply k))).div_const _)
    have hle1 : ∫ ξ, ξ k * (1 - ξ k) / m k ∂allocWitnessMeasure ≤
        ∫ ξ, piecewiseQuadCost (allocPiecesA m) (allocPiecesB m) 0 ξ ∂allocWitnessMeasure := by
      refine integral_mono_ae hint_k hint_loss (Filter.Eventually.of_forall fun ξ ↦ ?_)
      dsimp only
      rw [← quadFun_allocPieces m k ξ]
      exact quadFun_le_piecewiseQuadCost (allocPiecesA m) (allocPiecesB m) 0 k ξ
    rw [integral_div] at hle1
    exact le_trans hle1 (le_csSup (bddAbove_allocP hm) ⟨allocWitnessMeasure, hmem, rfl⟩)
  have hv := alloc_expected_cond_var hmem
  exact ⟨by rw [← hv.2.1]; exact h_stratum 1, by rw [← hv.2.2]; exact h_stratum 2⟩

private lemma droInnerWorstCase_alloc_ge_witness_formula {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i) :
    (41 / 200) * max (1 / m 1) (1 / m 2) + (7 / 200) * (1 / m 2) + (1 / 100) * (1 / m 0) ≤
      droInnerWorstCase allocMu allocSigma (allocPiecesA m) (allocPiecesB m) 0 := by
  have hmem := allocWitnessMeasure_mem_P
  have hsup : ∫ ξ, allocLoss m ξ ∂allocWitnessMeasure ≤
      droInnerWorstCase allocMu allocSigma (allocPiecesA m) (allocPiecesB m) 0 :=
    le_csSup (bddAbove_allocP hm) ⟨allocWitnessMeasure, hmem, rfl⟩
  have hpt0 : allocLoss m (allocWitnessPt 0) = max 0 (max (1 / (4 * m 1)) (1 / (4 * m 2))) := by
    rw [allocLoss_three_eq]
    have h0 : allocWitnessPt 0 0 = 0 := by norm_num [allocWitnessPt]
    have h1 : allocWitnessPt 0 1 = 1 / 2 := by norm_num [allocWitnessPt]
    have h2 : allocWitnessPt 0 2 = 1 / 2 := by norm_num [allocWitnessPt]
    rw [h0, h1, h2]; ring_nf
  have hpt1 : allocLoss m (allocWitnessPt 1) = max (1 / (4 * m 0)) (max 0 0) := by
    rw [allocLoss_three_eq]
    have h0 : allocWitnessPt 1 0 = 1 / 2 := by norm_num [allocWitnessPt]
    have h1 : allocWitnessPt 1 1 = 0 := by norm_num [allocWitnessPt]
    have h2 : allocWitnessPt 1 2 = 0 := by norm_num [allocWitnessPt]
    rw [h0, h1, h2]; ring_nf
  have hpt2 : allocLoss m (allocWitnessPt 2) = max (1 / (4 * m 0)) (max (1 / (4 * m 1)) 0) := by
    rw [allocLoss_three_eq]
    have h0 : allocWitnessPt 2 0 = 1 / 2 := by norm_num [allocWitnessPt]
    have h1 : allocWitnessPt 2 1 = 1 / 2 := by norm_num [allocWitnessPt]
    have h2 : allocWitnessPt 2 2 = 1 := by norm_num [allocWitnessPt]
    rw [h0, h1, h2]; ring_nf
  have hpt3 : allocLoss m (allocWitnessPt 3) = max 0 (max 0 (1 / (4 * m 2))) := by
    rw [allocLoss_three_eq]
    have h0 : allocWitnessPt 3 0 = 1 := by norm_num [allocWitnessPt]
    have h1 : allocWitnessPt 3 1 = 0 := by norm_num [allocWitnessPt]
    have h2 : allocWitnessPt 3 2 = 1 / 2 := by norm_num [allocWitnessPt]
    rw [h0, h1, h2]; ring_nf
  have hpt4 : allocLoss m (allocWitnessPt 4) = max 0 (max (1 / (4 * m 1)) (1 / (4 * m 2))) := by
    rw [allocLoss_three_eq]
    have h0 : allocWitnessPt 4 0 = 1 := by norm_num [allocWitnessPt]
    have h1 : allocWitnessPt 4 1 = 1 / 2 := by norm_num [allocWitnessPt]
    have h2 : allocWitnessPt 4 2 = 1 / 2 := by norm_num [allocWitnessPt]
    rw [h0, h1, h2]; ring_nf
  have hpt5 : allocLoss m (allocWitnessPt 5) = max 0 (max 0 (1 / (4 * m 2))) := by
    rw [allocLoss_three_eq]
    have h0 : allocWitnessPt 5 0 = 1 := by norm_num [allocWitnessPt]
    have h1 : allocWitnessPt 5 1 = 1 := by norm_num [allocWitnessPt]
    have h2 : allocWitnessPt 5 2 = 1 / 2 := by norm_num [allocWitnessPt]
    rw [h0, h1, h2]; ring_nf
  have heval : ∫ ξ, allocLoss m ξ ∂allocWitnessMeasure =
      (24 / 50) * max 0 (max (1 / (4 * m 1)) (1 / (4 * m 2))) +
      (1 / 50) * max (1 / (4 * m 0)) (max 0 0) +
      (1 / 50) * max (1 / (4 * m 0)) (max (1 / (4 * m 1)) 0) +
      (3 / 50) * max 0 (max 0 (1 / (4 * m 2))) +
      (17 / 50) * max 0 (max (1 / (4 * m 1)) (1 / (4 * m 2))) +
      (4 / 50) * max 0 (max 0 (1 / (4 * m 2))) := by
    rw [integral_allocWitnessMeasure, Fin.sum_univ_six, hpt0, hpt1, hpt2, hpt3, hpt4, hpt5]
    have hw0 : allocWitnessWt 0 = 24 / 50 := by norm_num [allocWitnessWt]
    have hw1 : allocWitnessWt 1 = 1 / 50 := by norm_num [allocWitnessWt]
    have hw2 : allocWitnessWt 2 = 1 / 50 := by norm_num [allocWitnessWt]
    have hw3 : allocWitnessWt 3 = 3 / 50 := by norm_num [allocWitnessWt]
    have hw4 : allocWitnessWt 4 = 17 / 50 := by norm_num [allocWitnessWt]
    have hw5 : allocWitnessWt 5 = 4 / 50 := by norm_num [allocWitnessWt]
    rw [hw0, hw1, hw2, hw3, hw4, hw5]
  have hlb0 : (1 / 4) * max (1 / m 1) (1 / m 2) ≤ max 0 (max (1 / (4 * m 1)) (1 / (4 * m 2))) := by
    refine le_trans ?_ (le_max_right _ _)
    rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    exact max_le_max (by ring_nf; exact le_rfl) (by ring_nf; exact le_rfl)
  have hlb1 : 1 / (4 * m 0) ≤ max (1 / (4 * m 0)) (max 0 0) := le_max_left _ _
  have hlb2 : 1 / (4 * m 0) ≤ max (1 / (4 * m 0)) (max (1 / (4 * m 1)) 0) := le_max_left _ _
  have hlb3 : 1 / (4 * m 2) ≤ max 0 (max 0 (1 / (4 * m 2))) :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have hcomb : (41 / 200) * max (1 / m 1) (1 / m 2) + (7 / 200) * (1 / m 2) +
      (1 / 100) * (1 / m 0) ≤ ∫ ξ, allocLoss m ξ ∂allocWitnessMeasure := by
    rw [heval]
    have h0eq : (1 / 100 : ℝ) * (1 / m 0) = (2 / 50) * (1 / (4 * m 0)) := by ring
    have h2eq : (7 / 200 : ℝ) * (1 / m 2) = (7 / 50) * (1 / (4 * m 2)) := by ring
    linarith
  exact le_trans hcomb hsup

private lemma nat_alloc_pos_real {m : Fin 3 → ℕ} (hm : ∀ i, 1 ≤ m i) :
    ∀ i : Fin 3, (0 : ℝ) < (m i : ℝ) := fun i ↦ by
  exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one (hm i))

private lemma inv_nat_ge_of_le {k b : ℕ} (hk : 1 ≤ k) (hkb : k ≤ b) :
    (1 / (b : ℝ) : ℝ) ≤ 1 / (k : ℝ) :=
  one_div_le_one_div_of_le (by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
    (by exact_mod_cast hkb)

/-- Strict optimality of `m^*_{\mathcal{P}} = (4, 13, 13)` among all positive integer allocations
with `m_1 + m_2 + m_3 ≤ 30` (`main1.tex:1812–1826`, `Table \ref{tab:ber}`): every distinct
feasible integer allocation has strictly larger worst-case expected maximum conditional variance
under `\mathcal{P}`. -/
theorem alloc_P_mP_unique_optimal {m : Fin 3 → ℕ} (hm : ∀ i, 1 ≤ m i)
    (hB : m 0 + m 1 + m 2 ≤ 30) (hne : m ≠ ![4, 13, 13]) :
    (109 / 5200 : ℝ) <
      droInnerWorstCase allocMu allocSigma
        (allocPiecesA (fun i ↦ (m i : ℝ))) (allocPiecesB (fun i ↦ (m i : ℝ))) 0 := by
  have hmr : ∀ i, (0 : ℝ) < (m i : ℝ) := nat_alloc_pos_real hm
  have hstr := droInnerWorstCase_alloc_ge_stratum hmr
  have hwit := droInnerWorstCase_alloc_ge_witness_formula hmr
  by_cases hm1 : m 1 ≤ 10
  · have hle : (m 1 : ℝ) ≤ 10 := by exact_mod_cast hm1
    have h1 : (21 / 1000 : ℝ) ≤ 21 / 100 / (m 1 : ℝ) := by
      rw [div_div, div_le_div_iff₀ (by norm_num) (by linarith [hmr 1])]
      linarith
    linarith [hstr.1]
  by_cases hm2 : m 2 ≤ 11
  · have hle : (m 2 : ℝ) ≤ 11 := by exact_mod_cast hm2
    have h2 : (24 / 1100 : ℝ) ≤ 24 / 100 / (m 2 : ℝ) := by
      rw [div_div, div_le_div_iff₀ (by norm_num) (by linarith [hmr 2])]
      linarith
    linarith [hstr.2]
  have hm0_ge : 1 ≤ m 0 := hm 0
  have hm1_ge : 11 ≤ m 1 := by omega
  have hm2_ge : 12 ≤ m 2 := by omega
  by_cases h21 : m 2 ≤ m 1
  · have hm2_le : m 2 ≤ 14 := by omega
    have hmax : (1 / (m 2 : ℝ) : ℝ) ≤ max (1 / (m 1 : ℝ)) (1 / (m 2 : ℝ)) := le_max_right _ _
    have hsimp : (6 / 25 : ℝ) * (1 / (m 2 : ℝ)) + (1 / 100) * (1 / (m 0 : ℝ)) ≤
        droInnerWorstCase allocMu allocSigma
          (allocPiecesA (fun i ↦ (m i : ℝ))) (allocPiecesB (fun i ↦ (m i : ℝ))) 0 := by
      linarith
    interval_cases h2 : m 2
    · have hinv0 := inv_nat_ge_of_le (hm 0) (show m 0 ≤ 6 by omega)
      norm_num at hsimp hinv0; linarith
    · have hm0_lt : m 0 ≤ 3 := by
        by_contra h
        have h0_eq : m 0 = 4 := by omega
        have h1_eq : m 1 = 13 := by omega
        apply hne; ext i; fin_cases i <;> simp [h0_eq, h1_eq, h2]
      have hinv0 := inv_nat_ge_of_le (hm 0) hm0_lt
      norm_num at hsimp hinv0; linarith
    · have hinv0 := inv_nat_ge_of_le (hm 0) (show m 0 ≤ 2 by omega)
      norm_num at hsimp hinv0; linarith
  · have hm1_lt : m 1 < m 2 := by omega
    have hm1_le : m 1 ≤ 14 := by omega
    have hmax : (1 / (m 1 : ℝ) : ℝ) ≤ max (1 / (m 1 : ℝ)) (1 / (m 2 : ℝ)) := le_max_left _ _
    have hsimp : (41 / 200 : ℝ) * (1 / (m 1 : ℝ)) + (7 / 200) * (1 / (m 2 : ℝ)) +
        (1 / 100) * (1 / (m 0 : ℝ)) ≤
        droInnerWorstCase allocMu allocSigma
          (allocPiecesA (fun i ↦ (m i : ℝ))) (allocPiecesB (fun i ↦ (m i : ℝ))) 0 := by
      linarith
    interval_cases h1 : m 1
    · have hinv2 := inv_nat_ge_of_le (hm 2) (show m 2 ≤ 18 by omega)
      have hinv0 := inv_nat_ge_of_le (hm 0) (show m 0 ≤ 7 by omega)
      norm_num at hsimp hinv2 hinv0; linarith
    · have hinv2 := inv_nat_ge_of_le (hm 2) (show m 2 ≤ 17 by omega)
      have hinv0 := inv_nat_ge_of_le (hm 0) (show m 0 ≤ 5 by omega)
      norm_num at hsimp hinv2 hinv0; linarith
    · have hinv2 := inv_nat_ge_of_le (hm 2) (show m 2 ≤ 16 by omega)
      have hinv0 := inv_nat_ge_of_le (hm 0) (show m 0 ≤ 3 by omega)
      norm_num at hsimp hinv2 hinv0; linarith
    · have hinv2 := inv_nat_ge_of_le (hm 2) (show m 2 ≤ 15 by omega)
      have hinv0 := inv_nat_ge_of_le (hm 0) (show m 0 ≤ 1 by omega)
      norm_num at hsimp hinv2 hinv0; linarith

/-- Optimality of `m^*_{\mathcal{P}} = (4, 13, 13)` over all positive integer allocations with
`m_1 + m_2 + m_3 ≤ 30` (`main1.tex:1812–1826`, `Table \ref{tab:ber}`). -/
theorem alloc_P_mP_optimal {m : Fin 3 → ℕ} (hm : ∀ i, 1 ≤ m i) (hB : m 0 + m 1 + m 2 ≤ 30) :
    (109 / 5200 : ℝ) ≤
      droInnerWorstCase allocMu allocSigma
        (allocPiecesA (fun i ↦ (m i : ℝ))) (allocPiecesB (fun i ↦ (m i : ℝ))) 0 := by
  by_cases h : m = ![4, 13, 13]
  · subst h
    have hcast : (fun i : Fin 3 ↦ ((![4, 13, 13] : Fin 3 → ℕ) i : ℝ)) = allocMP := by
      ext i
      fin_cases i <;> norm_num [allocMP]
    rw [hcast, alloc_P_at_mP]
  · exact (alloc_P_mP_unique_optimal hm hB h).le

end AmbiguitySetPAnalysis

end Papers.arxiv_2504_03996
