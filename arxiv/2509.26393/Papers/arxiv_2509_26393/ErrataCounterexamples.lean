module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Skorski, Francisco-Javier Soto, Onur
   Günlü, "Exact Bias of Linear TRNG Correctors -- Spectral Approach", arXiv:2509.26393 (v2),
   https://arxiv.org/abs/2509.26393. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_26393.RandomCodes

import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Concrete Boundary and Edge-Case Witnesses

This module provides explicit, self-contained Lean witnesses on genuine carriers illustrating
boundary conditions for the $\ell_2$ extraction formulas in Section 4.3 of `arXiv:2509.26393v2`
(`ISITmain.tex`) and the supporting random-code ensemble formulas in `RandomCodes.lean`:

1. **Necessity of `rank(G) = k` in Section 4.3 (Theorem 4, Corollary 3)**:
   `erratum1_l2_distance_counterexample` and `erratum1_l2_iid_counterexample` construct a
   $2 \times 2$ binary matrix `erratum1Matrix` with nonzero rows and $\mathrm{rank}(G) = 1 < 2$
   under uniform independent coins ($p_i = 1/2$, $\delta_i = 0$), showing that
   $\|\mathbf{P}_Y - \mathbf{P}_{U_2}\|_2^2 = 1/4$ and
   $\|\mathbf{P}_Y - \mathbf{P}_{U_2}\|_2 = 1/2$ (due to the $2^{-\mathrm{rank}(G)} - 2^{-k}$
   offset in `l2_distance`), whereas the full-rank formulas without the offset evaluate to $0$.
   In `ISITmain.tex` (v2), Theorem 4 and Corollary 3 explicitly assume `rank(G) = k`.
2. **$G$-model vs. $H$-model expected squared $\ell_2$ distance (`RandomCodes.lean`)**:
   `erratum2_gModel_expected_l2_counterexample` and `erratum2_gModel_expected_l2_gap_tendsto`
   show that for $k = 1$, $n \ge 2$, and deterministic input $q = 0$ ($\delta = 1$), the
   $G$-model expected squared $\ell_2$ distance is $1/2$ whereas $2^{-n}((1 + \delta^2)^n - 1) =
   1 - 2^{-n}$, leaving a gap $\frac{1}{2} - 2^{-n} \ge \frac{1}{4}$ converging to $1/2$ as
   $n \to \infty$.
3. **Chebyshev critical rate threshold (`RandomCodes.lean`)**:
   `erratum3_chebyshev_threshold_counterexample` proves that at $\delta = 1/2$, $\varepsilon = 1$,
   and $n(m) = 3m, k(m) = m$ ($m \ge 1$), the rate $k / n = 1/3$ lies below
   $1 - \log_2((1 + \delta^2)^2 / (1 + \delta^4))$ for all $m \ge 1$, and
   `chebyshevRelBound (3 * m) m (1 / 2) 1` diverges to $+\infty$ (exceeding $1$ at $m = 6$).

## Main declarations

* `Papers.«arxiv-2509.26393».erratum1Matrix`,
  `Papers.«arxiv-2509.26393».erratum1Matrix_rank`,
  `Papers.«arxiv-2509.26393».erratum1_l2_distance_counterexample`,
  `Papers.«arxiv-2509.26393».erratum1_l2_iid_counterexample`.
* `Papers.«arxiv-2509.26393».erratum2_gModel_expected_l2_counterexample`,
  `Papers.«arxiv-2509.26393».erratum2_gModel_expected_l2_gap_tendsto`.
* `Papers.«arxiv-2509.26393».erratum3_chebyshev_threshold_counterexample`.

## Source correspondence

Source: `arXiv:2509.26393v2` (`ISITmain.tex`, *Exact Bias of Linear TRNG Correctors: Spectral
Approach*):
- Section 4.3 (Theorem 4, Corollary 3 — necessity of `rank(G) = k`):
  `erratum1_l2_distance_counterexample`, `erratum1_l2_iid_counterexample`.
- Supporting random-code ensemble edge cases (`RandomCodes.lean`, from v1 Appendix A):
  `erratum2_gModel_expected_l2_counterexample`, `erratum2_gModel_expected_l2_gap_tendsto`,
  `erratum3_chebyshev_threshold_counterexample`.

## Formalization Notes

See `Papers/arxiv-2509.26393/README.md` (`## Formalization Notes`) for how these boundary
witnesses relate to `ISITmain.tex` (v2) and the supporting random-code module.
-/

public section

namespace Papers.arxiv_2509_26393

open Matrix Filter
open scoped BigOperators ENNReal Topology

/-! ### Witness 1: Necessity of Full Rank in Section 4.3 (Theorem 4, Corollary 3) -/

section Discrepancy1

/-- Concrete rank-deficient $2 \times 2$ binary generator matrix
$G_1 = \begin{pmatrix} 1 & 0 \\ 1 & 0 \end{pmatrix}$ with two identical nonzero rows. -/
def erratum1Matrix : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  Matrix.of fun _ j ↦ if j = 0 then 1 else 0

/-- Definitional entry formula for `erratum1Matrix`. -/
lemma erratum1Matrix_apply (i j : Fin 2) :
    erratum1Matrix i j = if j = 0 then 1 else 0 := by
  unfold erratum1Matrix; rfl

/-- Every row of `erratum1Matrix` is nonzero. -/
lemma erratum1Matrix_row_ne_zero (i : Fin 2) : erratum1Matrix.row i ≠ 0 := by
  intro h
  have h0 : erratum1Matrix.row i 0 = 0 := congrFun h 0
  simp [erratum1Matrix_apply] at h0

private lemma erratum1Matrix_mem_generatedBy_iff (c : Fin 2 → ZMod 2) :
    c ∈ erratum1Matrix.generatedBy ↔ c = 0 ∨ c = (fun j : Fin 2 ↦ if j = 0 then 1 else 0) := by
  rw [Matrix.mem_generatedBy_iff]
  constructor
  · rintro ⟨x, rfl⟩
    have hx0 : x 0 = 0 ∨ x 0 = 1 := by revert x; decide
    have hx1 : x 1 = 0 ∨ x 1 = 1 := by revert x; decide
    rcases hx0 with h0 | h0 <;> rcases hx1 with h1 | h1
    · left
      ext j; fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two,
        erratum1Matrix_apply, h0, h1]
    · right
      ext j; fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two,
        erratum1Matrix_apply, h0, h1]
    · right
      ext j; fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two,
        erratum1Matrix_apply, h0, h1]
    · left
      ext j; fin_cases j <;>
        simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, erratum1Matrix_apply, h0, h1,
          Fin.zero_eta, Fin.isValue, Pi.zero_apply] <;>
        decide
  · rintro (rfl | rfl)
    · exact ⟨0, by simp⟩
    · refine ⟨fun i : Fin 2 ↦ if i = 0 then 1 else 0, ?_⟩
      ext j; fin_cases j <;> simp [Matrix.vecMul, dotProduct, erratum1Matrix_apply]

/-- `erratum1Matrix` has rank `1 < 2`. -/
theorem erratum1Matrix_rank : erratum1Matrix.rank = 1 := by
  let c₁ : Fin 2 → ZMod 2 := fun j ↦ if j = 0 then 1 else 0
  have hc₁_ne : c₁ ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0
    simp [c₁] at h0
  have hspan : erratum1Matrix.generatedBy = Submodule.span (ZMod 2) {c₁} := by
    ext c
    rw [erratum1Matrix_mem_generatedBy_iff, Submodule.mem_span_singleton]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨0, zero_smul _ _⟩
      · exact ⟨1, one_smul _ _⟩
    · rintro ⟨a, rfl⟩
      have ha : a = 0 ∨ a = 1 := by revert a; decide
      rcases ha with rfl | rfl
      · left; exact zero_smul _ _
      · right; exact one_smul _ _
  rw [← Matrix.finrank_generatedBy, hspan, finrank_span_singleton hc₁_ne]

/-- **Rank-deficiency witness for Theorem 4 (Section 4.3)**: on `erratum1Matrix`
($\mathrm{rank}(G_1) = 1 < 2$, nonzero rows) with uniform independent inputs $p_0 = p_1 = 1/2$
($\delta_0 = \delta_1 = 0$), the true squared $\ell_2$ distance is
$\|\mathbf{P}_Y - \mathbf{P}_{U_2}\|_2^2 = 1/4$, whereas the full-rank formula
$2^{-\mathrm{rank}(G_1)} \sum_{c \in \mathrm{rowspan}(G_1) \setminus \{0\}}
\prod_i (\delta_i^2)^{c_i}$ evaluates to $0$ (illustrating why Theorem 4 assumes
$\mathrm{rank}(G) = k$). -/
theorem erratum1_l2_distance_counterexample :
    let G := erratum1Matrix
    let p : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let hp0 : ∀ i, 0 ≤ p i := fun _ ↦ by norm_num
    let hp1 : ∀ i, p i ≤ 1 := fun _ ↦ by norm_num
    G.rank = 1 ∧
      (∀ i, G.row i ≠ 0) ∧
      l2NormSq ((outputDist G (indepBernoulliPMF p hp0 hp1)).toProbDist -
        (PMF.uniformFintype (Fin 2 → ZMod 2)).toProbDist) = 1 / 4 ∧
      ((2 : ℝ) ^ G.rank)⁻¹ *
        (∑ c ∈ (Set.toFinite (G.generatedBy : Set (Fin 2 → ZMod 2))).toFinset.erase 0,
          ∏ i : Fin 2, ((1 - 2 * p i) ^ 2) ^ (c i).val) = 0 := by
  dsimp only
  have hrank : erratum1Matrix.rank = 1 := erratum1Matrix_rank
  have hrows : ∀ i : Fin 2, erratum1Matrix.row i ≠ 0 := erratum1Matrix_row_ne_zero
  have hl2 :
      l2NormSq ((outputDist erratum1Matrix
          (indepBernoulliPMF (fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ by norm_num)
            (fun _ ↦ by norm_num))).toProbDist -
          (PMF.uniformFintype (Fin 2 → ZMod 2)).toProbDist) = 1 / 4 := by
    rw [l2_distance_eq_offset_add_nonzero, hrank]
    have hzero :
        (∑ c ∈ (Set.toFinite (erratum1Matrix.generatedBy : Set (Fin 2 → ZMod 2))).toFinset.erase 0,
          ∏ i : Fin 2, ((1 - 2 * (1 / 2 : ℝ)) ^ 2) ^ (c i).val) = 0 := by
      refine Finset.sum_eq_zero fun c hc ↦ ?_
      have hc_ne : c ≠ 0 := (Finset.mem_erase.mp hc).1
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hc_ne
      have hi₀_val : (c i₀).val = 1 := by
        have h2 : c i₀ = 0 ∨ c i₀ = 1 := by generalize c i₀ = z; revert z; decide
        rw [h2.resolve_left hi₀]
        decide
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      rw [hi₀_val]
      norm_num
    rw [hzero]
    norm_num
  have hpaper :
      ((2 : ℝ) ^ erratum1Matrix.rank)⁻¹ *
        (∑ c ∈ (Set.toFinite (erratum1Matrix.generatedBy : Set (Fin 2 → ZMod 2))).toFinset.erase 0,
          ∏ i : Fin 2, ((1 - 2 * (1 / 2 : ℝ)) ^ 2) ^ (c i).val) = 0 := by
    have hzero :
        (∑ c ∈ (Set.toFinite (erratum1Matrix.generatedBy : Set (Fin 2 → ZMod 2))).toFinset.erase 0,
          ∏ i : Fin 2, ((1 - 2 * (1 / 2 : ℝ)) ^ 2) ^ (c i).val) = 0 := by
      refine Finset.sum_eq_zero fun c hc ↦ ?_
      have hc_ne : c ≠ 0 := (Finset.mem_erase.mp hc).1
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hc_ne
      have hi₀_val : (c i₀).val = 1 := by
        have h2 : c i₀ = 0 ∨ c i₀ = 1 := by generalize c i₀ = z; revert z; decide
        rw [h2.resolve_left hi₀]
        decide
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      rw [hi₀_val]
      norm_num
    rw [hzero, mul_zero]
  exact ⟨hrank, hrows, hl2, hpaper⟩

/-- **Rank-deficiency witness for Corollary 3 (Section 4.3)**: on `erratum1Matrix` at
$\delta = 0$, the true $\ell_2$ distance to uniform is $1/2$, strictly exceeding the full-rank
formula $\sqrt{2^{-\mathrm{rank}(G_1)}(W_{G_1}(0^2) - 1)} = 0$ (illustrating why Corollary 3
assumes $\mathrm{rank}(G) = k$). -/
theorem erratum1_l2_iid_counterexample :
    let G := erratum1Matrix
    let p : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let hp0 : ∀ i, 0 ≤ p i := fun _ ↦ by norm_num
    let hp1 : ∀ i, p i ≤ 1 := fun _ ↦ by norm_num
    (∀ i, |1 - 2 * p i| ≤ (0 : ℝ)) ∧
      l2Norm ((outputDist G (indepBernoulliPMF p hp0 hp1)).toProbDist -
        (PMF.uniformFintype (Fin 2 → ZMod 2)).toProbDist) = 1 / 2 ∧
      Real.sqrt (((2 : ℝ) ^ G.rank)⁻¹ *
        (Polynomial.eval ((0 : ℝ) ^ 2)
          ((G.generatedBy : Set (Fin 2 → ZMod 2)).weightPolynomial.map
            (Int.castRingHom ℝ)) - 1)) = 0 := by
  dsimp only
  have hbias : ∀ i : Fin 2, |1 - 2 * (1 / 2 : ℝ)| ≤ (0 : ℝ) := fun _ ↦ by norm_num
  have hnorm :
      l2Norm ((outputDist erratum1Matrix
          (indepBernoulliPMF (fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ by norm_num)
            (fun _ ↦ by norm_num))).toProbDist -
          (PMF.uniformFintype (Fin 2 → ZMod 2)).toProbDist) = 1 / 2 := by
    rw [l2Norm_def, erratum1_l2_distance_counterexample.2.2.1]
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hpaper :
      Real.sqrt (((2 : ℝ) ^ erratum1Matrix.rank)⁻¹ *
        (Polynomial.eval ((0 : ℝ) ^ 2)
          ((erratum1Matrix.generatedBy : Set (Fin 2 → ZMod 2)).weightPolynomial.map
            (Int.castRingHom ℝ)) - 1)) = 0 := by
    rw [eval_weightPolynomial_sub_one_eq_sum_erase erratum1Matrix.generatedBy.zero_mem]
    have hzero :
        (∑ c ∈ (Set.toFinite (erratum1Matrix.generatedBy : Set (Fin 2 → ZMod 2))).toFinset.erase 0,
          ((0 : ℝ) ^ 2) ^ hammingNorm c) = 0 := by
      refine Finset.sum_eq_zero fun c hc ↦ ?_
      have hc_ne : c ≠ 0 := (Finset.mem_erase.mp hc).1
      have hwt : 0 < hammingNorm c := hammingNorm_pos_iff.mpr hc_ne
      rw [show (0 : ℝ) ^ 2 = 0 by norm_num, zero_pow hwt.ne']
    rw [hzero, mul_zero, Real.sqrt_zero]
  exact ⟨hbias, hnorm, hpaper⟩

end Discrepancy1

/-! ### Witness 2: $G$-Model Expected Squared $\ell_2$ Distance (`RandomCodes.lean`) -/

section Discrepancy2

/-- **$G$-model vs. $H$-model expectation witness (`RandomCodes.lean`)**: for $k = 1$,
any $n \ge 2$, and deterministic input $q = 0$ ($\delta = 1$), the $G$-model expected squared
$\ell_2$ distance is $1/2$, whereas $2^{-n}((1 + \delta^2)^n - 1) = 1 - 2^{-n}$, so their
difference has magnitude $\frac{1}{2} - 2^{-n} \ge \frac{1}{4}$ and does not vanish as
$n \to \infty$. -/
theorem erratum2_gModel_expected_l2_counterexample {n : ℕ} (hn : 2 ≤ n) :
    let q : ℝ := 0
    let hq0 : 0 ≤ q := by norm_num
    let hq1 : q ≤ 1 := by norm_num
    let δ : ℝ := 1 - 2 * q
    ProbabilityTheory.pmfExpect (ProbabilityTheory.uniformMatrixPMF 1 n (ZMod 2))
        (fun G ↦ l2NormSq ((outputDist G (iidBernoulliPMF n q hq0 hq1)).toProbDist -
          (PMF.uniformFintype (Fin 1 → ZMod 2)).toProbDist)) = 1 / 2 ∧
      ((2 : ℝ) ^ n)⁻¹ * ((1 + δ ^ 2) ^ n - 1) = 1 - ((2 : ℝ) ^ n)⁻¹ ∧
      (1 / 4 : ℝ) ≤
        |ProbabilityTheory.pmfExpect (ProbabilityTheory.uniformMatrixPMF 1 n (ZMod 2))
            (fun G ↦ l2NormSq ((outputDist G (iidBernoulliPMF n q hq0 hq1)).toProbDist -
              (PMF.uniformFintype (Fin 1 → ZMod 2)).toProbDist)) -
          ((2 : ℝ) ^ n)⁻¹ * ((1 + δ ^ 2) ^ n - 1)| := by
  dsimp only
  have h := gModel_expected_l2_sub_hModel_formula (k := 1) (n := n) (by norm_num)
  have hg : ProbabilityTheory.pmfExpect (ProbabilityTheory.uniformMatrixPMF 1 n (ZMod 2))
      (fun G ↦ l2NormSq ((outputDist G
        (iidBernoulliPMF n 0 (by norm_num) (by norm_num))).toProbDist -
        (PMF.uniformFintype (Fin 1 → ZMod 2)).toProbDist)) = 1 / 2 :=
    h.2.1.trans (by norm_num)
  have hh : ((2 : ℝ) ^ n)⁻¹ * ((1 + (1 - 2 * (0 : ℝ)) ^ 2) ^ n - 1) = 1 - ((2 : ℝ) ^ n)⁻¹ := by
    simpa using h.2.2
  have hpow4 : (4 : ℝ) ≤ (2 : ℝ) ^ n := by
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn
  have hinv_le : ((2 : ℝ) ^ n)⁻¹ ≤ 1 / 4 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    linarith
  have habs :
      (1 / 4 : ℝ) ≤
        |ProbabilityTheory.pmfExpect (ProbabilityTheory.uniformMatrixPMF 1 n (ZMod 2))
            (fun G ↦ l2NormSq ((outputDist G (iidBernoulliPMF n 0
              (by norm_num) (by norm_num))).toProbDist -
              (PMF.uniformFintype (Fin 1 → ZMod 2)).toProbDist)) -
          ((2 : ℝ) ^ n)⁻¹ * ((1 + (1 - 2 * (0 : ℝ)) ^ 2) ^ n - 1)| := by
    rw [hg, hh]
    have hdiff : (1 / 2 : ℝ) - (1 - ((2 : ℝ) ^ n)⁻¹) = -(1 / 2 - ((2 : ℝ) ^ n)⁻¹) := by ring
    rw [hdiff, abs_neg, abs_of_nonneg (by linarith)]
    linarith
  exact ⟨hg, hh, habs⟩

/-- **Asymptotic non-vanishing of the $G$-model discrepancy**: for $k = 1$ and deterministic input
$q = 0$ ($\delta = 1$), the absolute gap between the $G$-model expected squared $\ell_2$ distance
and $2^{-n}((1 + \delta^2)^n - 1)$ converges to $1 / 2$ (rather than $0$) as $n \to \infty$. -/
theorem erratum2_gModel_expected_l2_gap_tendsto :
    let q : ℝ := 0
    let hq0 : 0 ≤ q := by norm_num
    let hq1 : q ≤ 1 := by norm_num
    let δ : ℝ := 1 - 2 * q
    Tendsto (fun n : ℕ ↦
      |ProbabilityTheory.pmfExpect (ProbabilityTheory.uniformMatrixPMF 1 n (ZMod 2))
          (fun G ↦ l2NormSq ((outputDist G (iidBernoulliPMF n q hq0 hq1)).toProbDist -
            (PMF.uniformFintype (Fin 1 → ZMod 2)).toProbDist)) -
        ((2 : ℝ) ^ n)⁻¹ * ((1 + δ ^ 2) ^ n - 1)|)
      atTop (𝓝 (1 / 2)) := by
  dsimp only
  have hlim_inv : Tendsto (fun n : ℕ ↦ ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    refine h.congr fun n ↦ ?_
    rw [one_div, inv_pow]
  have hlim : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) - ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 (1 / 2)) := by
    simpa using tendsto_const_nhds.sub hlim_inv
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hc := erratum2_gModel_expected_l2_counterexample hn
  dsimp only at hc
  have hpow4 : (4 : ℝ) ≤ (2 : ℝ) ^ n := by
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn
  have hinv_le : ((2 : ℝ) ^ n)⁻¹ ≤ 1 / 4 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    linarith
  rw [hc.1, hc.2.1]
  have hdiff : (1 / 2 : ℝ) - (1 - ((2 : ℝ) ^ n)⁻¹) = -(1 / 2 - ((2 : ℝ) ^ n)⁻¹) := by ring
  rw [hdiff, abs_neg, abs_of_nonneg (by linarith)]

end Discrepancy2

/-! ### Witness 3: Chebyshev Rate Threshold (`RandomCodes.lean`) -/

section Discrepancy3

private lemma one_third_lt_chebyshevCriticalRate_half :
    (1 / 3 : ℝ) < chebyshevCriticalRate (1 / 2) := by
  rw [chebyshevCriticalRate_def]
  have hval : (1 + (1 / 2 : ℝ) ^ 2) ^ 2 / (1 + (1 / 2 : ℝ) ^ 4) = 25 / 17 := by norm_num
  rw [hval]
  have hlog : Real.logb 2 (25 / 17) < 2 / 3 := by
    rw [Real.logb_lt_iff_lt_rpow one_lt_two (by norm_num)]
    have hpow : ((25 / 17 : ℝ)) ^ 3 < ((2 : ℝ) ^ (2 / 3 : ℝ)) ^ 3 := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (2 / 3 : ℝ)) 3, ← Real.rpow_mul zero_le_two]
      norm_num
    by_contra hge
    push Not at hge
    have hpow' : ((2 : ℝ) ^ (2 / 3 : ℝ)) ^ 3 ≤ ((25 / 17 : ℝ)) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hge 3
    linarith
  linarith

/-- **Chebyshev rate threshold witness (`RandomCodes.lean`)**: at
$\delta = 1/2$ and $\varepsilon = 1$, the sequence $n(m) = 3m, k(m) = m$ ($m \ge 1$) satisfies
$k / n < 1 - \log_2((1 + \delta^2)^2 / (1 + \delta^4))$ for every $m \ge 1$, and
`chebyshevRelBound (3 * m) m (1 / 2) 1` diverges to $+\infty$ as $m \to \infty$
(already exceeding $1$ at $m = 6$, i.e., $n = 18, k = 6$). -/
theorem erratum3_chebyshev_threshold_counterexample :
    (∀ m : ℕ, 1 ≤ m →
      (m : ℝ) / ((3 * m : ℕ) : ℝ) <
        1 - Real.logb 2 ((1 + (1 / 2 : ℝ) ^ 2) ^ 2 / (1 + (1 / 2 : ℝ) ^ 4))) ∧
      Tendsto (fun m : ℕ ↦ chebyshevRelBound (3 * m) m (1 / 2) 1) atTop atTop ∧
      (1 : ℝ) < chebyshevRelBound 18 6 (1 / 2) 1 := by
  have hrate : ∀ m : ℕ, 1 ≤ m →
      (m : ℝ) / ((3 * m : ℕ) : ℝ) <
        1 - Real.logb 2 ((1 + (1 / 2 : ℝ) ^ 2) ^ 2 / (1 + (1 / 2 : ℝ) ^ 4)) := by
    intro m hm
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hdiv : (m : ℝ) / ((3 * m : ℕ) : ℝ) = 1 / 3 := by
      push_cast
      field_simp [hm_pos.ne']
    rw [hdiv, ← chebyshevCriticalRate_def]
    exact one_third_lt_chebyshevCriticalRate_half
  have hdiverge : Tendsto (fun m : ℕ ↦ chebyshevRelBound (3 * m) m (1 / 2) 1) atTop atTop := by
    have hbase := tendsto_chebyshevRelBound_atTop_of_lt (δ := 1 / 2) (ε := 1) (R₀ := 1 / 3)
      (by norm_num) (by norm_num) one_third_lt_chebyshevCriticalRate_half
      (fun n : ℕ ↦ n / 3) (Filter.Eventually.of_forall fun n : ℕ ↦ by
        have hle : ((n / 3 : ℕ) : ℝ) * 3 ≤ (n : ℝ) := by
          exact_mod_cast Nat.div_mul_le_self n 3
        linarith)
    have hsub : Tendsto (fun m : ℕ ↦ 3 * m) atTop atTop :=
      tendsto_atTop_mono (fun m ↦ by dsimp; omega) tendsto_id
    have hcomp := hbase.comp hsub
    refine hcomp.congr fun m ↦ ?_
    dsimp only [Function.comp_def]
    rw [Nat.mul_div_right m (by norm_num)]
  have hexplicit : (1 : ℝ) < chebyshevRelBound 18 6 (1 / 2) 1 := by
    rw [chebyshevRelBound_def]
    norm_num
  exact ⟨hrate, hdiverge, hexplicit⟩

end Discrepancy3

end Papers.arxiv_2509_26393
