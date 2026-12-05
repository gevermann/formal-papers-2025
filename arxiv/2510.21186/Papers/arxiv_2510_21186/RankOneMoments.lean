module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benoît Collins, Sho Matsumoto, "Weingarten
   Calculus with Virtual Isometries", arXiv:2510.21186v1, https://arxiv.org/abs/2510.21186, DOI:
   https://doi.org/10.3842/SIGMA.2026.077. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_21186.HypergeometricSum
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.Fintype.Sigma

/-!
# Sections 2.2–2.3: Rank-One Matrix Moments (`arXiv:2510.21186v1`)

This module formalizes Sections 2.2 and 2.3 together with the Introduction rank-one example of
Benoît Collins and Sho Matsumoto, *"Weingarten Calculus with Virtual Isometries"*
(`arXiv:2510.21186v1`, *SIGMA* 22 (2026), 077):
- Exponent-matrix moment formula for $P_n(x) = I_n - R_n(x)$ (`\label{thm:momentsP2}`, `L491-572`),
  proved from the radially regularized binomial-series limit
  (`tendsto_tsum_sphere_moment_rankOneDiffMatrix`), complex-sphere monomial moments, and
  integer-parameter Gauss hypergeometric summation (`gauss_hypergeometric_one_int`);
- Tuple-to-matrix exponent aggregation (`tupleExpMatrix`), inverse matrix-to-tuple disaggregation
  (`exists_tupleExpMatrix_eq`), and the non-circular equivalence
  (`forall_sequence_moment_iff_forall_matrix_moment`, `L489`) over arbitrary matrix-valued
  functions;
- Index-sequence moment formula for $P_n(x)$ (`\label{thm:momentsP}`, `L405-426`), prefix diagonal
  norm-square moment (`L232-235`), and worked moment evaluations (`L431-473`).

## Main declarations

- `rankOneDiffMatrix_moment_matrix_eq_zero_of_exists_ne`,
  `rankOneDiffMatrix_moment_matrix_of_balanced`, `rankOneDiffMatrix_moment_matrix`:
  exponent-matrix rank-one moment theorem.
- `instDecidableIsSeqPerm`, `tupleExpMatrix`, `tupleExpMatrix_def`, `tupleExpMatrix_apply`,
  `rowSum_tupleExpMatrix`, `colSum_tupleExpMatrix`, `matSum_tupleExpMatrix`,
  `prod_eq_prod_pow_tupleExpMatrix`, `exists_tupleExpMatrix_eq`: decidability of `IsSeqPerm`,
  tuple-to-matrix exponent aggregation, and inverse disaggregation.
- `forall_sequence_moment_iff_forall_matrix_moment`: non-circular equivalence between sequence and
  exponent-matrix moment formulas (`L489`).
- `rankOneDiffMatrix_moment`, `rankOneDiffMatrix_moment_eq_zero_of_not_isSeqPerm`,
  `rankOneDiffMatrix_moment_eq_of_isSeqPerm`, `rankOneDiffMatrix_moment_of_isSeqPerm`: sequence
  rank-one moment theorem.
- `rankOneDiffMatrix_diag_prefix_norm_sq_moment` (`L232-235`),
  `rankOneDiffMatrix_example_one` (`L433-446`), `rankOneDiffMatrix_example_two` (`L447-458`),
  `rankOneDiffMatrix_example_three` (`L459-471`).

## Source correspondence

- `CollinsMatsumoto20251024.tex:232-235`: `rankOneDiffMatrix_diag_prefix_norm_sq_moment`.
- `CollinsMatsumoto20251024.tex:405-426`: `rankOneDiffMatrix_moment`,
  `rankOneDiffMatrix_moment_eq_zero_of_not_isSeqPerm`, `rankOneDiffMatrix_moment_eq_of_isSeqPerm`,
  `rankOneDiffMatrix_moment_of_isSeqPerm`.
- `CollinsMatsumoto20251024.tex:433-471`: `rankOneDiffMatrix_example_one`,
  `rankOneDiffMatrix_example_two`, `rankOneDiffMatrix_example_three`.
- `CollinsMatsumoto20251024.tex:489`: `forall_sequence_moment_iff_forall_matrix_moment`.
- `CollinsMatsumoto20251024.tex:491-572`:
  `rankOneDiffMatrix_moment_matrix_eq_zero_of_exists_ne`,
  `rankOneDiffMatrix_moment_matrix_of_balanced`, `rankOneDiffMatrix_moment_matrix`.

## Formalization Notes

None in the theorem statements of Sections 2.2–2.3. (In the intermediate display at line 516 of
`\label{thm:momentsP2}`, the exponents $a_{\bullet k} + b_{k \bullet}$ and $a_{k \bullet} +
b_{\bullet k}$ on $x_k$ and $\overline{x_k}$ are swapped relative to `\eqref{matrixP}`, leaving the
balance condition and final formula unchanged.)
-/

public section

noncomputable section

namespace Papers.arxiv_2510_21186

open MeasureTheory Metric ProbabilityTheory Filter Topology TauCeti TauCeti.Probability
open scoped BigOperators InnerProductSpace Matrix

/-! ### 1. Exponent-Matrix Moment Formula -/

private lemma filter_lt_lastIndex_insert {n : ℕ} (hn : 1 ≤ n) :
    insert (lastIndex hn) (Finset.univ.filter (· < lastIndex hn)) = Finset.univ := by
  ext k; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  exact (eq_or_lt_of_le (by rw [lastIndex_val]; omega : k.1 ≤ (lastIndex hn).1)).imp Fin.ext id

private lemma eq_lastIndex_of_not_lt {n : ℕ} (hn : 1 ≤ n) {k : Fin n} (hk : ¬ k < lastIndex hn) :
    k = lastIndex hn := by
  have hlt := k.isLt; have hge : (lastIndex hn).1 ≤ k.1 := not_lt.mp hk
  apply Fin.ext; rw [lastIndex_val] at hge ⊢; omega

private lemma ofReal_norm_sq_eq_mul_conj (z : ℂ) : ((‖z‖ : ℂ) ^ 2) = z * starRingEnd ℂ z := by
  rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.mul_conj]

private lemma sphere_moment_ite_lastIndex_eq {n : ℕ} (hn : 1 ≤ n) (α : Fin n → ℕ) (m : ℕ) :
    let l := lastIndex hn
    let S := ∑ k ∈ Finset.univ.filter (· < l), α k
    ∫ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        (∏ k : Fin n, ((x : EuclideanSpace ℂ (Fin n)) k) ^ (if k < l then α k else m) *
          starRingEnd ℂ (((x : EuclideanSpace ℂ (Fin n)) k) ^ (if k < l then α k else m)))
        ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) =
      ((∏ k ∈ Finset.univ.filter (· < l), ((α k).factorial : ℂ)) * (m.factorial : ℂ)) /
        (risingFactorial (n : ℂ) S * risingFactorial ((n + S : ℕ) : ℂ) m) := by
  intro l S; let e : Fin n → ℕ := fun k ↦ if k < l then α k else m
  have hnorm_eq : ∀ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      (∏ k : Fin n, ((x : EuclideanSpace ℂ (Fin n)) k) ^ e k *
        starRingEnd ℂ (((x : EuclideanSpace ℂ (Fin n)) k) ^ e k)) =
      ∏ k : Fin n, (((‖(x : EuclideanSpace ℂ (Fin n)) k‖ : ℂ)) ^ (2 * e k)) := fun x ↦
    Finset.prod_congr rfl fun k _ ↦ by rw [pow_mul, ofReal_norm_sq_eq_mul_conj, mul_pow, map_pow]
  change ∫ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      (∏ k : Fin n, ((x : EuclideanSpace ℂ (Fin n)) k) ^ e k *
        starRingEnd ℂ (((x : EuclideanSpace ℂ (Fin n)) k) ^ e k))
      ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) = _
  simp_rw [hnorm_eq]; rw [sphere_monomial_norm_sq_moment hn e]
  have hnotmem : l ∉ Finset.univ.filter (· < l) := by simp
  have hprod : (∏ k : Fin n, ((e k).factorial : ℂ)) =
      (∏ k ∈ Finset.univ.filter (· < l), ((α k).factorial : ℂ)) * (m.factorial : ℂ) := by
    conv_lhs => rw [← filter_lt_lastIndex_insert hn, Finset.prod_insert hnotmem]
    rw [mul_comm]; congr 1
    · exact Finset.prod_congr rfl fun k hk ↦ by simp [e, (Finset.mem_filter.mp hk).2]
    · simp [e, l]
  have hsum : (∑ k : Fin n, e k) = S + m := by
    conv_lhs => rw [← filter_lt_lastIndex_insert hn, Finset.sum_insert hnotmem]
    rw [add_comm]; congr 1
    · exact Finset.sum_congr rfl fun k hk ↦ by simp [e, (Finset.mem_filter.mp hk).2]
    · simp [e, l]
  rw [hprod, hsum, risingFactorial_add]; push_cast; rfl

/-- Vanishing part of the exponent-matrix moment formula for $P_n(x)$
(`\label{thm:momentsP2}`, `CollinsMatsumoto20251024.tex:491-501`): if
$a_{\bullet k} + b_{k \bullet} \ne a_{k \bullet} + b_{\bullet k}$ for some $k \in \mathrm{Fin}\,n$,
then $\mathbb{E}[\prod_{i, j} p_{i j}^{a_{i j}} \overline{p_{i j}}^{b_{i j}}] = 0$. -/
theorem rankOneDiffMatrix_moment_matrix_eq_zero_of_exists_ne {n : ℕ} (hn : 1 ≤ n)
    (A B : Matrix (Fin n) (Fin n) ℕ)
    (hne : ∃ k : Fin n, colSum A k + rowSum B k ≠ rowSum A k + colSum B k) :
    ∫ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        (∏ i : Fin n, ∏ j : Fin n,
          (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) i j) ^ A i j *
            (starRingEnd ℂ (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) i j)) ^ B i j)
        ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) = 0 := by
  let l := lastIndex hn
  have hne_lt : ∃ k : Fin n, k < l ∧ colSum A k + rowSum B k ≠ rowSum A k + colSum B k := by
    by_contra hall; push Not at hall; obtain ⟨k₀, hk₀⟩ := hne
    have hnotmem : l ∉ Finset.univ.filter (· < l) := by simp
    have htot1 : (∑ k : Fin n, (colSum A k + rowSum B k)) = matSum A + matSum B := by
      rw [Finset.sum_add_distrib, sum_colSum, sum_rowSum]
    have htot2 : (∑ k : Fin n, (rowSum A k + colSum B k)) = matSum A + matSum B := by
      rw [Finset.sum_add_distrib, sum_rowSum, sum_colSum]
    conv_lhs at htot1 => rw [← filter_lt_lastIndex_insert hn, Finset.sum_insert hnotmem]
    conv_lhs at htot2 => rw [← filter_lt_lastIndex_insert hn, Finset.sum_insert hnotmem]
    have hsum_lt : (∑ k ∈ Finset.univ.filter (· < l), (colSum A k + rowSum B k)) =
        ∑ k ∈ Finset.univ.filter (· < l), (rowSum A k + colSum B k) :=
      Finset.sum_congr rfl fun k hk ↦ hall k (Finset.mem_filter.mp hk).2
    have hlast : colSum A l + rowSum B l = rowSum A l + colSum B l := by omega
    by_cases hklt : k₀ < l
    · exact hk₀ (hall k₀ hklt)
    · rw [eq_lastIndex_of_not_lt hn hklt] at hk₀; exact hk₀ hlast
  obtain ⟨k₁, hk₁_lt, hk₁_ne⟩ := hne_lt
  have hinter := fun m' q : ℕ ↦ sphere_monomial_moment_eq_zero_of_ne hn
    (m := fun k ↦ if k < lastIndex hn then rowSum A k + colSum B k else m')
    (l := fun k ↦ if k < lastIndex hn then colSum A k + rowSum B k else q)
    fun heq ↦ hk₁_ne (by simpa [l, hk₁_lt] using (congrFun heq k₁).symm)
  have htend : Tendsto (fun _ : ℕ ↦ (0 : ℂ)) atTop
      (𝓝 (∫ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        (∏ i : Fin n, ∏ j : Fin n,
          (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) i j) ^ A i j *
            (starRingEnd ℂ (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) i j)) ^ B i j)
        ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)))) :=
    (tendsto_tsum_sphere_moment_rankOneDiffMatrix hn A B).congr fun _ ↦ by
      dsimp only; simp_rw [hinter, mul_zero, tsum_zero]
  exact tendsto_nhds_unique htend tendsto_const_nhds

/-- Balanced part of the exponent-matrix moment formula for $P_n(x)$
(`\label{thm:momentsP2}`, `CollinsMatsumoto20251024.tex:491-507`): when
$a_{\bullet k} + b_{k \bullet} = a_{k \bullet} + b_{\bullet k} =: \alpha_k$ for all
$k \in \mathrm{Fin}\,n$, $\mathbb{E}[\prod_{i, j} p_{i j}^{a_{i j}} \overline{p_{i j}}^{b_{i j}}] =
(\prod_{k < n - 1} \alpha_k!) \frac{n^{\uparrow \alpha_{n-1}}}{n^{\uparrow \Sigma_A}
n^{\uparrow \Sigma_B}}$. -/
theorem rankOneDiffMatrix_moment_matrix_of_balanced {n : ℕ} (hn : 1 ≤ n)
    (A B : Matrix (Fin n) (Fin n) ℕ)
    (hbal : ∀ k : Fin n, colSum A k + rowSum B k = rowSum A k + colSum B k) :
    let α : Fin n → ℕ := fun k ↦ colSum A k + rowSum B k
    ∫ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        (∏ i : Fin n, ∏ j : Fin n,
          (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) i j) ^ A i j *
            (starRingEnd ℂ (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) i j)) ^ B i j)
        ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) =
      (∏ k ∈ Finset.univ.filter (· < lastIndex hn), ((α k).factorial : ℂ)) *
        (risingFactorial (n : ℂ) (α (lastIndex hn)) /
          (risingFactorial (n : ℂ) (matSum A) * risingFactorial (n : ℂ) (matSum B))) := by
  intro α; let l := lastIndex hn
  let S : ℕ := ∑ k ∈ Finset.univ.filter (· < l), α k
  let s : ℤ := (rowSum A l : ℤ) - ∑ k ∈ Finset.univ.filter (· < l), (colSum B k : ℤ)
  let t : ℤ := (rowSum B l : ℤ) - ∑ k ∈ Finset.univ.filter (· < l), (colSum A k : ℤ)
  have hnotmem : l ∉ Finset.univ.filter (· < l) := by simp
  have hs_S : s + (S : ℤ) = (matSum A : ℤ) := by
    have hS : S = (∑ k ∈ Finset.univ.filter (· < l), rowSum A k) +
        ∑ k ∈ Finset.univ.filter (· < l), colSum B k := by
      dsimp [S, α]; simp_rw [hbal]; rw [Finset.sum_add_distrib]
    have hA : matSum A = rowSum A l + ∑ k ∈ Finset.univ.filter (· < l), rowSum A k := by
      conv_lhs => rw [← sum_rowSum A, ← filter_lt_lastIndex_insert hn, Finset.sum_insert hnotmem]
    dsimp [s]; push_cast [hS, hA]; ring
  have ht_S : t + (S : ℤ) = (matSum B : ℤ) := by
    have hS : S = (∑ k ∈ Finset.univ.filter (· < l), colSum A k) +
        ∑ k ∈ Finset.univ.filter (· < l), rowSum B k := by dsimp [S, α]; rw [Finset.sum_add_distrib]
    have hB : matSum B = rowSum B l + ∑ k ∈ Finset.univ.filter (· < l), rowSum B k := by
      conv_lhs => rw [← sum_rowSum B, ← filter_lt_lastIndex_insert hn, Finset.sum_insert hnotmem]
    dsimp [t]; push_cast [hS, hB]; ring
  have hsum_α : α l + S = matSum A + matSum B := by
    have htot : (∑ k : Fin n, α k) = matSum A + matSum B := by
      dsimp [α]; rw [Finset.sum_add_distrib, sum_colSum, sum_rowSum]
    rwa [← filter_lt_lastIndex_insert hn, Finset.sum_insert hnotmem] at htot
  let hgTerm : ℕ → ℂ := fun m ↦ risingFactorial (-(s : ℂ)) m * risingFactorial (-(t : ℂ)) m /
    ((m.factorial : ℂ) * risingFactorial ((n + S : ℕ) : ℂ) m)
  let r : ℕ → ℝ := fun N ↦ 1 - 1 / ((N : ℝ) + 2)
  have hsign_one : (-1 : ℂ) ^ (∑ k ∈ Finset.univ.filter (· < l),
      (rowSum A k + rowSum B k + colSum A k + colSum B k)) = 1 := by
    refine Even.neg_one_pow ⟨S, ?_⟩
    have h2 : (∑ k ∈ Finset.univ.filter (· < l),
        (rowSum A k + rowSum B k + colSum A k + colSum B k)) = 2 * S := by
      dsimp [S, α]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by have := hbal k; omega
    omega
  have htend_lhs : Tendsto (fun N : ℕ ↦
      ((∏ k ∈ Finset.univ.filter (· < l), ((α k).factorial : ℂ)) / risingFactorial (n : ℂ) S) *
        ∑' m : ℕ, hgTerm m * (r N : ℂ) ^ (2 * m)) atTop
      (𝓝 (∫ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        (∏ i : Fin n, ∏ j : Fin n,
          (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) i j) ^ A i j *
            (starRingEnd ℂ (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) i j)) ^ B i j)
        ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)))) :=
    (tendsto_tsum_sphere_moment_rankOneDiffMatrix hn A B).congr fun N ↦ by
      dsimp only; rw [← tsum_mul_left]; refine tsum_congr fun m ↦ ?_
      rw [tsum_eq_single m]
      · rw [hsign_one, one_mul]
        have hexp_eq : ∀ k : Fin n, (if k < lastIndex hn then rowSum A k + colSum B k else m) =
            if k < l then α k else m := fun k ↦ by dsimp only [α, l]; rw [(hbal k).symm]
        simp_rw [hexp_eq]
        change (risingFactorial (-(s : ℂ)) m / (m.factorial : ℂ) * (r N : ℂ) ^ m) *
            (risingFactorial (-(t : ℂ)) m / (m.factorial : ℂ) * (r N : ℂ) ^ m) *
            ∫ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
              (∏ k : Fin n, ((x : EuclideanSpace ℂ (Fin n)) k) ^ (if k < l then α k else m) *
                starRingEnd ℂ (((x : EuclideanSpace ℂ (Fin n)) k) ^ (if k < l then α k else m)))
              ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) = _
        rw [sphere_moment_ite_lastIndex_eq hn α m, two_mul, pow_add]; dsimp only [hgTerm, r, S, l]
        field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m),
          risingFactorial_natCast_ne_zero hn S, risingFactorial_natCast_ne_zero (by omega) m]
      · intro q hqm
        rw [sphere_monomial_moment_eq_zero_of_ne hn fun heq ↦
          hqm (by simpa [l] using (congrFun heq l).symm), mul_zero]
  let n₀ := n - 1; have hn_eq : n = n₀ + 1 := by omega
  have hbal_idx : (n₀ + S) + (n₀ + α l) = (n₀ + matSum A) + (n₀ + matSum B) := by omega
  obtain ⟨hsum_hg_raw, hval_hg_raw⟩ := gauss_hypergeometric_one_int hbal_idx
  have hs_eq : (((n₀ + matSum A : ℕ) : ℤ) - ((n₀ + S : ℕ) : ℤ)) = s := by push_cast; linarith
  have ht_eq : (((n₀ + matSum B : ℕ) : ℤ) - ((n₀ + S : ℕ) : ℤ)) = t := by push_cast; linarith
  have hc1_eq : n₀ + S + 1 = n + S := by omega
  have hsum_hg : Summable (fun m : ℕ ↦ ‖hgTerm m‖) := by
    simpa only [hs_eq, ht_eq, hc1_eq] using hsum_hg_raw
  have hval_hg : (∑' m : ℕ, hgTerm m) =
      (((n₀ + S).factorial : ℂ) * ((n₀ + α l).factorial : ℂ)) /
        (((n₀ + matSum A).factorial : ℂ) * ((n₀ + matSum B).factorial : ℂ)) := by
    simpa only [hs_eq, ht_eq, hc1_eq] using hval_hg_raw
  have hr_lim : Tendsto r atTop (𝓝 1) :=
    (sub_zero (1 : ℝ)) ▸ (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop))
  have htend_rhs : Tendsto (fun N : ℕ ↦
      ((∏ k ∈ Finset.univ.filter (· < l), ((α k).factorial : ℂ)) / risingFactorial (n : ℂ) S) *
        ∑' m : ℕ, hgTerm m * (r N : ℂ) ^ (2 * m)) atTop
      (𝓝 (((∏ k ∈ Finset.univ.filter (· < l), ((α k).factorial : ℂ)) /
        risingFactorial (n : ℂ) S) * ∑' m : ℕ, hgTerm m)) := by
    refine Tendsto.const_mul _ (tendsto_tsum_of_dominated_convergence hsum_hg (fun m ↦ ?_) ?_)
    · simpa using (((Complex.continuous_ofReal.tendsto 1).comp hr_lim).pow (2 * m)).const_mul
        (hgTerm m)
    · refine Filter.Eventually.of_forall fun N m ↦ ?_
      have hr0 : 0 ≤ r N := by
        dsimp [r]; linarith [div_le_one_of_le₀ (by linarith : (1 : ℝ) ≤ N + 2) (by positivity)]
      have hr1 : r N ≤ 1 := by
        dsimp [r]; linarith [show (0 : ℝ) ≤ 1 / ((N : ℝ) + 2) by positivity]
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hr0 hr1)
  refine (tendsto_nhds_unique htend_lhs htend_rhs).trans ?_; rw [hval_hg]
  have hfac_rf : ∀ K : ℕ, (((n₀ + K).factorial : ℂ)) =
      (n₀.factorial : ℂ) * risingFactorial (n : ℂ) K := fun K ↦ by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [← Nat.add_assoc, Nat.factorial_succ, Nat.cast_mul, ih, risingFactorial_succ, hn_eq]
      push_cast; ring
  rw [hfac_rf S, hfac_rf (α l), hfac_rf (matSum A), hfac_rf (matSum B)]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n₀), risingFactorial_natCast_ne_zero hn S,
    risingFactorial_natCast_ne_zero hn (matSum A), risingFactorial_natCast_ne_zero hn (matSum B)]
  rfl

/-- Unified exponent-matrix moment formula for $P_n(x)$ (`\label{thm:momentsP2}`,
`CollinsMatsumoto20251024.tex:491-507`). -/
theorem rankOneDiffMatrix_moment_matrix {n : ℕ} (hn : 1 ≤ n) (A B : Matrix (Fin n) (Fin n) ℕ) :
    ∫ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        (∏ i : Fin n, ∏ j : Fin n,
          (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) i j) ^ A i j *
            (starRingEnd ℂ (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) i j)) ^ B i j)
        ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) =
      if ∀ k : Fin n, colSum A k + rowSum B k = rowSum A k + colSum B k then
        (∏ k ∈ Finset.univ.filter (· < lastIndex hn),
            (((colSum A k + rowSum B k).factorial : ℂ))) *
          (risingFactorial (n : ℂ) (colSum A (lastIndex hn) + rowSum B (lastIndex hn)) /
            (risingFactorial (n : ℂ) (matSum A) * risingFactorial (n : ℂ) (matSum B)))
      else 0 := by
  by_cases hbal : ∀ k : Fin n, colSum A k + rowSum B k = rowSum A k + colSum B k
  · rw [ite_eq_left hbal]; exact rankOneDiffMatrix_moment_matrix_of_balanced hn A B hbal
  · rw [ite_eq_right hbal]; push Not at hbal
    exact rankOneDiffMatrix_moment_matrix_eq_zero_of_exists_ne hn A B hbal

/-! ### 2. Tuple-to-Matrix Exponent Aggregation and Inverse Disaggregation -/

/-- Computable decidability of `IsSeqPerm` via symbol multiplicities (`seqMult`). -/
instance instDecidableIsSeqPerm {d n : ℕ} (u v : Fin d → Fin n) : Decidable (IsSeqPerm u v) :=
  decidable_of_iff (∀ k : Fin n, seqMult k u = seqMult k v)
    (isSeqPerm_iff_forall_seqMult_eq u v).symm

/-- Exponent matrix $A = (a_{r s})$ counting occurrences of $(r, s)$ in $(i_h, j_h)_{h < m}$
(`CollinsMatsumoto20251024.tex:478-490`). -/
def tupleExpMatrix {m n : ℕ} (i j : Fin m → Fin n) : Matrix (Fin n) (Fin n) ℕ :=
  Matrix.of fun r s ↦ (Finset.univ.filter fun h : Fin m ↦ i h = r ∧ j h = s).card

theorem tupleExpMatrix_def {m n : ℕ} (i j : Fin m → Fin n) :
    tupleExpMatrix i j =
      Matrix.of fun r s ↦ (Finset.univ.filter fun h : Fin m ↦ i h = r ∧ j h = s).card := by rfl

@[simp]
theorem tupleExpMatrix_apply {m n : ℕ} (i j : Fin m → Fin n) (r s : Fin n) :
    tupleExpMatrix i j r s =
      (Finset.univ.filter fun h : Fin m ↦ i h = r ∧ j h = s).card := by rfl

private lemma tupleExpMatrix_swap_apply {m n : ℕ} (i j : Fin m → Fin n) (r s : Fin n) :
    tupleExpMatrix j i r s = tupleExpMatrix i j s r := by
  simp only [tupleExpMatrix_apply]; congr 1; ext h; simp [and_comm]

@[simp]
theorem rowSum_tupleExpMatrix {m n : ℕ} (i j : Fin m → Fin n) (k : Fin n) :
    rowSum (tupleExpMatrix i j) k = seqMult k i := by
  rw [rowSum_def, seqMult_def]; simp only [tupleExpMatrix_apply]; rw [← Finset.card_biUnion]
  · congr 1; ext h; simp
  · intro s₁ _ s₂ _ hs
    change Disjoint (Finset.univ.filter fun h : Fin m ↦ i h = k ∧ j h = s₁)
      (Finset.univ.filter fun h : Fin m ↦ i h = k ∧ j h = s₂)
    rw [Finset.disjoint_left]; intro h h₁ h₂
    rw [Finset.mem_filter] at h₁ h₂; exact hs (h₁.2.2.symm.trans h₂.2.2)

@[simp]
theorem colSum_tupleExpMatrix {m n : ℕ} (i j : Fin m → Fin n) (k : Fin n) :
    colSum (tupleExpMatrix i j) k = seqMult k j := by
  rw [colSum_def, ← rowSum_tupleExpMatrix j i k, rowSum_def]
  exact Finset.sum_congr rfl fun r _ ↦ (tupleExpMatrix_swap_apply i j k r).symm

@[simp]
theorem matSum_tupleExpMatrix {m n : ℕ} (i j : Fin m → Fin n) :
    matSum (tupleExpMatrix i j) = m := by
  rw [← sum_rowSum]; simp_rw [rowSum_tupleExpMatrix]; exact sum_seqMult i

/-- Aggregating a sequence product $\prod_{h=1}^m M_{i_h, j_h}$ into the matrix power product
$\prod_{r, s} M_{r, s}^{a_{r, s}}$ via `tupleExpMatrix`. -/
theorem prod_eq_prod_pow_tupleExpMatrix {M₀ : Type*} [CommMonoid M₀] {m n : ℕ}
    (M : Matrix (Fin n) (Fin n) M₀) (i j : Fin m → Fin n) :
    (∏ h : Fin m, M (i h) (j h)) =
      ∏ r : Fin n, ∏ s : Fin n, (M r s) ^ (tupleExpMatrix i j r s) := by
  have hunion : (Finset.univ : Finset (Fin m)) = (Finset.univ : Finset (Fin n × Fin n)).biUnion
      (fun p ↦ Finset.univ.filter fun h : Fin m ↦ i h = p.1 ∧ j h = p.2) := by ext h; simp
  conv_lhs => rw [hunion]
  rw [Finset.prod_biUnion, Fintype.prod_prod_type]
  · refine Finset.prod_congr rfl fun r _ ↦ Finset.prod_congr rfl fun s _ ↦ ?_
    have hcongr : (∏ h ∈ Finset.univ.filter (fun h : Fin m ↦ i h = r ∧ j h = s), M (i h) (j h)) =
        ∏ _h ∈ Finset.univ.filter (fun h : Fin m ↦ i h = r ∧ j h = s), M r s :=
      Finset.prod_congr rfl fun h hh ↦ by
        obtain ⟨_, hr, hs⟩ := Finset.mem_filter.mp hh; rw [hr, hs]
    rw [hcongr, Finset.prod_const, tupleExpMatrix_apply]
  · intro p₁ _ p₂ _ hp
    change Disjoint (Finset.univ.filter fun h : Fin m ↦ i h = p₁.1 ∧ j h = p₁.2)
      (Finset.univ.filter fun h : Fin m ↦ i h = p₂.1 ∧ j h = p₂.2)
    rw [Finset.disjoint_left]; intro h h₁ h₂; rw [Finset.mem_filter] at h₁ h₂
    exact hp (Prod.ext (h₁.2.1.symm.trans h₂.2.1) (h₁.2.2.symm.trans h₂.2.2))

/-- Every nonnegative integer matrix $A$ arises as `tupleExpMatrix i j` for index tuples
$i, j : \mathrm{Fin}(\Sigma_A) \to \mathrm{Fin}\,n$. -/
theorem exists_tupleExpMatrix_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) :
    ∃ i j : Fin (matSum A) → Fin n, tupleExpMatrix i j = A := by
  let f : Fin n → Fin n → ℕ := fun r s ↦ A r s
  have hcard : Fintype.card (Σ r : Fin n, Σ s : Fin n, Fin (f r s)) = matSum A := by
    rw [Fintype.card_sigma, matSum_def]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Fintype.card_sigma]; exact Finset.sum_congr rfl fun s _ ↦ Fintype.card_fin (f r s)
  let e : Fin (matSum A) ≃ Σ r : Fin n, Σ s : Fin n, Fin (f r s) :=
    (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun h ↦ (e h).1, fun h ↦ (e h).2.1, ?_⟩
  ext r s; rw [tupleExpMatrix_apply]; change _ = f r s
  rw [← Fintype.card_fin (f r s), ← Finset.card_univ]; symm
  refine Finset.card_bij (fun t _ ↦ e.symm ⟨r, ⟨s, t⟩⟩) ?_ ?_ ?_
  · intro t _; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_, ?_⟩ <;>
      rw [Equiv.apply_symm_apply]
  · intro t₁ _ t₂ _ ht
    have hsig := congrArg e ht; rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hsig
    cases hsig; rfl
  · intro h hh; rw [Finset.mem_filter] at hh; rcases he : e h with ⟨r', ⟨s', t⟩⟩
    have hr : r' = r := by rw [← hh.2.1, he]
    have hs : s' = s := by rw [← hh.2.2, he]
    subst hr hs; exact ⟨t, Finset.mem_univ _, by rw [← he, e.symm_apply_apply]⟩

/-! ### 3. Sequence Moment Formula and Equivalence (`L489`) -/

private lemma isSeqPerm_append_iff_tupleExpMatrix_balanced {m l n : ℕ}
    (i j : Fin m → Fin n) (i' j' : Fin l → Fin n) :
    IsSeqPerm (Fin.append i j') (Fin.append j i') ↔
      ∀ k : Fin n, colSum (tupleExpMatrix i j) k + rowSum (tupleExpMatrix i' j') k =
        rowSum (tupleExpMatrix i j) k + colSum (tupleExpMatrix i' j') k := by
  rw [isSeqPerm_iff_forall_seqMult_eq]; exact forall_congr' fun _ ↦ by simp [eq_comm]

private lemma prod_mul_conj_eq_tupleExpMatrix_prod {m l n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℂ) (i j : Fin m → Fin n) (i' j' : Fin l → Fin n) :
    (∏ r : Fin m, M (i r) (j r)) * (∏ s : Fin l, starRingEnd ℂ (M (i' s) (j' s))) =
      ∏ r : Fin n, ∏ s : Fin n, (M r s) ^ (tupleExpMatrix i j r s) *
        (starRingEnd ℂ (M r s)) ^ (tupleExpMatrix i' j' r s) := by
  let Mc : Matrix (Fin n) (Fin n) ℂ := fun r s ↦ starRingEnd ℂ (M r s)
  have h2 : (∏ s : Fin l, starRingEnd ℂ (M (i' s) (j' s))) =
      ∏ r : Fin n, ∏ s : Fin n, (starRingEnd ℂ (M r s)) ^ (tupleExpMatrix i' j' r s) :=
    prod_eq_prod_pow_tupleExpMatrix Mc i' j'
  rw [prod_eq_prod_pow_tupleExpMatrix M i j, h2, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun r _ ↦ Finset.prod_mul_distrib.symm

private lemma sequence_moment_rhs_eq_tupleExpMatrix_rhs {m l n : ℕ} (hn : 1 ≤ n)
    (i j : Fin m → Fin n) (i' j' : Fin l → Fin n) :
    let A := tupleExpMatrix i j; let B := tupleExpMatrix i' j'
    (if IsSeqPerm (Fin.append i j') (Fin.append j i') then
      (∏ k ∈ Finset.univ.filter (· < lastIndex hn),
          ((seqMult k (Fin.append i j')).factorial : ℂ)) *
        (risingFactorial (n : ℂ) (seqMult (lastIndex hn) (Fin.append i j')) /
          (risingFactorial (n : ℂ) m * risingFactorial (n : ℂ) l)) else 0) =
    (if ∀ k : Fin n, colSum A k + rowSum B k = rowSum A k + colSum B k then
      (∏ k ∈ Finset.univ.filter (· < lastIndex hn),
          (((colSum A k + rowSum B k).factorial : ℂ))) *
        (risingFactorial (n : ℂ) (colSum A (lastIndex hn) + rowSum B (lastIndex hn)) /
          (risingFactorial (n : ℂ) (matSum A) * risingFactorial (n : ℂ) (matSum B))) else 0) := by
  intro A B
  by_cases hperm : IsSeqPerm (Fin.append i j') (Fin.append j i')
  · have hbal := (isSeqPerm_append_iff_tupleExpMatrix_balanced i j i' j').mp hperm
    rw [ite_eq_left hperm, ite_eq_left hbal]
    have hmult : ∀ k : Fin n, seqMult k (Fin.append i j') = colSum A k + rowSum B k := fun k ↦ by
      rw [hbal k, rowSum_tupleExpMatrix, colSum_tupleExpMatrix, seqMult_append]
    simp_rw [hmult]; rw [matSum_tupleExpMatrix, matSum_tupleExpMatrix]
  · have hnbal : ¬ ∀ k : Fin n, colSum A k + rowSum B k = rowSum A k + colSum B k :=
      fun hb ↦ hperm ((isSeqPerm_append_iff_tupleExpMatrix_balanced i j i' j').mpr hb)
    rw [ite_eq_right hperm, ite_eq_right hnbal]

/-- Non-circular equivalence (`CollinsMatsumoto20251024.tex:489`) between the universal
index-sequence moment formula and the universal exponent-matrix moment
formula for any matrix-valued function $P$ on $(\alpha, \mu)$. -/
theorem forall_sequence_moment_iff_forall_matrix_moment
    {α : Type*} [MeasurableSpace α] (μ : Measure α) {n : ℕ} (hn : 1 ≤ n)
    (P : α → Matrix (Fin n) (Fin n) ℂ) :
    (∀ (m l : ℕ) (i j : Fin m → Fin n) (i' j' : Fin l → Fin n),
      ∫ x, (∏ r : Fin m, P x (i r) (j r)) *
          (∏ s : Fin l, starRingEnd ℂ (P x (i' s) (j' s))) ∂μ =
        if IsSeqPerm (Fin.append i j') (Fin.append j i') then
          (∏ k ∈ Finset.univ.filter (· < lastIndex hn),
              ((seqMult k (Fin.append i j')).factorial : ℂ)) *
            (risingFactorial (n : ℂ) (seqMult (lastIndex hn) (Fin.append i j')) /
              (risingFactorial (n : ℂ) m * risingFactorial (n : ℂ) l)) else 0) ↔
    (∀ A B : Matrix (Fin n) (Fin n) ℕ,
      ∫ x, (∏ i : Fin n, ∏ j : Fin n, (P x i j) ^ A i j * (starRingEnd ℂ (P x i j)) ^ B i j) ∂μ =
        if ∀ k : Fin n, colSum A k + rowSum B k = rowSum A k + colSum B k then
          (∏ k ∈ Finset.univ.filter (· < lastIndex hn),
              (((colSum A k + rowSum B k).factorial : ℂ))) *
            (risingFactorial (n : ℂ) (colSum A (lastIndex hn) + rowSum B (lastIndex hn)) /
              (risingFactorial (n : ℂ) (matSum A) * risingFactorial (n : ℂ) (matSum B)))
        else 0) := by
  constructor
  · intro hseq A B
    obtain ⟨i, j, hA⟩ := exists_tupleExpMatrix_eq A
    obtain ⟨i', j', hB⟩ := exists_tupleExpMatrix_eq B
    have hint : ∀ x, (∏ r : Fin (matSum A), P x (i r) (j r)) *
        (∏ s : Fin (matSum B), starRingEnd ℂ (P x (i' s) (j' s))) =
        ∏ r : Fin n, ∏ s : Fin n, (P x r s) ^ A r s * (starRingEnd ℂ (P x r s)) ^ B r s :=
      fun x ↦ by rw [prod_mul_conj_eq_tupleExpMatrix_prod _ i j i' j', hA, hB]
    have hrhs := sequence_moment_rhs_eq_tupleExpMatrix_rhs hn i j i' j'
    dsimp only at hrhs; rw [hA, hB] at hrhs
    exact (integral_congr_ae (Filter.Eventually.of_forall hint)).symm.trans
      ((hseq (matSum A) (matSum B) i j i' j').trans hrhs)
  · intro hmat m l i j i' j'
    have hint : ∀ x, (∏ r : Fin m, P x (i r) (j r)) *
        (∏ s : Fin l, starRingEnd ℂ (P x (i' s) (j' s))) =
        ∏ r : Fin n, ∏ s : Fin n, (P x r s) ^ (tupleExpMatrix i j r s) *
          (starRingEnd ℂ (P x r s)) ^ (tupleExpMatrix i' j' r s) :=
      fun x ↦ prod_mul_conj_eq_tupleExpMatrix_prod _ i j i' j'
    exact (integral_congr_ae (Filter.Eventually.of_forall hint)).trans
      ((hmat (tupleExpMatrix i j) (tupleExpMatrix i' j')).trans
        (sequence_moment_rhs_eq_tupleExpMatrix_rhs hn i j i' j').symm)

/-- **Theorem 2.4, unified form** (`\label{thm:momentsP}`, `CollinsMatsumoto20251024.tex:405-426`):
exact sphere moment of $\prod_{r=1}^m p_{i_r, j_r} \prod_{s=1}^l \overline{p_{i'_s, j'_s}}$. -/
theorem rankOneDiffMatrix_moment {n m l : ℕ} (hn : 1 ≤ n)
    (i j : Fin m → Fin n) (i' j' : Fin l → Fin n) :
    ∫ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        (∏ r : Fin m, rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) (i r) (j r)) *
          (∏ s : Fin l,
            starRingEnd ℂ (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) (i' s) (j' s)))
        ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) =
      if IsSeqPerm (Fin.append i j') (Fin.append j i') then
        (∏ k ∈ Finset.univ.filter (· < lastIndex hn),
            ((seqMult k (Fin.append i j')).factorial : ℂ)) *
          (risingFactorial (n : ℂ) (seqMult (lastIndex hn) (Fin.append i j')) /
            (risingFactorial (n : ℂ) m * risingFactorial (n : ℂ) l))
      else 0 :=
  (forall_sequence_moment_iff_forall_matrix_moment
    (uniformSphereMeasure (EuclideanSpace ℂ (Fin n))) hn
    (fun x ↦ rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)))).mpr
    (rankOneDiffMatrix_moment_matrix hn) m l i j i' j'

/-- **Theorem 2.4, vanishing part** (`\label{thm:momentsP}`,
`CollinsMatsumoto20251024.tex:405-416`): when $\bm{i} \sqcup \bm{j}'$ is not a permutation of
$\bm{j} \sqcup \bm{i}'$, the sphere moment vanishes. -/
theorem rankOneDiffMatrix_moment_eq_zero_of_not_isSeqPerm {n m l : ℕ} (hn : 1 ≤ n)
    (i j : Fin m → Fin n) (i' j' : Fin l → Fin n)
    (hnot : ¬ IsSeqPerm (Fin.append i j') (Fin.append j i')) :
    ∫ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        (∏ r : Fin m, rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) (i r) (j r)) *
          (∏ s : Fin l,
            starRingEnd ℂ (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) (i' s) (j' s)))
        ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) = 0 := by
  rw [rankOneDiffMatrix_moment hn, ite_eq_right hnot]

/-- **Theorem 2.4, surviving value** (`\label{thm:momentsP}`,
`CollinsMatsumoto20251024.tex:417-426`): closed-form sphere moment when $\bm{i} \sqcup \bm{j}'$ is
a permutation of $\bm{j} \sqcup \bm{i}'$. -/
theorem rankOneDiffMatrix_moment_eq_of_isSeqPerm {n m l : ℕ} (hn : 1 ≤ n)
    (i j : Fin m → Fin n) (i' j' : Fin l → Fin n)
    (hperm : IsSeqPerm (Fin.append i j') (Fin.append j i')) :
    ∫ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        (∏ r : Fin m, rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) (i r) (j r)) *
          (∏ s : Fin l,
            starRingEnd ℂ (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) (i' s) (j' s)))
        ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) =
      (∏ k ∈ Finset.univ.filter (· < lastIndex hn),
          ((seqMult k (Fin.append i j')).factorial : ℂ)) *
        (risingFactorial (n : ℂ) (seqMult (lastIndex hn) (Fin.append i j')) /
          (risingFactorial (n : ℂ) m * risingFactorial (n : ℂ) l)) := by
  rw [rankOneDiffMatrix_moment hn, ite_eq_left hperm]

/-- **Theorem 2.4, combined surviving form** (`\label{thm:momentsP}`,
`CollinsMatsumoto20251024.tex:417-426`): records both multiplicity equality and the closed-form
sphere moment. -/
theorem rankOneDiffMatrix_moment_of_isSeqPerm {n m l : ℕ} (hn : 1 ≤ n)
    (i j : Fin m → Fin n) (i' j' : Fin l → Fin n)
    (hperm : IsSeqPerm (Fin.append i j') (Fin.append j i')) :
    (∀ k : Fin n, seqMult k (Fin.append i j') = seqMult k (Fin.append j i')) ∧
      ∫ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
          (∏ r : Fin m, rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) (i r) (j r)) *
            (∏ s : Fin l,
              starRingEnd ℂ (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) (i' s) (j' s)))
          ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) =
        (∏ k ∈ Finset.univ.filter (· < lastIndex hn),
            ((seqMult k (Fin.append i j')).factorial : ℂ)) *
          (risingFactorial (n : ℂ) (seqMult (lastIndex hn) (Fin.append i j')) /
            (risingFactorial (n : ℂ) m * risingFactorial (n : ℂ) l)) :=
  ⟨(isSeqPerm_iff_forall_seqMult_eq _ _).mp hperm,
    rankOneDiffMatrix_moment_eq_of_isSeqPerm hn i j i' j' hperm⟩

/-! ### 4. Introduction Example (`L232-235`) and Example 2.5 (`L431-473`) -/

private lemma integral_sphere_congr {n : ℕ}
    {f : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → ℂ}
    (g : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → ℂ) (h : ∀ x, f x = g x) :
    ∫ x, f x ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) =
      ∫ x, g x ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) :=
  integral_congr_ae (Filter.Eventually.of_forall h)

private lemma natCast_add_ne_zero {n c : ℕ} (h : 0 < n + c) : (n : ℂ) + (c : ℂ) ≠ 0 := by
  exact_mod_cast h.ne'

private lemma seqMult_vecEmpty {n : ℕ} (k : Fin n) : seqMult k ![] = 0 := by simp

@[simp] private lemma seqMult_vecCons {m n : ℕ} (k a : Fin n) (u : Fin m → Fin n) :
    seqMult k (Matrix.vecCons a u) = (if a = k then 1 else 0) + seqMult k u := by
  rw [seqMult_def, seqMult_def, Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
  simp; by_cases hak : a = k <;> simp [hak]

/-- Prefix diagonal norm-square moment (`CollinsMatsumoto20251024.tex:232-235`): for $k < n$,
$\mathbb{E}[|p_{11} \cdots p_{kk}|^2] = 2^k / \prod_{j=0}^{k-1} (n + j)^2$. -/
theorem rankOneDiffMatrix_diag_prefix_norm_sq_moment {n k : ℕ} (hkn : k < n) :
    ∫ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        (∏ r : Fin k, ((‖rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n))
          (Fin.castLE hkn.le r) (Fin.castLE hkn.le r)‖ : ℂ) ^ 2))
        ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) =
      (2 : ℂ) ^ k / ∏ j ∈ Finset.range k, ((n : ℂ) + (j : ℂ)) ^ 2 := by
  have hn : 1 ≤ n := by omega
  let idx : Fin k → Fin n := Fin.castLE hkn.le
  refine Eq.trans (integral_sphere_congr (fun x ↦
    (∏ r : Fin k, rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) (idx r) (idx r)) *
      ∏ r : Fin k, starRingEnd ℂ (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) (idx r) (idx r)))
    fun x ↦ by simp_rw [ofReal_norm_sq_eq_mul_conj]; exact Finset.prod_mul_distrib) ?_
  rw [rankOneDiffMatrix_moment_eq_of_isSeqPerm hn idx idx idx idx (isSeqPerm_refl _)]
  have hmult : ∀ s : Fin n, seqMult s idx = if s.1 < k then 1 else 0 := fun s ↦ by
    rw [seqMult_def]; split_ifs with hs
    · rw [Finset.card_eq_one]; refine ⟨⟨s.1, hs⟩, ?_⟩; ext r; simp [idx, Fin.ext_iff]
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro r _ h
      have := congrArg Fin.val h; simp only [idx, Fin.val_castLE] at this; omega
  have hlast_zero : seqMult (lastIndex hn) (Fin.append idx idx) = 0 := by
    rw [seqMult_append, hmult, lastIndex_val, ite_eq_right (by omega)]
  have hprod : (∏ s ∈ Finset.univ.filter (· < lastIndex hn),
      ((seqMult s (Fin.append idx idx)).factorial : ℂ)) = (2 : ℂ) ^ k := by
    have hsub : (Finset.univ.image idx) ⊆ Finset.univ.filter (· < lastIndex hn) := fun s hs ↦ by
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hs; rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩; rw [Fin.lt_def, lastIndex_val]; simp [idx, Fin.val_castLE]
      omega
    rw [← Finset.prod_subset hsub]
    · rw [Finset.prod_image fun a _ b _ hab ↦ (Fin.castLE_injective hkn.le) hab,
        Finset.prod_congr rfl fun r _ ↦ (by
          rw [seqMult_append, hmult]; simp [idx, Fin.val_castLE, r.isLt] :
            ((seqMult (idx r) (Fin.append idx idx)).factorial : ℂ) = 2),
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    · intro s _ hs_not
      have hge : ¬ s.1 < k := fun hlt ↦ hs_not (Finset.mem_image.mpr
        ⟨⟨s.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      rw [seqMult_append, hmult, ite_eq_right hge]; simp
  have hden : risingFactorial (n : ℂ) k * risingFactorial (n : ℂ) k =
      ∏ j ∈ Finset.range k, ((n : ℂ) + (j : ℂ)) ^ 2 := by
    rw [risingFactorial_def, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ (sq _).symm
  rw [hprod, hlast_zero, risingFactorial_zero, hden, mul_one_div]

/-- **Example 2.5 (1)** (`CollinsMatsumoto20251024.tex:433-446`): for $n > 1$, both
$\mathbb{E}[|p_{11}|^4 |p_{nn}|^2]$ and
$\mathbb{E}[p_{11}^2 p_{nn} \overline{p_{11}}^2 \overline{p_{nn}}]$ equal
$24 / (n(n+1)(n+2)^2)$. -/
theorem rankOneDiffMatrix_example_one {n : ℕ} (hn : 1 < n) :
    let i₀ : Fin n := ⟨0, by omega⟩; let l : Fin n := lastIndex (by omega)
    (∫ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        ((‖rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) i₀ i₀‖ : ℂ) ^ 4) *
          ((‖rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) l l‖ : ℂ) ^ 2)
        ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) =
      24 / ((n : ℂ) * ((n : ℂ) + 1) * ((n : ℂ) + 2) ^ 2)) ∧
    (∫ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) i₀ i₀) ^ 2 *
          rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) l l *
          (starRingEnd ℂ (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) i₀ i₀)) ^ 2 *
          starRingEnd ℂ (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) l l)
        ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) =
      24 / ((n : ℂ) * ((n : ℂ) + 1) * ((n : ℂ) + 2) ^ 2)) := by
  intro i₀ l; have hn1 : 1 ≤ n := by omega
  have hi₀_lt : i₀ < l := by rw [Fin.lt_def, lastIndex_val]; dsimp [i₀]; omega
  have hconj_form : ∫ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) i₀ i₀) ^ 2 *
        rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) l l *
        (starRingEnd ℂ (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) i₀ i₀)) ^ 2 *
        starRingEnd ℂ (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) l l)
      ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) =
      24 / ((n : ℂ) * ((n : ℂ) + 1) * ((n : ℂ) + 2) ^ 2) := by
    let u : Fin 3 → Fin n := ![i₀, i₀, l]
    refine Eq.trans (integral_sphere_congr (fun x ↦
      (∏ r : Fin 3, rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) (u r) (u r)) *
        ∏ s : Fin 3, starRingEnd ℂ (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) (u s) (u s)))
      fun x ↦ by
        simp only [u, Fin.prod_univ_succ, Fin.prod_univ_zero, Matrix.cons_val_zero,
          Matrix.cons_val_succ]; ring) ?_
    rw [rankOneDiffMatrix_moment_eq_of_isSeqPerm hn1 u u u u (isSeqPerm_refl _)]
    have hprod : (∏ k ∈ Finset.univ.filter (· < l),
        ((seqMult k (Fin.append u u)).factorial : ℂ)) = 24 := by
      rw [Finset.prod_eq_single i₀]
      · dsimp only [u]; simp only [seqMult_append, seqMult_vecCons, seqMult_vecEmpty, ↓reduceIte,
          ite_eq_right (ne_of_gt hi₀_lt)]; norm_num
      · intro k hk hne; dsimp only [u]; simp [hne.symm, ne_of_gt (Finset.mem_filter.mp hk).2]
      · intro h; simp [hi₀_lt] at h
    have hl_mult : seqMult l (Fin.append u u) = 2 := by dsimp only [u]; simp [ne_of_lt hi₀_lt]
    have hrf3 : risingFactorial (n : ℂ) 3 = risingFactorial (n : ℂ) 2 * ((n : ℂ) + 2) := by
      simpa using risingFactorial_succ (n : ℂ) 2
    have hrf2 : risingFactorial (n : ℂ) 2 = (n : ℂ) * ((n : ℂ) + 1) := by
      rw [risingFactorial_succ, risingFactorial_one]; simp
    rw [hprod, hl_mult, hrf3, hrf2]
    field_simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0),
      natCast_add_ne_zero (c := 1) (by omega), natCast_add_ne_zero (c := 2) (by omega)]
  refine ⟨Eq.trans (integral_sphere_congr _ fun x ↦ ?_) hconj_form, hconj_form⟩
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, ofReal_norm_sq_eq_mul_conj, ofReal_norm_sq_eq_mul_conj]
  ring

/-- **Example 2.5 (2)** (`CollinsMatsumoto20251024.tex:447-458`): for $n > 2$,
$\mathbb{E}[p_{12}^2 p_{n1}^2 p_{nn}^3 \overline{p_{n2}}^2] = 4 / (n(n+1)(n+5)(n+6))$. -/
theorem rankOneDiffMatrix_example_two {n : ℕ} (hn : 2 < n) :
    let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
    let l : Fin n := lastIndex (by omega)
    ∫ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) i₀ i₁) ^ 2 *
          (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) l i₀) ^ 2 *
          (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) l l) ^ 3 *
          (starRingEnd ℂ (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) l i₁)) ^ 2
        ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) =
      4 / ((n : ℂ) * ((n : ℂ) + 1) * ((n : ℂ) + 5) * ((n : ℂ) + 6)) := by
  intro i₀ i₁ l; have hn1 : 1 ≤ n := by omega
  have hi₀_lt : i₀ < l := by rw [Fin.lt_def, lastIndex_val]; dsimp [i₀]; omega
  have hi₁_lt : i₁ < l := by rw [Fin.lt_def, lastIndex_val]; dsimp [i₁]; omega
  have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  let i : Fin 7 → Fin n := ![i₀, i₀, l, l, l, l, l]
  let j : Fin 7 → Fin n := ![i₁, i₁, i₀, i₀, l, l, l]
  let i' : Fin 2 → Fin n := ![l, l]; let j' : Fin 2 → Fin n := ![i₁, i₁]
  have hperm : IsSeqPerm (Fin.append i j') (Fin.append j i') := by
    rw [isSeqPerm_iff_forall_seqMult_eq]; intro k; dsimp only [i, j, i', j']
    simp only [seqMult_append, seqMult_vecCons, seqMult_vecEmpty]; ring
  refine Eq.trans (integral_sphere_congr (fun x ↦
    (∏ r : Fin 7, rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) (i r) (j r)) *
      ∏ s : Fin 2, starRingEnd ℂ (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) (i' s) (j' s)))
    fun x ↦ by simp only [i, j, i', j', Fin.prod_univ_succ, Fin.prod_univ_zero,
      Matrix.cons_val_zero, Matrix.cons_val_succ]; ring) ?_
  rw [rankOneDiffMatrix_moment_eq_of_isSeqPerm hn1 i j i' j' hperm]
  have hprod : (∏ k ∈ Finset.univ.filter (· < l),
      ((seqMult k (Fin.append i j')).factorial : ℂ)) = 4 := by
    rw [← Finset.mul_prod_erase _ _ (by simp [hi₀_lt] : i₀ ∈ Finset.univ.filter (· < l)),
      ← Finset.mul_prod_erase _ _
        (by simp [hi₀₁.symm, hi₁_lt] : i₁ ∈ (Finset.univ.filter (· < l)).erase i₀)]
    have hrest : (∏ k ∈ ((Finset.univ.filter (· < l)).erase i₀).erase i₁,
        ((seqMult k (Fin.append i j')).factorial : ℂ)) = 1 := Finset.prod_eq_one fun k hk ↦ by
      obtain ⟨hk₁, hk'⟩ := Finset.mem_erase.mp hk; obtain ⟨hk₀, hk''⟩ := Finset.mem_erase.mp hk'
      dsimp only [i, j']; simp [Ne.symm hk₀, Ne.symm hk₁, ne_of_gt (Finset.mem_filter.mp hk'').2]
    rw [hrest, mul_one]; dsimp only [i, j']
    simp only [seqMult_append, seqMult_vecCons, seqMult_vecEmpty, ↓reduceIte,
      ite_eq_right (ne_of_gt hi₀_lt), ite_eq_right hi₀₁.symm, ite_eq_right hi₀₁,
      ite_eq_right (ne_of_gt hi₁_lt)]; norm_num
  have hl_mult : seqMult l (Fin.append i j') = 5 := by
    dsimp only [i, j']; simp [ne_of_lt hi₀_lt, ne_of_lt hi₁_lt]
  have hrf7 : risingFactorial (n : ℂ) 7 =
      risingFactorial (n : ℂ) 5 * (((n : ℂ) + 5) * ((n : ℂ) + 6)) := by
    rw [risingFactorial_succ (n : ℂ) 6, risingFactorial_succ (n : ℂ) 5]; push_cast; ring
  have hrf2 : risingFactorial (n : ℂ) 2 = (n : ℂ) * ((n : ℂ) + 1) := by
    rw [risingFactorial_succ, risingFactorial_one]; simp
  rw [hprod, hl_mult, hrf7, hrf2]
  field_simp [risingFactorial_natCast_ne_zero hn1 5, Nat.cast_ne_zero.mpr (by omega : n ≠ 0),
    natCast_add_ne_zero (c := 1) (by omega), natCast_add_ne_zero (c := 5) (by omega),
    natCast_add_ne_zero (c := 6) (by omega)]

/-- **Example 2.5 (3)** (`CollinsMatsumoto20251024.tex:459-471`): for $n > 3$,
$\mathbb{E}[p_{12} p_{21} p_{nn}^4 \overline{p_{33}}^2 \overline{p_{nn}}^3] =
2(n+6) / (n(n+1)(n+2)(n+3)(n+4))$. -/
theorem rankOneDiffMatrix_example_three {n : ℕ} (hn : 3 < n) :
    let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
    let i₂ : Fin n := ⟨2, by omega⟩; let l : Fin n := lastIndex (by omega)
    ∫ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) i₀ i₁ *
          rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) i₁ i₀ *
          (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) l l) ^ 4 *
          (starRingEnd ℂ (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) i₂ i₂)) ^ 2 *
          (starRingEnd ℂ (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) l l)) ^ 3
        ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) =
      2 * ((n : ℂ) + 6) /
        ((n : ℂ) * ((n : ℂ) + 1) * ((n : ℂ) + 2) * ((n : ℂ) + 3) * ((n : ℂ) + 4)) := by
  intro i₀ i₁ i₂ l; have hn1 : 1 ≤ n := by omega
  have hi₀_lt : i₀ < l := by rw [Fin.lt_def, lastIndex_val]; dsimp [i₀]; omega
  have hi₁_lt : i₁ < l := by rw [Fin.lt_def, lastIndex_val]; dsimp [i₁]; omega
  have hi₂_lt : i₂ < l := by rw [Fin.lt_def, lastIndex_val]; dsimp [i₂]; omega
  have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have hi₀₂ : i₀ ≠ i₂ := by simp [i₀, i₂, Fin.ext_iff]
  have hi₁₂ : i₁ ≠ i₂ := by simp [i₁, i₂, Fin.ext_iff]
  let i : Fin 6 → Fin n := ![i₀, i₁, l, l, l, l]; let j : Fin 6 → Fin n := ![i₁, i₀, l, l, l, l]
  let i' : Fin 5 → Fin n := ![i₂, i₂, l, l, l]
  have hperm : IsSeqPerm (Fin.append i i') (Fin.append j i') := by
    rw [isSeqPerm_iff_forall_seqMult_eq]; intro k; dsimp only [i, j, i']
    simp only [seqMult_append, seqMult_vecCons, seqMult_vecEmpty]; ring
  refine Eq.trans (integral_sphere_congr (fun x ↦
    (∏ r : Fin 6, rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) (i r) (j r)) *
      ∏ s : Fin 5, starRingEnd ℂ (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) (i' s) (i' s)))
    fun x ↦ by simp only [i, j, i', Fin.prod_univ_succ, Fin.prod_univ_zero, Matrix.cons_val_zero,
      Matrix.cons_val_succ]; ring) ?_
  rw [rankOneDiffMatrix_moment_eq_of_isSeqPerm hn1 i j i' i' hperm]
  have hprod : (∏ k ∈ Finset.univ.filter (· < l),
      ((seqMult k (Fin.append i i')).factorial : ℂ)) = 2 := by
    rw [Finset.prod_eq_single i₂]
    · dsimp only [i, i']; simp only [seqMult_append, seqMult_vecCons, seqMult_vecEmpty, ↓reduceIte,
        ite_eq_right hi₀₂, ite_eq_right hi₁₂, ite_eq_right (ne_of_gt hi₂_lt)]; norm_num
    · intro k hk hne₂; have hkl : k < l := (Finset.mem_filter.mp hk).2
      have hle1 : seqMult k (Fin.append i i') ≤ 1 := by
        dsimp only [i, i']; simp only [seqMult_append, seqMult_vecCons, seqMult_vecEmpty,
          ite_eq_right hne₂.symm, ite_eq_right (ne_of_gt hkl), add_zero]
        by_cases hk₀ : i₀ = k <;> by_cases hk₁ : i₁ = k <;>
          first | exact absurd (hk₀.trans hk₁.symm) hi₀₁ | simp [hk₀, hk₁]
      rcases hseq : seqMult k (Fin.append i i') with _ | _ | m
      · simp
      · simp
      · omega
    · intro h; simp [hi₂_lt] at h
  have hl_mult : seqMult l (Fin.append i i') = 7 := by
    dsimp only [i, i']; simp [ne_of_lt hi₀_lt, ne_of_lt hi₁_lt, ne_of_lt hi₂_lt]
  have hrf7 : risingFactorial (n : ℂ) 7 = risingFactorial (n : ℂ) 6 * ((n : ℂ) + 6) := by
    simpa using risingFactorial_succ (n : ℂ) 6
  have hrf5 : risingFactorial (n : ℂ) 5 =
      (n : ℂ) * ((n : ℂ) + 1) * ((n : ℂ) + 2) * ((n : ℂ) + 3) * ((n : ℂ) + 4) := by
    simp only [risingFactorial_succ, risingFactorial_zero]; push_cast; ring
  rw [hprod, hl_mult, hrf7, mul_div_mul_left _ _ (risingFactorial_natCast_ne_zero hn1 6), hrf5,
    mul_div_assoc]

end Papers.arxiv_2510_21186

end
