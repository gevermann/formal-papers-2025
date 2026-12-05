module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aidan Tiruvan, "Robust Randomized Low-Rank
   Approximation with Row-Wise Outlier Detection", arXiv:2504.02432 (v1),
   https://arxiv.org/abs/2504.02432. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_02432.SubmatrixBounds

/-!
# Section 4 Joint Non-Vacuity and Theorem 4.1 Disproofs

This module formalizes the joint non-vacuity witness and standard-Lean-axioms disproofs for
Section 4 Theorem 4.1 (`\label{thm:main}`, `main.tex:444–493`) and Appendix A.2 Theorem 4.1
Restated (`\label{app:theorem4.1}`, `main.tex:1013–1042`, Table 2 `\label{tab:constants}`,
`main.tex:1100–1124`) of `arXiv:2504.02432v1` (while sound submatrix Frobenius/rank properties,
zeroed-row truncated-SVD and Step 3b Stage-B lemmas, Eckart–Young/Wedin perturbation bounds, and
the Appendix A.4 worked example live in `Papers/arxiv_2504_02432/SubmatrixBounds.lean`):

1. **Joint non-vacuity of the standing and local hypotheses** (`main.tex:65–147, 152–173,
   375–395, 444–493`):
   `exists_nonvacuous_theorem_main_hypotheses`, witnessing joint satisfiability of all Section 2,
   Lemma 3.1, Lemma 3.2, and Theorem 4.1 hypotheses on a non-degenerate rank-`1` matrix in
   `Matrix (Fin 3) (Fin n) ℝ` for every column dimension `n ≥ 2` (`B.rank = 1`,
   `((advRows S_clean).card : ℝ) = α * 3`).
2. **Disproofs of Theorem 4.1 and Appendix A.2**:
   `thm_main_appendix_restated_refuted`, `thm_main_refuted`,
   `thm_main_gaussian_prob_refuted`, and `thm_main_refuted_arbitrary_psi`, proving under standard
   Lean axioms on a full `Matrix (Fin 3) (Fin n) ℝ` (`n ≥ 2 > k = 1`) rank-`1` witness
   (`B.rank = 1`, `(advRows S_clean).Nonempty`, `((advRows S_clean).card : ℝ) = α * 3`,
   admitting a zero-distortion JL sketch `Ψ₀`, and recovering `retainedRows = S_clean` under both
   all-row and clean-row-only median/MAD thresholds for every `(1 ± ε)`-JL sketch `Ψ ∈ ℝ^{n × s}`)
   that the claimed full-matrix recovery bound
   $$\|B - \widetilde{B}\|_F \le (1 + \varepsilon)\|B - B_k\|_F +
     C_1 \frac{\delta^2}{\min_{i \in S_{\mathrm{clean}}} \|B_{i,:}\|_2} +
     C_2 \psi(\alpha, \gamma, \varepsilon)$$
   fails for **every** sketch dimension `s : ℕ`, **every** projection matrix
   `Ψ : Matrix (Fin n) (Fin s) ℝ`, **every** best rank-`1` approximation `B_tilde` of
   `filterRows A S_ret` (including `robustLowRankApprox A S_ret 1`), and even **arbitrary**
   universal error functions `ψ : ℝ → ℝ → ℝ → ℝ` (and with `jlGaussianMatrixMeasure` probability
   `0` for every `s : ℕ` and `δ' < 1`, while `algSketchDim 3 α ε δ₀' ≤ s₀` holds at `s₀ = 1600`,
   giving genuine dimensionality reduction `s₀ < n` for `n > 1600`).

## Main declarations

- `Papers.arxiv_2504_02432.exists_nonvacuous_theorem_main_hypotheses`.
- `Papers.arxiv_2504_02432.thm_main_appendix_restated_refuted`,
  `Papers.arxiv_2504_02432.thm_main_refuted`,
  `Papers.arxiv_2504_02432.thm_main_gaussian_prob_refuted`,
  `Papers.arxiv_2504_02432.thm_main_refuted_arbitrary_psi`.

## Source correspondence

- `main.tex` (`arXiv:2504.02432v1`):
  - Section 4, Theorem 4.1 (`\label{thm:main}`, `main.tex:444–493`) and Appendix A.2, Theorem 4.1
    Restated (`\label{app:theorem4.1}`, `main.tex:1013–1042`, Table 2 `\label{tab:constants}`,
    `main.tex:1100–1124`):
    `exists_nonvacuous_theorem_main_hypotheses`, `thm_main_appendix_restated_refuted`,
    `thm_main_refuted`, `thm_main_gaussian_prob_refuted`, `thm_main_refuted_arbitrary_psi`.

## Formalization Notes

In Theorem 4.1 (`\label{thm:main}`, `main.tex:444–493`) and Appendix A.2
(`\label{app:theorem4.1}`, `main.tex:1016–1042`), the clean-row noise perturbation term is written
with the dimensionally inconsistent scaling
$\delta^2 / \min_{i \in S_{\mathrm{clean}}} \|B_{i,:}\|_2$ instead of the Euclidean noise norm
$\sqrt{|S_{\mathrm{clean}}|}\,\delta$ from `main.tex:516`. As shown in
`thm_main_appendix_restated_refuted`, `thm_main_refuted`, `thm_main_gaussian_prob_refuted`, and
`thm_main_refuted_arbitrary_psi`, even when $\mathrm{rank}(B) = 1 \le k$ (so $\|B - B_k\|_F = 0$),
taking $\delta = 1$ with $\kappa$ and $\Delta$ large gives $\|B - \widetilde{B}\|_F \ge \sqrt{2}$
while $\delta^2 / \min \|B_{i,:}\|_2$ and $\psi(\alpha, \gamma, \varepsilon)$ vanish, and taking
$B_{i,:} = M^2 e_1^\top$, $N_{i,:} = M e_1^\top$ with $\delta = \kappa = M$, $\Delta = M^2$, and
$\gamma = 1$ forces $\|B - \widetilde{B}\|_F \ge \sqrt{2} M$ while
$\delta^2 / \min \|B_{i,:}\|_2 = \gamma = 1$, refuting any bound of the stated form even for
arbitrary functions $\psi$. See `SubmatrixBounds.lean` and `README.md#formalization-notes`.
-/

public section

open scoped BigOperators Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2504_02432

/-! ### 1. Concrete `Fin 3` and `embedCol0` helpers for non-vacuity and disproofs -/

section Fin3CounterexampleHelpers

private def cleanFin3 : Finset (Fin 3) := {0, 1}

private lemma cleanFin3_nonempty : cleanFin3.Nonempty :=
  ⟨0, by decide⟩

private lemma card_cleanFin3 : cleanFin3.card = 2 := by
  decide

private lemma advRows_cleanFin3 : advRows cleanFin3 = {2} := by
  rw [advRows_def]
  decide

private lemma card_advRows_cleanFin3 : (advRows cleanFin3).card = 1 := by
  rw [advRows_cleanFin3]
  decide

private lemma advRows_cleanFin3_nonempty : (advRows cleanFin3).Nonempty := by
  rw [advRows_cleanFin3]
  exact ⟨2, by decide⟩

private lemma sampleThreshold_of_subset_eq {m : ℕ} [NeZero m] {r : Fin m → ℝ}
    {S : Finset (Fin m)} {α v : ℝ} (hα : α < 1 / 2)
    (hcard : (1 - α) * (m : ℝ) ≤ (S.card : ℝ)) (hr : ∀ i ∈ S, r i = v) (c : ℝ) :
    sampleThreshold r c = v := by
  have hmed_le : |medianEst r - v| ≤ 0 := by
    rw [medianEst_def]
    refine ProbabilityTheory.abs_centralSampleMedian_sub_le hα hcard fun i hi ↦ ?_
    rw [hr i hi, sub_self, abs_zero]
  have hmed : medianEst r = v := sub_eq_zero.mp (abs_nonpos_iff.mp hmed_le)
  have hmad_le : |unscaledMAD r - 0| ≤ 0 := by
    rw [unscaledMAD_def]
    refine ProbabilityTheory.abs_centralSampleMedian_sub_le hα hcard fun i hi ↦ ?_
    rw [hr i hi, hmed, sub_self, abs_zero, sub_zero, abs_zero]
  have hmad : unscaledMAD r = 0 := by
    simpa using abs_nonpos_iff.mp hmad_le
  rw [sampleThreshold_def, scaledMAD_def, hmed, hmad, mul_zero, mul_zero, add_zero]

private lemma sampleThreshold_of_eq_on_cleanFin3 {r : Fin 3 → ℝ} {v : ℝ}
    (hr : ∀ i ∈ cleanFin3, r i = v) (c : ℝ) :
    sampleThreshold r c = v := by
  refine sampleThreshold_of_subset_eq (α := 1 / 3) (by norm_num) ?_ hr c
  rw [card_cleanFin3]
  norm_num

private lemma sampleThreshold_of_const_fin2 {r : Fin 2 → ℝ} {v : ℝ}
    (hr : ∀ i : Fin 2, r i = v) (c : ℝ) :
    sampleThreshold r c = v := by
  refine sampleThreshold_of_subset_eq (S := Finset.univ) (α := 0) (by norm_num) ?_
    (fun i _ ↦ hr i) c
  simp

/-- If `r : Fin 3 → ℝ` takes value `v` on `cleanFin3 = {0, 1}` and satisfies `v < r 2`, then
`retainedRows r v = cleanFin3`. -/
private lemma retainedRows_eq_cleanFin3_of_lt {r : Fin 3 → ℝ} {v : ℝ}
    (hr : ∀ i ∈ cleanFin3, r i = v) (h2 : v < r 2) :
    retainedRows r v = cleanFin3 := by
  ext i
  rw [mem_retainedRows]
  fin_cases i
  · have h0 : (0 : Fin 3) ∈ cleanFin3 := by decide
    simp [h0, hr 0 h0]
  · have h1 : (1 : Fin 3) ∈ cleanFin3 := by decide
    simp [h1, hr 1 h1]
  · have h2not : (2 : Fin 3) ∉ cleanFin3 := by decide
    simp [h2not, not_le.mpr h2]

private lemma rowNorm_fin1_eq_abs (M : Matrix (Fin 3) (Fin 1) ℝ) (i : Fin 3) :
    rowNorm M i = |M i 0| := by
  have hsq : rowNorm M i ^ 2 = |M i 0| ^ 2 := by
    rw [rowNorm_sq_eq_sum, Fin.sum_univ_one, sq_abs]
  exact (sq_eq_sq₀ (rowNorm_nonneg M i) (abs_nonneg _)).mp hsq

private lemma rowNorm_fin1_of_nonneg (M : Matrix (Fin 3) (Fin 1) ℝ) (i : Fin 3)
    (h : 0 ≤ M i 0) :
    rowNorm M i = M i 0 := by
  rw [rowNorm_fin1_eq_abs, abs_of_nonneg h]

/-- Clean signal matrix `B(b) ∈ ℝ^{3 × 1}` with value `b` on `cleanFin3 = {0, 1}` and `0` on row
`2`. -/
private def scaledSignalB (b : ℝ) : Matrix (Fin 3) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i ∈ cleanFin3 then b else 0

/-- Noise/corruption matrix `N(b, δ, Δ) ∈ ℝ^{3 × 1}` with value `δ` on `cleanFin3 = {0, 1}` and
`b + Δ` on adversarial row `2`. -/
private def scaledNoiseN (b δ Δ : ℝ) : Matrix (Fin 3) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i ∈ cleanFin3 then δ else b + Δ

private lemma rowNorm_scaledSignalB_of_mem {b : ℝ} (hb : 0 ≤ b) {i : Fin 3}
    (hi : i ∈ cleanFin3) :
    rowNorm (scaledSignalB b) i = b := by
  rw [rowNorm_fin1_of_nonneg]
  · simp [scaledSignalB, hi]
  · simp [scaledSignalB, hi, hb]

private lemma maxCleanRowNorm_scaledSignalB {b : ℝ} (hb : 0 ≤ b) :
    maxCleanRowNorm (scaledSignalB b) cleanFin3 = b := by
  refine le_antisymm ?_ ?_
  · rw [maxCleanRowNorm_le_iff (scaledSignalB b) cleanFin3_nonempty]
    intro i hi
    rw [rowNorm_scaledSignalB_of_mem hb hi]
  · have h0 : (0 : Fin 3) ∈ cleanFin3 := by decide
    have hle := rowNorm_le_maxCleanRowNorm (scaledSignalB b) h0
    rwa [rowNorm_scaledSignalB_of_mem hb h0] at hle

private lemma minCleanRowNorm_scaledSignalB {b : ℝ} (hb : 0 ≤ b) :
    minCleanRowNorm (scaledSignalB b) cleanFin3 = b := by
  refine le_antisymm ?_ ?_
  · have h0 : (0 : Fin 3) ∈ cleanFin3 := by decide
    have hle := minCleanRowNorm_le_rowNorm (scaledSignalB b) h0
    rwa [rowNorm_scaledSignalB_of_mem hb h0] at hle
  · rw [le_minCleanRowNorm_iff (scaledSignalB b) cleanFin3_nonempty]
    intro i hi
    rw [rowNorm_scaledSignalB_of_mem hb hi]

private lemma rowNorm_scaledNoiseN_of_mem {b δ Δ : ℝ} (hδ : 0 ≤ δ) {i : Fin 3}
    (hi : i ∈ cleanFin3) :
    rowNorm (scaledNoiseN b δ Δ) i = δ := by
  rw [rowNorm_fin1_of_nonneg] <;> simp [scaledNoiseN, hi, hδ]

private lemma rowNorm_scaledA_of_mem {b δ Δ : ℝ} (hb : 0 ≤ b) (hδ : 0 ≤ δ) {i : Fin 3}
    (hi : i ∈ cleanFin3) :
    rowNorm (scaledSignalB b + scaledNoiseN b δ Δ) i = b + δ := by
  rw [rowNorm_fin1_of_nonneg]
  · simp [scaledSignalB, scaledNoiseN, hi]
  · simp [scaledSignalB, scaledNoiseN, hi]
    linarith

private lemma rowNorm_scaledA_of_mem_advRows {b δ Δ : ℝ} (hb : 0 ≤ b) (hΔ : 0 ≤ Δ)
    {j : Fin 3} (hj : j ∈ advRows cleanFin3) :
    rowNorm (scaledSignalB b + scaledNoiseN b δ Δ) j = b + Δ := by
  have hjnot : j ∉ cleanFin3 := mem_advRows.mp hj
  rw [rowNorm_fin1_of_nonneg]
  · simp [scaledSignalB, scaledNoiseN, hjnot]
  · simp [scaledSignalB, scaledNoiseN, hjnot]
    linarith

/-- Isometric embedding of `Matrix (Fin 3) (Fin 1) ℝ` into the first column of
`Matrix (Fin 3) (Fin n) ℝ` for arbitrary `n : ℕ`. -/
private def embedCol0 {n : ℕ} (M : Matrix (Fin 3) (Fin 1) ℝ) : Matrix (Fin 3) (Fin n) ℝ :=
  M * Matrix.of (fun _ (j : Fin n) ↦ if (j : ℕ) = 0 then (1 : ℝ) else 0)

private lemma embedCol0_apply {n : ℕ} (M : Matrix (Fin 3) (Fin 1) ℝ) (i : Fin 3) (j : Fin n) :
    embedCol0 M i j = if (j : ℕ) = 0 then M i 0 else 0 := by
  simp [embedCol0, Matrix.mul_apply]

private lemma embedCol0_add {n : ℕ} (M₁ M₂ : Matrix (Fin 3) (Fin 1) ℝ) :
    embedCol0 (n := n) (M₁ + M₂) = embedCol0 M₁ + embedCol0 M₂ :=
  Matrix.add_mul M₁ M₂ _

private lemma filterRows_embedCol0 {n : ℕ} (M : Matrix (Fin 3) (Fin 1) ℝ)
    (S_ret : Finset (Fin 3)) :
    filterRows (embedCol0 (n := n) M) S_ret = embedCol0 (filterRows M S_ret) := by
  ext i j
  simp only [filterRows_apply, embedCol0_apply]
  split_ifs <;> rfl

private lemma rowNorm_embedCol0 {n : ℕ} (hn : 1 ≤ n) (M : Matrix (Fin 3) (Fin 1) ℝ) (i : Fin 3) :
    rowNorm (embedCol0 (n := n) M) i = rowNorm M i := by
  have hsq : rowNorm (embedCol0 (n := n) M) i ^ 2 = rowNorm M i ^ 2 := by
    rw [rowNorm_sq_eq_sum, rowNorm_sq_eq_sum, Fin.sum_univ_one]
    rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
    · simp [embedCol0_apply]
    · intro j _ hj
      have hj0 : (j : ℕ) ≠ 0 := fun h0 ↦ hj (Fin.ext h0)
      simp [embedCol0_apply, hj0]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  exact (sq_eq_sq₀ (rowNorm_nonneg _ i) (rowNorm_nonneg M i)).mp hsq

private lemma maxCleanRowNorm_embedCol0 {n : ℕ} (hn : 1 ≤ n) (M : Matrix (Fin 3) (Fin 1) ℝ) :
    maxCleanRowNorm (embedCol0 (n := n) M) cleanFin3 = maxCleanRowNorm M cleanFin3 := by
  rw [maxCleanRowNorm_eq_sup' _ cleanFin3_nonempty, maxCleanRowNorm_eq_sup' _ cleanFin3_nonempty]
  exact Finset.sup'_congr cleanFin3_nonempty rfl fun i _ ↦ rowNorm_embedCol0 hn M i

private lemma minCleanRowNorm_embedCol0 {n : ℕ} (hn : 1 ≤ n) (M : Matrix (Fin 3) (Fin 1) ℝ) :
    minCleanRowNorm (embedCol0 (n := n) M) cleanFin3 = minCleanRowNorm M cleanFin3 := by
  rw [minCleanRowNorm_eq_inf' _ cleanFin3_nonempty, minCleanRowNorm_eq_inf' _ cleanFin3_nonempty]
  exact Finset.inf'_congr cleanFin3_nonempty rfl fun i _ ↦ rowNorm_embedCol0 hn M i

private lemma rank_embedCol0_le_one {n : ℕ} (M : Matrix (Fin 3) (Fin 1) ℝ) :
    (embedCol0 (n := n) M).rank ≤ 1 :=
  (Matrix.rank_mul_le_left _ _).trans (by simpa using M.rank_le_card_width)

private lemma rank_embedCol0_eq_one {n : ℕ} (hn : 1 ≤ n) (M : Matrix (Fin 3) (Fin 1) ℝ)
    (hM : ∃ i : Fin 3, M i 0 ≠ 0) :
    (embedCol0 (n := n) M).rank = 1 := by
  have hle := rank_embedCol0_le_one (n := n) M
  have hpos : 0 < (embedCol0 (n := n) M).rank := by
    rw [Matrix.rank, Module.finrank_pos_iff]
    rcases hM with ⟨i, hi⟩
    let x : Fin n → ℝ := Pi.single ⟨0, hn⟩ (1 : ℝ)
    refine ⟨⟨⟨(embedCol0 (n := n) M).mulVecLin x, LinearMap.mem_range.mpr ⟨x, rfl⟩⟩, 0, ?_⟩⟩
    intro hzero
    have heval := congrArg (fun v ↦ v.1 i) hzero
    have hmul : (embedCol0 (n := n) M).mulVecLin x i = M i 0 := by
      rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single ⟨0, hn⟩]
      · simp [x, embedCol0_apply]
      · intro j _ hj
        simp [x, hj]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    simp only [ZeroMemClass.coe_zero, Pi.zero_apply] at heval
    exact hi (hmul.symm.trans heval)
  omega

private lemma frobenius_norm_embedCol0_sub_truncatedSVD {n : ℕ} (M : Matrix (Fin 3) (Fin 1) ℝ) :
    ‖embedCol0 (n := n) M - (embedCol0 (n := n) M).truncatedSVD 1‖ = 0 := by
  rw [PaperLib.Matrix.truncatedSVD_eq_self_of_rank_le (rank_embedCol0_le_one M), sub_self,
    norm_zero]

private lemma rowNorm_sketchMatrix_embedCol0 {n s : ℕ} (hn : 1 ≤ n) (M : Matrix (Fin 3) (Fin 1) ℝ)
    (Ψ : Matrix (Fin n) (Fin s) ℝ) (i : Fin 3) :
    rowNorm (sketchMatrix (embedCol0 (n := n) M) Ψ) i = rowNorm M i * rowNorm Ψ ⟨0, hn⟩ := by
  have hsq : rowNorm (sketchMatrix (embedCol0 (n := n) M) Ψ) i ^ 2 =
      (rowNorm M i * rowNorm Ψ ⟨0, hn⟩) ^ 2 := by
    rw [rowNorm_sq_eq_sum, mul_pow, rowNorm_sq_eq_sum, rowNorm_sq_eq_sum, Fin.sum_univ_one]
    have hrow : ∀ l : Fin s,
        sketchMatrix (embedCol0 (n := n) M) Ψ i l = M i 0 * Ψ ⟨0, hn⟩ l := fun l ↦ by
      rw [sketchMatrix_apply, Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
      · simp [embedCol0_apply]
      · intro j _ hj
        have hj0 : (j : ℕ) ≠ 0 := fun h0 ↦ hj (Fin.ext h0)
        simp [embedCol0_apply, hj0]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    simp_rw [hrow, mul_pow, ← Finset.mul_sum]
  exact (sq_eq_sq₀ (rowNorm_nonneg _ i)
    (mul_nonneg (rowNorm_nonneg M i) (rowNorm_nonneg Ψ ⟨0, hn⟩))).mp hsq

private lemma best_rank_one_eq_filterRows_embedCol0 {n : ℕ}
    (M : Matrix (Fin 3) (Fin 1) ℝ) (S_ret : Finset (Fin 3))
    (B_tilde : Matrix (Fin 3) (Fin n) ℝ)
    (hbest : ∀ C : Matrix (Fin 3) (Fin n) ℝ, C.rank ≤ 1 →
      ‖filterRows (embedCol0 (n := n) M) S_ret - B_tilde‖ ≤
        ‖filterRows (embedCol0 (n := n) M) S_ret - C‖) :
    B_tilde = filterRows (embedCol0 (n := n) M) S_ret := by
  have hrank : (filterRows (embedCol0 (n := n) M) S_ret).rank ≤ 1 := by
    rw [filterRows_embedCol0]
    exact rank_embedCol0_le_one _
  have hle : ‖filterRows (embedCol0 (n := n) M) S_ret - B_tilde‖ ≤ 0 := by
    simpa [sub_self, norm_zero] using hbest (filterRows (embedCol0 (n := n) M) S_ret) hrank
  have hzero : filterRows (embedCol0 (n := n) M) S_ret - B_tilde = 0 :=
    norm_le_zero_iff.mp hle
  exact (sub_eq_zero.mp hzero).symm

private lemma sqrt_two_mul_delta_le_frobenius_norm_sub_best_embedCol0 {n : ℕ} (hn : 1 ≤ n)
    {b δ Δ : ℝ} (hδ0 : 0 ≤ δ) (hδb : δ ≤ b) (S_ret : Finset (Fin 3))
    (B_tilde : Matrix (Fin 3) (Fin n) ℝ)
    (hbest : ∀ C : Matrix (Fin 3) (Fin n) ℝ, C.rank ≤ 1 →
      ‖filterRows (embedCol0 (n := n) (scaledSignalB b + scaledNoiseN b δ Δ)) S_ret - B_tilde‖ ≤
        ‖filterRows (embedCol0 (n := n) (scaledSignalB b + scaledNoiseN b δ Δ)) S_ret - C‖) :
    √2 * δ ≤ ‖embedCol0 (n := n) (scaledSignalB b) - B_tilde‖ := by
  let B : Matrix (Fin 3) (Fin n) ℝ := embedCol0 (scaledSignalB b)
  let A : Matrix (Fin 3) (Fin n) ℝ := embedCol0 (scaledSignalB b + scaledNoiseN b δ Δ)
  have hBt : B_tilde = filterRows A S_ret :=
    best_rank_one_eq_filterRows_embedCol0 _ S_ret B_tilde hbest
  have hrow_ge : ∀ i ∈ cleanFin3, δ ^ 2 ≤ rowNorm (B - filterRows A S_ret) i ^ 2 := by
    intro i hi
    have hsq_ge : ((B - filterRows A S_ret) i ⟨0, hn⟩) ^ 2 ≤
        rowNorm (B - filterRows A S_ret) i ^ 2 := by
      rw [rowNorm_sq_eq_sum]
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ((B - filterRows A S_ret) i j))
        (Finset.mem_univ (⟨0, hn⟩ : Fin n))
    have hδ_le : δ ^ 2 ≤ ((B - filterRows A S_ret) i ⟨0, hn⟩) ^ 2 := by
      by_cases hiS : i ∈ S_ret
      · have hval : (B - filterRows A S_ret) i ⟨0, hn⟩ = -δ := by
          simp [B, A, filterRows_apply, hiS, embedCol0_apply, scaledSignalB, scaledNoiseN, hi]
        rw [hval, neg_sq]
      · have hval : (B - filterRows A S_ret) i ⟨0, hn⟩ = b := by
          simp [B, A, filterRows_apply, hiS, embedCol0_apply, scaledSignalB, hi]
        rw [hval]
        exact pow_le_pow_left₀ hδ0 hδb 2
    exact hδ_le.trans hsq_ge
  have hnorm_sq : (√2 * δ) ^ 2 ≤ ‖B - filterRows A S_ret‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), frobenius_norm_sq_eq_sum_rowNorm_sq,
      Fin.sum_univ_three]
    have h0 := hrow_ge 0 (by decide)
    have h1 := hrow_ge 1 (by decide)
    linarith [sq_nonneg (rowNorm (B - filterRows A S_ret) 2)]
  rw [hBt]
  exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).mp hnorm_sq

private lemma sampleThreshold_and_retainedRows_embedCol0 {n : ℕ} (hn : 1 ≤ n) {b δ Δ : ℝ}
    (hb : 0 ≤ b) (hδ : 0 < δ) (hΔ : 0 ≤ Δ) (hδ_lt_Δ : δ < Δ)
    (hsep_num : (b + δ) * (11 / 10 : ℝ) < (9 / 10 : ℝ) * (b + Δ))
    {s : ℕ} (Ψ : Matrix (Fin n) (Fin s) ℝ)
    (hΨ : 1 - (1 / 10 : ℝ) ≤ rowNorm Ψ ⟨0, hn⟩ ^ 2 ∧
      rowNorm Ψ ⟨0, hn⟩ ^ 2 ≤ 1 + (1 / 10 : ℝ)) :
    let B := embedCol0 (n := n) (scaledSignalB b)
    let A := embedCol0 (n := n) (scaledSignalB b + scaledNoiseN b δ Δ)
    sampleThreshold (projectedRowNorms A Ψ) 3 = (b + δ) * rowNorm Ψ ⟨0, hn⟩ ∧
      sampleThreshold (fun i : Fin 2 ↦ projectedRowNorms A Ψ i.castSucc) 3 =
        (b + δ) * rowNorm Ψ ⟨0, hn⟩ ∧
      (b + δ) * rowNorm Ψ ⟨0, hn⟩ < (1 - (1 / 10 : ℝ)) * (maxCleanRowNorm B cleanFin3 + Δ) ∧
      retainedRows (projectedRowNorms A Ψ) ((b + δ) * rowNorm Ψ ⟨0, hn⟩) = cleanFin3 := by
  intro B A
  have hΨ_pos : 0 < rowNorm Ψ ⟨0, hn⟩ := by
    have hsq : (0 : ℝ) < rowNorm Ψ ⟨0, hn⟩ ^ 2 := by linarith [hΨ.1]
    have hne : rowNorm Ψ ⟨0, hn⟩ ≠ 0 := fun h ↦ by simp [h] at hsq
    exact lt_of_le_of_ne (rowNorm_nonneg Ψ ⟨0, hn⟩) hne.symm
  have hΨ_ub : rowNorm Ψ ⟨0, hn⟩ ≤ 11 / 10 := by
    have hsq : rowNorm Ψ ⟨0, hn⟩ ^ 2 ≤ (11 / 10 : ℝ) ^ 2 := by linarith [hΨ.2]
    exact (pow_le_pow_iff_left₀ (rowNorm_nonneg Ψ ⟨0, hn⟩) (by positivity) two_ne_zero).mp hsq
  have hclean_eq :
      ∀ i ∈ cleanFin3, projectedRowNorms A Ψ i = (b + δ) * rowNorm Ψ ⟨0, hn⟩ := fun i hi ↦ by
    rw [projectedRowNorms_apply, rowNorm_sketchMatrix_embedCol0 hn,
      rowNorm_scaledA_of_mem hb hδ.le hi]
  have hclean2_eq :
      ∀ i : Fin 2,
        projectedRowNorms A Ψ i.castSucc = (b + δ) * rowNorm Ψ ⟨0, hn⟩ := fun i ↦ by
    refine hclean_eq i.castSucc ?_
    fin_cases i <;> decide
  have h2_val : projectedRowNorms A Ψ 2 = (b + Δ) * rowNorm Ψ ⟨0, hn⟩ := by
    rw [projectedRowNorms_apply, rowNorm_sketchMatrix_embedCol0 hn,
      rowNorm_scaledA_of_mem_advRows hb hΔ (by rw [advRows_cleanFin3]; decide)]
  have h2_gt : (b + δ) * rowNorm Ψ ⟨0, hn⟩ < projectedRowNorms A Ψ 2 := by
    rw [h2_val]
    exact mul_lt_mul_of_pos_right (by linarith) hΨ_pos
  refine ⟨sampleThreshold_of_eq_on_cleanFin3 hclean_eq 3,
    sampleThreshold_of_const_fin2 hclean2_eq 3, ?_,
    retainedRows_eq_cleanFin3_of_lt hclean_eq h2_gt⟩
  rw [show B = embedCol0 (n := n) (scaledSignalB b) from rfl, maxCleanRowNorm_embedCol0 hn,
    maxCleanRowNorm_scaledSignalB hb]
  have hle : (b + δ) * rowNorm Ψ ⟨0, hn⟩ ≤ (b + δ) * (11 / 10) :=
    mul_le_mul_of_nonneg_left hΨ_ub (by linarith)
  linarith

private lemma rowNorm_col0_sq_bounds_of_jl {n : ℕ} (hn : 1 ≤ n) {b δ Δ : ℝ} (hb : 0 ≤ b)
    (hδ : 0 < δ) {s : ℕ} (Ψ : Matrix (Fin n) (Fin s) ℝ)
    (hJL :
      ∀ i : Fin 3,
        (1 - (1 / 10 : ℝ)) *
              rowNorm (embedCol0 (n := n) (scaledSignalB b + scaledNoiseN b δ Δ)) i ^ 2 ≤
            projectedRowNorms (embedCol0 (n := n) (scaledSignalB b + scaledNoiseN b δ Δ)) Ψ i ^ 2 ∧
          projectedRowNorms (embedCol0 (n := n) (scaledSignalB b + scaledNoiseN b δ Δ)) Ψ i ^ 2 ≤
            (1 + (1 / 10 : ℝ)) *
              rowNorm (embedCol0 (n := n) (scaledSignalB b + scaledNoiseN b δ Δ)) i ^ 2) :
    1 - (1 / 10 : ℝ) ≤ rowNorm Ψ ⟨0, hn⟩ ^ 2 ∧ rowNorm Ψ ⟨0, hn⟩ ^ 2 ≤ 1 + (1 / 10 : ℝ) := by
  obtain ⟨hlo, hhi⟩ := hJL 0
  have h0 : (0 : Fin 3) ∈ cleanFin3 := by decide
  rw [projectedRowNorms_apply, rowNorm_sketchMatrix_embedCol0 hn, rowNorm_embedCol0 hn,
    rowNorm_scaledA_of_mem hb hδ.le h0, mul_pow] at hlo hhi
  have hc_pos : 0 < (b + δ) ^ 2 := by positivity
  rw [mul_comm ((b + δ) ^ 2)] at hlo hhi
  exact ⟨(mul_le_mul_iff_left₀ hc_pos).mp hlo, (mul_le_mul_iff_left₀ hc_pos).mp hhi⟩

private lemma exists_zero_distortion_jl_embedCol0 {n : ℕ} (hn : 1 ≤ n)
    (M : Matrix (Fin 3) (Fin 1) ℝ) :
    ∃ Ψ₀ : Matrix (Fin n) (Fin 1) ℝ,
      ∀ i : Fin 3,
        projectedRowNorms (embedCol0 (n := n) M) Ψ₀ i = rowNorm (embedCol0 (n := n) M) i := by
  let Ψ₀ : Matrix (Fin n) (Fin 1) ℝ :=
    Matrix.of fun (j : Fin n) _ ↦ if (j : ℕ) = 0 then (1 : ℝ) else 0
  have hΨ₀ : rowNorm Ψ₀ ⟨0, hn⟩ = 1 := by
    have hsq : rowNorm Ψ₀ ⟨0, hn⟩ ^ 2 = 1 := by
      rw [rowNorm_sq_eq_sum, Fin.sum_univ_one]
      simp [Ψ₀]
    nlinarith [rowNorm_nonneg Ψ₀ ⟨0, hn⟩]
  refine ⟨Ψ₀, fun i ↦ ?_⟩
  rw [projectedRowNorms_apply, rowNorm_sketchMatrix_embedCol0 hn, rowNorm_embedCol0 hn, hΨ₀,
    mul_one]

private lemma card_advRows_cleanFin3_eq :
    ((advRows cleanFin3).card : ℝ) = (1 / 3 : ℝ) * (3 : ℝ) := by
  rw [card_advRows_cleanFin3]
  norm_num

private lemma rowNorm_embedCol0_scaledNoiseN_le {n : ℕ} (hn : 1 ≤ n) {b δ Δ : ℝ} (hδ : 0 ≤ δ) :
    ∀ i ∈ cleanFin3, rowNorm (embedCol0 (n := n) (scaledNoiseN b δ Δ)) i ≤ δ := fun i hi ↦ by
  rw [rowNorm_embedCol0 hn, rowNorm_scaledNoiseN_of_mem hδ hi]

private lemma kappa_le_rowNorm_embedCol0_scaledSignalB {n : ℕ} (hn : 1 ≤ n) {b κ δ : ℝ}
    (hb : 0 ≤ b) (hκδ : κ * δ ≤ b) :
    ∀ i ∈ cleanFin3, κ * δ ≤ rowNorm (embedCol0 (n := n) (scaledSignalB b)) i := fun i hi ↦ by
  rw [rowNorm_embedCol0 hn, rowNorm_scaledSignalB_of_mem hb hi]
  exact hκδ

private lemma advRows_gap_embedCol0_scaledA {n : ℕ} (hn : 1 ≤ n) {b δ Δ : ℝ}
    (hb : 0 ≤ b) (hΔ : 0 ≤ Δ) :
    ∀ j ∈ advRows cleanFin3,
      maxCleanRowNorm (embedCol0 (n := n) (scaledSignalB b)) cleanFin3 + Δ ≤
        rowNorm (embedCol0 (n := n) (scaledSignalB b + scaledNoiseN b δ Δ)) j := fun j hj ↦ by
  rw [maxCleanRowNorm_embedCol0 hn, maxCleanRowNorm_scaledSignalB hb, rowNorm_embedCol0 hn,
    rowNorm_scaledA_of_mem_advRows hb hΔ hj]

private lemma embedCol0_jl_retention {n : ℕ} (hn : 1 ≤ n) {b δ Δ : ℝ} (hb : 0 ≤ b)
    (hδ : 0 < δ) (hΔ : 0 ≤ Δ) (hδ_lt_Δ : δ < Δ)
    (hsep_num : (b + δ) * (11 / 10 : ℝ) < (9 / 10 : ℝ) * (b + Δ))
    {s : ℕ} (Ψ : Matrix (Fin n) (Fin s) ℝ)
    (hJL :
      ∀ i : Fin 3,
        (1 - (1 / 10 : ℝ)) *
              rowNorm (embedCol0 (n := n) (scaledSignalB b + scaledNoiseN b δ Δ)) i ^ 2 ≤
            projectedRowNorms (embedCol0 (n := n) (scaledSignalB b + scaledNoiseN b δ Δ)) Ψ i ^ 2 ∧
          projectedRowNorms (embedCol0 (n := n) (scaledSignalB b + scaledNoiseN b δ Δ)) Ψ i ^ 2 ≤
            (1 + (1 / 10 : ℝ)) *
              rowNorm (embedCol0 (n := n) (scaledSignalB b + scaledNoiseN b δ Δ)) i ^ 2) :
    let B := embedCol0 (n := n) (scaledSignalB b)
    let A := embedCol0 (n := n) (scaledSignalB b + scaledNoiseN b δ Δ)
    sampleThreshold (projectedRowNorms A Ψ) 3 <
        (1 - (1 / 10 : ℝ)) * (maxCleanRowNorm B cleanFin3 + Δ) ∧
      retainedRows (projectedRowNorms A Ψ) (sampleThreshold (projectedRowNorms A Ψ) 3) =
        cleanFin3 ∧
      sampleThreshold (fun i : Fin 2 ↦ projectedRowNorms A Ψ i.castSucc) 3 <
        (1 - (1 / 10 : ℝ)) * (maxCleanRowNorm B cleanFin3 + Δ) ∧
      retainedRows (projectedRowNorms A Ψ)
          (sampleThreshold (fun i : Fin 2 ↦ projectedRowNorms A Ψ i.castSucc) 3) =
        cleanFin3 := by
  obtain ⟨hth1, hth2, hth_lt, hret⟩ :=
    sampleThreshold_and_retainedRows_embedCol0 hn hb hδ hΔ hδ_lt_Δ hsep_num Ψ
      (rowNorm_col0_sq_bounds_of_jl hn hb hδ Ψ hJL)
  exact ⟨hth1.symm ▸ hth_lt, hth1.symm ▸ hret, hth2.symm ▸ hth_lt, hth2.symm ▸ hret⟩

end Fin3CounterexampleHelpers

/-! ### 2. Joint non-vacuity of all standing and local hypotheses -/

section NonVacuity

/-- **Joint Non-Vacuity Theorem**: for every column dimension `n ≥ 2` (`n > k = 1`), all standing
and local hypotheses of Section 2, Lemma 3.1 (including `(6 + 4 * ε) / ε ≤ κ`), Lemma 3.2
(including strict threshold separation and exact clean row recovery
`retainedRows (projectedRowNorms A Ψ) (sampleThreshold (projectedRowNorms A Ψ) c) = S_clean`), and
Theorem 4.1 are jointly inhabited on a non-degenerate rank-`1` matrix model in
`Matrix (Fin 3) (Fin n) ℝ` with `B.rank = 1` and `((advRows S_clean).card : ℝ) = α * 3`. -/
theorem exists_nonvacuous_theorem_main_hypotheses {n : ℕ} (hn : 2 ≤ n) :
    ∃ (B N A : Matrix (Fin 3) (Fin n) ℝ) (Ψ : Matrix (Fin n) (Fin 1) ℝ)
      (S_clean : Finset (Fin 3)) (α δ κ Δ ε c : ℝ),
      A = B + N ∧
      B.rank = 1 ∧
      S_clean.Nonempty ∧
      (advRows S_clean).Nonempty ∧
      0 < α ∧ α < 1 / 2 ∧
      ((advRows S_clean).card : ℝ) = α * (3 : ℝ) ∧
      0 < δ ∧ 1 < κ ∧
      0 < ε ∧ ε < 1 ∧
      (6 + 4 * ε) / ε ≤ κ ∧
      0 < Δ ∧ 0 < c ∧
      (∀ i ∈ S_clean, rowNorm N i ≤ δ) ∧
      (∀ i ∈ S_clean, κ * δ ≤ rowNorm B i) ∧
      (∀ j ∈ advRows S_clean, maxCleanRowNorm B S_clean + Δ ≤ rowNorm A j) ∧
      (∀ i : Fin 3,
        (1 - ε) * rowNorm A i ^ 2 ≤ projectedRowNorms A Ψ i ^ 2 ∧
          projectedRowNorms A Ψ i ^ 2 ≤ (1 + ε) * rowNorm A i ^ 2) ∧
      sampleThreshold (projectedRowNorms A Ψ) c <
        (1 - ε) * (maxCleanRowNorm B S_clean + Δ) ∧
      retainedRows (projectedRowNorms A Ψ) (sampleThreshold (projectedRowNorms A Ψ) c) =
        S_clean := by
  have hn1 : 1 ≤ n := by omega
  let B₀ := scaledSignalB 100
  let N₀ := scaledNoiseN 100 1 10000
  let A₀ := B₀ + N₀
  obtain ⟨Ψ, hΨ₀⟩ := exists_zero_distortion_jl_embedCol0 hn1 A₀
  have hΨ_jl : ∀ i : Fin 3,
      (1 - (1 / 10 : ℝ)) * rowNorm (embedCol0 (n := n) A₀) i ^ 2 ≤
          projectedRowNorms (embedCol0 (n := n) A₀) Ψ i ^ 2 ∧
        projectedRowNorms (embedCol0 (n := n) A₀) Ψ i ^ 2 ≤
          (1 + (1 / 10 : ℝ)) * rowNorm (embedCol0 (n := n) A₀) i ^ 2 := fun i ↦ by
    rw [hΨ₀ i]
    have hsq : 0 ≤ rowNorm (embedCol0 (n := n) A₀) i ^ 2 := sq_nonneg _
    exact ⟨by linarith, by linarith⟩
  obtain ⟨hth_lt, hret, _, _⟩ :=
    embedCol0_jl_retention hn1 (b := 100) (δ := 1) (Δ := 10000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) Ψ hΨ_jl
  have hrank : (embedCol0 (n := n) B₀).rank = 1 :=
    rank_embedCol0_eq_one hn1 B₀ ⟨0, by simp [B₀, scaledSignalB, cleanFin3]⟩
  exact ⟨embedCol0 B₀, embedCol0 N₀, embedCol0 A₀, Ψ, cleanFin3, 1 / 3, 1, 100, 10000,
    1 / 10, 3, embedCol0_add B₀ N₀, hrank, cleanFin3_nonempty,
    advRows_cleanFin3_nonempty, by norm_num, by norm_num, card_advRows_cleanFin3_eq,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    rowNorm_embedCol0_scaledNoiseN_le hn1 (by norm_num),
    kappa_le_rowNorm_embedCol0_scaledSignalB hn1 (by norm_num) (by norm_num),
    advRows_gap_embedCol0_scaledA hn1 (by norm_num) (by norm_num), hΨ_jl, hth_lt, hret⟩

end NonVacuity

/-! ### 3. Disproofs of Theorem 4.1, Appendix A.2, and Gaussian JL -/

section Disproofs

/-- **Disproof of Appendix A.2 Theorem 4.1 Restated (`\label{app:theorem4.1}`,
`main.tex:1016–1042`) and Table 2 (`\label{tab:constants}`, `main.tex:1105–1124`)**: under
standard Lean axioms, for **every** column dimension `n ≥ 2` (`n > k = 1`), there exist
`B N A : Matrix (Fin 3) (Fin n) ℝ`, `S_clean : Finset (Fin 3)` (`S_clean = {0, 1}`), and
parameters `α = 1 / 3`, `δ = 1`, `κ = 100`, `Δ = 10000000`, `ε = 1 / 10`, `c = 3` satisfying every
standing and local hypothesis of Section 2, Lemma 3.1, Lemma 3.2, Theorem 4.1, and Appendix A.2
(including `B.rank = 1`, `((advRows S_clean).card : ℝ) = α * 3`, `S_clean.Nonempty`,
`(advRows S_clean).Nonempty`, `(6 + 4 * ε) / ε ≤ κ`, existence of a zero-distortion JL map `Ψ₀`,
and exact outlier recovery `retainedRows = S_clean` under both all-row and clean-row-only
median/MAD thresholds for every `(1 ± ε)`-JL sketch `Ψ : Matrix (Fin n) (Fin s) ℝ`), yet for
**every** sketch dimension `s : ℕ`, **every** projection matrix `Ψ : Matrix (Fin n) (Fin s) ℝ`,
**every** false-positive rate `β ∈ [0, falsePositiveBound c]`, and **every** best rank-`1`
approximation `B_tilde` of `filterRows A S_ret` (including `robustLowRankApprox A S_ret 1`), the
computed reconstruction strictly violates the Appendix A.2 upper bound. -/
theorem thm_main_appendix_restated_refuted {n : ℕ} (hn : 2 ≤ n) :
    ∃ (B N A : Matrix (Fin 3) (Fin n) ℝ) (S_clean : Finset (Fin 3))
      (α δ κ Δ ε c : ℝ),
      A = B + N ∧
      B.rank = 1 ∧
      S_clean.Nonempty ∧
      (advRows S_clean).Nonempty ∧
      0 < α ∧ α < 1 / 2 ∧
      ((advRows S_clean).card : ℝ) = α * (3 : ℝ) ∧
      0 < δ ∧ 1 < κ ∧
      0 < ε ∧ ε < 1 ∧
      (6 + 4 * ε) / ε ≤ κ ∧
      0 < Δ ∧ 0 < c ∧
      (∀ i ∈ S_clean, rowNorm N i ≤ δ) ∧
      (∀ i ∈ S_clean, κ * δ ≤ rowNorm B i) ∧
      (∀ j ∈ advRows S_clean, maxCleanRowNorm B S_clean + Δ ≤ rowNorm A j) ∧
      (∃ Ψ₀ : Matrix (Fin n) (Fin 1) ℝ,
        ∀ i : Fin 3, projectedRowNorms A Ψ₀ i = rowNorm A i) ∧
      (∀ (s : ℕ) (Ψ : Matrix (Fin n) (Fin s) ℝ),
        (∀ i : Fin 3,
          (1 - ε) * rowNorm A i ^ 2 ≤ projectedRowNorms A Ψ i ^ 2 ∧
            projectedRowNorms A Ψ i ^ 2 ≤ (1 + ε) * rowNorm A i ^ 2) →
          sampleThreshold (projectedRowNorms A Ψ) c <
              (1 - ε) * (maxCleanRowNorm B S_clean + Δ) ∧
            retainedRows (projectedRowNorms A Ψ) (sampleThreshold (projectedRowNorms A Ψ) c) =
              S_clean ∧
            sampleThreshold (fun i : Fin 2 ↦ projectedRowNorms A Ψ i.castSucc) c <
              (1 - ε) * (maxCleanRowNorm B S_clean + Δ) ∧
            retainedRows (projectedRowNorms A Ψ)
                (sampleThreshold (fun i : Fin 2 ↦ projectedRowNorms A Ψ i.castSucc) c) =
              S_clean) ∧
      (∀ (s : ℕ) (Ψ : Matrix (Fin n) (Fin s) ℝ) (β : ℝ),
        0 ≤ β ∧ β ≤ falsePositiveBound c →
          let S_ret :=
            retainedRows (projectedRowNorms A Ψ) (sampleThreshold (projectedRowNorms A Ψ) c)
          let rhs :=
            (1 + ε) * ‖B - B.truncatedSVD 1‖ +
              appendixErrorEta (noisePerturbConst ε α β) (missingRowsConst ε β) δ
                (minCleanRowNorm B S_clean) α (normGap B S_clean Δ)
                (maxCleanRowNorm B S_clean)
          rhs < ‖B - robustLowRankApprox A S_ret 1‖ ∧
            ∀ B_tilde : Matrix (Fin 3) (Fin n) ℝ,
              B_tilde.rank ≤ 1 →
              (∀ C : Matrix (Fin 3) (Fin n) ℝ, C.rank ≤ 1 →
                ‖filterRows A S_ret - B_tilde‖ ≤ ‖filterRows A S_ret - C‖) →
              rhs < ‖B - B_tilde‖) := by
  have hn1 : 1 ≤ n := by omega
  let κ : ℝ := 100
  let Δ : ℝ := 10000000
  have hrank : (embedCol0 (n := n) (scaledSignalB κ)).rank = 1 :=
    rank_embedCol0_eq_one hn1 (scaledSignalB κ) ⟨0, by simp [scaledSignalB, cleanFin3, κ]⟩
  refine ⟨embedCol0 (scaledSignalB κ), embedCol0 (scaledNoiseN κ 1 Δ),
    embedCol0 (scaledSignalB κ + scaledNoiseN κ 1 Δ), cleanFin3, 1 / 3, 1, κ, Δ, 1 / 10, 3,
    embedCol0_add _ _, hrank, cleanFin3_nonempty,
    advRows_cleanFin3_nonempty, by norm_num, by norm_num, card_advRows_cleanFin3_eq,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    rowNorm_embedCol0_scaledNoiseN_le hn1 (by norm_num),
    kappa_le_rowNorm_embedCol0_scaledSignalB hn1 (by norm_num) (by norm_num),
    advRows_gap_embedCol0_scaledA hn1 (by norm_num) (by norm_num),
    exists_zero_distortion_jl_embedCol0 hn1 _,
    fun _ Ψ hJL ↦ embedCol0_jl_retention hn1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) Ψ hJL, ?_⟩
  intro s Ψ β ⟨hβ0, hβ1⟩ S_ret rhs
  have hbound : ∀ B_tilde : Matrix (Fin 3) (Fin n) ℝ,
      (∀ C : Matrix (Fin 3) (Fin n) ℝ, C.rank ≤ 1 →
        ‖filterRows (embedCol0 (n := n) (scaledSignalB κ + scaledNoiseN κ 1 Δ)) S_ret - B_tilde‖ ≤
          ‖filterRows (embedCol0 (n := n) (scaledSignalB κ + scaledNoiseN κ 1 Δ)) S_ret - C‖) →
      rhs < ‖embedCol0 (n := n) (scaledSignalB κ) - B_tilde‖ := by
    intro B_tilde hbest
    have hnorm := sqrt_two_mul_delta_le_frobenius_norm_sub_best_embedCol0 hn1
      (b := κ) (δ := 1) (Δ := Δ) (by norm_num) (by norm_num) S_ret B_tilde hbest
    dsimp [rhs]
    rw [frobenius_norm_embedCol0_sub_truncatedSVD, maxCleanRowNorm_embedCol0 hn1,
      minCleanRowNorm_embedCol0 hn1, maxCleanRowNorm_scaledSignalB (by norm_num),
      minCleanRowNorm_scaledSignalB (by norm_num), normGap_def,
      maxCleanRowNorm_embedCol0 hn1, maxCleanRowNorm_scaledSignalB (by norm_num),
      appendixErrorEta_def, noisePerturbConst_def, missingRowsConst_def,
      crossTermConst_def, separationErrorPsi_def]
    have hβ_le_one : β ≤ 1 := hβ1.trans falsePositiveBound_three_le_one
    have hsqrt1 : √(1 - (1 / 3 : ℝ) - β) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
    have hsqrt2 : √β ≤ 1 := Real.sqrt_le_one.mpr hβ_le_one
    have h1_lt_sqrt2 : (1 : ℝ) < √2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hlt1 :
        (1 + (1 / 10 : ℝ)) * 0 +
          ((1 + (1 + (1 / 10 : ℝ))) * √(1 - (1 / 3 : ℝ) - β) * ((1 : ℝ) ^ 2 / κ) +
            (1 + (1 + (1 / 10 : ℝ))) * √β * ((1 / 3 : ℝ) / (Δ / κ) * κ ^ 2)) < √2 * 1 := by
      nlinarith
    exact hlt1.trans_le hnorm
  refine ⟨hbound (robustLowRankApprox _ S_ret 1) fun C hC ↦ ?_,
    fun B_tilde _ hbest ↦ hbound B_tilde hbest⟩
  rw [robustLowRankApprox_def]
  exact PaperLib.Matrix.frobenius_norm_sub_truncatedSVD_le_of_rank_le (filterRows _ S_ret) hC

private lemma thm_main_refuted_aux {n : ℕ} (hn : 2 ≤ n) (C₁ C₂ : ℝ)
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) :
    ∃ (B N A : Matrix (Fin 3) (Fin n) ℝ) (S_clean : Finset (Fin 3)) (δ κ Δ c : ℝ),
      let α : ℝ := 1 / 3
      let ε : ℝ := 1 / 10
      A = B + N ∧
      B.rank = 1 ∧
      S_clean.Nonempty ∧
      (advRows S_clean).Nonempty ∧
      0 < α ∧ α < 1 / 2 ∧
      ((advRows S_clean).card : ℝ) = α * (3 : ℝ) ∧
      0 < δ ∧ 1 < κ ∧
      0 < ε ∧ ε < 1 ∧
      (6 + 4 * ε) / ε ≤ κ ∧
      0 < Δ ∧ 0 < c ∧
      (∀ i ∈ S_clean, rowNorm N i ≤ δ) ∧
      (∀ i ∈ S_clean, κ * δ ≤ rowNorm B i) ∧
      (∀ j ∈ advRows S_clean, maxCleanRowNorm B S_clean + Δ ≤ rowNorm A j) ∧
      (∃ Ψ₀ : Matrix (Fin n) (Fin 1) ℝ,
        ∀ i : Fin 3, projectedRowNorms A Ψ₀ i = rowNorm A i) ∧
      (∀ (s : ℕ) (Ψ : Matrix (Fin n) (Fin s) ℝ),
        (∀ i : Fin 3,
          (1 - ε) * rowNorm A i ^ 2 ≤ projectedRowNorms A Ψ i ^ 2 ∧
            projectedRowNorms A Ψ i ^ 2 ≤ (1 + ε) * rowNorm A i ^ 2) →
          sampleThreshold (projectedRowNorms A Ψ) c <
              (1 - ε) * (maxCleanRowNorm B S_clean + Δ) ∧
            retainedRows (projectedRowNorms A Ψ) (sampleThreshold (projectedRowNorms A Ψ) c) =
              S_clean ∧
            sampleThreshold (fun i : Fin 2 ↦ projectedRowNorms A Ψ i.castSucc) c <
              (1 - ε) * (maxCleanRowNorm B S_clean + Δ) ∧
            retainedRows (projectedRowNorms A Ψ)
                (sampleThreshold (fun i : Fin 2 ↦ projectedRowNorms A Ψ i.castSucc) c) =
              S_clean) ∧
      (∀ (s : ℕ) (Ψ : Matrix (Fin n) (Fin s) ℝ),
        let S_ret :=
          retainedRows (projectedRowNorms A Ψ) (sampleThreshold (projectedRowNorms A Ψ) c)
        let rhs :=
          (1 + ε) * ‖B - B.truncatedSVD 1‖ +
            C₁ * (δ ^ 2 / minCleanRowNorm B S_clean) +
            C₂ * separationErrorPsi α (normGap B S_clean Δ) (maxCleanRowNorm B S_clean)
        rhs < ‖B - robustLowRankApprox A S_ret 1‖ ∧
          ∀ B_tilde : Matrix (Fin 3) (Fin n) ℝ,
            B_tilde.rank ≤ 1 →
            (∀ C : Matrix (Fin 3) (Fin n) ℝ, C.rank ≤ 1 →
              ‖filterRows A S_ret - B_tilde‖ ≤ ‖filterRows A S_ret - C‖) →
            rhs < ‖B - B_tilde‖) := by
  have hn1 : 1 ≤ n := by omega
  let κ : ℝ := max 100 (2 * C₁ + 1)
  let Δ : ℝ := max (max 10000 κ) (2 * C₂ * κ ^ 3 + 1)
  have hκ100 : 100 ≤ κ := le_max_left _ _
  have hκC₁ : 2 * C₁ + 1 ≤ κ := le_max_right _ _
  have h2C₁ : 0 < 2 * C₁ := mul_pos two_pos hC₁
  have hκ_gt_one : 1 < κ := lt_of_lt_of_le (by linarith [h2C₁]) hκC₁
  have hκ0 : 0 ≤ κ := by linarith
  have hκ_pos : 0 < κ := by linarith
  have hΔ10000 : 10000 ≤ Δ := (le_max_left _ _).trans (le_max_left _ _)
  have hκΔ : κ ≤ Δ := (le_max_right _ _).trans (le_max_left _ _)
  have hΔC₂ : 2 * C₂ * κ ^ 3 + 1 ≤ Δ := le_max_right _ _
  have h2C₂ : 0 < 2 * C₂ * κ ^ 3 := mul_pos (mul_pos two_pos hC₂) (pow_pos hκ_pos 3)
  have hΔ_pos : 0 < Δ := lt_of_lt_of_le (by linarith [h2C₂]) hΔC₂
  have hΔ0 : 0 ≤ Δ := hΔ_pos.le
  have hsep_num : (κ + 1) * (11 / 10 : ℝ) < (9 / 10 : ℝ) * (κ + Δ) := by linarith
  have hrank : (embedCol0 (n := n) (scaledSignalB κ)).rank = 1 := by
    refine rank_embedCol0_eq_one hn1 (scaledSignalB κ) ⟨0, ?_⟩
    simp [scaledSignalB, cleanFin3, hκ_pos.ne']
  refine ⟨embedCol0 (scaledSignalB κ), embedCol0 (scaledNoiseN κ 1 Δ),
    embedCol0 (scaledSignalB κ + scaledNoiseN κ 1 Δ), cleanFin3, 1, κ, Δ, 3,
    embedCol0_add _ _, hrank, cleanFin3_nonempty,
    advRows_cleanFin3_nonempty, by norm_num, by norm_num, card_advRows_cleanFin3_eq,
    by norm_num, hκ_gt_one, by norm_num, by norm_num, by linarith, hΔ_pos, by norm_num,
    rowNorm_embedCol0_scaledNoiseN_le hn1 (by norm_num),
    kappa_le_rowNorm_embedCol0_scaledSignalB hn1 hκ0 (by linarith),
    advRows_gap_embedCol0_scaledA hn1 hκ0 hΔ0,
    exists_zero_distortion_jl_embedCol0 hn1 _,
    fun _ Ψ hJL ↦ embedCol0_jl_retention hn1 hκ0 (by norm_num) hΔ0 (by linarith) hsep_num Ψ hJL,
    ?_⟩
  intro s Ψ S_ret rhs
  have hbound : ∀ B_tilde : Matrix (Fin 3) (Fin n) ℝ,
      (∀ C : Matrix (Fin 3) (Fin n) ℝ, C.rank ≤ 1 →
        ‖filterRows (embedCol0 (n := n) (scaledSignalB κ + scaledNoiseN κ 1 Δ)) S_ret - B_tilde‖ ≤
          ‖filterRows (embedCol0 (n := n) (scaledSignalB κ + scaledNoiseN κ 1 Δ)) S_ret - C‖) →
      rhs < ‖embedCol0 (n := n) (scaledSignalB κ) - B_tilde‖ := by
    intro B_tilde hbest
    have hnorm := sqrt_two_mul_delta_le_frobenius_norm_sub_best_embedCol0 hn1
      (b := κ) (δ := 1) (Δ := Δ) (by norm_num) (by linarith) S_ret B_tilde hbest
    dsimp [rhs]
    rw [frobenius_norm_embedCol0_sub_truncatedSVD, normGap_def, maxCleanRowNorm_embedCol0 hn1,
      minCleanRowNorm_embedCol0 hn1, maxCleanRowNorm_scaledSignalB hκ0,
      minCleanRowNorm_scaledSignalB hκ0, separationErrorPsi_def]
    have hterm1 : C₁ * ((1 : ℝ) ^ 2 / κ) < 1 / 2 := by
      rw [one_pow, mul_one_div, div_lt_iff₀ hκ_pos]
      linarith
    have hterm2 : C₂ * ((1 / 3 : ℝ) / (Δ / κ) * κ ^ 2) < 1 / 2 := by
      have heq : C₂ * ((1 / 3 : ℝ) / (Δ / κ) * κ ^ 2) = (C₂ * κ ^ 3) / (3 * Δ) := by
        field_simp
      rw [heq, div_lt_iff₀ (by positivity)]
      linarith
    have h1_lt_sqrt2 : (1 : ℝ) < √2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hlt1 :
        (1 + (1 / 10 : ℝ)) * 0 + C₁ * ((1 : ℝ) ^ 2 / κ) +
          C₂ * ((1 / 3 : ℝ) / (Δ / κ) * κ ^ 2) < √2 * 1 := by
      linarith
    exact hlt1.trans_le hnorm
  refine ⟨hbound (robustLowRankApprox _ S_ret 1) fun C hC ↦ ?_,
    fun B_tilde _ hbest ↦ hbound B_tilde hbest⟩
  rw [robustLowRankApprox_def]
  exact PaperLib.Matrix.frobenius_norm_sub_truncatedSVD_le_of_rank_le (filterRows _ S_ret) hC

/-- **Disproof of Theorem 4.1 (`\label{thm:main}`, `main.tex:444–493`) for arbitrary universal
constants $C_1, C_2 > 0$**: under standard Lean axioms, for **every** column dimension `n ≥ 2`
(`n > k = 1`) and any constants $C_1 > 0$ and $C_2 > 0$, there exist matrices
`B N A : Matrix (Fin 3) (Fin n) ℝ`, `S_clean : Finset (Fin 3)` (`S_clean = {0, 1}`), and
parameters `α = 1 / 3`, `δ = 1`, `κ > 1`, `Δ > 0`, `ε = 1 / 10`, `c = 3` satisfying all standing
and local hypotheses of Section 2, Lemma 3.1, Lemma 3.2, and Theorem 4.1 (including `B.rank = 1`,
`((advRows S_clean).card : ℝ) = α * 3`, `S_clean.Nonempty`, `(advRows S_clean).Nonempty`,
`(6 + 4 * ε) / ε ≤ κ`, existence of a zero-distortion JL map `Ψ₀`, and exact outlier recovery
`retainedRows = S_clean` under both all-row and clean-row-only median/MAD thresholds for every
`(1 ± ε)`-JL sketch `Ψ : Matrix (Fin n) (Fin s) ℝ`), yet for **every** sketch dimension `s : ℕ`,
**every** projection matrix `Ψ : Matrix (Fin n) (Fin s) ℝ`, and **every** best rank-`1`
approximation `B_tilde` of `filterRows A S_ret` (including `robustLowRankApprox A S_ret 1`), the
computed approximation strictly violates the claimed error bound of Theorem 4.1. -/
theorem thm_main_refuted {n : ℕ} (hn : 2 ≤ n) (C₁ C₂ : ℝ) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) :
    ∃ (B N A : Matrix (Fin 3) (Fin n) ℝ) (S_clean : Finset (Fin 3))
      (α δ κ Δ ε c : ℝ),
      A = B + N ∧
      B.rank = 1 ∧
      S_clean.Nonempty ∧
      (advRows S_clean).Nonempty ∧
      0 < α ∧ α < 1 / 2 ∧
      ((advRows S_clean).card : ℝ) = α * (3 : ℝ) ∧
      0 < δ ∧ 1 < κ ∧
      0 < ε ∧ ε < 1 ∧
      (6 + 4 * ε) / ε ≤ κ ∧
      0 < Δ ∧ 0 < c ∧
      (∀ i ∈ S_clean, rowNorm N i ≤ δ) ∧
      (∀ i ∈ S_clean, κ * δ ≤ rowNorm B i) ∧
      (∀ j ∈ advRows S_clean, maxCleanRowNorm B S_clean + Δ ≤ rowNorm A j) ∧
      (∃ Ψ₀ : Matrix (Fin n) (Fin 1) ℝ,
        ∀ i : Fin 3, projectedRowNorms A Ψ₀ i = rowNorm A i) ∧
      (∀ (s : ℕ) (Ψ : Matrix (Fin n) (Fin s) ℝ),
        (∀ i : Fin 3,
          (1 - ε) * rowNorm A i ^ 2 ≤ projectedRowNorms A Ψ i ^ 2 ∧
            projectedRowNorms A Ψ i ^ 2 ≤ (1 + ε) * rowNorm A i ^ 2) →
          sampleThreshold (projectedRowNorms A Ψ) c <
              (1 - ε) * (maxCleanRowNorm B S_clean + Δ) ∧
            retainedRows (projectedRowNorms A Ψ) (sampleThreshold (projectedRowNorms A Ψ) c) =
              S_clean ∧
            sampleThreshold (fun i : Fin 2 ↦ projectedRowNorms A Ψ i.castSucc) c <
              (1 - ε) * (maxCleanRowNorm B S_clean + Δ) ∧
            retainedRows (projectedRowNorms A Ψ)
                (sampleThreshold (fun i : Fin 2 ↦ projectedRowNorms A Ψ i.castSucc) c) =
              S_clean) ∧
      (∀ (s : ℕ) (Ψ : Matrix (Fin n) (Fin s) ℝ),
        let S_ret :=
          retainedRows (projectedRowNorms A Ψ) (sampleThreshold (projectedRowNorms A Ψ) c)
        let rhs :=
          (1 + ε) * ‖B - B.truncatedSVD 1‖ +
            C₁ * (δ ^ 2 / minCleanRowNorm B S_clean) +
            C₂ * separationErrorPsi α (normGap B S_clean Δ) (maxCleanRowNorm B S_clean)
        rhs < ‖B - robustLowRankApprox A S_ret 1‖ ∧
          ∀ B_tilde : Matrix (Fin 3) (Fin n) ℝ,
            B_tilde.rank ≤ 1 →
            (∀ C : Matrix (Fin 3) (Fin n) ℝ, C.rank ≤ 1 →
              ‖filterRows A S_ret - B_tilde‖ ≤ ‖filterRows A S_ret - C‖) →
            rhs < ‖B - B_tilde‖) := by
  obtain ⟨B, N, A, S_clean, δ, κ, Δ, c, h⟩ := thm_main_refuted_aux hn C₁ C₂ hC₁ hC₂
  exact ⟨B, N, A, S_clean, 1 / 3, δ, κ, Δ, 1 / 10, c, h⟩

/-- **Probabilistic Disproof of Theorem 4.1 (`\label{thm:main}`, `main.tex:444–493`) under
Gaussian JL Sketching**: for **every** column dimension `n ≥ 2` (`n > k = 1`) and any constants
$C_1, C_2 > 0$, the rank-`1` counterexample in `Matrix (Fin 3) (Fin n) ℝ` satisfies every standing
and local hypothesis (including satisfiability of the Algorithm 1 Step 1a sketch dimension
`algSketchDim 3 α ε δ₀' ≤ s₀` at `s₀ = 1600`, `δ₀' = 1 / 2`, giving genuine dimensionality reduction
`s₀ < n` for `n > 1600`), yet for **every** sketch dimension `s : ℕ` and **every** failure
probability `δ' < 1`, the Gaussian JL probability under
`ProbabilityTheory.jlGaussianMatrixMeasure s n` that Algorithm 1 (or any best rank-`1`
approximation of `filterRows A S_ret`) achieves the claimed error bound is `0 < 1 - δ'`. -/
theorem thm_main_gaussian_prob_refuted {n : ℕ} (hn : 2 ≤ n) (C₁ C₂ : ℝ)
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) :
    ∃ (B N A : Matrix (Fin 3) (Fin n) ℝ) (S_clean : Finset (Fin 3))
      (α δ κ Δ ε c : ℝ),
      A = B + N ∧
      B.rank = 1 ∧
      S_clean.Nonempty ∧
      (advRows S_clean).Nonempty ∧
      0 < α ∧ α < 1 / 2 ∧
      ((advRows S_clean).card : ℝ) = α * (3 : ℝ) ∧
      0 < δ ∧ 1 < κ ∧
      0 < ε ∧ ε < 1 ∧
      (6 + 4 * ε) / ε ≤ κ ∧
      0 < Δ ∧ 0 < c ∧
      (∀ i ∈ S_clean, rowNorm N i ≤ δ) ∧
      (∀ i ∈ S_clean, κ * δ ≤ rowNorm B i) ∧
      (∀ j ∈ advRows S_clean, maxCleanRowNorm B S_clean + Δ ≤ rowNorm A j) ∧
      (∃ Ψ₀ : Matrix (Fin n) (Fin 1) ℝ,
        ∀ i : Fin 3, projectedRowNorms A Ψ₀ i = rowNorm A i) ∧
      (∀ (s : ℕ) (Ψ : Matrix (Fin n) (Fin s) ℝ),
        (∀ i : Fin 3,
          (1 - ε) * rowNorm A i ^ 2 ≤ projectedRowNorms A Ψ i ^ 2 ∧
            projectedRowNorms A Ψ i ^ 2 ≤ (1 + ε) * rowNorm A i ^ 2) →
          sampleThreshold (projectedRowNorms A Ψ) c <
              (1 - ε) * (maxCleanRowNorm B S_clean + Δ) ∧
            retainedRows (projectedRowNorms A Ψ) (sampleThreshold (projectedRowNorms A Ψ) c) =
              S_clean ∧
            sampleThreshold (fun i : Fin 2 ↦ projectedRowNorms A Ψ i.castSucc) c <
              (1 - ε) * (maxCleanRowNorm B S_clean + Δ) ∧
            retainedRows (projectedRowNorms A Ψ)
                (sampleThreshold (fun i : Fin 2 ↦ projectedRowNorms A Ψ i.castSucc) c) =
              S_clean) ∧
      (∃ s₀ : ℕ, ∃ δ₀' : ℝ,
        1 ≤ s₀ ∧ s₀ ≤ 1600 ∧ 0 < δ₀' ∧ δ₀' < 1 ∧ algSketchDim 3 α ε δ₀' ≤ s₀) ∧
      (∀ (s : ℕ) (δ' : ℝ), δ' < 1 →
        (ProbabilityTheory.jlGaussianMatrixMeasure s n).real
            {G | let Ψ := gaussianJLMatrix G
              let S_ret :=
                retainedRows (projectedRowNorms A Ψ) (sampleThreshold (projectedRowNorms A Ψ) c)
              ∃ B_tilde : Matrix (Fin 3) (Fin n) ℝ,
                B_tilde.rank ≤ 1 ∧
                (∀ C : Matrix (Fin 3) (Fin n) ℝ, C.rank ≤ 1 →
                  ‖filterRows A S_ret - B_tilde‖ ≤ ‖filterRows A S_ret - C‖) ∧
                ‖B - B_tilde‖ ≤
                  (1 + ε) * ‖B - B.truncatedSVD 1‖ +
                    C₁ * (δ ^ 2 / minCleanRowNorm B S_clean) +
                    C₂ * separationErrorPsi α (normGap B S_clean Δ)
                      (maxCleanRowNorm B S_clean)} = 0 ∧
          0 < 1 - δ') := by
  obtain ⟨B, N, A, S_clean, δ, κ, Δ, c, hrest⟩ := thm_main_refuted_aux hn C₁ C₂ hC₁ hC₂
  rcases hrest with ⟨hABN, hrank, hSc_ne, hAdv_ne, hα0, hα1, hcard, hδ, hκ, hε0, hε1,
    hSNR, hΔ, hc, hN, hB, hAdv, hΨ₀, hJL, hdet⟩
  have h1600 : algSketchDim 3 (1 / 3) (1 / 10) (1 / 2) ≤ 1600 := by
    rw [algSketchDim_def, Nat.ceil_le]
    have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h4_le : (4 : ℝ) ≤ Real.exp 2 := by
      calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
        _ ≤ Real.exp 1 ^ (2 : ℕ) := by gcongr
        _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
    have hlog4 : Real.log 4 ≤ 2 := (Real.log_le_iff_le_exp (by norm_num)).mpr h4_le
    push_cast
    rw [show (1 - 1 / 3 : ℝ) * 3 / (1 / 2) = 4 by norm_num]
    linarith
  refine ⟨B, N, A, S_clean, 1 / 3, δ, κ, Δ, 1 / 10, c, hABN, hrank, hSc_ne, hAdv_ne, hα0, hα1,
    hcard, hδ, hκ, hε0, hε1, hSNR, hΔ, hc, hN, hB, hAdv, hΨ₀, hJL,
    ⟨1600, 1 / 2, by omega, le_rfl, by norm_num, by norm_num, h1600⟩, ?_⟩
  intro s δ' hδ'
  refine ⟨?_, sub_pos.mpr hδ'⟩
  have hempty :
      {G : Fin s → Fin n → ℝ |
        let Ψ := gaussianJLMatrix G
        let S_ret :=
          retainedRows (projectedRowNorms A Ψ) (sampleThreshold (projectedRowNorms A Ψ) c)
        ∃ B_tilde : Matrix (Fin 3) (Fin n) ℝ,
          B_tilde.rank ≤ 1 ∧
          (∀ C : Matrix (Fin 3) (Fin n) ℝ, C.rank ≤ 1 →
            ‖filterRows A S_ret - B_tilde‖ ≤ ‖filterRows A S_ret - C‖) ∧
          ‖B - B_tilde‖ ≤
            (1 + (1 / 10 : ℝ)) * ‖B - B.truncatedSVD 1‖ +
              C₁ * (δ ^ 2 / minCleanRowNorm B S_clean) +
              C₂ * separationErrorPsi (1 / 3) (normGap B S_clean Δ)
                (maxCleanRowNorm B S_clean)} = ∅ := by
    ext G
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and,
      not_le]
    intro B_tilde hBrank hBbest
    exact (hdet s (gaussianJLMatrix G)).2 B_tilde hBrank hBbest
  rw [hempty, MeasureTheory.measureReal_empty]

/-- **Structural Disproof of Theorem 4.1 for Arbitrary Universal Functions `ψ`**
(`main.tex:444–493`): under standard Lean axioms, for **every** column dimension `n ≥ 2`
(`n > k = 1`), **every** pair of real constants `C₁ C₂ : ℝ`, and **every** function
`ψ : ℝ → ℝ → ℝ → ℝ` (mapping `(α, γ, ε)` to an arbitrary real penalty), there exist a rank-`1`
clean matrix `B`, clean noise `N`, corrupted `A = B + N ∈ ℝ^{3 × n}`, clean row set
`S_clean = {0, 1}`, and parameters `(α, δ, κ, Δ, ε, c)` (`b = M^2`, `δ = κ = M`, `Δ = M^2`,
`normGap B S_clean Δ = 1`) satisfying every standing and local hypothesis of Section 2, Lemma 3.1,
Lemma 3.2, and Theorem 4.1 (including exact outlier detection for every `(1 ± ε)`-JL sketch),
yet for **every** sketch dimension `s : ℕ`, **every** projection `Ψ : Matrix (Fin n) (Fin s) ℝ`,
and **every** best rank-`1` approximation `B_tilde` of `filterRows A S_ret`, the recovery error
satisfies `(1 + ε) * ‖B - B.truncatedSVD 1‖ + C₁ * (δ^2 / minCleanRowNorm B S_clean) +
C₂ * ψ α (normGap B S_clean Δ) ε < ‖B - B_tilde‖`. Thus Theorem 4.1 cannot be repaired merely by
modifying the constants `C₁, C₂` or the function `ψ(α, γ, ε)`. -/
theorem thm_main_refuted_arbitrary_psi {n : ℕ} (hn : 2 ≤ n)
    (C₁ C₂ : ℝ) (ψ : ℝ → ℝ → ℝ → ℝ) :
    ∃ (B N A : Matrix (Fin 3) (Fin n) ℝ) (S_clean : Finset (Fin 3))
      (α δ κ Δ ε c : ℝ),
      A = B + N ∧
      B.rank = 1 ∧
      S_clean.Nonempty ∧
      (advRows S_clean).Nonempty ∧
      0 < α ∧ α < 1 / 2 ∧
      ((advRows S_clean).card : ℝ) = α * (3 : ℝ) ∧
      0 < δ ∧ 1 < κ ∧
      0 < ε ∧ ε < 1 ∧
      (6 + 4 * ε) / ε ≤ κ ∧
      0 < Δ ∧ 0 < c ∧
      (∀ i ∈ S_clean, rowNorm N i ≤ δ) ∧
      (∀ i ∈ S_clean, κ * δ ≤ rowNorm B i) ∧
      (∀ j ∈ advRows S_clean, maxCleanRowNorm B S_clean + Δ ≤ rowNorm A j) ∧
      (∃ Ψ₀ : Matrix (Fin n) (Fin 1) ℝ,
        ∀ i : Fin 3, projectedRowNorms A Ψ₀ i = rowNorm A i) ∧
      (∀ (s : ℕ) (Ψ : Matrix (Fin n) (Fin s) ℝ),
        (∀ i : Fin 3,
          (1 - ε) * rowNorm A i ^ 2 ≤ projectedRowNorms A Ψ i ^ 2 ∧
            projectedRowNorms A Ψ i ^ 2 ≤ (1 + ε) * rowNorm A i ^ 2) →
          sampleThreshold (projectedRowNorms A Ψ) c <
              (1 - ε) * (maxCleanRowNorm B S_clean + Δ) ∧
            retainedRows (projectedRowNorms A Ψ) (sampleThreshold (projectedRowNorms A Ψ) c) =
              S_clean ∧
            sampleThreshold (fun i : Fin 2 ↦ projectedRowNorms A Ψ i.castSucc) c <
              (1 - ε) * (maxCleanRowNorm B S_clean + Δ) ∧
            retainedRows (projectedRowNorms A Ψ)
                (sampleThreshold (fun i : Fin 2 ↦ projectedRowNorms A Ψ i.castSucc) c) =
              S_clean) ∧
      (∀ (s : ℕ) (Ψ : Matrix (Fin n) (Fin s) ℝ),
        let S_ret :=
          retainedRows (projectedRowNorms A Ψ) (sampleThreshold (projectedRowNorms A Ψ) c)
        let rhs :=
          (1 + ε) * ‖B - B.truncatedSVD 1‖ +
            C₁ * (δ ^ 2 / minCleanRowNorm B S_clean) +
            C₂ * ψ α (normGap B S_clean Δ) ε
        rhs < ‖B - robustLowRankApprox A S_ret 1‖ ∧
          ∀ B_tilde : Matrix (Fin 3) (Fin n) ℝ,
            B_tilde.rank ≤ 1 →
            (∀ C : Matrix (Fin 3) (Fin n) ℝ, C.rank ≤ 1 →
              ‖filterRows A S_ret - B_tilde‖ ≤ ‖filterRows A S_ret - C‖) →
            rhs < ‖B - B_tilde‖) := by
  have hn1 : 1 ≤ n := by omega
  let M : ℝ := max 100 (C₁ + C₂ * ψ (1 / 3) 1 (1 / 10) + 1)
  have hM100 : 100 ≤ M := le_max_left _ _
  have hMrhs : C₁ + C₂ * ψ (1 / 3) 1 (1 / 10) + 1 ≤ M := le_max_right _ _
  have hM_pos : 0 < M := by linarith
  let b : ℝ := M ^ 2
  let δ : ℝ := M
  let κ : ℝ := M
  let Δ : ℝ := M ^ 2
  have hb0 : 0 ≤ b := sq_nonneg M
  have hb_pos : 0 < b := sq_pos_of_pos hM_pos
  have hδb : δ ≤ b := by dsimp [δ, b]; nlinarith
  have hδ_lt_Δ : δ < Δ := by dsimp [δ, Δ]; nlinarith
  have hsep_num : (b + δ) * (11 / 10 : ℝ) < (9 / 10 : ℝ) * (b + Δ) := by
    dsimp [b, δ, Δ]; nlinarith
  have hrank : (embedCol0 (n := n) (scaledSignalB b)).rank = 1 := by
    refine rank_embedCol0_eq_one hn1 (scaledSignalB b) ⟨0, ?_⟩
    simp [scaledSignalB, cleanFin3, hb_pos.ne']
  refine ⟨embedCol0 (scaledSignalB b), embedCol0 (scaledNoiseN b δ Δ),
    embedCol0 (scaledSignalB b + scaledNoiseN b δ Δ), cleanFin3, 1 / 3, δ, κ, Δ, 1 / 10, 3,
    embedCol0_add _ _, hrank, cleanFin3_nonempty, advRows_cleanFin3_nonempty,
    by norm_num, by norm_num, card_advRows_cleanFin3_eq, hM_pos, by linarith,
    by norm_num, by norm_num, by linarith, hb_pos, by norm_num,
    rowNorm_embedCol0_scaledNoiseN_le hn1 hM_pos.le,
    kappa_le_rowNorm_embedCol0_scaledSignalB hn1 hb0 (by dsimp [κ, δ, b]; nlinarith),
    advRows_gap_embedCol0_scaledA hn1 hb0 hb0,
    exists_zero_distortion_jl_embedCol0 hn1 _,
    fun _ Ψ hJL ↦ embedCol0_jl_retention hn1 hb0 hM_pos hb0 hδ_lt_Δ hsep_num Ψ hJL, ?_⟩
  intro s Ψ S_ret rhs
  have hbound : ∀ B_tilde : Matrix (Fin 3) (Fin n) ℝ,
      (∀ C : Matrix (Fin 3) (Fin n) ℝ, C.rank ≤ 1 →
        ‖filterRows (embedCol0 (n := n) (scaledSignalB b + scaledNoiseN b δ Δ)) S_ret - B_tilde‖ ≤
          ‖filterRows (embedCol0 (n := n) (scaledSignalB b + scaledNoiseN b δ Δ)) S_ret - C‖) →
      rhs < ‖embedCol0 (n := n) (scaledSignalB b) - B_tilde‖ := by
    intro B_tilde hbest
    have hnorm := sqrt_two_mul_delta_le_frobenius_norm_sub_best_embedCol0 hn1
      hM_pos.le hδb S_ret B_tilde hbest
    dsimp [rhs]
    rw [frobenius_norm_embedCol0_sub_truncatedSVD, normGap_def, maxCleanRowNorm_embedCol0 hn1,
      minCleanRowNorm_embedCol0 hn1, maxCleanRowNorm_scaledSignalB hb0,
      minCleanRowNorm_scaledSignalB hb0]
    have hdiv1 : δ ^ 2 / b = 1 := by dsimp [δ, b]; exact div_self hb_pos.ne'
    rw [hdiv1]
    have h1_lt_sqrt2 : (1 : ℝ) < √2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hM_lt : M < √2 * δ := by
      calc M = 1 * M := (one_mul M).symm
        _ < √2 * M := mul_lt_mul_of_pos_right h1_lt_sqrt2 hM_pos
    have hrhs_lt : (1 + (1 / 10 : ℝ)) * 0 + C₁ * 1 + C₂ * ψ (1 / 3) 1 (1 / 10) < M := by
      linarith
    exact (hrhs_lt.trans hM_lt).trans_le hnorm
  refine ⟨hbound (robustLowRankApprox _ S_ret 1) fun C hC ↦ ?_,
    fun B_tilde _ hbest ↦ hbound B_tilde hbest⟩
  rw [robustLowRankApprox_def]
  exact PaperLib.Matrix.frobenius_norm_sub_truncatedSVD_le_of_rank_le (filterRows _ S_ret) hC

end Disproofs

end Papers.arxiv_2504_02432
