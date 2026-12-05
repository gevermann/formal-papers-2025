module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Cifuentes, Zhuorui Li, "Solving exact
   and noisy rank-one tensor completion with semidefinite programming", arXiv:2511.06062,
   https://arxiv.org/abs/2511.06062v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_06062.Propagation
public import Papers.arxiv_2511_06062.SOSCertificates
public import Papers.arxiv_2511_06062.WeightedCertificates

/-!
# Tightness of Exact and Reweighted SDP Relaxations

This module proves the main exact-completion tightness results for `(SDP-E)` and `(SDP-E^w)`:
tightness of `(SDP-E)` under square-restricted propagation (Theorem 3), the matrix completion
characterization for $d = 2$ (Corollary 1) together with the empty-slice counterexample showing
that mode coverage is required for the necessity direction, existence of tight nonnegative weights
under generalized-square propagation (Theorem 4), and tightness of the geometric layer weights
from Algorithm 1 under square propagation (Theorem 5).

## Main declarations

* `Papers.arxiv_2511_06062.isTightSDPEAt_of_satisfiesSRProp`,
  `Papers.arxiv_2511_06062.isTightSDPE_of_satisfiesSRProp`: tightness of `(SDP-E)` under
  square-restricted propagation (Theorem 3, `thm:tightsdp2`).
* `Papers.arxiv_2511_06062.satisfiesUniqueRecovery_of_isTightSDPE_of_coversAllModes`,
  `Papers.arxiv_2511_06062.isTightSDPE_iff_existsUnique_exactCompletion_of_two_of_coversAllModes`:
  repaired matrix-completion equivalence for $d = 2$ (Corollary 1, `thm:tightmatrix`).
* `Papers.arxiv_2511_06062.emptySliceMask2x2`,
  `Papers.arxiv_2511_06062.isTightSDPE_emptySliceMask2x2`,
  `Papers.arxiv_2511_06062.not_existsUnique_exactCompletion_emptySliceMask2x2`,
  `Papers.arxiv_2511_06062.not_thm_tightmatrix_unguarded`: empty-slice counterexample and
  disproof of the unguarded necessity direction of Corollary 1 (`thm:tightmatrix`).
* `Papers.arxiv_2511_06062.exists_nonneg_weights_isTightWeightedSDPE_of_satisfiesGSProp`:
  tightness of `(SDP-E^w)` for some positive/nonnegative weights under generalized-square
  propagation (Theorem 4, `thm:tight_weighted_sdp`).
* `Papers.arxiv_2511_06062.exists_threshold_isTightWeightedSDPE_algWeights_of_satisfiesSProp`:
  tightness of `(SDP-E^w)` with `algWeights Ω ϑ` for all `ϑ ∈ (0, t)` under square propagation
  (Theorem 5, `thm:tight_sdp_square`).

## Source correspondence

* Section 4, Theorem `\label{thm:tightsdp2}`, Corollary
  `\label{thm:tightmatrix}`, Theorem `\label{thm:tight_weighted_sdp}`, and Theorem
  `\label{thm:tight_sdp_square}`.
* Appendix A.4 and Appendix A.5.

## Formalization notes

* Section 4 (`main.tex:833`, Corollary `\label{thm:tightmatrix}` at `main.tex:845-849`,
  `arXiv:2511.06062v1`) claims that unique recovery is necessary for `(SDP-E)` to be tight.
  When an entire row/column slice is unobserved, the trace objective forces the unobserved slice
  to vanish, yielding a unique rank-one optimal solution despite infinitely many rank-one exact
  completions (`isTightSDPE_emptySliceMask2x2`,
  `not_existsUnique_exactCompletion_emptySliceMask2x2`, `not_thm_tightmatrix_unguarded`). Adding
  the mode-coverage assumption `CoversAllModes Ω` restores the exact equivalence
  (`isTightSDPE_iff_existsUnique_exactCompletion_of_two_of_coversAllModes`).
-/

public section

namespace Papers.arxiv_2511_06062

open MvPolynomial Matrix Optimization.SumOfSquares
open scoped BigOperators

/-! ### 1. Theorem 3: Tightness of `(SDP-E)` under SR-propagation -/

section Theorem3

variable {d : ℕ} {n : Fin d → ℕ} {Ω : Finset (TensorGrid n)} {T_hat : Ω → ℝ}
  {T : TensorGrid n → ℝ}

/-- Tightness of `(SDP-E)` at an exact completion `T` under square-restricted propagation
(Theorem 3, `thm:tightsdp2`). -/
theorem isTightSDPEAt_of_satisfiesSRProp (hSR : SatisfiesSRProp Ω)
    (hT : IsExactCompletion Ω T_hat T) (hT_ne : ∀ α : Ω, T_hat α ≠ 0) :
    IsTightSDPEAt Ω T_hat T := by
  obtain ⟨_, _, _, Q_bar, _, _, hQ_psd, hQ_rank, _, _, hmod⟩ :=
    exists_sos_gram_rank_gridSize_of_satisfiesSRProp hSR hT hT_ne
      (ξ := fun _ ↦ (1 : ℝ)) (fun _ ↦ one_pos) (half_pos one_pos)
  simp only [map_one, one_mul] at hmod
  exact isTightSDPEAt_of_dual_gram_rank_gridSize hT hQ_psd hQ_rank hmod

/-- Tightness of `(SDP-E)` under square-restricted propagation when an exact rank-one completion
exists with nonzero observed entries (Theorem 3, `thm:tightsdp2`). -/
theorem isTightSDPE_of_satisfiesSRProp (hSR : SatisfiesSRProp Ω)
    (hT : IsExactCompletion Ω T_hat T) (hT_ne : ∀ α : Ω, T_hat α ≠ 0) :
    IsTightSDPE Ω T_hat :=
  isTightSDPE_iff.mpr ⟨T, hT, isTightSDPEAt_of_satisfiesSRProp hSR hT hT_ne⟩

end Theorem3

/-! ### 2. Corollary 1: Matrix completion equivalence and empty-slice counterexample -/

section Corollary1

/-- When `Ω` covers all mode slices and observations are nonzero, tightness of `(SDP-E)` implies
that `Ω` satisfies unique recovery (repaired necessity claim of Section 4, `main.tex:833`). -/
theorem satisfiesUniqueRecovery_of_isTightSDPE_of_coversAllModes {d : ℕ} (hd : 0 < d)
    {n : Fin d → ℕ} (hn : ∀ k : Fin d, 0 < n k) {Ω : Finset (TensorGrid n)}
    (hcov : CoversAllModes Ω) {T_hat : Ω → ℝ} (hT_ne : ∀ α : Ω, T_hat α ≠ 0)
    (htight : IsTightSDPE Ω T_hat) : SatisfiesUniqueRecovery Ω := by
  by_contra hnot
  obtain ⟨T, hT, hAt⟩ := isTightSDPE_iff.mp htight
  obtain ⟨T', hT', hne, hsq⟩ :=
    exists_ne_exactCompletion_sq_eq_of_not_satisfiesUniqueRecovery hd hn hcov hT_ne hT hnot
  have hOptT : IsOptimalSDPE Ω T_hat (completedLiftMatrix T) :=
    (isTightSDPEAt_iff.mp hAt).1 (completedLiftMatrix T) |>.mpr rfl
  have htr_eq : (lowerRightBlock (completedLiftMatrix T')).trace =
      (lowerRightBlock (completedLiftMatrix T)).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, lowerRightBlock_apply, completedLiftMatrix_apply,
      liftedVec_inr, ← sq]
    exact Finset.sum_congr rfl fun β _ ↦ hsq β
  have hOptT' : IsOptimalSDPE Ω T_hat (completedLiftMatrix T') :=
    isOptimalSDPE_iff.mpr ⟨isFeasibleSDPE_completedLiftMatrix hT', fun M' hM' ↦
      htr_eq.le.trans ((isOptimalSDPE_iff.mp hOptT).2 M' hM')⟩
  have hmat_eq : completedLiftMatrix T' = completedLiftMatrix T :=
    ((isTightSDPEAt_iff.mp hAt).1 (completedLiftMatrix T')).mp hOptT'
  exact hne <| funext fun β ↦ by
    have h := congrFun (congrFun hmat_eq (.inr β)) (.inl ())
    simpa [completedLiftMatrix_apply, liftedVec_inr, liftedVec_inl] using h

/-- Repaired Corollary 1 (`thm:tightmatrix`): for $d = 2$ with positive dimensions, nonzero
observations admitting an exact completion, and all rows and columns covered by `Ω`, `(SDP-E)` is
tight if and only if `Ω` satisfies unique recovery. -/
theorem isTightSDPE_iff_satisfiesUniqueRecovery_of_two_of_coversAllModes {n : Fin 2 → ℕ}
    (hn : ∀ k : Fin 2, 0 < n k) {Ω : Finset (TensorGrid n)} (hcov : CoversAllModes Ω)
    {T_hat : Ω → ℝ} (hT_ne : ∀ α : Ω, T_hat α ≠ 0) (hfeas : ∃ T, IsExactCompletion Ω T_hat T) :
    IsTightSDPE Ω T_hat ↔ SatisfiesUniqueRecovery Ω := by
  constructor
  · exact satisfiesUniqueRecovery_of_isTightSDPE_of_coversAllModes (by decide) hn hcov hT_ne
  · intro hUR
    obtain ⟨T, hT⟩ := hfeas
    have hSR : SatisfiesSRProp Ω :=
      (satisfiesSRProp_iff_satisfiesUniqueRecovery_of_two hn Ω).mpr hUR
    exact isTightSDPE_of_satisfiesSRProp hSR hT hT_ne

/-- Repaired Corollary 1 (`thm:tightmatrix`) in terms of uniqueness of exact completion: for $d = 2$
with positive dimensions, nonzero observations admitting an exact completion, and all rows and
columns covered by `Ω`, `(SDP-E)` is tight if and only if the exact completion is unique. -/
theorem isTightSDPE_iff_existsUnique_exactCompletion_of_two_of_coversAllModes {n : Fin 2 → ℕ}
    (hn : ∀ k : Fin 2, 0 < n k) {Ω : Finset (TensorGrid n)} (hcov : CoversAllModes Ω)
    {T_hat : Ω → ℝ} (hT_ne : ∀ α : Ω, T_hat α ≠ 0) (hfeas : ∃ T, IsExactCompletion Ω T_hat T) :
    IsTightSDPE Ω T_hat ↔ ∃! T : TensorGrid n → ℝ, IsExactCompletion Ω T_hat T :=
  (isTightSDPE_iff_satisfiesUniqueRecovery_of_two_of_coversAllModes hn hcov hT_ne hfeas).trans
    (existsUnique_exactCompletion_iff_satisfiesUniqueRecovery (by decide) hn hT_ne hfeas).symm

/-- Observation mask `{(0, 0), (0, 1)}` on `[2] × [2]` leaving the second row completely
unobserved. -/
def emptySliceMask2x2 : Finset (TensorGrid ![2, 2]) :=
  {matrixPair (n := ![2, 2]) (0 : Fin 2) (0 : Fin 2),
   matrixPair (n := ![2, 2]) (0 : Fin 2) (1 : Fin 2)}

/-- Constant unit observations on `emptySliceMask2x2`. -/
def emptySliceObs2x2 : emptySliceMask2x2 → ℝ := fun _ ↦ 1

theorem emptySliceObs2x2_ne_zero (α : emptySliceMask2x2) : emptySliceObs2x2 α ≠ 0 :=
  one_ne_zero

/-- Rank-one completion of `emptySliceObs2x2` whose unobserved second row vanishes. -/
def emptySliceZeroCompletion : TensorGrid ![2, 2] → ℝ :=
  Matrix.outerProd (Fin.cons (![1, 0] : Fin 2 → ℝ)
    (Fin.cons (![1, 1] : Fin 2 → ℝ) fun k : Fin 0 ↦ k.elim0))

/-- Second rank-one completion of `emptySliceObs2x2` equal to the all-ones matrix. -/
def emptySliceOnesCompletion : TensorGrid ![2, 2] → ℝ :=
  Matrix.outerProd (Fin.cons (![1, 1] : Fin 2 → ℝ)
    (Fin.cons (![1, 1] : Fin 2 → ℝ) fun k : Fin 0 ↦ k.elim0))

private lemma emptySliceZeroCompletion_apply (i j : Fin 2) :
    emptySliceZeroCompletion (matrixPair (n := ![2, 2]) i j) = if i = 0 then 1 else 0 := by
  trans emptySliceZeroCompletion (Fin.cons i (Fin.cons j fun x : Fin 0 ↦ x.elim0))
  · exact congrArg emptySliceZeroCompletion (matrixPair_def (n := ![2, 2]) i j)
  · fin_cases i <;> fin_cases j <;>
      simp only [emptySliceZeroCompletion, Matrix.outerProd_apply, Fin.prod_univ_two]
    · change (1 : ℝ) * 1 = if (0 : Fin 2) = 0 then 1 else 0; simp
    · change (1 : ℝ) * 1 = if (0 : Fin 2) = 0 then 1 else 0; simp
    · change (0 : ℝ) * 1 = if (1 : Fin 2) = 0 then 1 else 0; simp
    · change (0 : ℝ) * 1 = if (1 : Fin 2) = 0 then 1 else 0; simp

private lemma emptySliceOnesCompletion_apply (i j : Fin 2) :
    emptySliceOnesCompletion (matrixPair (n := ![2, 2]) i j) = 1 := by
  trans emptySliceOnesCompletion (Fin.cons i (Fin.cons j fun x : Fin 0 ↦ x.elim0))
  · exact congrArg emptySliceOnesCompletion (matrixPair_def (n := ![2, 2]) i j)
  · fin_cases i <;> fin_cases j <;>
      simp only [emptySliceOnesCompletion, Matrix.outerProd_apply, Fin.prod_univ_two] <;>
      · change (1 : ℝ) * 1 = 1; norm_num

private lemma isExactCompletion_emptySliceZeroCompletion :
    IsExactCompletion emptySliceMask2x2 emptySliceObs2x2 emptySliceZeroCompletion := by
  refine isExactCompletion_iff.mpr ⟨isRankOneTensor_iff.mpr ⟨?_, ⟨_, rfl⟩⟩, fun α ↦ ?_⟩
  · intro h0
    have := congrFun h0 (matrixPair (n := ![2, 2]) (0 : Fin 2) (0 : Fin 2))
    simp [emptySliceZeroCompletion_apply] at this
  · rcases Finset.mem_insert.mp α.2 with h | h
    · rw [h, emptySliceZeroCompletion_apply]; rfl
    · rw [Finset.mem_singleton.mp h, emptySliceZeroCompletion_apply]; rfl

private lemma isExactCompletion_emptySliceOnesCompletion :
    IsExactCompletion emptySliceMask2x2 emptySliceObs2x2 emptySliceOnesCompletion := by
  refine isExactCompletion_iff.mpr ⟨isRankOneTensor_iff.mpr ⟨?_, ⟨_, rfl⟩⟩, fun α ↦ ?_⟩
  · intro h0
    have := congrFun h0 (matrixPair (n := ![2, 2]) (0 : Fin 2) (0 : Fin 2))
    simp [emptySliceOnesCompletion_apply] at this
  · rcases Finset.mem_insert.mp α.2 with h | h
    · rw [h, emptySliceOnesCompletion_apply]; rfl
    · rw [Finset.mem_singleton.mp h, emptySliceOnesCompletion_apply]; rfl

/-- The $2 \times 2$ empty-slice completion problem `(emptySliceMask2x2, emptySliceObs2x2)` does
not have a unique rank-one completion (both `emptySliceZeroCompletion` and
`emptySliceOnesCompletion` are exact completions). -/
theorem not_existsUnique_exactCompletion_emptySliceMask2x2 :
    ¬ ∃! T : TensorGrid ![2, 2] → ℝ, IsExactCompletion emptySliceMask2x2 emptySliceObs2x2 T := by
  rintro ⟨T, _, huniq⟩
  have h1 := huniq emptySliceZeroCompletion isExactCompletion_emptySliceZeroCompletion
  have h2 := huniq emptySliceOnesCompletion isExactCompletion_emptySliceOnesCompletion
  have hval := congrFun (h1.trans h2.symm) (matrixPair (n := ![2, 2]) (1 : Fin 2) (0 : Fin 2))
  simp [emptySliceZeroCompletion_apply, emptySliceOnesCompletion_apply] at hval

private lemma psd_entry_eq_zero_of_diag_zero {ι : Type*} {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    {i : ι} (hi : M i i = 0) (j : ι) : M i j = 0 := by
  have hW := hM.submatrix ![i, j]
  have hsym : M j i = M i j := by simpa using hM.isHermitian.apply i j
  by_contra hne
  have hquad : ∀ t : ℝ, 0 ≤ 2 * t * M i j + M j j := fun t ↦ by
    have h := hW.dotProduct_mulVec_nonneg ![t, 1]
    simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, Matrix.submatrix_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, hi, hsym] at h
    linarith
  have hneg := hquad (-(M j j + 1) / (2 * M i j))
  have hmul : 2 * (-(M j j + 1) / (2 * M i j)) * M i j = -(M j j + 1) := by
    field_simp [hne]
  linarith

/-- Counterexample to the unguarded necessity direction of Corollary 1 (`thm:tightmatrix`,
`main.tex:845-849`) and `main.tex:833`: on `[2] × [2]` with nonzero observations
`emptySliceObs2x2` on `emptySliceMask2x2`, `(SDP-E)` is tight (uniquely minimized by the rank-one
lift of `emptySliceZeroCompletion`) even though exact completion is not unique. -/
theorem isTightSDPE_emptySliceMask2x2 :
    IsTightSDPE emptySliceMask2x2 emptySliceObs2x2 := by
  have hFeas0 : IsFeasibleSDPE emptySliceMask2x2 emptySliceObs2x2
      (completedLiftMatrix emptySliceZeroCompletion) :=
    isFeasibleSDPE_completedLiftMatrix isExactCompletion_emptySliceZeroCompletion
  let p00 : TensorGrid ![2, 2] := matrixPair (n := ![2, 2]) (0 : Fin 2) (0 : Fin 2)
  let p01 : TensorGrid ![2, 2] := matrixPair (n := ![2, 2]) (0 : Fin 2) (1 : Fin 2)
  let p10 : TensorGrid ![2, 2] := matrixPair (n := ![2, 2]) (1 : Fin 2) (0 : Fin 2)
  let p11 : TensorGrid ![2, 2] := matrixPair (n := ![2, 2]) (1 : Fin 2) (1 : Fin 2)
  have h00_mem : p00 ∈ emptySliceMask2x2 := Finset.mem_insert_self _ _
  have h01_mem : p01 ∈ emptySliceMask2x2 := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hgrid : ∀ α : TensorGrid ![2, 2], α = p00 ∨ α = p01 ∨ α = p10 ∨ α = p11 := fun α ↦ by
    have hlt0 : (α 0).val < 2 := (α 0).isLt
    have hlt1 : (α 1).val < 2 := (α 1).isLt
    have h0 : (α 0).val = 0 ∨ (α 0).val = 1 := by omega
    have h1 : (α 1).val = 0 ∨ (α 1).val = 1 := by omega
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
    · exact Or.inl ((matrixPair_eta α).symm.trans
        (matrixPair_inj.mpr ⟨Fin.ext h0, Fin.ext h1⟩))
    · exact Or.inr (Or.inl ((matrixPair_eta α).symm.trans
        (matrixPair_inj.mpr ⟨Fin.ext h0, Fin.ext h1⟩)))
    · exact Or.inr (Or.inr (Or.inl ((matrixPair_eta α).symm.trans
        (matrixPair_inj.mpr ⟨Fin.ext h0, Fin.ext h1⟩))))
    · exact Or.inr (Or.inr (Or.inr ((matrixPair_eta α).symm.trans
        (matrixPair_inj.mpr ⟨Fin.ext h0, Fin.ext h1⟩))))
  have hsum4 : ∀ f : TensorGrid ![2, 2] → ℝ,
      (∑ β : TensorGrid ![2, 2], f β) = f p00 + f p01 + f p10 + f p11 := fun f ↦ by
    have huniv : (Finset.univ : Finset (TensorGrid ![2, 2])) = {p00, p01, p10, p11} := by
      ext α; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact hgrid α
    have hne : p00 ≠ p01 ∧ p00 ≠ p10 ∧ p00 ≠ p11 ∧ p01 ≠ p10 ∧ p01 ≠ p11 ∧ p10 ≠ p11 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h
      · exact absurd (congrArg Fin.val (matrixPair_inj.mp h).2) (by decide)
      · exact absurd (congrArg Fin.val (matrixPair_inj.mp h).1) (by decide)
      · exact absurd (congrArg Fin.val (matrixPair_inj.mp h).1) (by decide)
      · exact absurd (congrArg Fin.val (matrixPair_inj.mp h).1) (by decide)
      · exact absurd (congrArg Fin.val (matrixPair_inj.mp h).1) (by decide)
      · exact absurd (congrArg Fin.val (matrixPair_inj.mp h).2) (by decide)
    rw [huniv, Finset.sum_insert (by simp [hne.1, hne.2.1, hne.2.2.1]),
      Finset.sum_insert (by simp [hne.2.2.2.1, hne.2.2.2.2.1]),
      Finset.sum_insert (by simp [hne.2.2.2.2.2]), Finset.sum_singleton]
    ring
  have htr0 : (lowerRightBlock (completedLiftMatrix emptySliceZeroCompletion)).trace = 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, lowerRightBlock_apply, hsum4,
      completedLiftMatrix_apply, liftedVec_inr, p00, p01, p10, p11,
      emptySliceZeroCompletion_apply]
    norm_num
  have hbound : ∀ M, IsFeasibleSDPE emptySliceMask2x2 emptySliceObs2x2 M →
      2 ≤ (lowerRightBlock M).trace ∧
      ((lowerRightBlock M).trace ≤ 2 → M = completedLiftMatrix emptySliceZeroCompletion) := by
    intro M hM
    obtain ⟨hPSD, h00, hxΩ, hXΩ, _⟩ := isFeasibleSDPE_iff.mp hM
    have htrM : (lowerRightBlock M).trace =
        1 + 1 + M (.inr p10) (.inr p10) + M (.inr p11) (.inr p11) := by
      simp only [Matrix.trace, Matrix.diag_apply, lowerRightBlock_apply, hsum4]
      rw [hXΩ ⟨p00, h00_mem⟩, hXΩ ⟨p01, h01_mem⟩]; norm_num [emptySliceObs2x2]
    have hd10 : 0 ≤ M (.inr p10) (.inr p10) := by simpa using hPSD.diag_nonneg (i := .inr p10)
    have hd11 : 0 ≤ M (.inr p11) (.inr p11) := by simpa using hPSD.diag_nonneg (i := .inr p11)
    refine ⟨by linarith, fun hle ↦ ?_⟩
    have hz10 : M (.inr p10) (.inr p10) = 0 := by linarith
    have hz11 : M (.inr p11) (.inr p11) = 0 := by linarith
    have hsym : ∀ u v, M u v = M v u := fun u v ↦ by simpa using hPSD.isHermitian.apply v u
    have hrow10 : ∀ v, M (.inr p10) v = 0 := psd_entry_eq_zero_of_diag_zero hPSD hz10
    have hrow11 : ∀ v, M (.inr p11) v = 0 := psd_entry_eq_zero_of_diag_zero hPSD hz11
    have hx00 : M (.inr p00) (.inl ()) = 1 := hxΩ ⟨p00, h00_mem⟩
    have hx01 : M (.inr p01) (.inl ()) = 1 := hxΩ ⟨p01, h01_mem⟩
    have hX00 : M (.inr p00) (.inr p00) = 1 := by simpa [emptySliceObs2x2] using hXΩ ⟨p00, h00_mem⟩
    have hX01 : M (.inr p01) (.inr p01) = 1 := by simpa [emptySliceObs2x2] using hXΩ ⟨p01, h01_mem⟩
    have hX00_01 : M (.inr p00) (.inr p01) = 1 := by
      have h1 := hPSD.submatrix ![Sum.inl (), Sum.inr p00, Sum.inr p01]
      have hq : ∀ t : ℝ, 0 ≤ 2 * t * (M (.inr p00) (.inr p01) - 1) := fun t ↦ by
        have h := h1.dotProduct_mulVec_nonneg ![-(t + 1), t, 1]
        simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_three, Matrix.submatrix_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons, h00, hX00, hX01, hx00, hx01, hsym (.inl ()) (.inr p00),
          hsym (.inl ()) (.inr p01), hsym (.inr p01) (.inr p00)] at h
        linarith
      linarith [hq 1, hq (-1)]
    ext (⟨⟩ | α) (⟨⟩ | β)
    · simpa using h00
    · rw [hsym]
      rcases hgrid β with rfl | rfl | rfl | rfl <;>
        simp [hx00, hx01, hrow10, hrow11, p00, p01, p10, p11, emptySliceZeroCompletion_apply]
    · rcases hgrid α with rfl | rfl | rfl | rfl <;>
        simp [hx00, hx01, hrow10, hrow11, p00, p01, p10, p11, emptySliceZeroCompletion_apply]
    · rcases hgrid α with rfl | rfl | rfl | rfl <;> rcases hgrid β with rfl | rfl | rfl | rfl <;>
        simp [hX00, hX01, hX00_01, hsym (.inr p01) (.inr p00), hrow10, hrow11,
          hsym _ (.inr p10), hsym _ (.inr p11), p00, p01, p10, p11,
          emptySliceZeroCompletion_apply]
  refine isTightSDPE_iff.mpr ⟨emptySliceZeroCompletion, isExactCompletion_emptySliceZeroCompletion,
    isTightSDPEAt_iff.mpr ⟨fun M ↦ ⟨fun hOpt ↦ ?_, fun hEq ↦ ?_⟩,
      rank_completedLiftMatrix _⟩⟩
  · obtain ⟨hFeasM, hMinM⟩ := isOptimalSDPE_iff.mp hOpt
    exact (hbound M hFeasM).2 ((hMinM _ hFeas0).trans_eq htr0)
  · subst hEq
    exact isOptimalSDPE_iff.mpr ⟨hFeas0, fun M' hM' ↦ htr0.le.trans (hbound M' hM').1⟩

/-- Disproof of the unguarded necessity direction of Corollary 1 (`thm:tightmatrix`,
`main.tex:845-849`) without the mode-coverage assumption `CoversAllModes Ω`. -/
theorem not_thm_tightmatrix_unguarded :
    ¬ (∀ (n : Fin 2 → ℕ), (∀ k, 0 < n k) →
        ∀ (Ω : Finset (TensorGrid n)) (T_hat : Ω → ℝ),
          (∀ α : Ω, T_hat α ≠ 0) → (∃ T, IsExactCompletion Ω T_hat T) →
          (IsTightSDPE Ω T_hat ↔ ∃! T : TensorGrid n → ℝ, IsExactCompletion Ω T_hat T)) := by
  intro h
  have hiff := h ![2, 2] (fun k ↦ by fin_cases k <;> norm_num)
    emptySliceMask2x2 emptySliceObs2x2 emptySliceObs2x2_ne_zero
    ⟨emptySliceZeroCompletion, isExactCompletion_emptySliceZeroCompletion⟩
  exact not_existsUnique_exactCompletion_emptySliceMask2x2
    (hiff.mp isTightSDPE_emptySliceMask2x2)

end Corollary1

/-! ### 3. Theorem 4: Tightness of `(SDP-E^w)` under GS-propagation -/

section WeightedTightness

variable {d : ℕ} {n : Fin d → ℕ} {Ω : Finset (TensorGrid n)} {T_hat : Ω → ℝ}
  {T : TensorGrid n → ℝ}

private lemma posSemidef_sum {ι α : Type*} {s : Finset α}
    {f : α → Matrix ι ι ℝ} (hf : ∀ a ∈ s, (f a).PosSemidef) :
    (∑ a ∈ s, f a).PosSemidef := by
  classical
  induction s using Finset.induction with
  | empty => simpa using Matrix.PosSemidef.zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma quadGramPoly_zero {σ : Type*} [Fintype σ] :
    quadGramPoly (0 : Matrix (Unit ⊕ σ) (Unit ⊕ σ) ℝ) = 0 := by
  simp [quadGramPoly_def]

private lemma quadGramPoly_sum {α σ : Type*} [Fintype σ]
    (s : Finset α) (f : α → Matrix (Unit ⊕ σ) (Unit ⊕ σ) ℝ) :
    quadGramPoly (∑ a ∈ s, f a) = ∑ a ∈ s, quadGramPoly (f a) := by
  classical
  induction s using Finset.induction with
  | empty => simp [quadGramPoly_zero]
  | @insert a s ha ih => rw [Finset.sum_insert ha, quadGramPoly_add, ih, Finset.sum_insert ha]

private lemma modEqSubspace_symm {σ : Type*} {G : Submodule ℝ (MvPolynomial σ ℝ)}
    {p q : MvPolynomial σ ℝ} (h : ModEqSubspace G p q) : ModEqSubspace G q p := by
  rw [modEqSubspace_iff_sub_mem] at h ⊢
  simpa only [neg_sub] using G.neg_mem h

private lemma fPoly_sq_eq_gPoly_sub (T : TensorGrid n → ℝ) (β : TensorGrid n) :
    (fPoly T β) ^ 2 = gPoly T β - C (2 * T β) * fPoly T β := by
  simp only [fPoly_def, gPoly_def, map_mul, map_ofNat, map_pow]
  ring

private lemma quadGramPoly_noisyPenaltyMatrix (T : TensorGrid n → ℝ) (β : TensorGrid n) :
    quadGramPoly (noisyPenaltyMatrix (T β) β) = (fPoly T β) ^ 2 := by
  rw [noisyPenaltyMatrix_def, quadGramPoly_vecMulVec, fPoly_def]
  congr 1
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.single_apply, apply_ite C, map_one, map_zero,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, map_neg]
  ring

private lemma posSemidef_noisyPenaltyMatrix (t_val : ℝ) (β : TensorGrid n) :
    (noisyPenaltyMatrix t_val β).PosSemidef := by
  have hstar : star (Sum.elim (fun _ : Unit ↦ -t_val) (Pi.single β (1 : ℝ))) =
      Sum.elim (fun _ : Unit ↦ -t_val) (Pi.single β (1 : ℝ)) := funext fun _ ↦ star_trivial _
  rw [noisyPenaltyMatrix_def]
  nth_rw 2 [← hstar]
  exact Matrix.posSemidef_vecMulVec_self_star _

private lemma dotProduct_mulVec_noisyPenaltyMatrix (t_val : ℝ) (β : TensorGrid n)
    (v : Unit ⊕ TensorGrid n → ℝ) :
    v ⬝ᵥ (noisyPenaltyMatrix t_val β).mulVec v = (v (.inr β) - t_val * v (.inl ())) ^ 2 := by
  classical
  let w : Unit ⊕ TensorGrid n → ℝ := Sum.elim (fun _ ↦ -t_val) (Pi.single β 1)
  have hw : dotProduct w v = v (.inr β) - t_val * v (.inl ()) := by
    simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, PUnit.default_eq_unit, w,
      Sum.elim_inl, Sum.elim_inr, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    ring
  have hmul : (noisyPenaltyMatrix t_val β).mulVec v = (dotProduct w v) • w := by
    ext i
    simp only [noisyPenaltyMatrix_def, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply,
      Pi.smul_apply, smul_eq_mul, w, mul_assoc, ← Finset.mul_sum]
    ring
  rw [hmul, dotProduct_smul, smul_eq_mul, dotProduct_comm v w, hw, sq]

private lemma eval_eq_zero_of_mem_I2_sup_J2 (hT : IsExactCompletion Ω T_hat T)
    {p : MvPolynomial (TensorGrid n) ℝ} (hp : p ∈ obsSubspaceI2 Ω T_hat ⊔ squareSubspaceJ2 n) :
    eval T p = 0 := by
  have h1 : ∀ q ∈ obsSubspaceI2 Ω T_hat, eval T q = 0 := fun q hq ↦ by
    have hobs := (isExactCompletion_iff.mp hT).2
    rw [obsSubspaceI2_def] at hq
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ h1 h2 ↦ by simp [h1, h2])
      (fun a _ _ h1 ↦ by simp [h1]) hq
    rintro _ (⟨α, rfl⟩ | ⟨α, rfl⟩) <;> simp [hobs α]
  have h2 : ∀ q ∈ squareSubspaceJ2 n, eval T q = 0 := fun q hq ↦ by
    have hR : IsRankAtMostOneTensor T := (isRankOneTensor_def T ▸ (isExactCompletion_iff.mp hT).1).2
    rw [squareSubspaceJ2_def] at hq
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ h1 h2 ↦ by simp [h1, h2])
      (fun a _ _ h1 ↦ by simp [h1]) hq
    rintro _ ⟨α₁, α₂, α₃, α₄, hsq, rfl⟩
    simp [isRankAtMostOneTensor_mul_eq_of_isSquare hR hsq]
  obtain ⟨q₁, hq₁, q₂, hq₂, rfl⟩ := Submodule.mem_sup.mp hp
  simp [h1 q₁ hq₁, h2 q₂ hq₂]

/-- Existence of positive (in particular nonnegative) weights making `(SDP-E^w)` tight under
generalized-square propagation (Theorem 4, `thm:tight_weighted_sdp`). -/
theorem exists_nonneg_weights_isTightWeightedSDPE_of_satisfiesGSProp (hGS : SatisfiesGSProp Ω)
    (hT : IsExactCompletion Ω T_hat T) (hT_ne : ∀ α : Ω, T_hat α ≠ 0) :
    ∃ w : TensorGrid n → ℝ, (∀ β : TensorGrid n, 0 < w β) ∧
      IsTightWeightedSDPE Ω T_hat w ∧ IsTightWeightedSDPEAt Ω T_hat w T := by
  classical
  choose S_β w_β p_β hw_nn hp_sos hmod_β using
    fun β : TensorGrid n ↦ exists_weighted_sos_of_satisfiesGSProp hGS hT hT_ne β (T β)
  let w : TensorGrid n → ℝ := fun γ ↦ 2 + ∑ β : TensorGrid n, if γ ∈ S_β β then w_β β γ else 0
  have hw_pos : ∀ γ : TensorGrid n, 0 < w γ := fun γ ↦ by
    have hnn : 0 ≤ ∑ β : TensorGrid n, if γ ∈ S_β β then w_β β γ else 0 :=
      Finset.sum_nonneg fun β _ ↦ by split_ifs <;> [exact hw_nn β γ; exact le_rfl]
    dsimp only [w]; linarith
  obtain ⟨Q_p, hQp_psd, hQp_poly⟩ :=
    isBoundedDegreeSOS_one_iff_exists_posSemidef_quadGramPoly.mp
      (IsBoundedDegreeSOS.sum fun β _ ↦ hp_sos β)
  let Q_bar : Matrix (Unit ⊕ TensorGrid n) (Unit ⊕ TensorGrid n) ℝ :=
    (∑ β : TensorGrid n, noisyPenaltyMatrix (T β) β) + Q_p
  have hQ_psd : Q_bar.PosSemidef :=
    (posSemidef_sum fun β _ ↦ posSemidef_noisyPenaltyMatrix (T β) β).add hQp_psd
  have hQ_poly : quadGramPoly Q_bar = ∑ β : TensorGrid n, ((fPoly T β) ^ 2 + p_β β) := by
    rw [show Q_bar = (∑ β, noisyPenaltyMatrix (T β) β) + Q_p from rfl, quadGramPoly_add,
      quadGramPoly_sum, hQp_poly, Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun β _ ↦ quadGramPoly_noisyPenaltyMatrix T β
  have hmod_step : ∀ β : TensorGrid n, ModEqSubspace (obsSubspaceI2 Ω T_hat ⊔ squareSubspaceJ2 n)
      ((fPoly T β) ^ 2 + p_β β)
      (C 2 * gPoly T β + ∑ γ ∈ S_β β, C (w_β β γ) * gPoly T γ) := fun β ↦ by
    have hmem := modEqSubspace_iff_sub_mem.mp (hmod_β β)
    refine modEqSubspace_iff_sub_mem.mpr ?_
    have heq : (C 2 * gPoly T β + ∑ γ ∈ S_β β, C (w_β β γ) * gPoly T γ) -
        ((fPoly T β) ^ 2 + p_β β) =
        (gPoly T β + ∑ γ ∈ S_β β, C (w_β β γ) * gPoly T γ) -
        (-C (2 * T β) * fPoly T β + p_β β) := by
      rw [fPoly_sq_eq_gPoly_sub, map_ofNat]; ring
    rwa [heq]
  have hmod_all : ModEqSubspace (obsSubspaceI2 Ω T_hat ⊔ squareSubspaceJ2 n)
      (quadGramPoly Q_bar) (∑ γ : TensorGrid n, C (w γ) * gPoly T γ) := by
    rw [hQ_poly]
    have hsum : ModEqSubspace (obsSubspaceI2 Ω T_hat ⊔ squareSubspaceJ2 n)
        (∑ β : TensorGrid n, ((fPoly T β) ^ 2 + p_β β))
        (∑ β : TensorGrid n, (C 2 * gPoly T β + ∑ γ ∈ S_β β, C (w_β β γ) * gPoly T γ)) := by
      rw [modEqSubspace_iff_sub_mem, ← Finset.sum_sub_distrib]
      exact sum_mem fun β _ ↦ modEqSubspace_iff_sub_mem.mp (hmod_step β)
    have hrhs : (∑ β : TensorGrid n, (C 2 * gPoly T β + ∑ γ ∈ S_β β, C (w_β β γ) * gPoly T γ)) =
        ∑ γ : TensorGrid n, C (w γ) * gPoly T γ := by
      rw [Finset.sum_add_distrib]
      have hswap : (∑ β : TensorGrid n, ∑ γ ∈ S_β β, C (w_β β γ) * gPoly T γ) =
          ∑ γ : TensorGrid n, C (∑ β : TensorGrid n, if γ ∈ S_β β then w_β β γ else 0) *
            gPoly T γ := by
        trans ∑ β : TensorGrid n, ∑ γ : TensorGrid n,
            (if γ ∈ S_β β then C (w_β β γ) * gPoly T γ else 0)
        · exact Finset.sum_congr rfl fun β _ ↦ by rw [Finset.sum_ite_mem, Finset.univ_inter]
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun γ _ ↦ ?_
          rw [map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun β _ ↦ ?_
          split_ifs <;> simp
      rw [hswap, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      simp only [w, map_add, map_ofNat, add_mul]
    rwa [hrhs] at hsum
  have hQ_ker : Q_bar.mulVec (liftedVec T) = 0 := by
    rw [posSemidef_mulVec_eq_zero_iff_dotProduct_eq_zero hQ_psd, ← eval_quadGramPoly]
    have hdiff := eval_eq_zero_of_mem_I2_sup_J2 hT (modEqSubspace_iff_sub_mem.mp hmod_all)
    rw [map_sub, map_sum, Finset.sum_eq_zero (fun γ _ ↦ by simp [eval_gPoly]), zero_sub] at hdiff
    exact neg_eq_zero.mp hdiff
  have hQ_rank : Q_bar.rank = gridSize n := by
    refine rank_eq_gridSize_of_ker_eq_span_liftedVec hQ_ker fun v hv ↦ ?_
    have hdot : v ⬝ᵥ Q_bar.mulVec v = 0 := hv
    rw [show Q_bar = (∑ β, noisyPenaltyMatrix (T β) β) + Q_p from rfl,
      Matrix.add_mulVec, dotProduct_add, Matrix.sum_mulVec, dotProduct_sum] at hdot
    have hQp_nn : 0 ≤ v ⬝ᵥ Q_p.mulVec v := by
      simpa only [star_trivial] using hQp_psd.dotProduct_mulVec_nonneg v
    have hsum_nn : 0 ≤ ∑ β : TensorGrid n, v ⬝ᵥ (noisyPenaltyMatrix (T β) β).mulVec v :=
      Finset.sum_nonneg fun β _ ↦ by rw [dotProduct_mulVec_noisyPenaltyMatrix]; exact sq_nonneg _
    have hsum0 : ∑ β : TensorGrid n, (v (.inr β) - T β * v (.inl ())) ^ 2 = 0 := by
      have : (∑ β : TensorGrid n, v ⬝ᵥ (noisyPenaltyMatrix (T β) β).mulVec v) = 0 := by linarith
      simpa only [dotProduct_mulVec_noisyPenaltyMatrix] using this
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0
    intro β
    have hsq0 : v (.inr β) - T β * v (.inl ()) = 0 := sq_eq_zero_iff.mp (hall β (Finset.mem_univ β))
    linarith
  have hAt :=
    isTightWeightedSDPEAt_of_dual_gram_rank_gridSize hT hQ_psd hQ_rank (modEqSubspace_symm hmod_all)
  exact ⟨w, hw_pos, isTightWeightedSDPE_iff.mpr ⟨T, hT, hAt⟩, hAt⟩

/-! ### 4. Theorem 5: Tightness of `(SDP-E^w)` with Algorithm 1 weights under S-propagation -/

private lemma exists_layer_coeffs {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Finset ι) (lvl : ι → ℕ) (S : ι → Finset ι) (w : ι → ι → ℝ)
    (hw_nn : ∀ β γ, 0 ≤ w β γ)
    (hstrict : ∀ β ∈ U, ∀ γ ∈ S β, lvl γ < lvl β)
    {ϑ : ℝ} (hϑ_pos : 0 < ϑ) (hϑ_lt1 : ϑ < 1)
    (hsmall : ϑ * (∑ β ∈ U, ∑ γ : ι, w β γ) ≤ 1 / 2) :
    ∃ c : ι → ℝ,
      (∀ β ∈ U, 0 < c β ∧ c β ≤ ϑ ^ lvl β / 2) ∧
      (∀ β ∉ U, c β = 0) ∧
      ∀ γ ∈ U, 2 * c γ + ∑ β ∈ U, (if γ ∈ S β then c β * w β γ else 0) = ϑ ^ lvl γ := by
  let M : ℕ := Finset.univ.sup lvl
  have hlvl_le : ∀ β : ι, lvl β ≤ M := fun β ↦ Finset.le_sup (f := lvl) (Finset.mem_univ β)
  suffices hrec : ∀ k : ℕ, ∃ c : ι → ℝ,
      (∀ β ∈ U, M - lvl β < k → 0 < c β ∧ c β ≤ ϑ ^ lvl β / 2) ∧
      (∀ β, (β ∉ U ∨ k ≤ M - lvl β) → c β = 0) ∧
      ∀ γ ∈ U, M - lvl γ < k →
        2 * c γ + ∑ β ∈ U, (if γ ∈ S β then c β * w β γ else 0) = ϑ ^ lvl γ by
    obtain ⟨c, hpos, hzero, heq⟩ := hrec (M + 1)
    exact ⟨c, fun β hβ ↦ hpos β hβ (by omega), fun β hβ ↦ hzero β (Or.inl hβ),
      fun γ hγ ↦ heq γ hγ (by omega)⟩
  intro k
  induction k with
  | zero =>
    exact ⟨fun _ ↦ 0, fun _ _ h ↦ by omega, fun _ _ ↦ rfl, fun _ _ h ↦ by omega⟩
  | succ k ih =>
    obtain ⟨c, hpos, hzero, heq⟩ := ih
    let c' : ι → ℝ := fun γ ↦
      if γ ∈ U ∧ M - lvl γ = k then
        (ϑ ^ lvl γ - ∑ β ∈ U, if γ ∈ S β then c β * w β γ else 0) / 2
      else c γ
    have hsum_eq : ∀ γ ∈ U, M - lvl γ ≤ k →
        (∑ β ∈ U, if γ ∈ S β then c' β * w β γ else 0) =
        ∑ β ∈ U, if γ ∈ S β then c β * w β γ else 0 := fun γ _ hγk ↦
      Finset.sum_congr rfl fun β hβ ↦ by
        split_ifs with hγS
        · have hlt := hstrict β hβ γ hγS
          have hne : M - lvl β ≠ k := by have := hlvl_le β; have := hlvl_le γ; omega
          simp [c', hne]
        · rfl
    have hborrow : ∀ γ ∈ U, M - lvl γ = k →
        0 ≤ (∑ β ∈ U, if γ ∈ S β then c β * w β γ else 0) ∧
        (∑ β ∈ U, if γ ∈ S β then c β * w β γ else 0) ≤ ϑ ^ lvl γ / 4 := fun γ _ hγk ↦ by
      have hc_nn : ∀ β ∈ U, γ ∈ S β → 0 ≤ c β ∧ c β ≤ ϑ ^ lvl β / 2 := fun β hβ hγS ↦ by
        have hlt := hstrict β hβ γ hγS
        have h1 := hpos β hβ (by have := hlvl_le β; have := hlvl_le γ; omega)
        exact ⟨h1.1.le, h1.2⟩
      refine ⟨Finset.sum_nonneg fun β hβ ↦ ?_, ?_⟩
      · split_ifs with hγS
        · exact mul_nonneg (hc_nn β hβ hγS).1 (hw_nn β γ)
        · exact le_rfl
      · have hterm : ∀ β ∈ U, (if γ ∈ S β then c β * w β γ else 0) ≤
            (ϑ ^ (lvl γ + 1) / 2) * ∑ γ' : ι, w β γ' := fun β hβ ↦ by
          split_ifs with hγS
          · have hlt := hstrict β hβ γ hγS
            have hpow : ϑ ^ lvl β ≤ ϑ ^ (lvl γ + 1) :=
              pow_le_pow_of_le_one hϑ_pos.le hϑ_lt1.le hlt
            have hwle : w β γ ≤ ∑ γ' : ι, w β γ' :=
              Finset.single_le_sum (fun γ' _ ↦ hw_nn β γ') (Finset.mem_univ γ)
            have hc1 : c β ≤ ϑ ^ (lvl γ + 1) / 2 := (hc_nn β hβ hγS).2.trans (by linarith)
            exact mul_le_mul hc1 hwle (hw_nn β γ) (by positivity)
          · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun γ' _ ↦ hw_nn β γ')
        calc (∑ β ∈ U, if γ ∈ S β then c β * w β γ else 0)
            ≤ ∑ β ∈ U, (ϑ ^ (lvl γ + 1) / 2) * ∑ γ' : ι, w β γ' := Finset.sum_le_sum hterm
          _ = (ϑ ^ lvl γ / 2) * (ϑ * ∑ β ∈ U, ∑ γ' : ι, w β γ') := by
              rw [← Finset.mul_sum, pow_succ]; ring
          _ ≤ (ϑ ^ lvl γ / 2) * (1 / 2) :=
              mul_le_mul_of_nonneg_left hsmall (by positivity)
          _ = ϑ ^ lvl γ / 4 := by ring
    refine ⟨c', fun β hβ hβk ↦ ?_, fun β hβ ↦ ?_, fun γ hγ hγk ↦ ?_⟩
    · by_cases hEq : M - lvl β = k
      · simp only [c', hβ, hEq, and_self, ↓reduceIte]
        obtain ⟨hb_nn, hb_le⟩ := hborrow β hβ hEq
        have hpow_pos : 0 < ϑ ^ lvl β := pow_pos hϑ_pos _
        exact ⟨by linarith, by linarith⟩
      · simp only [c', hEq, and_false, ↓reduceIte]
        exact hpos β hβ (by omega)
    · have hcond : ¬ (β ∈ U ∧ M - lvl β = k) := fun ⟨h1, h2⟩ ↦ hβ.elim (· h1) (by omega)
      simp only [c', hcond, ↓reduceIte]
      exact hzero β (hβ.elim Or.inl fun h ↦ Or.inr (by omega))
    · rw [hsum_eq γ hγ (by omega)]
      by_cases hEq : M - lvl γ = k
      · simp only [c', hγ, hEq, and_self, ↓reduceIte]; ring
      · simp only [c', hEq, and_false, ↓reduceIte]
        exact heq γ hγ (by omega)

/-- Tightness of `(SDP-E^w)` with the geometric layer weights `algWeights Ω ϑ` from Algorithm 1
for all sufficiently small `ϑ ∈ (0, t)` under square propagation (Theorem 5,
`thm:tight_sdp_square`). -/
theorem exists_threshold_isTightWeightedSDPE_algWeights_of_satisfiesSProp (hS : SatisfiesSProp Ω)
    (hT : IsExactCompletion Ω T_hat T) (hT_ne : ∀ α : Ω, T_hat α ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∀ ϑ ∈ Set.Ioo (0 : ℝ) t,
      IsTightWeightedSDPE Ω T_hat (algWeights Ω ϑ) ∧
      IsTightWeightedSDPEAt Ω T_hat (algWeights Ω ϑ) T := by
  classical
  have hex : ∀ β : TensorGrid n, ∃ ℓ : ℕ, β ∈ sPropCumul Ω ℓ := fun β ↦
    exists_mem_sPropCumul_of_inSProp (satisfiesSProp_iff.mp hS β)
  let U : Finset (TensorGrid n) := Finset.univ.filter fun β ↦ β ∉ srPropSet Ω
  have hmemU : ∀ β, β ∈ U ↔ β ∉ srPropSet Ω := fun β ↦ by simp [U]
  have hlayer_pos : ∀ β ∈ U, ∃ ℓ : ℕ, sPropLayerIdx Ω β = ℓ + 1 ∧ β ∈ sPropLayer Ω (ℓ + 1) := by
    intro β hβ
    have hne0 : sPropLayerIdx Ω β ≠ 0 := fun h0 ↦
      (hmemU β).mp hβ (sPropLayer_zero Ω ▸ (sPropLayerIdx_eq_iff_mem_sPropLayer (hex β) 0).mp h0)
    obtain ⟨ℓ, hℓ⟩ := Nat.exists_eq_succ_of_ne_zero hne0
    exact ⟨ℓ, hℓ, (sPropLayerIdx_eq_iff_mem_sPropLayer (hex β) (ℓ + 1)).mp hℓ⟩
  have hex_cert : ∀ β : TensorGrid n, ∃ (S_β : Finset (TensorGrid n)) (w_β : TensorGrid n → ℝ)
      (p_β : MvPolynomial (TensorGrid n) ℝ),
      (∀ γ, 0 ≤ w_β γ) ∧
      (β ∈ U → ∀ γ ∈ S_β, sPropLayerIdx Ω γ < sPropLayerIdx Ω β) ∧
      IsBoundedDegreeSOS 1 p_β ∧
      (β ∈ U → ModEqSubspace (obsSubspaceI2 Ω T_hat ⊔ squareSubspaceJ2 n)
        ((fPoly T β) ^ 2 + p_β)
        (C 2 * gPoly T β + ∑ γ ∈ S_β, C (w_β γ) * gPoly T γ)) := fun β ↦ by
    by_cases hβ : β ∈ U
    · obtain ⟨ℓ, hℓ_eq, hβ_layer⟩ := hlayer_pos β hβ
      obtain ⟨S_β, w_β, p_β, hS_sub, hw_nn, hp_sos, hmod⟩ :=
        exists_weighted_sos_sPropLayer hT hT_ne hβ_layer (T β)
      refine ⟨S_β, w_β, p_β, hw_nn, fun _ γ hγS ↦ ?_, hp_sos, fun _ ↦ ?_⟩
      · have hγ_cum : γ ∈ sPropCumul Ω ℓ := hS_sub hγS
        obtain ⟨r, hr_le, hγ_r⟩ := (mem_sPropCumul_iff_exists_sPropLayer Ω ℓ γ).mp hγ_cum
        have hr_eq : sPropLayerIdx Ω γ = r :=
          (sPropLayerIdx_eq_iff_mem_sPropLayer (hex γ) r).mpr hγ_r
        omega
      · refine modEqSubspace_iff_sub_mem.mpr ?_
        have hmem := modEqSubspace_iff_sub_mem.mp hmod
        have heq : (C 2 * gPoly T β + ∑ γ ∈ S_β, C (w_β γ) * gPoly T γ) -
            ((fPoly T β) ^ 2 + p_β) =
            (gPoly T β + ∑ γ ∈ S_β, C (w_β γ) * gPoly T γ) -
            (-C (2 * T β) * fPoly T β + p_β) := by
          rw [fPoly_sq_eq_gPoly_sub, map_ofNat]; ring
        rwa [heq]
    · exact ⟨∅, fun _ ↦ 0, 0, fun _ ↦ le_rfl, fun h ↦ absurd h hβ,
        isBoundedDegreeSOS_zero 1, fun h ↦ absurd h hβ⟩
  choose S_β w_β p_β hw_nn hstrict hp_sos hmod_β using hex_cert
  let M_w : ℝ := ∑ β ∈ U, ∑ γ : TensorGrid n, w_β β γ
  have hMw_nn : 0 ≤ M_w :=
    Finset.sum_nonneg fun β _ ↦ Finset.sum_nonneg fun γ _ ↦ hw_nn β γ
  let t : ℝ := min (1 / 2) (1 / (2 * M_w + 2))
  refine ⟨t, lt_min (by norm_num) (by positivity), (min_le_left _ _).trans_lt (by norm_num),
    fun ϑ ⟨hϑ_pos, hϑ_lt⟩ ↦ ?_⟩
  have hϑ_lt1 : ϑ < 1 := hϑ_lt.trans_le ((min_le_left _ _).trans (by norm_num))
  have hsmall : ϑ * M_w ≤ 1 / 2 := by
    have h1 : ϑ ≤ 1 / (2 * M_w + 2) := hϑ_lt.le.trans (min_le_right _ _)
    have h2 : ϑ * (2 * M_w + 2) ≤ 1 := (le_div_iff₀ (by linarith)).mp h1
    nlinarith
  obtain ⟨c, hc_pos, hc_zero, hc_eq⟩ :=
    exists_layer_coeffs U (sPropLayerIdx Ω) S_β w_β hw_nn hstrict hϑ_pos hϑ_lt1 hsmall
  let ι_sr : TensorGrid n → ℝ := fun γ ↦
    if γ ∈ srPropSet Ω then 1 - ∑ β ∈ U, if γ ∈ S_β β then c β * w_β β γ else 0 else 0
  have hι_pos : ∀ γ ∈ srPropSet Ω, 0 < ι_sr γ := fun γ hγ ↦ by
    simp only [ι_sr, hγ, ↓reduceIte]
    have hsum_le : (∑ β ∈ U, if γ ∈ S_β β then c β * w_β β γ else 0) ≤ 1 / 4 := by
      have hterm : ∀ β ∈ U, (if γ ∈ S_β β then c β * w_β β γ else 0) ≤
          (ϑ / 2) * ∑ γ' : TensorGrid n, w_β β γ' := fun β hβ ↦ by
        split_ifs with hγS
        · have hlvl0 : sPropLayerIdx Ω γ = 0 := sPropLayerIdx_eq_zero_of_mem_srPropSet hγ
          have hlt : 1 ≤ sPropLayerIdx Ω β := by
            have := hstrict β hβ γ hγS; omega
          have hpow : ϑ ^ sPropLayerIdx Ω β ≤ ϑ := by
            simpa only [pow_one] using pow_le_pow_of_le_one hϑ_pos.le hϑ_lt1.le hlt
          have hwle : w_β β γ ≤ ∑ γ' : TensorGrid n, w_β β γ' :=
            Finset.single_le_sum (fun γ' _ ↦ hw_nn β γ') (Finset.mem_univ γ)
          exact mul_le_mul ((hc_pos β hβ).2.trans (by linarith)) hwle (hw_nn β γ) (by positivity)
        · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun γ' _ ↦ hw_nn β γ')
      calc (∑ β ∈ U, if γ ∈ S_β β then c β * w_β β γ else 0)
          ≤ ∑ β ∈ U, (ϑ / 2) * ∑ γ' : TensorGrid n, w_β β γ' := Finset.sum_le_sum hterm
        _ = (1 / 2) * (ϑ * M_w) := by rw [← Finset.mul_sum]; dsimp only [M_w]; ring
        _ ≤ (1 / 2) * (1 / 2) := mul_le_mul_of_nonneg_left hsmall (by norm_num)
        _ = 1 / 4 := by ring
    linarith
  have hι_zero : ∀ γ, γ ∉ srPropSet Ω → ι_sr γ = 0 := fun γ hγ ↦ by
    simp only [ι_sr, hγ, ↓reduceIte]
  obtain ⟨_, _, _, Q_SR, _, _, hQSR_psd, hQSR_ker, _, _, hQSR_mod⟩ :=
    exists_sos_on_srPropSet hT hT_ne hι_pos hι_zero (half_pos one_pos)
  obtain ⟨Q_p, hQp_psd, hQp_poly⟩ :=
    isBoundedDegreeSOS_one_iff_exists_posSemidef_quadGramPoly.mp
      (IsBoundedDegreeSOS.sum fun β hβ ↦
        IsBoundedDegreeSOS.smul (hc_pos β hβ).1.le (hp_sos β))
  let Q_U : Matrix (Unit ⊕ TensorGrid n) (Unit ⊕ TensorGrid n) ℝ :=
    ∑ β ∈ U, c β • noisyPenaltyMatrix (T β) β
  let Q_bar : Matrix (Unit ⊕ TensorGrid n) (Unit ⊕ TensorGrid n) ℝ := Q_SR + Q_U + Q_p
  have hQU_psd : Q_U.PosSemidef :=
    posSemidef_sum fun β hβ ↦ (posSemidef_noisyPenaltyMatrix (T β) β).smul (hc_pos β hβ).1.le
  have hQ_psd : Q_bar.PosSemidef := (hQSR_psd.add hQU_psd).add hQp_psd
  have hQ_mod : ModEqSubspace (obsSubspaceI2 Ω T_hat ⊔ squareSubspaceJ2 n)
      (quadGramPoly Q_bar) (∑ γ : TensorGrid n, C (algWeights Ω ϑ γ) * gPoly T γ) := by
    have hQU_poly : quadGramPoly Q_U = ∑ β ∈ U, C (c β) * (fPoly T β) ^ 2 := by
      rw [show Q_U = ∑ β ∈ U, c β • noisyPenaltyMatrix (T β) β from rfl, quadGramPoly_sum]
      exact Finset.sum_congr rfl fun β _ ↦ by
        rw [quadGramPoly_smul, quadGramPoly_noisyPenaltyMatrix, smul_eq_C_mul]
    have hmod_U : ModEqSubspace (obsSubspaceI2 Ω T_hat ⊔ squareSubspaceJ2 n)
        (quadGramPoly Q_U + quadGramPoly Q_p)
        (∑ β ∈ U, C (c β) * (C 2 * gPoly T β + ∑ γ ∈ S_β β, C (w_β β γ) * gPoly T γ)) := by
      rw [hQU_poly, hQp_poly, ← Finset.sum_add_distrib, modEqSubspace_iff_sub_mem,
        ← Finset.sum_sub_distrib]
      refine sum_mem fun β hβ ↦ ?_
      have h1 := Submodule.smul_mem _ (c β) (modEqSubspace_iff_sub_mem.mp (hmod_β β hβ))
      simpa only [smul_sub, smul_add, smul_eq_C_mul, mul_add] using h1
    have hmod_tot : ModEqSubspace (obsSubspaceI2 Ω T_hat ⊔ squareSubspaceJ2 n)
        (quadGramPoly Q_bar)
        ((∑ γ : TensorGrid n, C (ι_sr γ) * gPoly T γ) +
          ∑ β ∈ U, C (c β) * (C 2 * gPoly T β + ∑ γ ∈ S_β β, C (w_β β γ) * gPoly T γ)) := by
      rw [show Q_bar = Q_SR + (Q_U + Q_p) from add_assoc Q_SR Q_U Q_p, quadGramPoly_add,
        quadGramPoly_add, modEqSubspace_iff_sub_mem]
      have h1 := modEqSubspace_iff_sub_mem.mp (modEqSubspace_symm hQSR_mod)
      have h2 := modEqSubspace_iff_sub_mem.mp hmod_U
      convert add_mem h1 h2 using 1; abel
    have hrhs : (∑ γ : TensorGrid n, C (ι_sr γ) * gPoly T γ) +
        (∑ β ∈ U, C (c β) * (C 2 * gPoly T β + ∑ γ ∈ S_β β, C (w_β β γ) * gPoly T γ)) =
        ∑ γ : TensorGrid n, C (algWeights Ω ϑ γ) * gPoly T γ := by
      have hU1 : (∑ β ∈ U, C (c β) * (C 2 * gPoly T β + ∑ γ ∈ S_β β, C (w_β β γ) * gPoly T γ)) =
          (∑ γ : TensorGrid n, C (2 * c γ) * gPoly T γ) +
          ∑ γ : TensorGrid n, C (∑ β ∈ U, if γ ∈ S_β β then c β * w_β β γ else 0) * gPoly T γ := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        congr 1
        · rw [← Finset.sum_subset (Finset.subset_univ U) (fun β _ hβ ↦ by simp [hc_zero β hβ])]
          refine Finset.sum_congr rfl fun β _ ↦ ?_
          rw [map_mul, map_ofNat]; ring
        · trans ∑ β ∈ U, ∑ γ : TensorGrid n,
              (if γ ∈ S_β β then C (c β * w_β β γ) * gPoly T γ else 0)
          · refine Finset.sum_congr rfl fun β _ ↦ ?_
            rw [Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter]
            refine Finset.sum_congr rfl fun γ _ ↦ ?_
            rw [map_mul, mul_assoc]
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun γ _ ↦ ?_
            rw [map_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun β _ ↦ ?_
            split_ifs <;> simp
      rw [hU1, ← add_assoc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [← add_mul, ← add_mul, ← map_add, ← map_add, algWeights_apply]
      congr 2
      by_cases hγ : γ ∈ srPropSet Ω
      · have hnotU : γ ∉ U := fun h ↦ (hmemU γ).mp h hγ
        rw [hc_zero γ hnotU, sPropLayerIdx_eq_zero_of_mem_srPropSet hγ, pow_zero]
        simp only [ι_sr, hγ, ↓reduceIte]; ring
      · have hγU : γ ∈ U := (hmemU γ).mpr hγ
        simp only [ι_sr, hγ, ↓reduceIte, zero_add]
        exact hc_eq γ hγU
    rwa [hrhs] at hmod_tot
  have hQ_ker : Q_bar.mulVec (liftedVec T) = 0 := by
    rw [posSemidef_mulVec_eq_zero_iff_dotProduct_eq_zero hQ_psd, ← eval_quadGramPoly]
    have hdiff := eval_eq_zero_of_mem_I2_sup_J2 hT (modEqSubspace_iff_sub_mem.mp hQ_mod)
    rw [map_sub, map_sum, Finset.sum_eq_zero (fun γ _ ↦ by simp [eval_gPoly]), zero_sub] at hdiff
    exact neg_eq_zero.mp hdiff
  have hQ_rank : Q_bar.rank = gridSize n := by
    refine rank_eq_gridSize_of_ker_eq_span_liftedVec hQ_ker fun v hv ↦ ?_
    have hdot : v ⬝ᵥ Q_bar.mulVec v = 0 := hv
    rw [show Q_bar = Q_SR + Q_U + Q_p from rfl, Matrix.add_mulVec, Matrix.add_mulVec,
      dotProduct_add, dotProduct_add] at hdot
    have hSR_nn : 0 ≤ v ⬝ᵥ Q_SR.mulVec v := by
      simpa only [star_trivial] using hQSR_psd.dotProduct_mulVec_nonneg v
    have hU_nn : 0 ≤ v ⬝ᵥ Q_U.mulVec v := by
      simpa only [star_trivial] using hQU_psd.dotProduct_mulVec_nonneg v
    have hp_nn : 0 ≤ v ⬝ᵥ Q_p.mulVec v := by
      simpa only [star_trivial] using hQp_psd.dotProduct_mulVec_nonneg v
    have hSR0 : v ⬝ᵥ Q_SR.mulVec v = 0 := by linarith
    have hU0 : v ⬝ᵥ Q_U.mulVec v = 0 := by linarith
    have hSR_eq : ∀ γ ∈ srPropSet Ω, v (.inr γ) = T γ * v (.inl ()) :=
      (hQSR_ker v).mp ((posSemidef_mulVec_eq_zero_iff_dotProduct_eq_zero hQSR_psd v).mpr hSR0)
    have hU_sum0 : ∑ β ∈ U, c β * (v (.inr β) - T β * v (.inl ())) ^ 2 = 0 := by
      have : (∑ β ∈ U, c β * (v ⬝ᵥ (noisyPenaltyMatrix (T β) β).mulVec v)) = 0 := by
        simpa only [Q_U, Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec, dotProduct_smul,
          smul_eq_mul] using hU0
      simpa only [dotProduct_mulVec_noisyPenaltyMatrix] using this
    have hU_all := (Finset.sum_eq_zero_iff_of_nonneg fun β hβ ↦
      mul_nonneg (hc_pos β hβ).1.le (sq_nonneg _)).mp hU_sum0
    intro β
    by_cases hβ : β ∈ srPropSet Ω
    · exact hSR_eq β hβ
    · have hβU : β ∈ U := (hmemU β).mpr hβ
      have hmul0 := hU_all β hβU
      have hsq0 : (v (.inr β) - T β * v (.inl ())) ^ 2 = 0 :=
        (mul_eq_zero.mp hmul0).resolve_left (hc_pos β hβU).1.ne'
      have hsub0 := sq_eq_zero_iff.mp hsq0
      linarith
  have hAt :=
    isTightWeightedSDPEAt_of_dual_gram_rank_gridSize hT hQ_psd hQ_rank (modEqSubspace_symm hQ_mod)
  exact ⟨isTightWeightedSDPE_iff.mpr ⟨T, hT, hAt⟩, hAt⟩

end WeightedTightness

end Papers.arxiv_2511_06062
