module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vikram Singh, Min Sun, "An Algorithm to
   Solve Cardinality Constrained Quadratic Optimization Problem with an Application to the Best
   Subset Selection in Regression", arXiv:2504.04043v1, https://arxiv.org/abs/2504.04043, DOI:
   https://doi.org/10.14736/kyb-2026-3-0373. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_04043.ProblemFormulation
public import PaperLib.LinearAlgebra.TensorProduct.ModeProduct
public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import PaperLib.Optimization.NonlinearProgramming.OrthantQuadraticProgram.Equicorrelated

import PaperLib.LinearAlgebra.TensorProduct.Rank
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Sequential Feature Swapping, Thin-QR OLS Updates, and Numerical Setup

Formalization of Sequential Feature Swapping (SFS), thin-QR ordinary least-squares lower bounds
and column-drop updates, and the adaptive initial box, synthetic test problems, and performance
metrics from Sections 4.1, 4.2, and 5 of Singh and Sun (`arXiv:2504.04043v1`), carried out under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2504_04043.sfsGain`, `Papers.arxiv_2504_04043.sfsReduction`,
  `Papers.arxiv_2504_04043.sfsDropIndex`, `Papers.arxiv_2504_04043.sfsPickIndex`,
  `Papers.arxiv_2504_04043.sfsStep`, `Papers.arxiv_2504_04043.sfsBetterCount`,
  `Papers.arxiv_2504_04043.sfsRun`: Sequential Feature Swapping (SFS) gain/reduction scores,
  drop/pick index selectors, single-swap transition, strict-improvement counting measure, recursive
  execution, finite termination within at most $\binom{p}{k}$ swaps, cardinality preservation,
  monotone decrease, fixed-point property, and feasible-point attainment.
- `Papers.arxiv_2504_04043.card_le_of_mulVec_injective`,
  `Papers.arxiv_2504_04043.thin_qr_transpose_mul_eq`,
  `Papers.arxiv_2504_04043.thin_qr_isUnit_det_R`,
  `Papers.arxiv_2504_04043.multipleOlsEstimate_eq_thinQR`,
  `Papers.arxiv_2504_04043.exists_thinQR_olsEstimate`,
  `Papers.arxiv_2504_04043.dropCol`, `Papers.arxiv_2504_04043.exists_thinQR_dropCol`,
  `Papers.arxiv_2504_04043.sInf_olsObjective_univ_eq_thinQR`,
  `Papers.arxiv_2504_04043.sInf_olsObjective_erase_eq_thinQR_dropCol`,
  `Papers.arxiv_2504_04043.subsetBoxMin_bss_univ_eq_olsObjective`,
  `Papers.arxiv_2504_04043.subsetBoxMin_bss_erase_eq_olsObjective_dropCol`,
  `Papers.arxiv_2504_04043.subsetBoxMin_bss_univ_adaptiveBox_eq_olsObjective`,
  `Papers.arxiv_2504_04043.subsetBoxMin_flagTwo_eq_parent`: thin-QR OLS formula, column-drop
  submatrix and thin-QR update, unconstrained and box-constrained `lb f(·)` bridges, and
  active-set invariance of flag-2 child boxes.
- `Papers.arxiv_2504_04043.adaptiveBoxMaxAbs`, `Papers.arxiv_2504_04043.adaptiveBoxLb`,
  `Papers.arxiv_2504_04043.adaptiveBoxUb`, `Papers.arxiv_2504_04043.synthCovMatrix`,
  `Papers.arxiv_2504_04043.exampleOneBeta`, `Papers.arxiv_2504_04043.exampleTwoBeta`,
  `Papers.arxiv_2504_04043.exampleThreeBeta`, `Papers.arxiv_2504_04043.snrValue`,
  `Papers.arxiv_2504_04043.perfRatio`, `Papers.arxiv_2504_04043.relGapPct`: adaptive initial
  box, positive-definite equicorrelated covariance matrix ($\rho = 0.8$), sparse ground-truth
  benchmark vectors, signal-to-noise ratio, Dolan–Moré performance ratio, and relative gap
  percentage.

## Source correspondence

From `main.tex`:

- Section 4.1 (Algorithm `SFS` and its finite-termination proposition): `sfsGain`, `sfsReduction`,
  `sfsDropIndex`, `sfsPickIndex`, `sfsStep`, `sfsBetterCount`, `sfsRun`, `sfsRun_card`,
  `sfsRun_steps_le_choose`, `sfsRun_le_init`, `sfsRun_fixedPoint`, `sfsRun_no_improving_swap`,
  `sfsRun_feasible_point`, `sInf_ccqoObj_le_subsetBoxMin`.
- Section 4.2 (Thin-QR `lb f(·)` and column drop): `card_le_of_mulVec_injective`,
  `thin_qr_transpose_mul_eq`, `thin_qr_isUnit_det_R`, `multipleOlsEstimate_eq_thinQR`,
  `exists_thinQR_olsEstimate`, `dropCol`, `injective_mulVec_dropCol`, `exists_thinQR_dropCol`,
  `sInf_olsObjective_univ_eq_thinQR`, `sInf_olsObjective_erase_eq_thinQR_dropCol`,
  `subsetBoxMin_bss_univ_eq_olsObjective`, `subsetBoxMin_bss_erase_eq_olsObjective_dropCol`,
  `subsetBoxMin_bss_univ_adaptiveBox_eq_olsObjective`, `subsetBoxMin_flagTwo_eq_parent`.
- Section 5.1 (Initial box): `adaptiveBoxMaxAbs`, `adaptiveBoxLb`, `adaptiveBoxUb`,
  `zero_mem_adaptiveBox`, `mem_adaptiveBox_self`, `adaptiveBox_strict_zero_mem`.
- Section 5.2 (Synthetic covariance, SNR, Examples 1–3): `synthCovMatrix`,
  `synthCovMatrix_posDef`, `exampleOneIdx`, `exampleOneBeta`, `l0Norm_exampleOneBeta`,
  `exampleTwoBeta`, `l0Norm_exampleTwoBeta`, `exampleThreeBeta`, `IsExampleThreeBeta`,
  `l0Norm_exampleThreeBeta`, `snrValue`, `snrValue_nonneg`, `snrValue_pos`.
- Sections 5.3–5.4 (Performance ratio and Relative Gap %): `perfRatio`, `one_le_perfRatio`,
  `relGapPct`, `relGapPct_nonneg`.

## Formalization Notes

- In Section 4.2 of `arXiv:2504.04043v1` (lines 273–275), the column-drop update states
  $Q_1 \in \mathbb{R}^{(p - 1) \times (p - 1)}$; for the product $Q_1^{\mathsf{T}} X_1 = R_1$
  with $X_1 \in \mathbb{R}^{n \times (p - 1)}$ to be conformable and yield the OLS estimate, the
  thin-QR factor has corrected dimension $Q_1 \in \mathbb{R}^{n \times (p - 1)}$ with orthonormal
  columns (`exists_thinQR_dropCol`). In addition, $Q^{\mathsf{T}} X = R$ alone does not determine
  $X$ when $n > p$; the full thin-QR relation $X = Q R$ (from which $Q^{\mathsf{T}} X = R$ follows)
  is required for $R^{-1} Q^{\mathsf{T}} y$ to equal the OLS estimator
  (`multipleOlsEstimate_eq_thinQR`).
- For unconstrained OLS subproblems (matching Section 5.1, line 338), `lb f(·)` equals the
  thin-QR OLS objective unconditionally (`sInf_olsObjective_univ_eq_thinQR`,
  `sInf_olsObjective_erase_eq_thinQR_dropCol`). For the box-constrained lower bound `subsetBoxMin`
  over $B$ (Section 4, lines 233–234), equality with the unconstrained thin-QR OLS objective
  holds automatically on `Finset.univ` for the adaptive initial box
  (`subsetBoxMin_bss_univ_adaptiveBox_eq_olsObjective`) and in general requires the unconstrained
  OLS estimate to lie in the box (`hbox` in `subsetBoxMin_bss_univ_eq_olsObjective` and
  `subsetBoxMin_bss_erase_eq_olsObjective_dropCol`; see `thinQR_dropCol_box_counterexample` in
  `ErrataAndWitnesses`).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2504_04043

/-! ### Sequential Feature Swapping (SFS) -/

section SFSCount

variable {κ : Type*} [Fintype κ]

/-- Number of `k`-element predictor subsets achieving a strictly smaller `subsetBoxMin` value than
the current support `I`, used as a well-founded termination measure for SFS. -/
noncomputable def sfsBetterCount (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ) (lb ub : κ → ℝ)
    (k : ℕ) (I : Finset κ) : ℕ := by
  classical
  exact (Finset.univ.filter fun S : Finset κ ↦
    S.card = k ∧ subsetBoxMin Q q c lb ub S < subsetBoxMin Q q c lb ub I).card

lemma sfsBetterCount_def (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ) (lb ub : κ → ℝ)
    (k : ℕ) (I : Finset κ)
    [DecidablePred fun S : Finset κ ↦
      S.card = k ∧ subsetBoxMin Q q c lb ub S < subsetBoxMin Q q c lb ub I] :
    sfsBetterCount Q q c lb ub k I =
      (Finset.univ.filter fun S : Finset κ ↦
        S.card = k ∧ subsetBoxMin Q q c lb ub S < subsetBoxMin Q q c lb ub I).card := by
  classical
  unfold sfsBetterCount
  congr 1
  ext S
  simp

/-- For any support `I`, at most $\binom{|\kappa|}{k}$ subsets of cardinality `k` achieve a
strictly smaller `subsetBoxMin` value than `I`. -/
theorem sfsBetterCount_le_choose (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ) (lb ub : κ → ℝ)
    (k : ℕ) (I : Finset κ) :
    sfsBetterCount Q q c lb ub k I ≤ Nat.choose (Fintype.card κ) k := by
  classical
  rw [sfsBetterCount_def]
  have hsub : (Finset.univ.filter fun S : Finset κ ↦
      S.card = k ∧ subsetBoxMin Q q c lb ub S < subsetBoxMin Q q c lb ub I) ⊆
        Finset.powersetCard k Finset.univ := by
    intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS.1⟩
  calc
    (Finset.univ.filter fun S : Finset κ ↦
        S.card = k ∧ subsetBoxMin Q q c lb ub S < subsetBoxMin Q q c lb ub I).card
      ≤ (Finset.powersetCard k (Finset.univ : Finset κ)).card := Finset.card_le_card hsub
    _ = Nat.choose (Fintype.card κ) k := by rw [Finset.card_powersetCard, Finset.card_univ]

/-- When `0 ∈ boxSet lb ub` and `I.card ≤ k`, the global CCQO infimum over `k`-sparse box-feasible
vectors is bounded above by `subsetBoxMin Q q c lb ub I`. -/
theorem sInf_ccqoObj_le_subsetBoxMin (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ) {lb ub : κ → ℝ}
    (h0 : (0 : κ → ℝ) ∈ boxSet lb ub) {k : ℕ} {I : Finset κ} (hI : I.card ≤ k) :
    sInf (ccqoObj Q q c '' ccqoFeasibleSet lb ub k) ≤ subsetBoxMin Q q c lb ub I := by
  rw [subsetBoxMin_def]
  have hbdd : BddBelow (ccqoObj Q q c '' ccqoFeasibleSet lb ub k) :=
    (isCompact_ccqoFeasibleSet lb ub k).bddBelow_image (continuous_ccqoObj Q q c).continuousOn
  have hne : (subBoxSet lb ub I).Nonempty :=
    nonempty_subBoxSet_of_zero_mem ((zero_mem_boxSet_iff lb ub).mp h0) I
  exact csInf_le_csInf hbdd (hne.image _)
    (Set.image_mono (subBoxSet_subset_ccqoFeasibleSet lb ub hI))

end SFSCount

section SFS

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Gain $G(s) = q(I \setminus \{s\}) - q(I)$ obtained when removing predictor `s` from the
active support `I`. -/
noncomputable def sfsGain (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ) (lb ub : κ → ℝ)
    (I : Finset κ) (s : κ) : ℝ :=
  subsetBoxMin Q q c lb ub (I.erase s) - subsetBoxMin Q q c lb ub I

lemma sfsGain_def (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ) (lb ub : κ → ℝ) (I : Finset κ) :
    sfsGain Q q c lb ub I =
      fun s ↦ subsetBoxMin Q q c lb ub (I.erase s) - subsetBoxMin Q q c lb ub I := by
  funext s
  simp [sfsGain]

@[simp, grind =]
lemma sfsGain_apply (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ) (lb ub : κ → ℝ)
    (I : Finset κ) (s : κ) :
    sfsGain Q q c lb ub I s =
      subsetBoxMin Q q c lb ub (I.erase s) - subsetBoxMin Q q c lb ub I := by
  simp [sfsGain]

/-- Removing a predictor `s` from `I` cannot decrease `subsetBoxMin` when `0 ∈ boxSet lb ub`, so
`sfsGain Q q c lb ub I s ≥ 0`. -/
theorem sfsGain_nonneg (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ) {lb ub : κ → ℝ}
    (h0 : (0 : κ → ℝ) ∈ boxSet lb ub) (I : Finset κ) (s : κ) :
    0 ≤ sfsGain Q q c lb ub I s := by
  rw [sfsGain_apply, sub_nonneg]
  exact subsetBoxMin_antitone Q q c (Finset.erase_subset s I)
    (nonempty_subBoxSet_of_zero_mem ((zero_mem_boxSet_iff lb ub).mp h0) (I.erase s))

/-- Reduction $R(s) = q(I) - q(I \cup \{s\})$ obtained when adding predictor `s` to the active
support `I`. -/
noncomputable def sfsReduction (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ) (lb ub : κ → ℝ)
    (I : Finset κ) (s : κ) : ℝ :=
  subsetBoxMin Q q c lb ub I - subsetBoxMin Q q c lb ub (insert s I)

lemma sfsReduction_def (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ) (lb ub : κ → ℝ) (I : Finset κ) :
    sfsReduction Q q c lb ub I =
      fun s ↦ subsetBoxMin Q q c lb ub I - subsetBoxMin Q q c lb ub (insert s I) := by
  funext s
  simp [sfsReduction]

@[simp, grind =]
lemma sfsReduction_apply (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ) (lb ub : κ → ℝ)
    (I : Finset κ) (s : κ) :
    sfsReduction Q q c lb ub I s =
      subsetBoxMin Q q c lb ub I - subsetBoxMin Q q c lb ub (insert s I) := by
  simp [sfsReduction]

/-- Adding a predictor `s` to `I` cannot increase `subsetBoxMin` when `0 ∈ boxSet lb ub`, so
`sfsReduction Q q c lb ub I s ≥ 0`. -/
theorem sfsReduction_nonneg (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ) {lb ub : κ → ℝ}
    (h0 : (0 : κ → ℝ) ∈ boxSet lb ub) (I : Finset κ) (s : κ) :
    0 ≤ sfsReduction Q q c lb ub I s := by
  rw [sfsReduction_apply, sub_nonneg]
  exact subsetBoxMin_antitone Q q c (Finset.subset_insert s I)
    (nonempty_subBoxSet_of_zero_mem ((zero_mem_boxSet_iff lb ub).mp h0) I)

/-- Predictor index $j \in I$ minimizing the removal gain `sfsGain Q q c lb ub I` over a nonempty
active support `I`. -/
noncomputable def sfsDropIndex (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ) (lb ub : κ → ℝ)
    (I : Finset κ) (hI : I.Nonempty) : κ :=
  Classical.choose (I.exists_min_image (sfsGain Q q c lb ub I) hI)

lemma sfsDropIndex_def (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ) (lb ub : κ → ℝ)
    (I : Finset κ) (hI : I.Nonempty) :
    sfsDropIndex Q q c lb ub I hI =
      Classical.choose (I.exists_min_image (sfsGain Q q c lb ub I) hI) := by
  simp [sfsDropIndex]

/-- The SFS drop index `sfsDropIndex Q q c lb ub I hI` belongs to the active support `I`. -/
theorem sfsDropIndex_mem (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ) (lb ub : κ → ℝ)
    (I : Finset κ) (hI : I.Nonempty) :
    sfsDropIndex Q q c lb ub I hI ∈ I :=
  (Classical.choose_spec (I.exists_min_image (sfsGain Q q c lb ub I) hI)).1

/-- The SFS drop index minimizes `sfsGain Q q c lb ub I` over all predictors `s ∈ I`. -/
theorem sfsDropIndex_min (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ) (lb ub : κ → ℝ)
    (I : Finset κ) (hI : I.Nonempty) {s : κ} (hs : s ∈ I) :
    sfsGain Q q c lb ub I (sfsDropIndex Q q c lb ub I hI) ≤ sfsGain Q q c lb ub I s :=
  (Classical.choose_spec (I.exists_min_image (sfsGain Q q c lb ub I) hI)).2 s hs

/-- Predictor index $i \notin I$ maximizing the insertion reduction `sfsReduction Q q c lb ub I`
over a nonempty complement `Finset.univ \ I`. -/
noncomputable def sfsPickIndex (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ) (lb ub : κ → ℝ)
    (I : Finset κ) (hC : (Finset.univ \ I).Nonempty) : κ :=
  Classical.choose ((Finset.univ \ I).exists_max_image (sfsReduction Q q c lb ub I) hC)

lemma sfsPickIndex_def (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ) (lb ub : κ → ℝ)
    (I : Finset κ) (hC : (Finset.univ \ I).Nonempty) :
    sfsPickIndex Q q c lb ub I hC =
      Classical.choose ((Finset.univ \ I).exists_max_image (sfsReduction Q q c lb ub I) hC) := by
  simp [sfsPickIndex]

/-- The SFS pick index `sfsPickIndex Q q c lb ub I hC` lies in the complement `Finset.univ \ I`. -/
theorem sfsPickIndex_mem (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ) (lb ub : κ → ℝ)
    (I : Finset κ) (hC : (Finset.univ \ I).Nonempty) :
    sfsPickIndex Q q c lb ub I hC ∈ Finset.univ \ I :=
  (Classical.choose_spec
    ((Finset.univ \ I).exists_max_image (sfsReduction Q q c lb ub I) hC)).1

/-- The SFS pick index `sfsPickIndex Q q c lb ub I hC` does not belong to `I`. -/
theorem sfsPickIndex_notMem (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ) (lb ub : κ → ℝ)
    (I : Finset κ) (hC : (Finset.univ \ I).Nonempty) :
    sfsPickIndex Q q c lb ub I hC ∉ I :=
  (Finset.mem_sdiff.mp (sfsPickIndex_mem Q q c lb ub I hC)).2

/-- The SFS pick index maximizes `sfsReduction Q q c lb ub I` over all predictors `s ∉ I`. -/
theorem sfsPickIndex_max (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ) (lb ub : κ → ℝ)
    (I : Finset κ) (hC : (Finset.univ \ I).Nonempty) {s : κ} (hs : s ∉ I) :
    sfsReduction Q q c lb ub I s ≤
      sfsReduction Q q c lb ub I (sfsPickIndex Q q c lb ub I hC) :=
  (Classical.choose_spec
    ((Finset.univ \ I).exists_max_image (sfsReduction Q q c lb ub I) hC)).2 s
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ s, hs⟩)

/-- One Sequential Feature Swapping (SFS) iteration on support `I`: picks `j ∈ I` minimizing gain
and `i ∉ I` maximizing reduction, returning `some (insert i (I.erase j))` if it strictly lowers
`subsetBoxMin`, and `none` otherwise. -/
noncomputable def sfsStep (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ) (lb ub : κ → ℝ)
    (I : Finset κ) : Option (Finset κ) := by
  classical
  exact if hI : I.Nonempty then
    if hC : (Finset.univ \ I).Nonempty then
      let j := sfsDropIndex Q q c lb ub I hI
      let i := sfsPickIndex Q q c lb ub I hC
      if subsetBoxMin Q q c lb ub (insert i (I.erase j)) < subsetBoxMin Q q c lb ub I then
        some (insert i (I.erase j))
      else none
    else none
  else none

lemma sfsStep_def (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ) (lb ub : κ → ℝ) (I : Finset κ) :
    sfsStep Q q c lb ub I = by
      classical
      exact if hI : I.Nonempty then
        if hC : (Finset.univ \ I).Nonempty then
          let j := sfsDropIndex Q q c lb ub I hI
          let i := sfsPickIndex Q q c lb ub I hC
          if subsetBoxMin Q q c lb ub (insert i (I.erase j)) < subsetBoxMin Q q c lb ub I then
            some (insert i (I.erase j))
          else none
        else none
      else none := by
  unfold sfsStep
  rfl

/-- Characterization of an improving SFS transition `sfsStep Q q c lb ub I = some I'`: both `I` and
`Finset.univ \ I` are nonempty, `I'` swaps `sfsDropIndex` for `sfsPickIndex`, and `subsetBoxMin`
strictly decreases. -/
theorem sfsStep_eq_some_iff (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ) (lb ub : κ → ℝ)
    {I I' : Finset κ} :
    sfsStep Q q c lb ub I = some I' ↔
      ∃ (hI : I.Nonempty) (hC : (Finset.univ \ I).Nonempty),
        I' = insert (sfsPickIndex Q q c lb ub I hC) (I.erase (sfsDropIndex Q q c lb ub I hI)) ∧
          subsetBoxMin Q q c lb ub I' < subsetBoxMin Q q c lb ub I := by
  classical
  by_cases hI : I.Nonempty
  · by_cases hC : (Finset.univ \ I).Nonempty
    · by_cases hlt : subsetBoxMin Q q c lb ub
          (insert (sfsPickIndex Q q c lb ub I hC) (I.erase (sfsDropIndex Q q c lb ub I hI))) <
          subsetBoxMin Q q c lb ub I
      · have hval : sfsStep Q q c lb ub I = some (insert (sfsPickIndex Q q c lb ub I hC)
            (I.erase (sfsDropIndex Q q c lb ub I hI))) := by rw [sfsStep_def]; simp [hI, hC, hlt]
        rw [hval, Option.some.injEq]
        exact ⟨fun h ↦ ⟨hI, hC, h.symm, h ▸ hlt⟩, fun ⟨_, _, h, _⟩ ↦ h.symm⟩
      · have hval : sfsStep Q q c lb ub I = none := by rw [sfsStep_def]; simp [hI, hC, hlt]
        rw [hval]
        exact ⟨fun h ↦ (nomatch h), fun ⟨_, _, heq, hlt'⟩ ↦ absurd (heq ▸ hlt') hlt⟩
    · have hval : sfsStep Q q c lb ub I = none := by rw [sfsStep_def]; simp [hI, hC]
      rw [hval]; exact ⟨fun h ↦ (nomatch h), fun ⟨_, hC', _⟩ ↦ absurd hC' hC⟩
  · have hval : sfsStep Q q c lb ub I = none := by rw [sfsStep_def]; simp [hI]
    rw [hval]; exact ⟨fun h ↦ (nomatch h), fun ⟨hI', _⟩ ↦ absurd hI' hI⟩

/-- Characterization of SFS termination `sfsStep Q q c lb ub I = none`: no pair of nonempty `I` and
nonempty `Finset.univ \ I` admits an SFS swap strictly lowering `subsetBoxMin`. -/
theorem sfsStep_eq_none_iff (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ) (lb ub : κ → ℝ)
    {I : Finset κ} :
    sfsStep Q q c lb ub I = none ↔
      ∀ (hI : I.Nonempty) (hC : (Finset.univ \ I).Nonempty),
        subsetBoxMin Q q c lb ub I ≤ subsetBoxMin Q q c lb ub
          (insert (sfsPickIndex Q q c lb ub I hC) (I.erase (sfsDropIndex Q q c lb ub I hI))) := by
  classical
  by_cases hI : I.Nonempty
  · by_cases hC : (Finset.univ \ I).Nonempty
    · by_cases hlt : subsetBoxMin Q q c lb ub
          (insert (sfsPickIndex Q q c lb ub I hC) (I.erase (sfsDropIndex Q q c lb ub I hI))) <
          subsetBoxMin Q q c lb ub I
      · have hval : sfsStep Q q c lb ub I = some (insert (sfsPickIndex Q q c lb ub I hC)
            (I.erase (sfsDropIndex Q q c lb ub I hI))) := by rw [sfsStep_def]; simp [hI, hC, hlt]
        rw [hval]
        exact ⟨fun h ↦ (nomatch h), fun hall ↦ absurd (hall hI hC) (not_le.mpr hlt)⟩
      · have hval : sfsStep Q q c lb ub I = none := by rw [sfsStep_def]; simp [hI, hC, hlt]
        rw [hval]; exact ⟨fun _ _ _ ↦ not_lt.mp hlt, fun _ ↦ rfl⟩
    · have hval : sfsStep Q q c lb ub I = none := by rw [sfsStep_def]; simp [hI, hC]
      rw [hval]; exact ⟨fun _ _ hC' ↦ absurd hC' hC, fun _ ↦ rfl⟩
  · have hval : sfsStep Q q c lb ub I = none := by rw [sfsStep_def]; simp [hI]
    rw [hval]; exact ⟨fun _ hI' ↦ absurd hI' hI, fun _ ↦ rfl⟩

/-- Every successful SFS swap `sfsStep Q q c lb ub I = some I'` preserves the support cardinality
`I'.card = I.card`. -/
theorem sfsStep_card {Q : Matrix κ κ ℝ} {q : κ → ℝ} {c : ℝ} {lb ub : κ → ℝ}
    {I I' : Finset κ} (hstep : sfsStep Q q c lb ub I = some I') :
    I'.card = I.card := by
  obtain ⟨hI, hC, rfl, -⟩ := (sfsStep_eq_some_iff Q q c lb ub).mp hstep
  have hj : sfsDropIndex Q q c lb ub I hI ∈ I := sfsDropIndex_mem Q q c lb ub I hI
  have hi : sfsPickIndex Q q c lb ub I hC ∉ I.erase (sfsDropIndex Q q c lb ub I hI) :=
    fun hmem ↦ sfsPickIndex_notMem Q q c lb ub I hC (Finset.erase_subset _ _ hmem)
  rw [Finset.card_insert_of_notMem hi, Finset.card_erase_of_mem hj]
  have hpos : 0 < I.card := Finset.card_pos.mpr hI
  omega

/-- Every successful SFS swap `sfsStep Q q c lb ub I = some I'` strictly decreases
`subsetBoxMin`. -/
theorem sfsStep_lt {Q : Matrix κ κ ℝ} {q : κ → ℝ} {c : ℝ} {lb ub : κ → ℝ}
    {I I' : Finset κ} (hstep : sfsStep Q q c lb ub I = some I') :
    subsetBoxMin Q q c lb ub I' < subsetBoxMin Q q c lb ub I :=
  ((sfsStep_eq_some_iff Q q c lb ub).mp hstep).choose_spec.choose_spec.2

/-- A successful SFS swap from a `k`-element support `I` to `I'` strictly decreases the
termination measure `sfsBetterCount Q q c lb ub k`. -/
theorem sfsBetterCount_lt_of_sfsStep {Q : Matrix κ κ ℝ} {q : κ → ℝ} {c : ℝ} {lb ub : κ → ℝ}
    {k : ℕ} {I I' : Finset κ} (hstep : sfsStep Q q c lb ub I = some I')
    (hcard : I.card = k) :
    sfsBetterCount Q q c lb ub k I' < sfsBetterCount Q q c lb ub k I := by
  classical
  rw [sfsBetterCount_def, sfsBetterCount_def]
  have hlt : subsetBoxMin Q q c lb ub I' < subsetBoxMin Q q c lb ub I := sfsStep_lt hstep
  have hcard' : I'.card = k := (sfsStep_card hstep).trans hcard
  refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ?_)
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
    exact ⟨hS.1, hS.2.trans hlt⟩
  · refine ⟨I', Finset.mem_filter.mpr ⟨Finset.mem_univ I', hcard', hlt⟩, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
    intro _; exact lt_irrefl _

/-- Recursive execution of Sequential Feature Swapping (SFS) from initial support `I`, returning the
terminal support `I*` together with the number of swap steps performed. -/
noncomputable def sfsRun (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ) (lb ub : κ → ℝ)
    (I : Finset κ) : Finset κ × ℕ :=
  match h : sfsStep Q q c lb ub I with
  | none => (I, 0)
  | some I' =>
      let res := sfsRun Q q c lb ub I'
      (res.1, res.2 + 1)
termination_by sfsBetterCount Q q c lb ub I.card I
decreasing_by
  rw [sfsStep_card h]
  exact sfsBetterCount_lt_of_sfsStep h rfl

/-- One-step unfolding equation for the recursive SFS execution `sfsRun`. -/
theorem sfsRun_def (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ) (lb ub : κ → ℝ) (I : Finset κ) :
    sfsRun Q q c lb ub I =
      match sfsStep Q q c lb ub I with
      | none => (I, 0)
      | some I' =>
          let res := sfsRun Q q c lb ub I'
          (res.1, res.2 + 1) := by
  conv_lhs => unfold sfsRun
  cases h : sfsStep Q q c lb ub I <;> simp

private lemma sfsRun_props (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ) (lb ub : κ → ℝ) (I : Finset κ) :
    (sfsRun Q q c lb ub I).1.card = I.card ∧
      (sfsRun Q q c lb ub I).2 ≤ sfsBetterCount Q q c lb ub I.card I ∧
      subsetBoxMin Q q c lb ub (sfsRun Q q c lb ub I).1 ≤ subsetBoxMin Q q c lb ub I ∧
      sfsStep Q q c lb ub (sfsRun Q q c lb ub I).1 = none := by
  suffices hmain : ∀ n : ℕ, ∀ J : Finset κ, sfsBetterCount Q q c lb ub J.card J = n →
      (sfsRun Q q c lb ub J).1.card = J.card ∧
        (sfsRun Q q c lb ub J).2 ≤ sfsBetterCount Q q c lb ub J.card J ∧
        subsetBoxMin Q q c lb ub (sfsRun Q q c lb ub J).1 ≤ subsetBoxMin Q q c lb ub J ∧
        sfsStep Q q c lb ub (sfsRun Q q c lb ub J).1 = none from hmain _ I rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro J hn
    rw [sfsRun_def]
    cases hstep : sfsStep Q q c lb ub J with
    | none => exact ⟨rfl, Nat.zero_le _, le_rfl, hstep⟩
    | some J' =>
      have hcard : J'.card = J.card := sfsStep_card hstep
      have hlt : sfsBetterCount Q q c lb ub J'.card J' < n := by
        rw [← hn, hcard]; exact sfsBetterCount_lt_of_sfsStep hstep rfl
      obtain ⟨ih_card, ih_steps, ih_le, ih_fix⟩ := ih _ hlt J' rfl
      refine ⟨ih_card.trans hcard, ?_, ih_le.trans (sfsStep_lt hstep).le, ih_fix⟩
      have hlt_count : sfsBetterCount Q q c lb ub J.card J' <
          sfsBetterCount Q q c lb ub J.card J := sfsBetterCount_lt_of_sfsStep hstep rfl
      rw [hcard] at ih_steps
      exact Nat.succ_le_of_lt (lt_of_le_of_lt ih_steps hlt_count)

/-- Recursive SFS execution `sfsRun` preserves the cardinality of the initial support `I`. -/
theorem sfsRun_card_eq (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ) (lb ub : κ → ℝ) (I : Finset κ) :
    (sfsRun Q q c lb ub I).1.card = I.card := (sfsRun_props Q q c lb ub I).1

/-- If `I.card = k`, the terminal support returned by `sfsRun` also has cardinality `k`. -/
theorem sfsRun_card (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ) (lb ub : κ → ℝ)
    {k : ℕ} {I : Finset κ} (hI : I.card = k) :
    (sfsRun Q q c lb ub I).1.card = k := (sfsRun_card_eq Q q c lb ub I).trans hI

/-- Starting from a `k`-element support `I`, `sfsRun` terminates in at most
$\binom{|\kappa|}{k}$ swap steps. -/
theorem sfsRun_steps_le_choose (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ) (lb ub : κ → ℝ)
    {k : ℕ} {I : Finset κ} (hI : I.card = k) :
    (sfsRun Q q c lb ub I).2 ≤ Nat.choose (Fintype.card κ) k := by
  subst hI
  exact (sfsRun_props Q q c lb ub I).2.1.trans (sfsBetterCount_le_choose Q q c lb ub I.card I)

/-- The terminal support returned by `sfsRun` achieves a `subsetBoxMin` value at most that of the
initial support `I`. -/
theorem sfsRun_le_init (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ) (lb ub : κ → ℝ) (I : Finset κ) :
    subsetBoxMin Q q c lb ub (sfsRun Q q c lb ub I).1 ≤ subsetBoxMin Q q c lb ub I :=
  (sfsRun_props Q q c lb ub I).2.2.1

/-- The terminal support `(sfsRun Q q c lb ub I).1` is a fixed point of `sfsStep`. -/
theorem sfsRun_fixedPoint (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ) (lb ub : κ → ℝ) (I : Finset κ) :
    sfsStep Q q c lb ub (sfsRun Q q c lb ub I).1 = none :=
  (sfsRun_props Q q c lb ub I).2.2.2

/-- For `1 ≤ k < |\kappa|` and `I.card = k`, the terminal support of `sfsRun` is nonempty with
nonempty complement and admits no SFS swap strictly lowering `subsetBoxMin`. -/
theorem sfsRun_no_improving_swap (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ) (lb ub : κ → ℝ)
    {k : ℕ} {I : Finset κ} (hk1 : 1 ≤ k) (hkp : k < Fintype.card κ) (hI : I.card = k) :
    ∃ (hI' : (sfsRun Q q c lb ub I).1.Nonempty)
      (hC' : (Finset.univ \ (sfsRun Q q c lb ub I).1).Nonempty),
      subsetBoxMin Q q c lb ub (sfsRun Q q c lb ub I).1 ≤
        subsetBoxMin Q q c lb ub
          (insert (sfsPickIndex Q q c lb ub (sfsRun Q q c lb ub I).1 hC')
            ((sfsRun Q q c lb ub I).1.erase
              (sfsDropIndex Q q c lb ub (sfsRun Q q c lb ub I).1 hI'))) := by
  have hcard : (sfsRun Q q c lb ub I).1.card = k := sfsRun_card Q q c lb ub hI
  have hI' : (sfsRun Q q c lb ub I).1.Nonempty := Finset.card_pos.mp (by omega)
  have hC' : (Finset.univ \ (sfsRun Q q c lb ub I).1).Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hne
    have hle : Fintype.card κ ≤ (sfsRun Q q c lb ub I).1.card := by
      simpa [Finset.card_univ] using Finset.card_le_card hne
    omega
  exact ⟨hI', hC', (sfsStep_eq_none_iff Q q c lb ub).mp (sfsRun_fixedPoint Q q c lb ub I) hI' hC'⟩

/-- When `0 ∈ boxSet lb ub` and `I.card ≤ k`, `sfsRun` yields a `k`-sparse box-feasible point
supported on `(sfsRun Q q c lb ub I).1` realizing its `subsetBoxMin` value. -/
theorem sfsRun_feasible_point (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ) {lb ub : κ → ℝ}
    (h0 : (0 : κ → ℝ) ∈ boxSet lb ub) {k : ℕ} {I : Finset κ} (hI : I.card ≤ k) :
    ∃ x ∈ ccqoFeasibleSet lb ub k,
      (∀ i, i ∉ (sfsRun Q q c lb ub I).1 → x i = 0) ∧
        ccqoObj Q q c x = subsetBoxMin Q q c lb ub (sfsRun Q q c lb ub I).1 := by
  set Istar := (sfsRun Q q c lb ub I).1
  have hne : (subBoxSet lb ub Istar).Nonempty :=
    nonempty_subBoxSet_of_zero_mem ((zero_mem_boxSet_iff lb ub).mp h0) Istar
  obtain ⟨x, hx, hmin⟩ := exists_isMinOn_subBoxSet Q q c hne
  have hcard : Istar.card ≤ k := by simpa [Istar, sfsRun_card_eq] using hI
  refine ⟨x, subBoxSet_subset_ccqoFeasibleSet lb ub hcard hx,
    ((mem_subBoxSet_iff lb ub Istar x).mp hx).2, (subsetBoxMin_eq_of_isMinOn Q q c hx hmin).symm⟩

end SFS

/-! ### Thin-QR OLS Lower Bounds and Column-Drop Update -/

section ThinQR

private lemma rank_eq_of_mulVec_injective {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ}
    (hX : Function.Injective X.mulVec) : X.rank = p := by
  rw [Matrix.rank, LinearMap.finrank_range_of_inj (show Function.Injective X.mulVecLin from hX),
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-- Full column rank (`Function.Injective X.mulVec`) for an $n \times p$ matrix `X` implies
$p \le n$. -/
theorem card_le_of_mulVec_injective {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ}
    (hX : Function.Injective X.mulVec) : p ≤ n := by
  calc p = X.rank := (rank_eq_of_mulVec_injective hX).symm
    _ ≤ Fintype.card (Fin n) := X.rank_le_card_height
    _ = n := Fintype.card_fin n

/-- In a thin QR factorization $X = Q R$ with orthonormal columns in `Q`, the upper-triangular
factor satisfies $Q^{\mathsf{T}} X = R$. -/
theorem thin_qr_transpose_mul_eq {n p : ℕ} {X Q : Matrix (Fin n) (Fin p) ℝ}
    {R : Matrix (Fin p) (Fin p) ℝ} (hQ : Q.IsOrthonormalCols) (hQR : X = Q * R) :
    Qᵀ * X = R := hQ.transpose_mul_of_eq_mul hQR

/-- If `X` has injective `mulVec` and $X = Q R$, then `R` has a unit determinant. -/
theorem thin_qr_isUnit_det_R {n p : ℕ} {X Q : Matrix (Fin n) (Fin p) ℝ}
    {R : Matrix (Fin p) (Fin p) ℝ} (hX : Function.Injective X.mulVec) (hQR : X = Q * R) :
    IsUnit R.det := by
  have hR_inj : Function.Injective R.mulVec := fun u v huv ↦ hX <| by
    rw [hQR, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, huv]
  exact (Matrix.isUnit_iff_isUnit_det R).mp (Matrix.mulVec_injective_iff_isUnit.mp hR_inj)

/-- Given a thin QR factorization $X = Q R$ of a full-column-rank matrix `X` with `Q` having
orthonormal columns and `IsUnit R.det`, the OLS estimate equals $R^{-1} Q^{\mathsf{T}} y$. -/
theorem multipleOlsEstimate_eq_thinQR {n p : ℕ} {X Q : Matrix (Fin n) (Fin p) ℝ}
    {R : Matrix (Fin p) (Fin p) ℝ} (hX : Function.Injective X.mulVec) (hQ : Q.IsOrthonormalCols)
    (hR : IsUnit R.det) (hQR : X = Q * R) (y : Fin n → ℝ) :
    ProbabilityTheory.multipleOlsEstimate X y = R⁻¹ *ᵥ (Qᵀ *ᵥ y) := by
  have hunitX : IsUnit (ProbabilityTheory.gramMatrix X).det :=
    (ProbabilityTheory.isUnit_det_gramMatrix_iff_injective X).mpr hX
  symm
  rw [← ProbabilityTheory.isMinOn_olsObjective_iff_eq_multipleOlsEstimate hunitX y,
    ProbabilityTheory.isMinOn_olsObjective_iff_normalEq, ProbabilityTheory.gramMatrix_def, hQR,
    Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ Q R,
    Matrix.isOrthonormalCols_iff.mp hQ, Matrix.one_mul, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec _ R R⁻¹, Matrix.mul_nonsing_inv R hR, Matrix.one_mulVec,
    Matrix.mulVec_mulVec]

/-- Every full-column-rank real matrix `X` admits a thin QR factorization $X = Q R$ with
orthonormal columns, upper-triangular `R` having positive diagonal, $Q^{\mathsf{T}} X = R$, and
OLS estimate $R^{-1} Q^{\mathsf{T}} y$. -/
theorem exists_thinQR_olsEstimate {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ}
    (hX : Function.Injective X.mulVec) (y : Fin n → ℝ) :
    ∃ (Q : Matrix (Fin n) (Fin p) ℝ) (R : Matrix (Fin p) (Fin p) ℝ),
      Q.IsOrthonormalCols ∧ R.IsUpperTriangular ∧ (∀ j, 0 < R j j) ∧
        X = Q * R ∧ Qᵀ * X = R ∧ ProbabilityTheory.multipleOlsEstimate X y = R⁻¹ *ᵥ (Qᵀ *ᵥ y) := by
  have hpn : p ≤ n := card_le_of_mulVec_injective hX
  have hrank : X.rank = p := rank_eq_of_mulVec_injective hX
  obtain ⟨Q, R, hQ_unit, hR_tri, _, hQR, hR_pos_imp⟩ := Matrix.exists_thin_qr_factorization hpn X
  have hQ : Q.IsOrthonormalCols := (Matrix.isUnitaryCols_real_iff_isOrthonormalCols Q).mp hQ_unit
  exact ⟨Q, R, hQ, hR_tri, hR_pos_imp hrank, hQR, thin_qr_transpose_mul_eq hQ hQR,
    multipleOlsEstimate_eq_thinQR hX hQ (thin_qr_isUnit_det_R hX hQR) hQR y⟩

/-- Design matrix $X_1 \in \mathbb{R}^{n \times p'}$ obtained from $X \in \mathbb{R}^{n \times
(p' + 1)}$ by deleting its $\eta$-th column. -/
def dropCol {n p' : ℕ} (X : Matrix (Fin n) (Fin (p' + 1)) ℝ) (η : Fin (p' + 1)) :
    Matrix (Fin n) (Fin p') ℝ := X.submatrix id (Fin.succAbove η)

lemma dropCol_def {n p' : ℕ} (X : Matrix (Fin n) (Fin (p' + 1)) ℝ) (η : Fin (p' + 1)) :
    dropCol X η = X.submatrix id (Fin.succAbove η) := by
  simp [dropCol]

@[simp, grind =]
lemma dropCol_apply {n p' : ℕ} (X : Matrix (Fin n) (Fin (p' + 1)) ℝ) (η : Fin (p' + 1))
    (i : Fin n) (j : Fin p') : dropCol X η i j = X i (η.succAbove j) := by
  simp [dropCol]

/-- Multiplying `X` by `Fin.insertNth η 0 β` equals multiplying `dropCol X η` by `β`. -/
theorem mulVec_insertNth_zero_eq_dropCol {n p' : ℕ} (X : Matrix (Fin n) (Fin (p' + 1)) ℝ)
    (η : Fin (p' + 1)) (β : Fin p' → ℝ) :
    X *ᵥ Fin.insertNth η (0 : ℝ) β = dropCol X η *ᵥ β := by
  ext i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succAbove _ η, Fin.insertNth_apply_same, mul_zero,
    zero_add]
  simp only [Matrix.mulVec, dotProduct, dropCol_apply, Fin.insertNth_apply_succAbove]

/-- Evaluating `olsObjective X y` on `Fin.insertNth η 0 β` coincides with
`olsObjective (dropCol X η) y β`. -/
theorem olsObjective_insertNth_zero_eq_dropCol {n p' : ℕ} (X : Matrix (Fin n) (Fin (p' + 1)) ℝ)
    (η : Fin (p' + 1)) (y : Fin n → ℝ) (β : Fin p' → ℝ) :
    ProbabilityTheory.olsObjective X y (Fin.insertNth η (0 : ℝ) β) =
      ProbabilityTheory.olsObjective (dropCol X η) y β := by
  rw [ProbabilityTheory.olsObjective_apply, ProbabilityTheory.olsObjective_apply,
    mulVec_insertNth_zero_eq_dropCol]

/-- Dropping any column `η` from a matrix `X` with injective `mulVec` preserves injectivity of
`mulVec`. -/
theorem injective_mulVec_dropCol {n p' : ℕ} {X : Matrix (Fin n) (Fin (p' + 1)) ℝ}
    (hX : Function.Injective X.mulVec) (η : Fin (p' + 1)) :
    Function.Injective (dropCol X η).mulVec := by
  intro u v huv
  have hmul : X *ᵥ Fin.insertNth η (0 : ℝ) u = X *ᵥ Fin.insertNth η (0 : ℝ) v := by
    rw [mulVec_insertNth_zero_eq_dropCol, mulVec_insertNth_zero_eq_dropCol, huv]
  have hins := hX hmul
  ext j; simpa only [Fin.insertNth_apply_succAbove] using congrFun hins (η.succAbove j)

/-- Removing column `η` from a full-column-rank matrix `X` yields a thin QR factorization
$X_1 = Q_1 R_1$ with $Q_1 \in \mathbb{R}^{n \times p'}$ orthonormal, $R_1$ upper-triangular
with positive diagonal, $Q_1^{\mathsf{T}} X_1 = R_1$, and matching OLS estimate. -/
theorem exists_thinQR_dropCol {n p' : ℕ} {X : Matrix (Fin n) (Fin (p' + 1)) ℝ}
    (hX : Function.Injective X.mulVec) (η : Fin (p' + 1)) (y : Fin n → ℝ) :
    ∃ (Q₁ : Matrix (Fin n) (Fin p') ℝ) (R₁ : Matrix (Fin p') (Fin p') ℝ),
      Q₁.IsOrthonormalCols ∧ R₁.IsUpperTriangular ∧ (∀ j, 0 < R₁ j j) ∧
        dropCol X η = Q₁ * R₁ ∧ Q₁ᵀ * dropCol X η = R₁ ∧
        ProbabilityTheory.multipleOlsEstimate (dropCol X η) y = R₁⁻¹ *ᵥ (Q₁ᵀ *ᵥ y) :=
  exists_thinQR_olsEstimate (injective_mulVec_dropCol hX η) y

/-- Unconditional unconstrained OLS lower bound on `Finset.univ` via thin QR (§4.2/§5.1):
without any box restriction, $\inf_{\beta} \|y - X \beta\|_2^2$ equals the OLS objective at
$R^{-1} Q^{\mathsf{T}} y$. -/
theorem sInf_olsObjective_univ_eq_thinQR {n p : ℕ} {X Q : Matrix (Fin n) (Fin p) ℝ}
    {R : Matrix (Fin p) (Fin p) ℝ} (hX : Function.Injective X.mulVec) (hQ : Q.IsOrthonormalCols)
    (hR : IsUnit R.det) (hQR : X = Q * R) (y : Fin n → ℝ) :
    sInf (Set.range (ProbabilityTheory.olsObjective X y)) =
      ProbabilityTheory.olsObjective X y (R⁻¹ *ᵥ (Qᵀ *ᵥ y)) := by
  have hest : R⁻¹ *ᵥ (Qᵀ *ᵥ y) = ProbabilityTheory.multipleOlsEstimate X y :=
    (multipleOlsEstimate_eq_thinQR hX hQ hR hQR y).symm
  have hunitX : IsUnit (ProbabilityTheory.gramMatrix X).det :=
    (ProbabilityTheory.isUnit_det_gramMatrix_iff_injective X).mpr hX
  refine le_antisymm ?_ ?_
  · exact csInf_le ⟨0, fun _ ⟨β, hβ⟩ ↦ hβ ▸ ProbabilityTheory.olsObjective_nonneg X y β⟩
      ⟨R⁻¹ *ᵥ (Qᵀ *ᵥ y), rfl⟩
  · refine le_csInf ⟨ProbabilityTheory.olsObjective X y (R⁻¹ *ᵥ (Qᵀ *ᵥ y)),
      ⟨R⁻¹ *ᵥ (Qᵀ *ᵥ y), rfl⟩⟩ ?_
    rintro _ ⟨β, rfl⟩
    rw [hest]
    exact ProbabilityTheory.olsObjective_multipleOlsEstimate_le hunitX y β

/-- Unconditional unconstrained OLS lower bound after dropping column `η` via thin QR
(§4.2/§5.1): without any box restriction, $\inf_{\beta : \beta_\eta = 0} \|y - X \beta\|_2^2$
equals the reduced OLS objective at $R_1^{-1} Q_1^{\mathsf{T}} y$. -/
theorem sInf_olsObjective_erase_eq_thinQR_dropCol {n p' : ℕ}
    {X : Matrix (Fin n) (Fin (p' + 1)) ℝ} (hX : Function.Injective X.mulVec) (η : Fin (p' + 1))
    {Q₁ : Matrix (Fin n) (Fin p') ℝ} {R₁ : Matrix (Fin p') (Fin p') ℝ}
    (hQ₁ : Q₁.IsOrthonormalCols) (hR₁ : IsUnit R₁.det) (hQR₁ : dropCol X η = Q₁ * R₁)
    (y : Fin n → ℝ) :
    sInf (ProbabilityTheory.olsObjective X y '' {β | β η = 0}) =
      ProbabilityTheory.olsObjective (dropCol X η) y (R₁⁻¹ *ᵥ (Q₁ᵀ *ᵥ y)) := by
  let β₁ : Fin p' → ℝ := R₁⁻¹ *ᵥ (Q₁ᵀ *ᵥ y)
  let βhat : Fin (p' + 1) → ℝ := Fin.insertNth η (0 : ℝ) β₁
  have hmem : βhat ∈ ({β : Fin (p' + 1) → ℝ | β η = 0}) := by simp [βhat]
  have hval : ProbabilityTheory.olsObjective X y βhat =
      ProbabilityTheory.olsObjective (dropCol X η) y β₁ :=
    olsObjective_insertNth_zero_eq_dropCol X η y β₁
  have hX₁ : Function.Injective (dropCol X η).mulVec := injective_mulVec_dropCol hX η
  have hunit₁ : IsUnit (ProbabilityTheory.gramMatrix (dropCol X η)).det :=
    (ProbabilityTheory.isUnit_det_gramMatrix_iff_injective (dropCol X η)).mpr hX₁
  have hest : β₁ = ProbabilityTheory.multipleOlsEstimate (dropCol X η) y :=
    (multipleOlsEstimate_eq_thinQR hX₁ hQ₁ hR₁ hQR₁ y).symm
  refine le_antisymm ?_ ?_
  · rw [← hval]
    exact csInf_le ⟨0, fun _ ⟨β, _, hβ⟩ ↦ hβ ▸ ProbabilityTheory.olsObjective_nonneg X y β⟩
      ⟨βhat, hmem, rfl⟩
  · refine le_csInf ⟨ProbabilityTheory.olsObjective X y βhat, ⟨βhat, hmem, rfl⟩⟩ ?_
    rintro _ ⟨γ, hγη, rfl⟩
    have hγ_eq : γ = Fin.insertNth η (0 : ℝ) (Fin.removeNth η γ) :=
      Fin.eq_insertNth_iff.mpr ⟨hγη, rfl⟩
    rw [hγ_eq, olsObjective_insertNth_zero_eq_dropCol,
      ← multipleOlsEstimate_eq_thinQR hX₁ hQ₁ hR₁ hQR₁ y]
    exact ProbabilityTheory.olsObjective_multipleOlsEstimate_le hunit₁ y (Fin.removeNth η γ)

/-- When the unconstrained OLS estimate $R^{-1} Q^{\mathsf{T}} y$ lies in `boxSet lb ub` (a
mathematically necessary condition for arbitrary boxes $B$), `subsetBoxMin` on `Finset.univ` equals
the OLS objective at $R^{-1} Q^{\mathsf{T}} y$. -/
theorem subsetBoxMin_bss_univ_eq_olsObjective {n p : ℕ} {X Q : Matrix (Fin n) (Fin p) ℝ}
    {R : Matrix (Fin p) (Fin p) ℝ} (hX : Function.Injective X.mulVec) (hQ : Q.IsOrthonormalCols)
    (hR : IsUnit R.det) (hQR : X = Q * R) (y : Fin n → ℝ) {lb ub : Fin p → ℝ}
    (hbox : R⁻¹ *ᵥ (Qᵀ *ᵥ y) ∈ boxSet lb ub) :
    subsetBoxMin (bssQ X) (bssq X y) (bssc y) lb ub Finset.univ =
      ProbabilityTheory.olsObjective X y (R⁻¹ *ᵥ (Qᵀ *ᵥ y)) := by
  have hest : R⁻¹ *ᵥ (Qᵀ *ᵥ y) = ProbabilityTheory.multipleOlsEstimate X y :=
    (multipleOlsEstimate_eq_thinQR hX hQ hR hQR y).symm
  have hunitX : IsUnit (ProbabilityTheory.gramMatrix X).det :=
    (ProbabilityTheory.isUnit_det_gramMatrix_iff_injective X).mpr hX
  have hmem : R⁻¹ *ᵥ (Qᵀ *ᵥ y) ∈ subBoxSet lb ub Finset.univ := by rwa [subBoxSet_univ]
  have hmin : IsMinOn (ccqoObj (bssQ X) (bssq X y) (bssc y)) (subBoxSet lb ub Finset.univ)
      (R⁻¹ *ᵥ (Qᵀ *ᵥ y)) := fun β _ ↦ by
    change ccqoObj (bssQ X) (bssq X y) (bssc y) (R⁻¹ *ᵥ (Qᵀ *ᵥ y)) ≤
      ccqoObj (bssQ X) (bssq X y) (bssc y) β
    rw [ccqoObj_bss_eq_olsObjective, ccqoObj_bss_eq_olsObjective, hest]
    exact ProbabilityTheory.olsObjective_multipleOlsEstimate_le hunitX y β
  rw [subsetBoxMin_eq_of_isMinOn _ _ _ hmem hmin, ccqoObj_bss_eq_olsObjective]

/-- When `0 ∈ [lb η, ub η]` and the reduced OLS estimate $R_1^{-1} Q_1^{\mathsf{T}} y$ lies in
the restricted box for `dropCol X η` (a condition proved necessary even on the Section 5.1 adaptive
box in `thinQR_dropCol_box_counterexample`), `subsetBoxMin` on `Finset.univ.erase η` equals the
reduced OLS objective at $R_1^{-1} Q_1^{\mathsf{T}} y$. -/
theorem subsetBoxMin_bss_erase_eq_olsObjective_dropCol {n p' : ℕ}
    {X : Matrix (Fin n) (Fin (p' + 1)) ℝ} (hX : Function.Injective X.mulVec) (η : Fin (p' + 1))
    {Q₁ : Matrix (Fin n) (Fin p') ℝ} {R₁ : Matrix (Fin p') (Fin p') ℝ}
    (hQ₁ : Q₁.IsOrthonormalCols) (hR₁ : IsUnit R₁.det) (hQR₁ : dropCol X η = Q₁ * R₁)
    (y : Fin n → ℝ) {lb ub : Fin (p' + 1) → ℝ} (h0η : lb η ≤ 0 ∧ 0 ≤ ub η)
    (hbox : R₁⁻¹ *ᵥ (Q₁ᵀ *ᵥ y) ∈ boxSet (fun j ↦ lb (η.succAbove j)) (fun j ↦ ub (η.succAbove j))) :
    subsetBoxMin (bssQ X) (bssq X y) (bssc y) lb ub (Finset.univ.erase η) =
      ProbabilityTheory.olsObjective (dropCol X η) y (R₁⁻¹ *ᵥ (Q₁ᵀ *ᵥ y)) := by
  let β₁ : Fin p' → ℝ := R₁⁻¹ *ᵥ (Q₁ᵀ *ᵥ y)
  let βhat : Fin (p' + 1) → ℝ := Fin.insertNth η (0 : ℝ) β₁
  have hmem : βhat ∈ subBoxSet lb ub (Finset.univ.erase η) := by
    rw [mem_subBoxSet_iff, mem_boxSet_iff]
    refine ⟨fun k ↦ ?_, fun k hk ↦ ?_⟩
    · rcases Fin.eq_self_or_eq_succAbove η k with rfl | ⟨j, rfl⟩
      · simp only [βhat, Fin.insertNth_apply_same]; exact h0η
      · simp only [βhat, Fin.insertNth_apply_succAbove]; exact (mem_boxSet_iff _ _ β₁).mp hbox j
    · have hkη : k = η := by
        by_contra hne; exact hk (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ k⟩)
      subst hkη; simp [βhat]
  have hX₁ : Function.Injective (dropCol X η).mulVec := injective_mulVec_dropCol hX η
  have hunit₁ : IsUnit (ProbabilityTheory.gramMatrix (dropCol X η)).det :=
    (ProbabilityTheory.isUnit_det_gramMatrix_iff_injective (dropCol X η)).mpr hX₁
  have hest : β₁ = ProbabilityTheory.multipleOlsEstimate (dropCol X η) y :=
    (multipleOlsEstimate_eq_thinQR hX₁ hQ₁ hR₁ hQR₁ y).symm
  have hmin : IsMinOn (ccqoObj (bssQ X) (bssq X y) (bssc y))
      (subBoxSet lb ub (Finset.univ.erase η)) βhat := fun γ hγ ↦ by
    have hγη : γ η = 0 :=
      ((mem_subBoxSet_iff lb ub (Finset.univ.erase η) γ).mp hγ).2 η (Finset.notMem_erase η _)
    have hγ_eq : γ = Fin.insertNth η (0 : ℝ) (Fin.removeNth η γ) :=
      Fin.eq_insertNth_iff.mpr ⟨hγη, rfl⟩
    change ccqoObj (bssQ X) (bssq X y) (bssc y) βhat ≤ ccqoObj (bssQ X) (bssq X y) (bssc y) γ
    rw [ccqoObj_bss_eq_olsObjective, ccqoObj_bss_eq_olsObjective, hγ_eq]
    dsimp only [βhat]
    rw [olsObjective_insertNth_zero_eq_dropCol, olsObjective_insertNth_zero_eq_dropCol, hest]
    exact ProbabilityTheory.olsObjective_multipleOlsEstimate_le hunit₁ y (Fin.removeNth η γ)
  rw [subsetBoxMin_eq_of_isMinOn _ _ _ hmem hmin, ccqoObj_bss_eq_olsObjective]
  exact olsObjective_insertNth_zero_eq_dropCol X η y β₁

/-- Setting a nonzero branch-and-bound flag `flags η ≠ 0` to `2` leaves the active support
`{i | flags i ≠ 0}`, and hence `subsetBoxMin`, unchanged. -/
theorem subsetBoxMin_flagTwo_eq_parent {κ : Type*} [Fintype κ] [DecidableEq κ]
    (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ) (lb ub : κ → ℝ) (flags : κ → Fin 3) {η : κ}
    (hη : flags η ≠ 0) :
    subsetBoxMin Q q c lb ub (Finset.univ.filter fun i ↦ Function.update flags η 2 i ≠ 0) =
      subsetBoxMin Q q c lb ub (Finset.univ.filter fun i ↦ flags i ≠ 0) := by
  congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hi : i = η
  · subst hi; simp only [Function.update_self, ne_eq, hη]; decide
  · simp [Function.update_of_ne hi]

/-- Setting a flag `flags η = 1` to `2` preserves `subsetBoxMin` relative to the parent node. -/
theorem subsetBoxMin_flagTwo_eq_parent_of_eq_one {κ : Type*} [Fintype κ] [DecidableEq κ]
    (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ) (lb ub : κ → ℝ) (flags : κ → Fin 3) {η : κ}
    (hη : flags η = 1) :
    subsetBoxMin Q q c lb ub (Finset.univ.filter fun i ↦ Function.update flags η 2 i ≠ 0) =
      subsetBoxMin Q q c lb ub (Finset.univ.filter fun i ↦ flags i ≠ 0) :=
  subsetBoxMin_flagTwo_eq_parent Q q c lb ub flags (by rw [hη]; decide)

end ThinQR

/-! ### Adaptive Initial Box, Synthetic Covariance, Examples, and Performance Metrics -/

section AdaptiveInitialBox

variable {κ : Type*} [Fintype κ]

/-- Maximum coordinate absolute value $m = \max_i |\hat{\beta}_i|$ (defaulting to `0` on an
empty index type). -/
noncomputable def adaptiveBoxMaxAbs (βHat : κ → ℝ) : ℝ :=
  if h : (Finset.univ : Finset κ).Nonempty then Finset.univ.sup' h fun i ↦ |βHat i| else 0

lemma adaptiveBoxMaxAbs_def (βHat : κ → ℝ) :
    adaptiveBoxMaxAbs βHat =
      if h : (Finset.univ : Finset κ).Nonempty then Finset.univ.sup' h fun i ↦ |βHat i| else 0 := by
  simp [adaptiveBoxMaxAbs]

/-- On a nonempty finite index type `κ`, `adaptiveBoxMaxAbs βHat` equals `Finset.univ.sup'` of
`fun i ↦ |βHat i|`. -/
lemma adaptiveBoxMaxAbs_eq_sup' [Nonempty κ] (βHat : κ → ℝ) :
    adaptiveBoxMaxAbs βHat = Finset.univ.sup' Finset.univ_nonempty fun i ↦ |βHat i| := by
  rw [adaptiveBoxMaxAbs_def]; simp [Finset.univ_nonempty]

/-- The coordinate supremum norm `adaptiveBoxMaxAbs βHat` is always nonnegative. -/
theorem adaptiveBoxMaxAbs_nonneg (βHat : κ → ℝ) : 0 ≤ adaptiveBoxMaxAbs βHat := by
  rw [adaptiveBoxMaxAbs_def]
  split_ifs with hne
  · obtain ⟨i, hi⟩ := hne
    exact (abs_nonneg (βHat i)).trans (Finset.le_sup' (fun j ↦ |βHat j|) hi)
  · exact le_rfl

/-- Every coordinate magnitude `|βHat i|` is bounded above by `adaptiveBoxMaxAbs βHat`. -/
theorem abs_le_adaptiveBoxMaxAbs (βHat : κ → ℝ) (i : κ) :
    |βHat i| ≤ adaptiveBoxMaxAbs βHat := by
  have hne : (Finset.univ : Finset κ).Nonempty := ⟨i, Finset.mem_univ i⟩
  rw [adaptiveBoxMaxAbs_def]
  simp [hne, Finset.le_sup' (fun j ↦ |βHat j|) (Finset.mem_univ i)]

/-- If `βHat ≠ 0`, then `adaptiveBoxMaxAbs βHat` is strictly positive. -/
theorem adaptiveBoxMaxAbs_pos_of_ne_zero {βHat : κ → ℝ} (hβ : βHat ≠ 0) :
    0 < adaptiveBoxMaxAbs βHat := by
  have hex : ∃ i, βHat i ≠ 0 := by by_contra hall; push Not at hall; exact hβ (funext hall)
  obtain ⟨i, hi⟩ := hex
  exact lt_of_lt_of_le (abs_pos.mpr hi) (abs_le_adaptiveBoxMaxAbs βHat i)

/-- Lower coordinate bound $-\tau m - |\hat{\beta}_i|$ of the adaptive initial box with
enlargement factor $\tau$ around $\hat{\beta}$. -/
noncomputable def adaptiveBoxLb (τ : ℝ) (βHat : κ → ℝ) (i : κ) : ℝ :=
  -τ * adaptiveBoxMaxAbs βHat - |βHat i|

lemma adaptiveBoxLb_def (τ : ℝ) (βHat : κ → ℝ) :
    adaptiveBoxLb τ βHat = fun i ↦ -τ * adaptiveBoxMaxAbs βHat - |βHat i| := by
  funext i
  simp [adaptiveBoxLb]

@[simp, grind =]
lemma adaptiveBoxLb_apply (τ : ℝ) (βHat : κ → ℝ) (i : κ) :
    adaptiveBoxLb τ βHat i = -τ * adaptiveBoxMaxAbs βHat - |βHat i| := by
  simp [adaptiveBoxLb]

/-- Upper coordinate bound $|\hat{\beta}_i| + \tau m$ of the adaptive initial box with
enlargement factor $\tau$ around $\hat{\beta}$. -/
noncomputable def adaptiveBoxUb (τ : ℝ) (βHat : κ → ℝ) (i : κ) : ℝ :=
  |βHat i| + τ * adaptiveBoxMaxAbs βHat

lemma adaptiveBoxUb_def (τ : ℝ) (βHat : κ → ℝ) :
    adaptiveBoxUb τ βHat = fun i ↦ |βHat i| + τ * adaptiveBoxMaxAbs βHat := by
  funext i
  simp [adaptiveBoxUb]

@[simp, grind =]
lemma adaptiveBoxUb_apply (τ : ℝ) (βHat : κ → ℝ) (i : κ) :
    adaptiveBoxUb τ βHat i = |βHat i| + τ * adaptiveBoxMaxAbs βHat := by
  simp [adaptiveBoxUb]

/-- The adaptive initial box is symmetric around the origin:
`adaptiveBoxLb τ βHat i = -adaptiveBoxUb τ βHat i`. -/
theorem adaptiveBoxLb_eq_neg_adaptiveBoxUb (τ : ℝ) (βHat : κ → ℝ) (i : κ) :
    adaptiveBoxLb τ βHat i = -adaptiveBoxUb τ βHat i := by
  rw [adaptiveBoxLb_apply, adaptiveBoxUb_apply]; ring

/-- For any `τ ≥ 0`, the origin `0` belongs to the adaptive initial box. -/
theorem zero_mem_adaptiveBox {τ : ℝ} (hτ : 0 ≤ τ) (βHat : κ → ℝ) :
    (0 : κ → ℝ) ∈ boxSet (adaptiveBoxLb τ βHat) (adaptiveBoxUb τ βHat) := by
  rw [mem_boxSet_iff]; intro i
  have hm : 0 ≤ τ * adaptiveBoxMaxAbs βHat := mul_nonneg hτ (adaptiveBoxMaxAbs_nonneg βHat)
  have ha : 0 ≤ |βHat i| := abs_nonneg (βHat i)
  rw [adaptiveBoxLb_apply, adaptiveBoxUb_apply, Pi.zero_apply]
  constructor <;> linarith

/-- For any `τ ≥ 0`, the reference vector `βHat` belongs to its adaptive initial box. -/
theorem mem_adaptiveBox_self {τ : ℝ} (hτ : 0 ≤ τ) (βHat : κ → ℝ) :
    βHat ∈ boxSet (adaptiveBoxLb τ βHat) (adaptiveBoxUb τ βHat) := by
  rw [mem_boxSet_iff]; intro i
  have hm : 0 ≤ τ * adaptiveBoxMaxAbs βHat := mul_nonneg hτ (adaptiveBoxMaxAbs_nonneg βHat)
  have h1 : -|βHat i| ≤ βHat i := neg_abs_le (βHat i)
  have h2 : βHat i ≤ |βHat i| := le_abs_self (βHat i)
  rw [adaptiveBoxLb_apply, adaptiveBoxUb_apply]
  constructor <;> linarith

/-- When `0 < τ` and `βHat ≠ 0`, `0` lies strictly in the interior of every coordinate interval
of the adaptive initial box. -/
theorem adaptiveBox_strict_zero_mem {τ : ℝ} (hτ : 0 < τ) {βHat : κ → ℝ} (hβ : βHat ≠ 0) (i : κ) :
    adaptiveBoxLb τ βHat i < 0 ∧ 0 < adaptiveBoxUb τ βHat i := by
  have hm : 0 < τ * adaptiveBoxMaxAbs βHat := mul_pos hτ (adaptiveBoxMaxAbs_pos_of_ne_zero hβ)
  have ha : 0 ≤ |βHat i| := abs_nonneg (βHat i)
  rw [adaptiveBoxLb_apply, adaptiveBoxUb_apply]
  constructor <;> linarith

/-- On the Section 5.1 adaptive initial box `[adaptiveBoxLb τ βHat, adaptiveBoxUb τ βHat]` with
`τ ≥ 0` and `βHat = R⁻¹ *ᵥ (Qᵀ *ᵥ y)` (so `βHat` automatically lies inside the adaptive box),
`subsetBoxMin` on `Finset.univ` equals the thin-QR OLS objective unconditionally without a separate
`hbox` hypothesis. -/
theorem subsetBoxMin_bss_univ_adaptiveBox_eq_olsObjective {n p : ℕ}
    {X Q : Matrix (Fin n) (Fin p) ℝ} {R : Matrix (Fin p) (Fin p) ℝ}
    (hX : Function.Injective X.mulVec) (hQ : Q.IsOrthonormalCols) (hR : IsUnit R.det)
    (hQR : X = Q * R) (y : Fin n → ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    let βHat : Fin p → ℝ := R⁻¹ *ᵥ (Qᵀ *ᵥ y)
    subsetBoxMin (bssQ X) (bssq X y) (bssc y)
      (adaptiveBoxLb τ βHat) (adaptiveBoxUb τ βHat) Finset.univ =
      ProbabilityTheory.olsObjective X y βHat := by
  intro βHat
  exact subsetBoxMin_bss_univ_eq_olsObjective hX hQ hR hQR y (mem_adaptiveBox_self hτ βHat)

end AdaptiveInitialBox

section SyntheticCovariance

open PaperLib

/-- Equicorrelated $p \times p$ synthetic covariance matrix $\Sigma$ with $\Sigma_{ii} = 1$ and
$\Sigma_{ij} = 4/5$ for $i \ne j$. -/
noncomputable def synthCovMatrix (p : ℕ) : Matrix (Fin p) (Fin p) ℝ :=
  OrthantQuadraticProgram.equicorrMatrix p (4 / 5 : ℝ)

lemma synthCovMatrix_def (p : ℕ) :
    synthCovMatrix p = OrthantQuadraticProgram.equicorrMatrix p (4 / 5 : ℝ) := by
  simp [synthCovMatrix]

@[simp, grind =]
lemma synthCovMatrix_apply (p : ℕ) (i j : Fin p) :
    synthCovMatrix p i j = if i = j then 1 else (4 / 5 : ℝ) :=
  OrthantQuadraticProgram.equicorrMatrix_apply p (4 / 5 : ℝ) i j

/-- The equicorrelated synthetic covariance matrix `synthCovMatrix p` is symmetric. -/
theorem synthCovMatrix_isSymm (p : ℕ) : (synthCovMatrix p).IsSymm :=
  OrthantQuadraticProgram.isSymm_equicorrMatrix p (4 / 5 : ℝ)

/-- For `p > 0`, `synthCovMatrix p` (with off-diagonal correlation `4 / 5`) is positive
definite. -/
theorem synthCovMatrix_posDef {p : ℕ} (hp : 0 < p) : (synthCovMatrix p).PosDef := by
  rw [synthCovMatrix_def]
  by_cases hp1 : p = 1
  · subst hp1; exact OrthantQuadraticProgram.posDef_equicorrMatrix_one (4 / 5 : ℝ)
  · have hp2 : 2 ≤ p := by omega
    refine (OrthantQuadraticProgram.posDef_equicorrMatrix_iff hp2 (4 / 5 : ℝ)).mpr ⟨?_, by norm_num⟩
    have hden : (0 : ℝ) < (p : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
      linarith
    have hneg : -1 / ((p : ℝ) - 1) < 0 := div_neg_of_neg_of_pos (by norm_num) hden
    linarith

/-- Explicit formula for `(synthCovMatrix p).det` when `p > 0`. -/
theorem synthCovMatrix_det {p : ℕ} (hp : 0 < p) :
    (synthCovMatrix p).det = (1 / 5 : ℝ) ^ (p - 1) * (1 + ((p : ℝ) - 1) * (4 / 5 : ℝ)) := by
  rw [synthCovMatrix_def, OrthantQuadraticProgram.det_equicorrMatrix hp (4 / 5 : ℝ)]
  norm_num

end SyntheticCovariance

section BenchmarkExamples

/-- Equally spaced `k₀` coordinate positions `j ↦ ⌊j * p / k₀⌋` in `Fin p` for `0 < k₀ ≤ p`. -/
def exampleOneIdx (p k₀ : ℕ) (hk₀ : k₀ ≤ p) (hp : 0 < k₀) (j : Fin k₀) : Fin p :=
  ⟨j.1 * p / k₀, Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_pos_right j.2 (lt_of_lt_of_le hp hk₀))⟩

lemma exampleOneIdx_def (p k₀ : ℕ) (hk₀ : k₀ ≤ p) (hp : 0 < k₀) :
    exampleOneIdx p k₀ hk₀ hp = fun j ↦
      ⟨j.1 * p / k₀,
        Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_pos_right j.2 (lt_of_lt_of_le hp hk₀))⟩ := by
  funext j
  simp [exampleOneIdx]

lemma exampleOneIdx_val (p k₀ : ℕ) (hk₀ : k₀ ≤ p) (hp : 0 < k₀) (j : Fin k₀) :
    (exampleOneIdx p k₀ hk₀ hp j : ℕ) = j.1 * p / k₀ := by
  simp [exampleOneIdx]

/-- The index map `exampleOneIdx p k₀ hk₀ hp` is strictly increasing on `Fin k₀`. -/
theorem exampleOneIdx_strictMono (p k₀ : ℕ) (hk₀ : k₀ ≤ p) (hp : 0 < k₀) :
    StrictMono (exampleOneIdx p k₀ hk₀ hp) := by
  intro j₁ j₂ hlt
  change j₁.1 * p / k₀ < j₂.1 * p / k₀
  have hstep : j₁.1 * p + k₀ ≤ j₂.1 * p := calc
    j₁.1 * p + k₀ ≤ j₁.1 * p + p := Nat.add_le_add_left hk₀ (j₁.1 * p)
    _ = (j₁.1 + 1) * p := by ring
    _ ≤ j₂.1 * p := Nat.mul_le_mul_right p hlt
  have hdiv : j₁.1 * p / k₀ + 1 ≤ j₂.1 * p / k₀ := calc
    j₁.1 * p / k₀ + 1 = (j₁.1 * p + k₀) / k₀ := (Nat.add_div_right (j₁.1 * p) hp).symm
    _ ≤ j₂.1 * p / k₀ := Nat.div_le_div_right hstep
  omega

/-- The index map `exampleOneIdx p k₀ hk₀ hp` is injective. -/
theorem exampleOneIdx_injective (p k₀ : ℕ) (hk₀ : k₀ ≤ p) (hp : 0 < k₀) :
    Function.Injective (exampleOneIdx p k₀ hk₀ hp) :=
  (exampleOneIdx_strictMono p k₀ hk₀ hp).injective

/-- Ground-truth coefficient vector with `1` at `k₀` equally spaced positions `exampleOneIdx`. -/
def exampleOneBeta (p k₀ : ℕ) (hk₀ : k₀ ≤ p) (hp : 0 < k₀) (i : Fin p) : ℝ :=
  if ∃ j : Fin k₀, exampleOneIdx p k₀ hk₀ hp j = i then 1 else 0

lemma exampleOneBeta_def (p k₀ : ℕ) (hk₀ : k₀ ≤ p) (hp : 0 < k₀) :
    exampleOneBeta p k₀ hk₀ hp =
      fun i ↦ if ∃ j : Fin k₀, exampleOneIdx p k₀ hk₀ hp j = i then 1 else 0 := by
  funext i
  simp [exampleOneBeta]

@[simp, grind =]
lemma exampleOneBeta_apply (p k₀ : ℕ) (hk₀ : k₀ ≤ p) (hp : 0 < k₀) (i : Fin p) :
    exampleOneBeta p k₀ hk₀ hp i =
      if ∃ j : Fin k₀, exampleOneIdx p k₀ hk₀ hp j = i then 1 else 0 := by
  simp [exampleOneBeta]

/-- Every selected coordinate `exampleOneIdx p k₀ hk₀ hp j` of `exampleOneBeta` takes value `1`. -/
theorem exampleOneBeta_at_idx (p k₀ : ℕ) (hk₀ : k₀ ≤ p) (hp : 0 < k₀) (j : Fin k₀) :
    exampleOneBeta p k₀ hk₀ hp (exampleOneIdx p k₀ hk₀ hp j) = 1 := by
  have hex : ∃ j', exampleOneIdx p k₀ hk₀ hp j' = exampleOneIdx p k₀ hk₀ hp j := ⟨j, rfl⟩
  simp [exampleOneBeta_apply, hex]

/-- The benchmark vector `exampleOneBeta p k₀ hk₀ hp` has exact sparsity `k₀`. -/
theorem l0Norm_exampleOneBeta (p k₀ : ℕ) (hk₀ : k₀ ≤ p) (hp : 0 < k₀) :
    l0Norm (exampleOneBeta p k₀ hk₀ hp) = k₀ := by
  classical
  rw [l0Norm_def]
  have himg : (Finset.univ.filter fun i : Fin p ↦ exampleOneBeta p k₀ hk₀ hp i ≠ 0) =
      Finset.univ.image (exampleOneIdx p k₀ hk₀ hp) := by
    ext i; rw [Finset.mem_filter, Finset.mem_image]
    simp only [Finset.mem_univ, true_and, exampleOneBeta_apply]
    by_cases hex : ∃ j : Fin k₀, exampleOneIdx p k₀ hk₀ hp j = i <;> simp [hex]
  rw [himg, Finset.card_image_of_injective _ (exampleOneIdx_injective p k₀ hk₀ hp),
    Finset.card_univ, Fintype.card_fin]

/-- Ground-truth coefficient vector with `1` in the first `k₀` coordinates (`i.1 < k₀`) and `0`
elsewhere. -/
def exampleTwoBeta (p k₀ : ℕ) (i : Fin p) : ℝ :=
  if i.1 < k₀ then 1 else 0

lemma exampleTwoBeta_def (p k₀ : ℕ) :
    exampleTwoBeta p k₀ = fun i : Fin p ↦ if i.1 < k₀ then 1 else 0 := by
  funext i
  simp [exampleTwoBeta]

@[simp, grind =]
lemma exampleTwoBeta_apply (p k₀ : ℕ) (i : Fin p) :
    exampleTwoBeta p k₀ i = if i.1 < k₀ then 1 else 0 := by
  simp [exampleTwoBeta]

/-- When `k₀ ≤ p`, the benchmark vector `exampleTwoBeta p k₀` has exact sparsity `k₀`. -/
theorem l0Norm_exampleTwoBeta (p k₀ : ℕ) (hk₀ : k₀ ≤ p) :
    l0Norm (exampleTwoBeta p k₀) = k₀ := by
  classical
  rw [l0Norm_def]
  have hbij : (Finset.univ.filter fun i : Fin p ↦ exampleTwoBeta p k₀ i ≠ 0).card =
      (Finset.range k₀).card := by
    refine Finset.card_bij (fun i _ ↦ i.1) ?_ (fun _ _ _ _ heq ↦ Fin.ext heq) fun m hm ↦ ?_
    · intro i hi; rw [Finset.mem_filter] at hi
      by_cases hlt : i.1 < k₀
      · exact Finset.mem_range.mpr hlt
      · exfalso; exact hi.2 (by simp [hlt])
    · have hmp : m < p := lt_of_lt_of_le (Finset.mem_range.mp hm) hk₀
      exact ⟨⟨m, hmp⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Finset.mem_range.mp hm]⟩,
        rfl⟩
  rw [hbij, Finset.card_range]

/-- Ground-truth coefficient vector supported on `S : Finset (Fin p)` with integer-valued entries
`w i` on `S`. -/
def exampleThreeBeta {p : ℕ} (S : Finset (Fin p)) (w : Fin p → ℕ) (i : Fin p) : ℝ :=
  if i ∈ S then (w i : ℝ) else 0

lemma exampleThreeBeta_def {p : ℕ} (S : Finset (Fin p)) (w : Fin p → ℕ) :
    exampleThreeBeta S w = fun i ↦ if i ∈ S then (w i : ℝ) else 0 := by
  funext i
  simp [exampleThreeBeta]

@[simp, grind =]
lemma exampleThreeBeta_apply {p : ℕ} (S : Finset (Fin p)) (w : Fin p → ℕ) (i : Fin p) :
    exampleThreeBeta S w i = if i ∈ S then (w i : ℝ) else 0 := by
  simp [exampleThreeBeta]

/-- Any `exampleThreeBeta S w` whose weights on `S` satisfy `1 ≤ w i ≤ 5` has sparsity
`S.card`. -/
theorem l0Norm_exampleThreeBeta {p : ℕ} {S : Finset (Fin p)} {w : Fin p → ℕ}
    (hw : ∀ i ∈ S, 1 ≤ w i ∧ w i ≤ 5) :
    l0Norm (exampleThreeBeta S w) = S.card := by
  classical
  rw [l0Norm_def]
  have hfilt : (Finset.univ.filter fun i : Fin p ↦ exampleThreeBeta S w i ≠ 0) = S := by
    ext i; rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, exampleThreeBeta_apply]
    by_cases hi : i ∈ S
    · have hpos : w i ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le Nat.one_pos (hw i hi).1)
      simp [hi, hpos]
    · simp [hi]
  rw [hfilt]

/-- Predicate characterizing `k₀`-sparse coefficient vectors whose nonzero entries lie in
`{1, 2, 3, 4, 5}`. -/
def IsExampleThreeBeta {p : ℕ} (k₀ : ℕ) (β : Fin p → ℝ) : Prop :=
  ∃ (S : Finset (Fin p)) (w : Fin p → ℕ),
    S.card = k₀ ∧ (∀ i ∈ S, 1 ≤ w i ∧ w i ≤ 5) ∧ β = exampleThreeBeta S w

lemma isExampleThreeBeta_def {p : ℕ} (k₀ : ℕ) (β : Fin p → ℝ) :
    IsExampleThreeBeta k₀ β ↔
      ∃ (S : Finset (Fin p)) (w : Fin p → ℕ),
        S.card = k₀ ∧ (∀ i ∈ S, 1 ≤ w i ∧ w i ≤ 5) ∧ β = exampleThreeBeta S w := Iff.rfl

/-- Any coefficient vector satisfying `IsExampleThreeBeta k₀ β` has exact sparsity `k₀`. -/
theorem l0Norm_of_isExampleThreeBeta {p k₀ : ℕ} {β : Fin p → ℝ}
    (hβ : IsExampleThreeBeta k₀ β) : l0Norm β = k₀ := by
  obtain ⟨S, w, hcard, hw, rfl⟩ := hβ; rw [l0Norm_exampleThreeBeta hw, hcard]

/-- `exampleOneBeta p k₀ hk₀ hp` satisfies the general benchmark predicate
`IsExampleThreeBeta k₀`. -/
theorem isExampleThreeBeta_exampleOneBeta (p k₀ : ℕ) (hk₀ : k₀ ≤ p) (hp : 0 < k₀) :
    IsExampleThreeBeta k₀ (exampleOneBeta p k₀ hk₀ hp) := by
  refine ⟨Finset.univ.image (exampleOneIdx p k₀ hk₀ hp), fun _ ↦ 1, ?_, fun _ _ ↦ by norm_num, ?_⟩
  · rw [Finset.card_image_of_injective _ (exampleOneIdx_injective p k₀ hk₀ hp),
      Finset.card_univ, Fintype.card_fin]
  · ext i; simp only [exampleOneBeta_apply, exampleThreeBeta_apply, Finset.mem_image,
      Finset.mem_univ, true_and, Nat.cast_one]

/-- When `k₀ ≤ p`, `exampleTwoBeta p k₀` satisfies the general benchmark predicate
`IsExampleThreeBeta k₀`. -/
theorem isExampleThreeBeta_exampleTwoBeta (p k₀ : ℕ) (hk₀ : k₀ ≤ p) :
    IsExampleThreeBeta k₀ (exampleTwoBeta p k₀) := by
  refine ⟨Finset.univ.filter fun i : Fin p ↦ i.1 < k₀, fun _ ↦ 1, ?_, fun _ _ ↦ by norm_num, ?_⟩
  · have hbij : (Finset.univ.filter fun i : Fin p ↦ i.1 < k₀).card = (Finset.range k₀).card := by
      refine Finset.card_bij (fun i _ ↦ i.1)
        (fun _ hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
        (fun _ _ _ _ heq ↦ Fin.ext heq) fun m hm ↦ ?_
      exact ⟨⟨m, lt_of_lt_of_le (Finset.mem_range.mp hm) hk₀⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩
    rw [hbij, Finset.card_range]
  · ext i; simp only [exampleTwoBeta_apply, exampleThreeBeta_apply, Finset.mem_filter,
      Finset.mem_univ, true_and, Nat.cast_one]

end BenchmarkExamples

section PerformanceMetrics

/-- Signal-to-noise ratio $\mathrm{SNR} = \|X \beta^0\|_2^2 / \sigma^2$. -/
noncomputable def snrValue {ι κ : Type*} [Fintype ι] [Fintype κ] (X : Matrix ι κ ℝ)
    (β0 : κ → ℝ) (σ : ℝ) : ℝ :=
  (∑ i : ι, (X *ᵥ β0) i ^ 2) / σ ^ 2

lemma snrValue_def {ι κ : Type*} [Fintype ι] [Fintype κ] (X : Matrix ι κ ℝ) (β0 : κ → ℝ) :
    snrValue X β0 = fun σ ↦ (∑ i : ι, (X *ᵥ β0) i ^ 2) / σ ^ 2 := by
  funext σ
  simp [snrValue]

@[simp, grind =]
lemma snrValue_apply {ι κ : Type*} [Fintype ι] [Fintype κ] (X : Matrix ι κ ℝ)
    (β0 : κ → ℝ) (σ : ℝ) :
    snrValue X β0 σ = (∑ i : ι, (X *ᵥ β0) i ^ 2) / σ ^ 2 := by
  simp [snrValue]

/-- The signal-to-noise ratio `snrValue X β0 σ` is always nonnegative. -/
theorem snrValue_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] (X : Matrix ι κ ℝ)
    (β0 : κ → ℝ) (σ : ℝ) : 0 ≤ snrValue X β0 σ :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg σ)

/-- If `X *ᵥ β0 ≠ 0` and `σ ≠ 0`, then `snrValue X β0 σ` is strictly positive. -/
theorem snrValue_pos {ι κ : Type*} [Fintype ι] [Fintype κ] {X : Matrix ι κ ℝ}
    {β0 : κ → ℝ} (hsignal : X *ᵥ β0 ≠ 0) {σ : ℝ} (hσ : σ ≠ 0) :
    0 < snrValue X β0 σ := by
  have hex : ∃ i : ι, (X *ᵥ β0) i ≠ 0 := by
    by_contra hall; push Not at hall; exact hsignal (funext hall)
  obtain ⟨i₀, hi₀⟩ := hex
  have hnum : 0 < ∑ i : ι, (X *ᵥ β0) i ^ 2 :=
    Finset.sum_pos' (fun i _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
  exact div_pos hnum (sq_pos_of_ne_zero hσ)

/-- Dolan–Moré performance ratio $r_{p, s} = t / t_{\min}$. -/
noncomputable def perfRatio (t tMin : ℝ) : ℝ := t / tMin

lemma perfRatio_def (t : ℝ) : perfRatio t = fun tMin ↦ t / tMin := by
  funext tMin
  simp [perfRatio]

@[simp, grind =]
lemma perfRatio_apply (t tMin : ℝ) : perfRatio t tMin = t / tMin := by
  simp [perfRatio]

/-- When `0 < tMin ≤ t`, the Dolan–Moré performance ratio `perfRatio t tMin` is at least `1`. -/
theorem one_le_perfRatio {t tMin : ℝ} (htMin : 0 < tMin) (hle : tMin ≤ t) :
    1 ≤ perfRatio t tMin := by
  rw [perfRatio_apply]; exact (one_le_div htMin).mpr hle

/-- For any nonempty finite solver family with strictly positive timings `t`, every solver `s ∈ S`
has `perfRatio (t s) (S.inf' hS t) ≥ 1`. -/
theorem one_le_perfRatio_inf' {α : Type*} {S : Finset α} (hS : S.Nonempty) (t : α → ℝ)
    (hpos : ∀ s ∈ S, 0 < t s) {s : α} (hs : s ∈ S) :
    1 ≤ perfRatio (t s) (S.inf' hS t) :=
  one_le_perfRatio ((Finset.lt_inf'_iff hS).mpr hpos) (Finset.inf'_le t hs)

/-- Relative gap percentage $((\tilde{f} - f^\ast) / f^\ast) \times 100$. -/
noncomputable def relGapPct (fTilde fStar : ℝ) : ℝ := ((fTilde - fStar) / fStar) * 100

lemma relGapPct_def (fTilde : ℝ) :
    relGapPct fTilde = fun fStar ↦ ((fTilde - fStar) / fStar) * 100 := by
  funext fStar
  simp [relGapPct]

@[simp, grind =]
lemma relGapPct_apply (fTilde fStar : ℝ) :
    relGapPct fTilde fStar = ((fTilde - fStar) / fStar) * 100 := by
  simp [relGapPct]

/-- When `0 < fStar ≤ fTilde`, the relative gap percentage `relGapPct fTilde fStar` is
nonnegative. -/
theorem relGapPct_nonneg {fTilde fStar : ℝ} (hfStar : 0 < fStar) (hle : fStar ≤ fTilde) :
    0 ≤ relGapPct fTilde fStar := by
  rw [relGapPct_apply]
  exact mul_nonneg (div_nonneg (sub_nonneg.mpr hle) hfStar.le) (by norm_num)

/-- For nonzero `fStar`, `relGapPct fTilde fStar = 0` if and only if `fTilde = fStar`. -/
theorem relGapPct_eq_zero_iff {fTilde fStar : ℝ} (hfStar : fStar ≠ 0) :
    relGapPct fTilde fStar = 0 ↔ fTilde = fStar := by
  rw [relGapPct_apply, mul_eq_zero]
  simp only [OfNat.ofNat_ne_zero, or_false, div_eq_zero_iff, hfStar, sub_eq_zero]

end PerformanceMetrics

end Papers.arxiv_2504_04043
