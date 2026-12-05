module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
José Ramón Pareja Monturiol, Alejandro Pozas-Kerstjens, and David Pérez-García,
"Tensorization of neural networks for improved privacy and interpretability",
arXiv:2501.06300 (v3; SciPost Phys. Core 8, 095 (2025), DOI: 10.21468/SciPostPhysCore.8.4.095),
https://arxiv.org/abs/2501.06300. Original paper copyright (c) 2025-2026 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.NumericalAnalysis.LinearAlgebra.TensorTrain.Functional
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# TT-RSS Complexity, Benchmarks, and Accuracy Metrics

Formalization of the algorithmic complexity bounds for TT-RSS, the cumulative SVD rank selection
rule, relative error and fidelity metrics, Slater functions and dyadic domain quantization
(matching `v3` eq. (3.5), plus `slaterGridPaper` documenting the `v2`-only `2^j` typo), Born-rule
amplitudes over `Finset.softmax`, multivariate polynomial embeddings for functional tensor trains,
and hard-label binary classification indicators and accuracy, proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2501.06300».ttrssSketchingOps`, `Papers.«arxiv-2501.06300».ttrssFittingOps`,
  `Papers.«arxiv-2501.06300».ttrssTrimmingOps`,
  `Papers.«arxiv-2501.06300».ttrssSystemFormingOps`,
  `Papers.«arxiv-2501.06300».ttrssSolvingOps`, `Papers.«arxiv-2501.06300».ttrssTotalOps`,
  `Papers.«arxiv-2501.06300».ttrssTotalOps_le_cubic_of_le`.
* `Papers.«arxiv-2501.06300».cumulativeSvdRank`, `Papers.«arxiv-2501.06300».trimmedRank`,
  `Papers.«arxiv-2501.06300».trimmedRank_le`,
  `Papers.«arxiv-2501.06300».cumulativeSvdRank_le_rank`,
  `Papers.«arxiv-2501.06300».cumulativeSvdRank_mono`,
  `Papers.«arxiv-2501.06300».cumulativeSvdRank_one_eq_rank`.
* `Papers.«arxiv-2501.06300».relativeError`, `Papers.«arxiv-2501.06300».relativeError_nonneg`,
  `Papers.«arxiv-2501.06300».relativeError_eq_zero_iff`,
  `Papers.«arxiv-2501.06300».tensorFidelity`,
  `Papers.«arxiv-2501.06300».abs_tensorFidelity_le_one`,
  `Papers.«arxiv-2501.06300».tensorFidelity_comm`,
  `Papers.«arxiv-2501.06300».tensorFidelity_self`,
  `Papers.«arxiv-2501.06300».tensorFidelity_eq_one_iff`,
  `Papers.«arxiv-2501.06300».eq_of_tensorFidelity_eq_one_of_norm_eq`.
* `Papers.«arxiv-2501.06300».slaterFun`, `Papers.«arxiv-2501.06300».slaterFun_pos`,
  `Papers.«arxiv-2501.06300».slaterFun_antitone_norm`,
  `Papers.«arxiv-2501.06300».slaterGridPaper`,
  `Papers.«arxiv-2501.06300».erratum3_slater_quantization_exceeds_domain`,
  `Papers.«arxiv-2501.06300».erratum3_slater_quantization_paper_params`,
  `Papers.«arxiv-2501.06300».slaterGrid`, `Papers.«arxiv-2501.06300».slaterGrid_nonneg`,
  `Papers.«arxiv-2501.06300».slaterGrid_le`, `Papers.«arxiv-2501.06300».slaterGrid_lt`,
  `Papers.«arxiv-2501.06300».slaterGrid_injective`.
* `Papers.«arxiv-2501.06300».polyEmbedding`,
  `Papers.«arxiv-2501.06300».fttEval_polyEmbedding_eq_mvPolynomial_eval`,
  `Papers.«arxiv-2501.06300».classificationAcc`,
  `Papers.«arxiv-2501.06300».classificationAcc_nonneg`,
  `Papers.«arxiv-2501.06300».classificationAcc_le_one`,
  `Papers.«arxiv-2501.06300».bornAmplitude`, `Papers.«arxiv-2501.06300».bornAmplitude_nonneg`,
  `Papers.«arxiv-2501.06300».sq_bornAmplitude`,
  `Papers.«arxiv-2501.06300».sum_sq_bornAmplitude_softmax`,
  `Papers.«arxiv-2501.06300».hardLabelIndicator`,
  `Papers.«arxiv-2501.06300».hardLabelIndicator_eq_zero_or_one`,
  `Papers.«arxiv-2501.06300».exists_hardLabelIndicator_eq_one_of_sum_eq_one`,
  `Papers.«arxiv-2501.06300».existsUnique_hardLabelIndicator_eq_one_of_sum_eq_one`.

## Source correspondence

Corresponds to `tensorization.tex` (`arXiv:2501.06300v3`, SciPost
Phys. Core 8, 095 (2025)):
* Section 2.4: `ttrssSketchingOps`, `ttrssFittingOps`,
  `ttrssTrimmingOps`, `ttrssSystemFormingOps`, `ttrssSolvingOps`, `ttrssTotalOps`,
  `ttrssTotalOps_le_cubic_of_le`.
* Section 3 (cumulative SVD rank, relative error, fidelity):
  `cumulativeSvdRank`, `trimmedRank`, `trimmedRank_le`, `cumulativeSvdRank_le_rank`,
  `cumulativeSvdRank_mono`, `cumulativeSvdRank_one_eq_rank`, `relativeError`,
  `relativeError_nonneg`, `relativeError_eq_zero_iff`, `tensorFidelity`,
  `abs_tensorFidelity_le_one`, `tensorFidelity_comm`, `tensorFidelity_self`,
  `tensorFidelity_eq_one_iff`, `eq_of_tensorFidelity_eq_one_of_norm_eq`.
* Section 3.1.2 (Slater functions and dyadic quantization): `slaterFun`, `slaterFun_pos`,
  `slaterFun_antitone_norm`, `slaterGrid`, `slaterGrid_nonneg`,
  `slaterGrid_le`, `slaterGrid_lt`, `slaterGrid_injective` (plus `slaterGridPaper`,
  `erratum3_slater_quantization_exceeds_domain`, and `erratum3_slater_quantization_paper_params`
  documenting the `v2`-only `2^j` typo).
* Section 3.2–3.3:
  `Finset.softmax`, `bornAmplitude`, `bornAmplitude_nonneg`, `sq_bornAmplitude`,
  `sum_sq_bornAmplitude_softmax`, `polyEmbedding`, `fttEval_polyEmbedding_eq_mvPolynomial_eval`,
  `classificationAcc`, `classificationAcc_nonneg`, `classificationAcc_le_one`.
* Section 4.1.3: `hardLabelIndicator`,
  `hardLabelIndicator_eq_zero_or_one`, `exists_hardLabelIndicator_eq_one_of_sum_eq_one`,
  `existsUnique_hardLabelIndicator_eq_one_of_sum_eq_one`.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2501_06300

open TensorTrain

/-! ### 1. TT-RSS Computational Complexity Bounds -/

section AlgoComplexity

/-- Operation count `N^2 * d * n` for the sketching stage of TT-RSS. -/
def ttrssSketchingOps (n N d : ℕ) : ℕ :=
  N ^ 2 * d * n

/-- Definitional expansion of `ttrssSketchingOps`. -/
theorem ttrssSketchingOps_def (n N d : ℕ) :
    ttrssSketchingOps n N d = N ^ 2 * d * n := rfl

/-- Evaluation of `ttrssSketchingOps`. -/
@[simp, grind =] theorem ttrssSketchingOps_apply (n N d : ℕ) :
    ttrssSketchingOps n N d = N ^ 2 * d * n := rfl

/-- Operation count `(d + N^2) * d^2 * n` for the least-squares fitting stage of TT-RSS. -/
def ttrssFittingOps (n N d : ℕ) : ℕ :=
  (d + N ^ 2) * d ^ 2 * n

/-- Definitional expansion of `ttrssFittingOps`. -/
theorem ttrssFittingOps_def (n N d : ℕ) :
    ttrssFittingOps n N d = (d + N ^ 2) * d ^ 2 * n := rfl

/-- Evaluation of `ttrssFittingOps`. -/
@[simp, grind =] theorem ttrssFittingOps_apply (n N d : ℕ) :
    ttrssFittingOps n N d = (d + N ^ 2) * d ^ 2 * n := rfl

/-- Operation count `N^3 * d * n` for the SVD trimming stage of TT-RSS. -/
def ttrssTrimmingOps (n N d : ℕ) : ℕ :=
  N ^ 3 * d * n

/-- Definitional expansion of `ttrssTrimmingOps`. -/
theorem ttrssTrimmingOps_def (n N d : ℕ) :
    ttrssTrimmingOps n N d = N ^ 3 * d * n := rfl

/-- Evaluation of `ttrssTrimmingOps`. -/
@[simp, grind =] theorem ttrssTrimmingOps_apply (n N d : ℕ) :
    ttrssTrimmingOps n N d = N ^ 3 * d * n := rfl

/-- Operation count `N^2 * d * r * n` for forming the CDE systems in TT-RSS. -/
def ttrssSystemFormingOps (n N d r : ℕ) : ℕ :=
  N ^ 2 * d * r * n

/-- Definitional expansion of `ttrssSystemFormingOps`. -/
theorem ttrssSystemFormingOps_def (n N d r : ℕ) :
    ttrssSystemFormingOps n N d r = N ^ 2 * d * r * n := rfl

/-- Evaluation of `ttrssSystemFormingOps`. -/
@[simp, grind =] theorem ttrssSystemFormingOps_apply (n N d r : ℕ) :
    ttrssSystemFormingOps n N d r = N ^ 2 * d * r * n := rfl

/-- Operation count `N * r^2 * (d + 1) * n` for solving the CDE systems in TT-RSS. -/
def ttrssSolvingOps (n N d r : ℕ) : ℕ :=
  N * r ^ 2 * (d + 1) * n

/-- Definitional expansion of `ttrssSolvingOps`. -/
theorem ttrssSolvingOps_def (n N d r : ℕ) :
    ttrssSolvingOps n N d r = N * r ^ 2 * (d + 1) * n := rfl

/-- Evaluation of `ttrssSolvingOps`. -/
@[simp, grind =] theorem ttrssSolvingOps_apply (n N d r : ℕ) :
    ttrssSolvingOps n N d r = N * r ^ 2 * (d + 1) * n := rfl

/-- Total operation count of all five stages of TT-RSS. -/
def ttrssTotalOps (n N d r : ℕ) : ℕ :=
  ttrssSketchingOps n N d + ttrssFittingOps n N d + ttrssTrimmingOps n N d +
    ttrssSystemFormingOps n N d r + ttrssSolvingOps n N d r

/-- Definitional expansion of `ttrssTotalOps`. -/
theorem ttrssTotalOps_def (n N d r : ℕ) :
    ttrssTotalOps n N d r =
      ttrssSketchingOps n N d + ttrssFittingOps n N d + ttrssTrimmingOps n N d +
        ttrssSystemFormingOps n N d r + ttrssSolvingOps n N d r := rfl

/-- Evaluation of `ttrssTotalOps` as an explicit polynomial in `n, N, d, r`. -/
@[simp, grind =] theorem ttrssTotalOps_apply (n N d r : ℕ) :
    ttrssTotalOps n N d r =
      N ^ 2 * d * n + (d + N ^ 2) * d ^ 2 * n + N ^ 3 * d * n +
        N ^ 2 * d * r * n + N * r ^ 2 * (d + 1) * n := rfl

/-- When `1 ≤ d`, `d ≤ N`, and `r ≤ N`, the total TT-RSS operation count is bounded by the cubic
term `7 * N ^ 3 * d * n` (linear in `n` and cubic in `N`). -/
theorem ttrssTotalOps_le_cubic_of_le {n N d r : ℕ} (hd1 : 1 ≤ d) (hdN : d ≤ N) (hrN : r ≤ N) :
    ttrssTotalOps n N d r ≤ 7 * N ^ 3 * d * n := by
  have h1N : 1 ≤ N := hd1.trans hdN
  have hsketch : N ^ 2 * d * n ≤ N ^ 3 * d * n := by
    have hpow : N ^ 2 ≤ N ^ 3 := by
      calc N ^ 2 = N ^ 2 * 1 := (Nat.mul_one _).symm
        _ ≤ N ^ 2 * N := Nat.mul_le_mul_left _ h1N
        _ = N ^ 3 := by ring
    exact Nat.mul_le_mul_right n (Nat.mul_le_mul_right d hpow)
  have hfit : (d + N ^ 2) * d ^ 2 * n ≤ 2 * N ^ 3 * d * n := by
    have hdd : d * d ≤ N ^ 2 := by
      calc d * d ≤ N * N := Nat.mul_le_mul hdN hdN
        _ = N ^ 2 := by ring
    have hdN2 : d ≤ N ^ 2 := by
      calc d ≤ N := hdN
        _ = N * 1 := (Nat.mul_one _).symm
        _ ≤ N * N := Nat.mul_le_mul_left N h1N
        _ = N ^ 2 := by ring
    have hbase : (d + N ^ 2) * d ≤ 2 * N ^ 3 := by
      calc (d + N ^ 2) * d ≤ (N ^ 2 + N ^ 2) * N := Nat.mul_le_mul (Nat.add_le_add_right hdN2 _) hdN
        _ = 2 * N ^ 3 := by ring
    calc (d + N ^ 2) * d ^ 2 * n = ((d + N ^ 2) * d) * d * n := by ring
      _ ≤ (2 * N ^ 3) * d * n := Nat.mul_le_mul_right n (Nat.mul_le_mul_right d hbase)
  have hsys : N ^ 2 * d * r * n ≤ N ^ 3 * d * n := by
    calc N ^ 2 * d * r * n = N ^ 2 * r * d * n := by ring
      _ ≤ N ^ 2 * N * d * n :=
        Nat.mul_le_mul_right n (Nat.mul_le_mul_right d (Nat.mul_le_mul_left _ hrN))
      _ = N ^ 3 * d * n := by ring
  have hsolv : N * r ^ 2 * (d + 1) * n ≤ 2 * N ^ 3 * d * n := by
    have hr2 : r ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left hrN 2
    have hd2 : d + 1 ≤ 2 * d := by omega
    calc N * r ^ 2 * (d + 1) * n ≤ N * N ^ 2 * (2 * d) * n :=
        Nat.mul_le_mul_right n (Nat.mul_le_mul (Nat.mul_le_mul_left N hr2) hd2)
      _ = 2 * N ^ 3 * d * n := by ring
  calc ttrssTotalOps n N d r
      = N ^ 2 * d * n + (d + N ^ 2) * d ^ 2 * n + N ^ 3 * d * n +
          N ^ 2 * d * r * n + N * r ^ 2 * (d + 1) * n := rfl
    _ ≤ N ^ 3 * d * n + 2 * N ^ 3 * d * n + N ^ 3 * d * n +
          N ^ 3 * d * n + 2 * N ^ 3 * d * n :=
        add_le_add (add_le_add (add_le_add (add_le_add hsketch hfit) le_rfl) hsys) hsolv
    _ = 7 * N ^ 3 * d * n := by ring

end AlgoComplexity

/-! ### 2. Cumulative Percentage SVD Rank Selection -/

section CumulativeSvdRank

private lemma sum_singularValues_eq_rank {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) {k : ℕ} (hk : A.rank ≤ k) :
    ∑ i ∈ Finset.range k, (A.toEuclideanLin).singularValues i =
      ∑ i ∈ Finset.range A.rank, (A.toEuclideanLin).singularValues i := by
  have hrank : Module.finrank ℝ (LinearMap.range A.toEuclideanLin) = A.rank :=
    (Matrix.rank_eq_finrank_range_toEuclideanLin A).symm
  symm
  refine Finset.sum_subset (Finset.range_mono hk) fun i _ hi ↦ ?_
  rw [Finset.mem_range, not_lt] at hi
  rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range, hrank]
  exact hi

/-- Existence of a prefix length `k` attaining cumulative singular-value threshold `c ≤ 1`. -/
lemma cumulativeSvd_exists {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) {c : ℝ} (hc : c ≤ 1) :
    ∃ k : ℕ, c * ∑ i ∈ Finset.range (Fintype.card n), (A.toEuclideanLin).singularValues i ≤
      ∑ i ∈ Finset.range k, (A.toEuclideanLin).singularValues i := by
  refine ⟨A.rank, ?_⟩
  have hle : A.rank ≤ Fintype.card n := A.rank_le_card_width
  rw [sum_singularValues_eq_rank A hle]
  have hnonneg : 0 ≤ ∑ i ∈ Finset.range A.rank, (A.toEuclideanLin).singularValues i :=
    Finset.sum_nonneg fun i _ ↦ (A.toEuclideanLin).singularValues_nonneg i
  nlinarith

/-- Cumulative-percentage SVD rank `tilde r` of a real matrix `A`: for `c ≤ 1`, the least `k` such
that `∑_{i < k} s_i ≥ c * ∑_{i < |n|} s_i`, where `s_i` are the singular values of
`A.toEuclideanLin`; for `1 < c`, totalized to `Fintype.card n`. -/
noncomputable def cumulativeSvdRank {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (c : ℝ) : ℕ :=
  @dite ℕ (c ≤ 1) (Classical.propDecidable _)
    (fun hc ↦ @Nat.find _ (Classical.decPred _) (cumulativeSvd_exists A hc))
    (fun _ ↦ Fintype.card n)

/-- Definitional expansion of `cumulativeSvdRank` for `c ≤ 1`. -/
theorem cumulativeSvdRank_def_of_le_one {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) {c : ℝ} (hc : c ≤ 1) :
    cumulativeSvdRank A c =
      @Nat.find _ (Classical.decPred _) (cumulativeSvd_exists A hc) := by
  rw [cumulativeSvdRank, dite_eq_left hc]

/-- For `1 < c`, `cumulativeSvdRank A c` evaluates to `Fintype.card n`. -/
@[simp, grind =] theorem cumulativeSvdRank_of_one_lt {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) {c : ℝ} (hc : 1 < c) :
    cumulativeSvdRank A c = Fintype.card n := by
  classical
  rw [cumulativeSvdRank, dite_eq_right (not_le.mpr hc)]

/-- Specification of `cumulativeSvdRank`: for `c ≤ 1`, the partial sum of the first
`cumulativeSvdRank A c` singular values is at least `c` times the total singular-value sum. -/
theorem cumulativeSvdRank_spec {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) {c : ℝ} (hc : c ≤ 1) :
    c * ∑ i ∈ Finset.range (Fintype.card n), (A.toEuclideanLin).singularValues i ≤
      ∑ i ∈ Finset.range (cumulativeSvdRank A c), (A.toEuclideanLin).singularValues i := by
  classical
  rw [cumulativeSvdRank, dite_eq_left hc]
  exact Nat.find_spec (cumulativeSvd_exists A hc)

/-- Minimality characterization of `cumulativeSvdRank` for `c ≤ 1`. -/
theorem cumulativeSvdRank_le_iff {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) {c : ℝ} (hc : c ≤ 1) {k : ℕ} :
    cumulativeSvdRank A c ≤ k ↔
      c * ∑ i ∈ Finset.range (Fintype.card n), (A.toEuclideanLin).singularValues i ≤
        ∑ i ∈ Finset.range k, (A.toEuclideanLin).singularValues i := by
  classical
  rw [cumulativeSvdRank, dite_eq_left hc]
  constructor
  · intro hle
    exact (Nat.find_spec (cumulativeSvd_exists A hc)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hle) fun i _ _ ↦
        (A.toEuclideanLin).singularValues_nonneg i)
  · intro hk
    exact Nat.find_min' (cumulativeSvd_exists A hc) hk

/-- For every threshold `c ≤ 1`, `cumulativeSvdRank A c` does not exceed `A.rank`. -/
theorem cumulativeSvdRank_le_rank {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) {c : ℝ} (hc : c ≤ 1) :
    cumulativeSvdRank A c ≤ A.rank := by
  rw [cumulativeSvdRank_le_iff A hc]
  rw [sum_singularValues_eq_rank A A.rank_le_card_width]
  have hnonneg : 0 ≤ ∑ i ∈ Finset.range A.rank, (A.toEuclideanLin).singularValues i :=
    Finset.sum_nonneg fun i _ ↦ (A.toEuclideanLin).singularValues_nonneg i
  nlinarith

/-- `cumulativeSvdRank A` is monotone in the cumulative percentage threshold on `(-∞, 1]`. -/
theorem cumulativeSvdRank_mono {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) {c₁ c₂ : ℝ} (h12 : c₁ ≤ c₂) (hc₂ : c₂ ≤ 1) :
    cumulativeSvdRank A c₁ ≤ cumulativeSvdRank A c₂ := by
  have hc₁ : c₁ ≤ 1 := h12.trans hc₂
  rw [cumulativeSvdRank_le_iff A hc₁]
  have hnonneg :
      0 ≤ ∑ i ∈ Finset.range (Fintype.card n), (A.toEuclideanLin).singularValues i :=
    Finset.sum_nonneg fun i _ ↦ (A.toEuclideanLin).singularValues_nonneg i
  have hmul :
      c₁ * ∑ i ∈ Finset.range (Fintype.card n), (A.toEuclideanLin).singularValues i ≤
        c₂ * ∑ i ∈ Finset.range (Fintype.card n), (A.toEuclideanLin).singularValues i :=
    mul_le_mul_of_nonneg_right h12 hnonneg
  exact hmul.trans (cumulativeSvdRank_spec A hc₂)

/-- At `c = 1`, the cumulative SVD rank recovers the exact matrix rank `A.rank`. -/
@[simp, grind =] theorem cumulativeSvdRank_one_eq_rank {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) :
    cumulativeSvdRank A 1 = A.rank := by
  apply le_antisymm (cumulativeSvdRank_le_rank A le_rfl)
  by_contra hlt
  push Not at hlt
  have hspec := cumulativeSvdRank_spec A le_rfl
  rw [one_mul] at hspec
  rw [sum_singularValues_eq_rank A A.rank_le_card_width] at hspec
  have hsplit :
      ∑ i ∈ Finset.range A.rank, (A.toEuclideanLin).singularValues i =
        (∑ i ∈ Finset.range (cumulativeSvdRank A 1), (A.toEuclideanLin).singularValues i) +
          ∑ i ∈ Finset.Ico (cumulativeSvdRank A 1) A.rank,
            (A.toEuclideanLin).singularValues i := by
    rw [← Finset.sum_range_add_sum_Ico _ hlt.le]
  have hmem : cumulativeSvdRank A 1 ∈ Finset.Ico (cumulativeSvdRank A 1) A.rank :=
    Finset.mem_Ico.mpr ⟨le_rfl, hlt⟩
  have hpos_val : 0 < (A.toEuclideanLin).singularValues (cumulativeSvdRank A 1) := by
    rw [LinearMap.singularValues_pos_iff_lt_finrank_range,
      ← Matrix.rank_eq_finrank_range_toEuclideanLin]
    exact hlt
  have hpos_tail :
      0 < ∑ i ∈ Finset.Ico (cumulativeSvdRank A 1) A.rank,
        (A.toEuclideanLin).singularValues i :=
    lt_of_lt_of_le hpos_val
      (Finset.single_le_sum (fun i _ ↦ (A.toEuclideanLin).singularValues_nonneg i) hmem)
  linarith

/-- Trimmed bond rank `min (cumulativeSvdRank A c) r` bounded above by the maximum allowed rank `r`.
-/
noncomputable def trimmedRank {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (c : ℝ) (r : ℕ) : ℕ :=
  min (cumulativeSvdRank A c) r

/-- Definitional expansion of `trimmedRank`. -/
theorem trimmedRank_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (c : ℝ) (r : ℕ) :
    trimmedRank A c r = min (cumulativeSvdRank A c) r := rfl

/-- Evaluation of `trimmedRank`. -/
@[simp, grind =] theorem trimmedRank_apply {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (c : ℝ) (r : ℕ) :
    trimmedRank A c r = min (cumulativeSvdRank A c) r := rfl

/-- The trimmed rank never exceeds the upper rank cap `r`. -/
theorem trimmedRank_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (c : ℝ) (r : ℕ) :
    trimmedRank A c r ≤ r :=
  min_le_right _ _

end CumulativeSvdRank

/-! ### 3. Relative Error and Tensor Fidelity -/

section Metrics

variable {α : Type*} [Fintype α]

/-- Stabilized `ℓ²` relative error `‖f - g‖₂ / (‖f‖₂ + ε)` between vectors `f, g : α → ℝ`. -/
noncomputable def relativeError (f g : α → ℝ) (ε : ℝ) : ℝ :=
  ‖WithLp.toLp 2 (f - g)‖ / (‖WithLp.toLp 2 f‖ + ε)

/-- Definitional expansion of `relativeError`. -/
theorem relativeError_def (f g : α → ℝ) (ε : ℝ) :
    relativeError f g ε = ‖WithLp.toLp 2 (f - g)‖ / (‖WithLp.toLp 2 f‖ + ε) := rfl

/-- Evaluation of `relativeError`. -/
@[simp, grind =] theorem relativeError_apply (f g : α → ℝ) (ε : ℝ) :
    relativeError f g ε = ‖WithLp.toLp 2 (f - g)‖ / (‖WithLp.toLp 2 f‖ + ε) := rfl

/-- For `0 ≤ ε`, the stabilized relative error is nonnegative. -/
theorem relativeError_nonneg (f g : α → ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    0 ≤ relativeError f g ε := by
  rw [relativeError_def]
  exact div_nonneg (norm_nonneg _) (add_nonneg (norm_nonneg _) hε)

/-- For `0 < ε`, the stabilized relative error vanishes if and only if `f = g`. -/
@[grind =] theorem relativeError_eq_zero_iff (f g : α → ℝ) {ε : ℝ} (hε : 0 < ε) :
    relativeError f g ε = 0 ↔ f = g := by
  have hden : 0 < ‖WithLp.toLp 2 f‖ + ε := add_pos_of_nonneg_of_pos (norm_nonneg _) hε
  rw [relativeError_def, div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · rw [norm_eq_zero] at h
      have hsub : f - g = 0 := congr_arg WithLp.ofLp h
      exact sub_eq_zero.mp hsub
    · linarith
  · rintro rfl
    left
    simp

/-- Normalized inner-product fidelity `⟪f, g⟫ / (‖f‖₂ * ‖g‖₂)` between finite real tensors
`f, g : α → ℝ`. -/
noncomputable def tensorFidelity (f g : α → ℝ) : ℝ :=
  ⟪WithLp.toLp 2 f, WithLp.toLp 2 g⟫ / (‖WithLp.toLp 2 f‖ * ‖WithLp.toLp 2 g‖)

/-- Definitional expansion of `tensorFidelity`. -/
theorem tensorFidelity_def (f g : α → ℝ) :
    tensorFidelity f g =
      ⟪WithLp.toLp 2 f, WithLp.toLp 2 g⟫ / (‖WithLp.toLp 2 f‖ * ‖WithLp.toLp 2 g‖) := rfl

/-- Evaluation of `tensorFidelity`. -/
@[simp, grind =] theorem tensorFidelity_apply (f g : α → ℝ) :
    tensorFidelity f g =
      ⟪WithLp.toLp 2 f, WithLp.toLp 2 g⟫ / (‖WithLp.toLp 2 f‖ * ‖WithLp.toLp 2 g‖) := rfl

/-- By Cauchy–Schwarz, `|tensorFidelity f g| ≤ 1` for all `f, g : α → ℝ`. -/
theorem abs_tensorFidelity_le_one (f g : α → ℝ) :
    |tensorFidelity f g| ≤ 1 := by
  rw [tensorFidelity_def, abs_div,
    abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact div_le_one_of_le₀ (abs_real_inner_le_norm (WithLp.toLp 2 f) (WithLp.toLp 2 g))
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))

/-- Fidelity is symmetric in its two arguments. -/
theorem tensorFidelity_comm (f g : α → ℝ) :
    tensorFidelity f g = tensorFidelity g f := by
  rw [tensorFidelity_def, tensorFidelity_def, real_inner_comm, mul_comm]

/-- Any nonzero tensor has self-fidelity equal to `1`. -/
theorem tensorFidelity_self {f : α → ℝ} (hf : f ≠ 0) :
    tensorFidelity f f = 1 := by
  have hnorm : ‖WithLp.toLp 2 f‖ ≠ 0 := by
    intro h0
    rw [norm_eq_zero] at h0
    exact hf (congr_arg WithLp.ofLp h0)
  rw [tensorFidelity_def, real_inner_self_eq_norm_mul_norm, div_self (mul_ne_zero hnorm hnorm)]

/-- Two nonzero tensors have fidelity `1` if and only if one is a positive scalar multiple of the
other. -/
theorem tensorFidelity_eq_one_iff {f g : α → ℝ} (hf : f ≠ 0) (hg : g ≠ 0) :
    tensorFidelity f g = 1 ↔ ∃ c : ℝ, 0 < c ∧ g = c • f := by
  have hnf_pos : 0 < ‖WithLp.toLp 2 f‖ := by
    refine norm_pos_iff.mpr fun h0 ↦ hf (congr_arg WithLp.ofLp h0)
  have hng_pos : 0 < ‖WithLp.toLp 2 g‖ := by
    refine norm_pos_iff.mpr fun h0 ↦ hg (congr_arg WithLp.ofLp h0)
  have hden_ne : ‖WithLp.toLp 2 f‖ * ‖WithLp.toLp 2 g‖ ≠ 0 :=
    (mul_pos hnf_pos hng_pos).ne'
  rw [tensorFidelity_def, div_eq_one_iff_eq hden_ne]
  constructor
  · intro hinner
    refine ⟨‖WithLp.toLp 2 g‖ / ‖WithLp.toLp 2 f‖, div_pos hng_pos hnf_pos, ?_⟩
    set c := ‖WithLp.toLp 2 g‖ / ‖WithLp.toLp 2 f‖
    have hnorm_sq :
        ‖WithLp.toLp 2 g - c • WithLp.toLp 2 f‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, real_inner_smul_right,
        real_inner_comm (WithLp.toLp 2 f) (WithLp.toLp 2 g), hinner,
        norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hng_pos hnf_pos)]
      have hc : c * ‖WithLp.toLp 2 f‖ = ‖WithLp.toLp 2 g‖ :=
        div_mul_cancel₀ _ hnf_pos.ne'
      calc ‖WithLp.toLp 2 g‖ ^ 2 - 2 * (c * (‖WithLp.toLp 2 f‖ * ‖WithLp.toLp 2 g‖)) +
            (c * ‖WithLp.toLp 2 f‖) ^ 2
          = ‖WithLp.toLp 2 g‖ ^ 2 - 2 * ((c * ‖WithLp.toLp 2 f‖) * ‖WithLp.toLp 2 g‖) +
            (c * ‖WithLp.toLp 2 f‖) ^ 2 := by ring
        _ = ‖WithLp.toLp 2 g‖ ^ 2 - 2 * (‖WithLp.toLp 2 g‖ * ‖WithLp.toLp 2 g‖) +
            ‖WithLp.toLp 2 g‖ ^ 2 := by rw [hc]
        _ = 0 := by ring
    have hzero : WithLp.toLp 2 g - c • WithLp.toLp 2 f = 0 := by
      rw [← norm_eq_zero]
      exact sq_eq_zero_iff.mp hnorm_sq
    have hEqLp : WithLp.toLp 2 g = WithLp.toLp 2 (c • f) := sub_eq_zero.mp hzero
    exact congr_arg WithLp.ofLp hEqLp
  · rintro ⟨c, hc, rfl⟩
    have hlp : WithLp.toLp 2 (c • f) = c • WithLp.toLp 2 f := rfl
    rw [hlp, real_inner_smul_right, real_inner_self_eq_norm_mul_norm, norm_smul,
      Real.norm_eq_abs, abs_of_pos hc]
    ring

/-- If `f ≠ 0`, `‖f‖₂ = ‖g‖₂`, and `tensorFidelity f g = 1`, then `f = g`. -/
theorem eq_of_tensorFidelity_eq_one_of_norm_eq {f g : α → ℝ} (hf : f ≠ 0)
    (hnorm : ‖WithLp.toLp 2 f‖ = ‖WithLp.toLp 2 g‖) (hfid : tensorFidelity f g = 1) :
    f = g := by
  have hnf_pos : 0 < ‖WithLp.toLp 2 f‖ :=
    norm_pos_iff.mpr fun h0 ↦ hf (congr_arg WithLp.ofLp h0)
  have hg : g ≠ 0 := by
    intro h0
    subst h0
    simp only [WithLp.toLp_zero, norm_zero] at hnorm
    linarith
  obtain ⟨c, hc, rfl⟩ := (tensorFidelity_eq_one_iff hf hg).mp hfid
  have hlp : WithLp.toLp 2 (c • f) = c • WithLp.toLp 2 f := rfl
  rw [hlp, norm_smul, Real.norm_eq_abs, abs_of_pos hc] at hnorm
  have hc1 : c = 1 := by
    have : 1 * ‖WithLp.toLp 2 f‖ = c * ‖WithLp.toLp 2 f‖ := by simpa using hnorm
    exact (mul_right_cancel₀ hnf_pos.ne' this).symm
  simp [hc1]

end Metrics

/-! ### 4. Slater Functions and Binary Quantization -/

section Slater

/-- The Slater function `f(z) = exp(-‖z‖₂) / ‖z‖₂` on `EuclideanSpace ℝ (Fin m)`. -/
noncomputable def slaterFun {m : ℕ} (z : EuclideanSpace ℝ (Fin m)) : ℝ :=
  Real.exp (-‖z‖) / ‖z‖

/-- Definitional expansion of `slaterFun`. -/
theorem slaterFun_def {m : ℕ} (z : EuclideanSpace ℝ (Fin m)) :
    slaterFun z = Real.exp (-‖z‖) / ‖z‖ := rfl

/-- Evaluation of `slaterFun`. -/
@[simp, grind =] theorem slaterFun_apply {m : ℕ} (z : EuclideanSpace ℝ (Fin m)) :
    slaterFun z = Real.exp (-‖z‖) / ‖z‖ := rfl

/-- On any nonzero point `z`, the Slater function `slaterFun z` is strictly positive. -/
theorem slaterFun_pos {m : ℕ} {z : EuclideanSpace ℝ (Fin m)} (hz : z ≠ 0) :
    0 < slaterFun z :=
  div_pos (Real.exp_pos _) (norm_pos_iff.mpr hz)

/-- The Slater function is radially decreasing: if `0 < ‖z₁‖ ≤ ‖z₂‖`, then
`slaterFun z₂ ≤ slaterFun z₁`. -/
theorem slaterFun_antitone_norm {m : ℕ} {z₁ z₂ : EuclideanSpace ℝ (Fin m)}
    (hpos : 0 < ‖z₁‖) (hle : ‖z₁‖ ≤ ‖z₂‖) :
    slaterFun z₂ ≤ slaterFun z₁ := by
  rw [slaterFun_def, slaterFun_def]
  have hpos₂ : 0 < ‖z₂‖ := lt_of_lt_of_le hpos hle
  have hexp : Real.exp (-‖z₂‖) ≤ Real.exp (-‖z₁‖) := Real.exp_le_exp.mpr (neg_le_neg hle)
  have hinv : ‖z₂‖⁻¹ ≤ ‖z₁‖⁻¹ := (inv_le_inv₀ hpos₂ hpos).mpr hle
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul hexp hinv (inv_nonneg.mpr hpos₂.le) (Real.exp_nonneg _)

/-- Literal positive-exponent binary quantization formula `L * ∑_{j=0}^{l-1} x_j * 2^{j+1}` using
positive powers of `2`. -/
def slaterGridPaper (L : ℝ) (l : ℕ) (x : Fin l → Fin 2) : ℝ :=
  L * ∑ j : Fin l, (x j : ℝ) * (2 : ℝ) ^ (j.1 + 1)

/-- Definitional expansion of `slaterGridPaper`. -/
theorem slaterGridPaper_def (L : ℝ) (l : ℕ) (x : Fin l → Fin 2) :
    slaterGridPaper L l x = L * ∑ j : Fin l, (x j : ℝ) * (2 : ℝ) ^ (j.1 + 1) := rfl

/-- Evaluation of `slaterGridPaper`. -/
@[simp, grind =] theorem slaterGridPaper_apply (L : ℝ) (l : ℕ) (x : Fin l → Fin 2) :
    slaterGridPaper L l x = L * ∑ j : Fin l, (x j : ℝ) * (2 : ℝ) ^ (j.1 + 1) := rfl

/-- For any `L > 0` and any bit string `x : Fin l → Fin 2` having at least one bit equal to `1`,
`slaterGridPaper L l x` satisfies `2 * L ≤ slaterGridPaper L l x` and
`L < slaterGridPaper L l x`. -/
theorem erratum3_slater_quantization_exceeds_domain {L : ℝ} (hL : 0 < L) {l : ℕ}
    (x : Fin l → Fin 2) (hx : ∃ j : Fin l, x j = 1) :
    2 * L ≤ slaterGridPaper L l x ∧ L < slaterGridPaper L l x := by
  obtain ⟨j₀, hj₀⟩ := hx
  have hterm : (2 : ℝ) ≤ (x j₀ : ℝ) * (2 : ℝ) ^ (j₀.1 + 1) := by
    rw [hj₀]
    simp only [Fin.val_one, Nat.cast_one, one_mul, pow_succ]
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ j₀.1 := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    linarith
  have hsum : (2 : ℝ) ≤ ∑ j : Fin l, (x j : ℝ) * (2 : ℝ) ^ (j.1 + 1) :=
    hterm.trans (Finset.single_le_sum (f := fun j : Fin l ↦ (x j : ℝ) * (2 : ℝ) ^ (j.1 + 1))
      (fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (by positivity)) (Finset.mem_univ j₀))
  have h2L : 2 * L ≤ slaterGridPaper L l x := by
    rw [slaterGridPaper_def]
    nlinarith
  exact ⟨h2L, by linarith⟩

/-- At `L = 10` and `l = 20`, the single-bit string `(1, 0, …, 0)` evaluates under
`slaterGridPaper` to `20 > 10`. -/
theorem erratum3_slater_quantization_paper_params :
    slaterGridPaper 10 20 (fun j ↦ if j.1 = 0 then 1 else 0) = 20 := by
  rw [slaterGridPaper_def]
  have hsum :
      ∑ j : Fin 20, ((if j.1 = 0 then (1 : Fin 2) else 0 : Fin 2) : ℝ) * (2 : ℝ) ^ (j.1 + 1) =
        2 := by
    rw [Finset.sum_eq_single (0 : Fin 20)]
    · norm_num
    · intro j _ hj0
      have hjne : j.1 ≠ 0 := fun h ↦ hj0 (Fin.ext h)
      simp [hjne]
    · intro h
      exact (h (Finset.mem_univ 0)).elim
  rw [hsum]
  norm_num

/-- Repaired dyadic binary quantization `L * ∑_{j=0}^{l-1} x_j * 2^{-(j+1)}` mapping `{0, 1}^l`
injectively into `[0, L)`. -/
noncomputable def slaterGrid (L : ℝ) (l : ℕ) (x : Fin l → Fin 2) : ℝ :=
  L * ∑ j : Fin l, (x j : ℝ) * (2 : ℝ) ^ (-(j.1 + 1 : ℤ))

/-- Definitional expansion of `slaterGrid`. -/
theorem slaterGrid_def (L : ℝ) (l : ℕ) (x : Fin l → Fin 2) :
    slaterGrid L l x = L * ∑ j : Fin l, (x j : ℝ) * (2 : ℝ) ^ (-(j.1 + 1 : ℤ)) := rfl

/-- Evaluation of `slaterGrid`. -/
@[simp, grind =] theorem slaterGrid_apply (L : ℝ) (l : ℕ) (x : Fin l → Fin 2) :
    slaterGrid L l x = L * ∑ j : Fin l, (x j : ℝ) * (2 : ℝ) ^ (-(j.1 + 1 : ℤ)) := rfl

/-- For `0 ≤ L`, every quantized grid point `slaterGrid L l x` is nonnegative. -/
theorem slaterGrid_nonneg {L : ℝ} (hL : 0 ≤ L) (l : ℕ) (x : Fin l → Fin 2) :
    0 ≤ slaterGrid L l x := by
  rw [slaterGrid_def]
  exact mul_nonneg hL (Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (by positivity))

private lemma sum_inv_two_pow_succ (l : ℕ) :
    ∑ j : Fin l, (2 : ℝ) ^ (-(j.1 + 1 : ℤ)) = 1 - (2 : ℝ)⁻¹ ^ l := by
  have hcast :
      ∑ j : Fin l, (2 : ℝ) ^ (-(j.1 + 1 : ℤ)) =
        (2 : ℝ)⁻¹ * ∑ j ∈ Finset.range l, ((2 : ℝ)⁻¹) ^ j := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ (2 : ℝ) ^ (-(k + 1 : ℤ))), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [zpow_neg, show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_natCast,
      inv_pow, pow_succ', mul_inv]
  rw [hcast, geom_sum_eq (by norm_num : (2 : ℝ)⁻¹ ≠ 1)]
  ring

/-- For `0 ≤ L`, the repaired binary quantization satisfies
`slaterGrid L l x ≤ L * (1 - 2⁻¹ ^ l)`. -/
theorem slaterGrid_le {L : ℝ} (hL : 0 ≤ L) (l : ℕ) (x : Fin l → Fin 2) :
    slaterGrid L l x ≤ L * (1 - (2 : ℝ)⁻¹ ^ l) := by
  rw [slaterGrid_def, ← sum_inv_two_pow_succ l]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) hL
  have hxj : (x j : ℝ) ≤ 1 := by
    have hlt : (x j).1 < 2 := (x j).2
    have hle : (x j).1 ≤ 1 := by omega
    exact_mod_cast hle
  calc (x j : ℝ) * (2 : ℝ) ^ (-(j.1 + 1 : ℤ))
      ≤ 1 * (2 : ℝ) ^ (-(j.1 + 1 : ℤ)) := mul_le_mul_of_nonneg_right hxj (by positivity)
    _ = (2 : ℝ) ^ (-(j.1 + 1 : ℤ)) := one_mul _

/-- For `0 < L`, every quantized grid point `slaterGrid L l x` lies strictly below `L`. -/
theorem slaterGrid_lt {L : ℝ} (hL : 0 < L) (l : ℕ) (x : Fin l → Fin 2) :
    slaterGrid L l x < L := by
  have hle := slaterGrid_le hL.le l x
  have hpow : (0 : ℝ) < (2 : ℝ)⁻¹ ^ l := by positivity
  nlinarith

private lemma slaterGrid_scaled_eq_nat (l : ℕ) (x : Fin l → Fin 2) :
    (2 : ℝ) ^ l * ∑ j : Fin l, (x j : ℝ) * (2 : ℝ) ^ (-(j.1 + 1 : ℤ)) =
      ((∑ j : Fin l, (x j).1 * 2 ^ (l - 1 - j.1) : ℕ) : ℝ) := by
  rw [Finset.mul_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : j.1 + 1 ≤ l := j.2
  have hexp : (2 : ℝ) ^ l * (2 : ℝ) ^ (-(j.1 + 1 : ℤ)) = (2 : ℝ) ^ (l - 1 - j.1) := by
    rw [← zpow_natCast (2 : ℝ) l, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      ← zpow_natCast (2 : ℝ) (l - 1 - j.1)]
    congr 1
    omega
  calc (2 : ℝ) ^ l * ((x j : ℝ) * (2 : ℝ) ^ (-(j.1 + 1 : ℤ)))
      = (x j : ℝ) * ((2 : ℝ) ^ l * (2 : ℝ) ^ (-(j.1 + 1 : ℤ))) := by ring
    _ = (x j : ℝ) * (2 : ℝ) ^ (l - 1 - j.1) := by rw [hexp]
    _ = ((x j).1 * 2 ^ (l - 1 - j.1) : ℕ) := by push_cast; rfl

private lemma sum_fin_two_pow_lt {l : ℕ} (x : Fin l → Fin 2) (k : ℕ) (hk : k ≤ l) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin l ↦ l - k ≤ j.1), (x j).1 * 2 ^ (l - 1 - j.1) <
      2 ^ k := by
  induction k with
  | zero =>
    have hempty : Finset.univ.filter (fun j : Fin l ↦ l - 0 ≤ j.1) = ∅ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.sub_zero,
        Finset.notMem_empty, iff_false, not_le]
      exact j.2
    rw [hempty, Finset.sum_empty]
    norm_num
  | succ k ih =>
    have hlt : l - (k + 1) < l := by omega
    let j₀ : Fin l := ⟨l - (k + 1), hlt⟩
    have hsplit :
        Finset.univ.filter (fun j : Fin l ↦ l - (k + 1) ≤ j.1) =
          insert j₀ (Finset.univ.filter (fun j : Fin l ↦ l - k ≤ j.1)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, j₀]
      omega
    have hnotmem : j₀ ∉ Finset.univ.filter (fun j : Fin l ↦ l - k ≤ j.1) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, j₀]
      omega
    rw [hsplit, Finset.sum_insert hnotmem]
    have htail := ih (Nat.le_of_succ_le hk)
    have hxj : (x j₀).1 ≤ 1 := by have := (x j₀).2; omega
    have hexp : l - 1 - j₀.1 = k := by simp only [j₀]; omega
    rw [hexp]
    have hmul : (x j₀).1 * 2 ^ k ≤ 2 ^ k := by simpa using Nat.mul_le_mul_right (2 ^ k) hxj
    have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    omega

/-- For `0 < L`, the repaired dyadic grid `slaterGrid L l` is injective on `{0, 1}^l`. -/
theorem slaterGrid_injective {L : ℝ} (hL : 0 < L) (l : ℕ) :
    Function.Injective (slaterGrid L l) := by
  intro x y hxy
  rw [slaterGrid_def, slaterGrid_def] at hxy
  have hsumR :
      ∑ j : Fin l, (x j : ℝ) * (2 : ℝ) ^ (-(j.1 + 1 : ℤ)) =
        ∑ j : Fin l, (y j : ℝ) * (2 : ℝ) ^ (-(j.1 + 1 : ℤ)) :=
    mul_left_cancel₀ hL.ne' hxy
  have hscaled :
      (2 : ℝ) ^ l * ∑ j : Fin l, (x j : ℝ) * (2 : ℝ) ^ (-(j.1 + 1 : ℤ)) =
        (2 : ℝ) ^ l * ∑ j : Fin l, (y j : ℝ) * (2 : ℝ) ^ (-(j.1 + 1 : ℤ)) :=
    congr_arg ((2 : ℝ) ^ l * ·) hsumR
  rw [slaterGrid_scaled_eq_nat l x, slaterGrid_scaled_eq_nat l y] at hscaled
  have hnat :
      ∑ j : Fin l, (x j).1 * 2 ^ (l - 1 - j.1) =
        ∑ j : Fin l, (y j).1 * 2 ^ (l - 1 - j.1) := by
    exact_mod_cast hscaled
  by_contra hne
  have hex : ∃ k : ℕ, ∃ hk : k < l, x ⟨k, hk⟩ ≠ y ⟨k, hk⟩ := by
    by_contra hall
    push Not at hall
    exact hne (funext fun j ↦ hall j.1 j.2)
  classical
  let k₀ := Nat.find hex
  have hk₀_spec : ∃ hk : k₀ < l, x ⟨k₀, hk⟩ ≠ y ⟨k₀, hk⟩ := Nat.find_spec hex
  obtain ⟨hk₀_lt, hk₀_ne⟩ := hk₀_spec
  have hprefix : ∀ j : Fin l, j.1 < k₀ → x j = y j := fun j hj ↦ by
    by_contra hneq
    exact Nat.find_min hex hj ⟨j.2, hneq⟩
  have hpart : ∀ z : Fin l → Fin 2,
      ∑ j : Fin l, (z j).1 * 2 ^ (l - 1 - j.1) =
        (∑ j ∈ Finset.univ.filter (fun j : Fin l ↦ j.1 < k₀),
            (z j).1 * 2 ^ (l - 1 - j.1)) +
          (z ⟨k₀, hk₀_lt⟩).1 * 2 ^ (l - 1 - k₀) +
          ∑ j ∈ Finset.univ.filter (fun j : Fin l ↦ l - (l - 1 - k₀) ≤ j.1),
            (z j).1 * 2 ^ (l - 1 - j.1) := by
    intro z
    have hdisj1 :
        Disjoint (Finset.univ.filter (fun j : Fin l ↦ j.1 < k₀))
          (insert ⟨k₀, hk₀_lt⟩
            (Finset.univ.filter (fun j : Fin l ↦ l - (l - 1 - k₀) ≤ j.1))) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff] at hj1 hj2
      omega
    have hnotmem :
        (⟨k₀, hk₀_lt⟩ : Fin l) ∉
          Finset.univ.filter (fun j : Fin l ↦ l - (l - 1 - k₀) ≤ j.1) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hunion :
        Finset.univ =
          Finset.univ.filter (fun j : Fin l ↦ j.1 < k₀) ∪
            insert ⟨k₀, hk₀_lt⟩
              (Finset.univ.filter (fun j : Fin l ↦ l - (l - 1 - k₀) ≤ j.1)) := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
        Finset.mem_insert, Fin.ext_iff, true_iff]
      omega
    conv_lhs => rw [hunion]
    rw [Finset.sum_union hdisj1, Finset.sum_insert hnotmem, add_assoc]
  rw [hpart x, hpart y] at hnat
  have hpre_eq :
      ∑ j ∈ Finset.univ.filter (fun j : Fin l ↦ j.1 < k₀), (x j).1 * 2 ^ (l - 1 - j.1) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin l ↦ j.1 < k₀), (y j).1 * 2 ^ (l - 1 - j.1) :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [hprefix j (Finset.mem_filter.mp hj).2]
  rw [hpre_eq] at hnat
  have htail_x := sum_fin_two_pow_lt x (l - 1 - k₀) (by omega)
  have htail_y := sum_fin_two_pow_lt y (l - 1 - k₀) (by omega)
  have hval_ne : (x ⟨k₀, hk₀_lt⟩).1 ≠ (y ⟨k₀, hk₀_lt⟩).1 := fun h ↦ hk₀_ne (Fin.ext h)
  have hx2 : (x ⟨k₀, hk₀_lt⟩).1 < 2 := (x ⟨k₀, hk₀_lt⟩).2
  have hy2 : (y ⟨k₀, hk₀_lt⟩).1 < 2 := (y ⟨k₀, hk₀_lt⟩).2
  set p := 2 ^ (l - 1 - k₀)
  set tx := ∑ j ∈ Finset.univ.filter (fun j : Fin l ↦ l - (l - 1 - k₀) ≤ j.1),
    (x j).1 * 2 ^ (l - 1 - j.1)
  set ty := ∑ j ∈ Finset.univ.filter (fun j : Fin l ↦ l - (l - 1 - k₀) ≤ j.1),
    (y j).1 * 2 ^ (l - 1 - j.1)
  rcases Nat.lt_trichotomy (x ⟨k₀, hk₀_lt⟩).1 (y ⟨k₀, hk₀_lt⟩).1 with hlt | heq | hgt
  · have hx0 : (x ⟨k₀, hk₀_lt⟩).1 = 0 := by omega
    have hy1 : (y ⟨k₀, hk₀_lt⟩).1 = 1 := by omega
    rw [hx0, hy1, zero_mul, one_mul] at hnat
    omega
  · exact (hval_ne heq).elim
  · have hx1 : (x ⟨k₀, hk₀_lt⟩).1 = 1 := by omega
    have hy0 : (y ⟨k₀, hk₀_lt⟩).1 = 0 := by omega
    rw [hx1, hy0, zero_mul, one_mul] at hnat
    omega

end Slater

/-! ### 5. Softmax, Polynomial Embedding, and Classification Accuracy -/

section ClassificationAndEmbedding

/-- Univariate monomial feature map `φ_i(x) = x ^ i` for `i : Fin d`. -/
def polyEmbedding (d : ℕ) (i : Fin d) (x : ℝ) : ℝ :=
  x ^ i.1

/-- Definitional expansion of `polyEmbedding`. -/
theorem polyEmbedding_def (d : ℕ) (i : Fin d) (x : ℝ) :
    polyEmbedding d i x = x ^ i.1 := rfl

/-- Evaluation of `polyEmbedding`. -/
@[simp, grind =] theorem polyEmbedding_apply (d : ℕ) (i : Fin d) (x : ℝ) :
    polyEmbedding d i x = x ^ i.1 := rfl

/-- Every functional tensor train with polynomial embedding `polyEmbedding d` (`0 < d`) represents a
multivariate polynomial `P ∈ ℝ[x_0, …, x_{n-1}]` whose individual degree in every variable is
strictly less than `d`. -/
theorem fttEval_polyEmbedding_eq_mvPolynomial_eval {n d : ℕ} {r : Fin (n + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last n))] (hd : 0 < d)
    (H : TTDecomposition n (fun _ ↦ d) r ℝ) :
    ∃ P : MvPolynomial (Fin n) ℝ,
      (∀ x : Fin n → ℝ, fttEval (fun _ ↦ polyEmbedding d) H x = MvPolynomial.eval x P) ∧
      ∀ k : Fin n, P.degreeOf k < d := by
  refine ⟨∑ i : Fin n → Fin d,
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun k ↦ (i k).1) (H.eval i),
    ?_, ?_⟩
  · intro x
    rw [fttEval_eq_sum_eval_mul_prod, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [MvPolynomial.eval_monomial]
    congr 1
    rw [Finsupp.prod_fintype _ _ (fun k ↦ pow_zero (x k))]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    simp
  · intro k
    rw [MvPolynomial.degreeOf_lt_iff hd]
    intro m hm
    obtain ⟨i, _, hmi⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
    have hmeq : m = Finsupp.equivFunOnFinite.symm (fun p ↦ (i p).1) :=
      Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hmi)
    rw [hmeq]
    simp [(i k).2]

/-- Empirical test classification accuracy `(1 / M) * |{i : pred i = truth i}|` on `M` labeled test
samples. -/
noncomputable def classificationAcc {M : ℕ} {Y : Type*} [DecidableEq Y]
    (pred truth : Fin M → Y) : ℝ :=
  ((Finset.univ.filter fun i : Fin M ↦ pred i = truth i).card : ℝ) / (M : ℝ)

/-- Definitional expansion of `classificationAcc`. -/
theorem classificationAcc_def {M : ℕ} {Y : Type*} [DecidableEq Y] (pred truth : Fin M → Y) :
    classificationAcc pred truth =
      ((Finset.univ.filter fun i : Fin M ↦ pred i = truth i).card : ℝ) / (M : ℝ) := rfl

/-- Evaluation of `classificationAcc`. -/
@[simp, grind =] theorem classificationAcc_apply {M : ℕ} {Y : Type*} [DecidableEq Y]
    (pred truth : Fin M → Y) :
    classificationAcc pred truth =
      ((Finset.univ.filter fun i : Fin M ↦ pred i = truth i).card : ℝ) / (M : ℝ) := rfl

/-- Classification accuracy is nonnegative. -/
theorem classificationAcc_nonneg {M : ℕ} {Y : Type*} [DecidableEq Y]
    (pred truth : Fin M → Y) :
    0 ≤ classificationAcc pred truth := by
  rw [classificationAcc_def]
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- For `0 < M`, classification accuracy is at most `1`. -/
theorem classificationAcc_le_one {M : ℕ} {Y : Type*} [DecidableEq Y] (hM : 0 < M)
    (pred truth : Fin M → Y) :
    classificationAcc pred truth ≤ 1 := by
  rw [classificationAcc_def, div_le_one (Nat.cast_pos.mpr hM)]
  have hle : (Finset.univ.filter fun i : Fin M ↦ pred i = truth i).card ≤ M := by
    calc (Finset.univ.filter fun i : Fin M ↦ pred i = truth i).card
        ≤ (Finset.univ : Finset (Fin M)).card := Finset.card_filter_le _ _
      _ = M := by simp
  exact_mod_cast hle

/-- Born-rule amplitude `√p` associated with a scalar probability or density value `p`. -/
noncomputable def bornAmplitude (p : ℝ) : ℝ := Real.sqrt p

/-- Definitional expansion of `bornAmplitude`. -/
theorem bornAmplitude_def (p : ℝ) : bornAmplitude p = Real.sqrt p := rfl

/-- Evaluation of `bornAmplitude`. -/
@[simp, grind =] theorem bornAmplitude_apply (p : ℝ) : bornAmplitude p = Real.sqrt p := rfl

/-- Every Born-rule amplitude is nonnegative. -/
theorem bornAmplitude_nonneg (p : ℝ) : 0 ≤ bornAmplitude p := Real.sqrt_nonneg p

/-- Squaring the Born-rule amplitude of a nonnegative probability `p` recovers `p`. -/
theorem sq_bornAmplitude {p : ℝ} (hp : 0 ≤ p) : bornAmplitude p ^ 2 = p := Real.sq_sqrt hp

/-- Squared Born-rule amplitudes of the softmax distribution `(Finset.univ : Finset ι).softmax z`
sum to `1`. -/
theorem sum_sq_bornAmplitude_softmax {ι : Type*} [Fintype ι] [Nonempty ι] (z : ι → ℝ) :
    ∑ y : ι, bornAmplitude ((Finset.univ : Finset ι).softmax z y) ^ 2 = 1 := by
  simp_rw [sq_bornAmplitude (Finset.softmax_pos Finset.univ_nonempty z _).le]
  exact Finset.sum_softmax Finset.univ_nonempty z

/-- Hard-label classification indicator returning `1` when `1 / 2 ≤ p x y` and `0` otherwise. -/
noncomputable def hardLabelIndicator {X Y : Type*} (p : X → Y → ℝ) (x : X) (y : Y) : ℝ :=
  if 1 / 2 ≤ p x y then 1 else 0

/-- Definitional expansion of `hardLabelIndicator`. -/
theorem hardLabelIndicator_def {X Y : Type*} (p : X → Y → ℝ) (x : X) (y : Y) :
    hardLabelIndicator p x y = if 1 / 2 ≤ p x y then 1 else 0 := rfl

/-- Evaluation of `hardLabelIndicator`. -/
@[simp, grind =] theorem hardLabelIndicator_apply {X Y : Type*} (p : X → Y → ℝ) (x : X) (y : Y) :
    hardLabelIndicator p x y = if 1 / 2 ≤ p x y then 1 else 0 := rfl

/-- Every hard-label indicator value equals `0` or `1`. -/
theorem hardLabelIndicator_eq_zero_or_one {X Y : Type*} (p : X → Y → ℝ) (x : X) (y : Y) :
    hardLabelIndicator p x y = 0 ∨ hardLabelIndicator p x y = 1 := by
  rw [hardLabelIndicator_def]; split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- If binary class probabilities at `x` sum to `1`, at least one class has hard-label indicator
equal to `1`. -/
theorem exists_hardLabelIndicator_eq_one_of_sum_eq_one {X : Type*} {p : X → Fin 2 → ℝ} {x : X}
    (hsum : p x 0 + p x 1 = 1) : ∃ y : Fin 2, hardLabelIndicator p x y = 1 := by
  by_cases h0 : 1 / 2 ≤ p x 0
  · exact ⟨0, by rw [hardLabelIndicator_def, ite_eq_left h0]⟩
  · exact ⟨1, by rw [hardLabelIndicator_def, ite_eq_left (by linarith)]⟩

/-- If binary class probabilities at `x` sum to `1` and avoid the tie `p x 0 = 1 / 2`, a unique
class has hard-label indicator equal to `1`. -/
theorem existsUnique_hardLabelIndicator_eq_one_of_sum_eq_one {X : Type*} {p : X → Fin 2 → ℝ}
    {x : X} (hsum : p x 0 + p x 1 = 1) (hne : p x 0 ≠ 1 / 2) :
    ∃! y : Fin 2, hardLabelIndicator p x y = 1 := by
  have h1 : ∀ y : Fin 2, hardLabelIndicator p x y = 1 ↔ 1 / 2 ≤ p x y := fun y ↦ by
    rw [hardLabelIndicator_def]; split_ifs with h <;> constructor <;> intro h' <;> linarith
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨1, (h1 1).mpr (by linarith), fun y hy ↦ ?_⟩
    fin_cases y
    · exact absurd ((h1 0).mp hy) (by linarith)
    · rfl
  · refine ⟨0, (h1 0).mpr hgt.le, fun y hy ↦ ?_⟩
    fin_cases y
    · rfl
    · exact absurd ((h1 1).mp hy) (by linarith)

end ClassificationAndEmbedding

end Papers.arxiv_2501_06300
