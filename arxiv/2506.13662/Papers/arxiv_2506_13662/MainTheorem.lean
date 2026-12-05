module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Rinaldo B. Schinazi, "An elementary proof of
existence and uniqueness of stationary distributions for irreducible Markov chains",
arXiv:2506.13662 (v1), https://arxiv.org/abs/2506.13662. Original paper copyright (c) 2025
Rinaldo B. Schinazi, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.MarkovProcess.IntertwiningDuality
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import «Papers».arxiv_2506_13662.CesaroExistence
public import «Papers».arxiv_2506_13662.KernelRank

/-!
# Existence and Uniqueness of Stationary Distributions for Irreducible Markov Chains

This module completes the formalization of Rinaldo B. Schinazi, *An elementary proof of existence
and uniqueness of stationary distributions for irreducible Markov chains* (`arXiv:2506.13662v1`,
`main_13.tex`), combining the kernel/rank results of
`Papers.«arxiv-2506.13662».KernelRank` (Section 2, Hypothesis (3), and Section 3, Steps 1–2) with
the Cesàro subsequence limit and strict positivity results of
`Papers.«arxiv-2506.13662».CesaroExistence` (Section 3, Steps 3–4).

## Main declarations

- **Uniqueness and Step 3 existence-and-uniqueness**:
  `Papers.«arxiv-2506.13662».unique_probDist_of_vecMul_eq`,
  `Papers.«arxiv-2506.13662».unique_isProbDist_of_isStationaryMeasure`,
  `Papers.«arxiv-2506.13662».existsUnique_probDist_vecMul_eq`,
  `Papers.«arxiv-2506.13662».existsUnique_isProbDist_vecMul_eq`,
  `Papers.«arxiv-2506.13662».existsUnique_isProbDist_isStationaryMeasure`.
- **Main Theorem (Section 2, general finite state spaces, `PMF`, and `Fin n`)**:
  `Papers.«arxiv-2506.13662».existsUnique_pos_probDist_vecMul_eq`,
  `Papers.«arxiv-2506.13662».existsUnique_pos_isProbDist_isStationaryMeasure`,
  `Papers.«arxiv-2506.13662».existsUnique_pos_stationary_pmf`,
  `Papers.«arxiv-2506.13662».existsUnique_pos_probDist_vecMul_eq_of_paper_hyps`,
  `Papers.«arxiv-2506.13662».existsUnique_stationary_fin`.
- **Canonical stationary distribution API**:
  `Papers.«arxiv-2506.13662».irreducibleStationaryDist`,
  `Papers.«arxiv-2506.13662».irreducibleStationaryDist_def`,
  `Papers.«arxiv-2506.13662».irreducibleStationaryDist_spec`,
  `Papers.«arxiv-2506.13662».irreducibleStationaryDist_pos`,
  `Papers.«arxiv-2506.13662».irreducibleStationaryDist_nonneg`,
  `Papers.«arxiv-2506.13662».sum_irreducibleStationaryDist_eq_one`,
  `Papers.«arxiv-2506.13662».isProbDist_irreducibleStationaryDist`,
  `Papers.«arxiv-2506.13662».irreducibleStationaryDist_vecMul_eq`,
  `Papers.«arxiv-2506.13662».isStationaryMeasure_irreducibleStationaryDist`,
  `Papers.«arxiv-2506.13662».eq_irreducibleStationaryDist_of_isProbDist_vecMul_eq`,
  `Papers.«arxiv-2506.13662».irreducibleStationaryPMF`,
  `Papers.«arxiv-2506.13662».irreducibleStationaryPMF_def`,
  `Papers.«arxiv-2506.13662».irreducibleStationaryPMF_apply`,
  `Papers.«arxiv-2506.13662».isStationaryMeasure_irreducibleStationaryPMF`.
- **Non-degenerate witness, sharpness witnesses, and formalization notes**:
  `Papers.«arxiv-2506.13662».asymmetricChainFinThree`,
  `Papers.«arxiv-2506.13662».asymmetricChainFinThree_def`,
  `Papers.«arxiv-2506.13662».asymmetricChainFinThree_apply`,
  `Papers.«arxiv-2506.13662».asymmetricChainFinThree_mem_rowStochastic`,
  `Papers.«arxiv-2506.13662».asymmetricChainFinThree_isStochasticMatrix`,
  `Papers.«arxiv-2506.13662».asymmetricChainFinThree_isIrreducible`,
  `Papers.«arxiv-2506.13662».asymmetricChainFinThree_ne_transpose`,
  `Papers.«arxiv-2506.13662».irreducibleStationaryDist_asymmetricChainFinThree`,
  `Papers.«arxiv-2506.13662».not_exists_sum_eq_one_of_isEmpty`,
  `Papers.«arxiv-2506.13662».not_exists_stationary_fin_zero`,
  `Papers.«arxiv-2506.13662».swapMatrixFinTwo_mem_rowStochastic`,
  `Papers.«arxiv-2506.13662».irreducibleStationaryDist_swapMatrixFinTwo`,
  `Papers.«arxiv-2506.13662».not_exists_vecMul_eq_broadcast_of_ne_row`,
  `Papers.«arxiv-2506.13662».not_exists_vecMul_eq_broadcast_swapMatrixFinTwo`,
  `Papers.«arxiv-2506.13662».swapMatrixFinTwo_pow_one_zero_zero`,
  `Papers.«arxiv-2506.13662».swapMatrixFinTwo_pow_two_zero_one`,
  `Papers.«arxiv-2506.13662».not_forall_pow_pos_swapMatrixFinTwo`.

## Source correspondence

Corresponds to `main_13.tex` (`arXiv:2506.13662v1`):

- **Section 3, Step 3 (uniqueness within the one-dimensional stationary space, line 127)**:
  `unique_probDist_of_vecMul_eq`, `unique_isProbDist_of_isStationaryMeasure`,
  `existsUnique_probDist_vecMul_eq`, `existsUnique_isProbDist_vecMul_eq`,
  `existsUnique_isProbDist_isStationaryMeasure`.
- **Section 2, Theorem and stationary-distribution rephrasing (lines 65–83)**:
  `existsUnique_pos_probDist_vecMul_eq`, `existsUnique_pos_isProbDist_isStationaryMeasure`,
  `existsUnique_pos_stationary_pmf`, `existsUnique_pos_probDist_vecMul_eq_of_paper_hyps`,
  `existsUnique_stationary_fin`, `irreducibleStationaryDist`, `irreducibleStationaryPMF`.

## Formalization notes

1. **Section 2 (Abstract, Theorem, and stationary definition, lines 51, 79, 82)**: the source
   prints $vP = P$ instead of $vP = v$, whereas Section 3 (Steps 2–4, lines 109–142) consistently
   solves $vP = v$ / $\pi P = \pi$. Formalized with the intended stationarity equation
   `v ᵥ* P = v`; `not_exists_vecMul_eq_broadcast_of_ne_row` and
   `not_exists_vecMul_eq_broadcast_swapMatrixFinTwo` show that even row-by-row broadcast equality
   fails for the irreducible chain `ProbabilityTheory.swapMatrixFinTwo`.
2. **Section 3, Step 3 (line 119)**: the source writes that $P^j$ has "only positive entries" for
   all $j \ge 1$, meaning nonnegative ($\ge 0$); `swapMatrixFinTwo_pow_one_zero_zero`,
   `swapMatrixFinTwo_pow_two_zero_one`, and `not_forall_pow_pos_swapMatrixFinTwo` exhibit zero
   entries in $P^1$ and $P^2$ for an irreducible periodic transition matrix.
-/

public section

namespace Papers.arxiv_2506_13662

open Matrix ProbabilityTheory
open scoped BigOperators

/-! ### Step 3: Uniqueness of stationary probability distributions -/

section Uniqueness

/-- For an irreducible row-stochastic matrix `P` on a nonempty finite state space `ι`, any two
probability distributions `π₁` and `π₂` satisfying `π₁ ᵥ* P = π₁` and `π₂ ᵥ* P = π₂` are equal. -/
theorem unique_probDist_of_vecMul_eq {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {P : Matrix ι ι ℝ} (hP : P ∈ rowStochastic ℝ ι) (hirr : P.IsIrreducible)
    {π₁ π₂ : ι → ℝ} (_hnonneg₁ : ∀ i, 0 ≤ π₁ i) (hsum₁ : ∑ i, π₁ i = 1) (hstat₁ : π₁ ᵥ* P = π₁)
    (_hnonneg₂ : ∀ i, 0 ≤ π₂ i) (hsum₂ : ∑ i, π₂ i = 1) (hstat₂ : π₂ ᵥ* P = π₂) :
    π₁ = π₂ := by
  let v₁ : LinearMap.ker (P - 1).vecMulLinear :=
    ⟨π₁, mem_ker_sub_one_vecMulLinear_iff.mpr hstat₁⟩
  let v₂ : LinearMap.ker (P - 1).vecMulLinear :=
    ⟨π₂, mem_ker_sub_one_vecMulLinear_iff.mpr hstat₂⟩
  have hv₁_ne : v₁ ≠ 0 := by
    intro hv0
    have hπ0 : π₁ = 0 := congrArg Subtype.val hv0
    simp [hπ0] at hsum₁
  obtain ⟨c, hc⟩ :=
    (finrank_eq_one_iff_of_ne_zero' v₁ hv₁_ne).mp
      (finrank_ker_sub_one_vecMulLinear_eq_one hP hirr) v₂
  have hc_vec : c • π₁ = π₂ := congrArg Subtype.val hc
  have hc_one : c = 1 := by
    have hsum_eq : ∑ i, (c • π₁) i = ∑ i, π₂ i := congrArg (fun w : ι → ℝ ↦ ∑ i, w i) hc_vec
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hsum₁, hsum₂, mul_one] at hsum_eq
    exact hsum_eq
  calc
    π₁ = (1 : ℝ) • π₁ := (one_smul ℝ π₁).symm
    _ = c • π₁ := by rw [hc_one]
    _ = π₂ := hc_vec

/-- Canonical `PaperLib` version of `unique_probDist_of_vecMul_eq` using `IsStochasticMatrix`,
`IsProbDist`, and `IsStationaryMeasure`. -/
theorem unique_isProbDist_of_isStationaryMeasure {ι : Type*} [Fintype ι] [Nonempty ι]
    {P : Matrix ι ι ℝ} (hP : IsStochasticMatrix P) (hirr : P.IsIrreducible)
    {π₁ π₂ : ι → ℝ} (hprob₁ : IsProbDist π₁) (hstat₁ : IsStationaryMeasure P π₁)
    (hprob₂ : IsProbDist π₂) (hstat₂ : IsStationaryMeasure P π₂) : π₁ = π₂ := by
  classical
  exact unique_probDist_of_vecMul_eq ((isStochasticMatrix_iff_mem_rowStochastic P).mp hP) hirr
    hprob₁.nonneg hprob₁.sum_eq_one ((isStationaryMeasure_iff P π₁).mp hstat₁)
    hprob₂.nonneg hprob₂.sum_eq_one ((isStationaryMeasure_iff P π₂).mp hstat₂)

/-- Step 3 (existence and uniqueness of a stationary probability distribution): for an irreducible
row-stochastic matrix `P` on a nonempty finite state space `ι`, there exists a unique row vector
`π : ι → ℝ` with nonnegative entries summing to `1` and satisfying `π ᵥ* P = π`. -/
theorem existsUnique_probDist_vecMul_eq {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {P : Matrix ι ι ℝ} (hP : P ∈ rowStochastic ℝ ι) (hirr : P.IsIrreducible) :
    ∃! π : ι → ℝ, (∀ i, 0 ≤ π i) ∧ (∑ i, π i = 1) ∧ π ᵥ* P = π := by
  obtain ⟨π, hnonneg, hsum, hstat⟩ := exists_probDist_vecMul_eq hP
  exact ⟨π, ⟨hnonneg, hsum, hstat⟩, fun π' ⟨hnonneg', hsum', hstat'⟩ ↦
    unique_probDist_of_vecMul_eq hP hirr hnonneg' hsum' hstat' hnonneg hsum hstat⟩

/-- Rephrasing of Step 3 in terms of `ProbabilityTheory.IsProbDist`: an irreducible row-stochastic
matrix `P` on a nonempty finite state space `ι` admits a unique stationary probability
distribution `π : ι → ℝ`. -/
theorem existsUnique_isProbDist_vecMul_eq {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {P : Matrix ι ι ℝ} (hP : P ∈ rowStochastic ℝ ι) (hirr : P.IsIrreducible) :
    ∃! π : ι → ℝ, IsProbDist π ∧ π ᵥ* P = π := by
  obtain ⟨π, ⟨hnonneg, hsum, hstat⟩, huniq⟩ := existsUnique_probDist_vecMul_eq hP hirr
  exact ⟨π, ⟨isProbDist_iff.mpr ⟨hnonneg, hsum⟩, hstat⟩, fun π' ⟨hprob', hstat'⟩ ↦
    huniq π' ⟨hprob'.nonneg, hprob'.sum_eq_one, hstat'⟩⟩

/-- Canonical `PaperLib` version of Step 3 using `IsStochasticMatrix`, `IsProbDist`, and
`IsStationaryMeasure`. -/
theorem existsUnique_isProbDist_isStationaryMeasure {ι : Type*} [Fintype ι] [Nonempty ι]
    {P : Matrix ι ι ℝ} (hP : IsStochasticMatrix P) (hirr : P.IsIrreducible) :
    ∃! π : ι → ℝ, IsProbDist π ∧ IsStationaryMeasure P π := by
  classical
  simpa only [isStationaryMeasure_iff] using
    existsUnique_isProbDist_vecMul_eq ((isStochasticMatrix_iff_mem_rowStochastic P).mp hP) hirr

end Uniqueness

/-! ### Main Theorem (Section 2) -/

section MainTheorem

/-- Main Theorem on a general nonempty finite state space `ι`: for an irreducible row-stochastic
matrix `P : Matrix ι ι ℝ`, there exists a unique row vector `v : ι → ℝ` with strictly positive
entries summing to `1` such that `v ᵥ* P = v`. -/
theorem existsUnique_pos_probDist_vecMul_eq {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {P : Matrix ι ι ℝ} (hP : P ∈ rowStochastic ℝ ι) (hirr : P.IsIrreducible) :
    ∃! v : ι → ℝ, (∀ i, 0 < v i) ∧ (∑ i, v i = 1) ∧ v ᵥ* P = v := by
  obtain ⟨π, ⟨hnonneg, hsum, hstat⟩, huniq⟩ := existsUnique_probDist_vecMul_eq hP hirr
  refine ⟨π, ⟨pos_of_probDist_vecMul_eq_of_isIrreducible hirr hnonneg hsum hstat, hsum, hstat⟩, ?_⟩
  rintro v ⟨hpos, hvsum, hvstat⟩
  exact huniq v ⟨fun i ↦ (hpos i).le, hvsum, hvstat⟩

/-- Canonical `PaperLib` version of the Main Theorem: for an irreducible stochastic matrix
`P : Matrix ι ι ℝ` on a nonempty finite state space `ι`, there exists a unique probability
distribution `π : ι → ℝ` with strictly positive entries such that `IsStationaryMeasure P π`. -/
theorem existsUnique_pos_isProbDist_isStationaryMeasure {ι : Type*} [Fintype ι] [Nonempty ι]
    {P : Matrix ι ι ℝ} (hP : IsStochasticMatrix P) (hirr : P.IsIrreducible) :
    ∃! π : ι → ℝ, (∀ i, 0 < π i) ∧ IsProbDist π ∧ IsStationaryMeasure P π := by
  classical
  obtain ⟨v, ⟨hpos, hsum, hstat⟩, huniq⟩ :=
    existsUnique_pos_probDist_vecMul_eq ((isStochasticMatrix_iff_mem_rowStochastic P).mp hP) hirr
  refine ⟨v, ⟨hpos, isProbDist_iff.mpr ⟨fun i ↦ (hpos i).le, hsum⟩,
    (isStationaryMeasure_iff P v).mpr hstat⟩, ?_⟩
  rintro w ⟨hwpos, hwprob, hwstat⟩
  exact huniq w ⟨hwpos, hwprob.sum_eq_one, (isStationaryMeasure_iff P w).mp hwstat⟩

/-- `PMF` version of the Main Theorem: for an irreducible stochastic matrix `P : Matrix ι ι ℝ`
on a nonempty finite state space `ι`, there exists a unique `π : PMF ι` with strictly positive
weights everywhere such that `IsStationaryMeasure P π.toProbDist`. -/
theorem existsUnique_pos_stationary_pmf {ι : Type*} [Fintype ι] [Nonempty ι]
    {P : Matrix ι ι ℝ} (hP : IsStochasticMatrix P) (hirr : P.IsIrreducible) :
    ∃! π : PMF ι, (∀ i, 0 < π i) ∧ IsStationaryMeasure P π.toProbDist := by
  obtain ⟨v, ⟨hpos, hprob, hstat⟩, huniq⟩ :=
    existsUnique_pos_isProbDist_isStationaryMeasure hP hirr
  refine ⟨hprob.toPMF, ⟨fun i ↦ ?_, ?_⟩, ?_⟩
  · rw [hprob.toPMF_apply]
    exact ENNReal.ofReal_pos.mpr (hpos i)
  · simpa only [hprob.toProbDist_toPMF] using hstat
  · rintro π' ⟨hπ'pos, hπ'stat⟩
    have hv_pos : ∀ i, 0 < π'.toProbDist i := fun i ↦ by
      rw [PMF.toProbDist_apply]
      exact ENNReal.toReal_pos (hπ'pos i).ne' (π'.apply_ne_top i)
    have hπ'_eq : π'.toProbDist = v :=
      huniq π'.toProbDist ⟨hv_pos, π'.isProbDist_toProbDist, hπ'stat⟩
    calc
      π' = π'.isProbDist_toProbDist.toPMF := π'.toPMF_toProbDist.symm
      _ = hprob.toPMF := by
        ext i
        simp only [IsProbDist.toPMF_apply]
        exact congrArg ENNReal.ofReal (congrFun hπ'_eq i)

/-- Main Theorem stated directly in terms of the three hypotheses (1)–(3) of Section 2 on a
nonempty finite state space `ι`: nonnegativity `0 ≤ P i j`, unit row sums `∑ j, P i j = 1`, and
eventual entrywise positivity `∀ i j, ∃ k : ℕ, 0 < (P ^ k) i j`. -/
theorem existsUnique_pos_probDist_vecMul_eq_of_paper_hyps {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {P : Matrix ι ι ℝ}
    (h1 : ∀ i j, 0 ≤ P i j) (h2 : ∀ i, ∑ j, P i j = 1)
    (h3 : ∀ i j, ∃ k : ℕ, 0 < (P ^ k) i j) :
    ∃! v : ι → ℝ, (∀ i, 0 < v i) ∧ (∑ i, v i = 1) ∧ v ᵥ* P = v := by
  have hP : P ∈ rowStochastic ℝ ι := mem_rowStochastic_iff_sum.mpr ⟨h1, h2⟩
  have hirr : P.IsIrreducible :=
    (isIrreducible_iff_exists_nat_pow_pos_of_mem_rowStochastic hP).mpr h3
  exact existsUnique_pos_probDist_vecMul_eq hP hirr

/-- Main Theorem specialized to the finite index set `Fin n` (`{1, ..., n}` with `n ≥ 1`):
given an `n × n` real matrix `P` satisfying (1) `0 ≤ P i j`, (2) `∑ j, P i j = 1`, and
(3) `∀ i j, ∃ k : ℕ, 0 < (P ^ k) i j`, there exists a unique row vector `v : Fin n → ℝ` with
strictly positive entries summing to `1` and satisfying `v ᵥ* P = v`. -/
theorem existsUnique_stationary_fin (n : ℕ) [NeZero n] (P : Matrix (Fin n) (Fin n) ℝ)
    (h1 : ∀ i j, 0 ≤ P i j) (h2 : ∀ i, ∑ j, P i j = 1)
    (h3 : ∀ i j, ∃ k : ℕ, 0 < (P ^ k) i j) :
    ∃! v : Fin n → ℝ, (∀ i, 0 < v i) ∧ (∑ i, v i = 1) ∧ v ᵥ* P = v :=
  existsUnique_pos_probDist_vecMul_eq_of_paper_hyps h1 h2 h3

end MainTheorem

/-! ### Canonical stationary distribution API -/

section StationaryDistAPI

/-- The unique stationary probability distribution `π : ι → ℝ` of an irreducible row-stochastic
matrix `P` on a nonempty finite state space `ι`. -/
@[expose] noncomputable def irreducibleStationaryDist {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {P : Matrix ι ι ℝ} (hP : P ∈ rowStochastic ℝ ι) (hirr : P.IsIrreducible) :
    ι → ℝ :=
  (existsUnique_pos_probDist_vecMul_eq hP hirr).choose

/-- Definitional equation for `irreducibleStationaryDist`. -/
theorem irreducibleStationaryDist_def {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {P : Matrix ι ι ℝ} (hP : P ∈ rowStochastic ℝ ι) (hirr : P.IsIrreducible) :
    irreducibleStationaryDist hP hirr = (existsUnique_pos_probDist_vecMul_eq hP hirr).choose :=
  rfl

/-- Defining properties of `irreducibleStationaryDist`: strict coordinate positivity, unit sum,
and stationarity `π ᵥ* P = π`. -/
theorem irreducibleStationaryDist_spec {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {P : Matrix ι ι ℝ} (hP : P ∈ rowStochastic ℝ ι) (hirr : P.IsIrreducible) :
    (∀ i, 0 < irreducibleStationaryDist hP hirr i) ∧
      (∑ i, irreducibleStationaryDist hP hirr i = 1) ∧
      irreducibleStationaryDist hP hirr ᵥ* P = irreducibleStationaryDist hP hirr :=
  (existsUnique_pos_probDist_vecMul_eq hP hirr).choose_spec.1

/-- Every coordinate of `irreducibleStationaryDist` is strictly positive. -/
theorem irreducibleStationaryDist_pos {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {P : Matrix ι ι ℝ} (hP : P ∈ rowStochastic ℝ ι) (hirr : P.IsIrreducible) (i : ι) :
    0 < irreducibleStationaryDist hP hirr i :=
  (irreducibleStationaryDist_spec hP hirr).1 i

/-- Every coordinate of `irreducibleStationaryDist` is nonnegative. -/
theorem irreducibleStationaryDist_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {P : Matrix ι ι ℝ} (hP : P ∈ rowStochastic ℝ ι) (hirr : P.IsIrreducible) (i : ι) :
    0 ≤ irreducibleStationaryDist hP hirr i :=
  (irreducibleStationaryDist_pos hP hirr i).le

/-- The coordinates of `irreducibleStationaryDist` sum to `1`. -/
theorem sum_irreducibleStationaryDist_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {P : Matrix ι ι ℝ} (hP : P ∈ rowStochastic ℝ ι) (hirr : P.IsIrreducible) :
    ∑ i, irreducibleStationaryDist hP hirr i = 1 :=
  (irreducibleStationaryDist_spec hP hirr).2.1

/-- `irreducibleStationaryDist` is a probability distribution in the sense of
`ProbabilityTheory.IsProbDist`. -/
theorem isProbDist_irreducibleStationaryDist {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {P : Matrix ι ι ℝ} (hP : P ∈ rowStochastic ℝ ι) (hirr : P.IsIrreducible) :
    IsProbDist (irreducibleStationaryDist hP hirr) :=
  isProbDist_iff.mpr
    ⟨irreducibleStationaryDist_nonneg hP hirr, sum_irreducibleStationaryDist_eq_one hP hirr⟩

/-- `irreducibleStationaryDist` satisfies the stationarity equation `π ᵥ* P = π`. -/
theorem irreducibleStationaryDist_vecMul_eq {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {P : Matrix ι ι ℝ} (hP : P ∈ rowStochastic ℝ ι) (hirr : P.IsIrreducible) :
    irreducibleStationaryDist hP hirr ᵥ* P = irreducibleStationaryDist hP hirr :=
  (irreducibleStationaryDist_spec hP hirr).2.2

/-- `irreducibleStationaryDist` is a stationary measure for `P` in the sense of
`ProbabilityTheory.IsStationaryMeasure`. -/
theorem isStationaryMeasure_irreducibleStationaryDist {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {P : Matrix ι ι ℝ} (hP : P ∈ rowStochastic ℝ ι) (hirr : P.IsIrreducible) :
    IsStationaryMeasure P (irreducibleStationaryDist hP hirr) :=
  (isStationaryMeasure_iff P (irreducibleStationaryDist hP hirr)).mpr
    (irreducibleStationaryDist_vecMul_eq hP hirr)

/-- Any stationary probability distribution of an irreducible row-stochastic matrix `P` equals
`irreducibleStationaryDist hP hirr`. -/
theorem eq_irreducibleStationaryDist_of_isProbDist_vecMul_eq {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] {P : Matrix ι ι ℝ} (hP : P ∈ rowStochastic ℝ ι)
    (hirr : P.IsIrreducible) {v : ι → ℝ} (hv : IsProbDist v) (hstat : v ᵥ* P = v) :
    v = irreducibleStationaryDist hP hirr := by
  have hpos : ∀ i, 0 < v i :=
    pos_of_probDist_vecMul_eq_of_isIrreducible hirr hv.nonneg hv.sum_eq_one hstat
  exact (existsUnique_pos_probDist_vecMul_eq hP hirr).choose_spec.2 v ⟨hpos, hv.sum_eq_one, hstat⟩

/-- The unique stationary probability mass function `PMF ι` of an irreducible row-stochastic
matrix `P` on a nonempty finite state space `ι`. -/
@[expose] noncomputable def irreducibleStationaryPMF {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {P : Matrix ι ι ℝ} (hP : P ∈ rowStochastic ℝ ι) (hirr : P.IsIrreducible) :
    PMF ι :=
  (isProbDist_irreducibleStationaryDist hP hirr).toPMF

/-- Definitional equation for `irreducibleStationaryPMF`. -/
theorem irreducibleStationaryPMF_def {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {P : Matrix ι ι ℝ} (hP : P ∈ rowStochastic ℝ ι) (hirr : P.IsIrreducible) :
    irreducibleStationaryPMF hP hirr = (isProbDist_irreducibleStationaryDist hP hirr).toPMF :=
  rfl

/-- Pointwise evaluation formula for `irreducibleStationaryPMF`. -/
@[simp]
theorem irreducibleStationaryPMF_apply {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {P : Matrix ι ι ℝ} (hP : P ∈ rowStochastic ℝ ι) (hirr : P.IsIrreducible) (i : ι) :
    irreducibleStationaryPMF hP hirr i = ENNReal.ofReal (irreducibleStationaryDist hP hirr i) :=
  (isProbDist_irreducibleStationaryDist hP hirr).toPMF_apply i

/-- `irreducibleStationaryPMF` induces a stationary measure for `P` via `PMF.toProbDist`. -/
theorem isStationaryMeasure_irreducibleStationaryPMF {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {P : Matrix ι ι ℝ} (hP : P ∈ rowStochastic ℝ ι) (hirr : P.IsIrreducible) :
    IsStationaryMeasure P (irreducibleStationaryPMF hP hirr).toProbDist := by
  rw [irreducibleStationaryPMF_def, IsProbDist.toProbDist_toPMF]
  exact isStationaryMeasure_irreducibleStationaryDist hP hirr

end StationaryDistAPI

/-! ### Non-degenerate witness, sharpness witnesses, and formalization notes -/

section ExamplesAndNotes

/-- A non-degenerate `3 × 3` asymmetric irreducible row-stochastic transition matrix on `Fin 3`,
with rows `(1/2, 1/2, 0)`, `(0, 1/3, 2/3)`, and `(2/3, 1/3, 0)`. -/
noncomputable def asymmetricChainFinThree : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦
    match i.val, j.val with
    | 0, 0 => 1 / 2
    | 0, 1 => 1 / 2
    | 0, 2 => 0
    | 1, 0 => 0
    | 1, 1 => 1 / 3
    | 1, 2 => 2 / 3
    | 2, 0 => 2 / 3
    | 2, 1 => 1 / 3
    | 2, 2 => 0
    | _, _ => 0

/-- Definitional equation for `asymmetricChainFinThree`. -/
theorem asymmetricChainFinThree_def :
    asymmetricChainFinThree = Matrix.of fun i j : Fin 3 ↦
      match i.val, j.val with
      | 0, 0 => (1 : ℝ) / 2 | 0, 1 => 1 / 2 | 0, 2 => 0
      | 1, 0 => 0 | 1, 1 => 1 / 3 | 1, 2 => 2 / 3
      | 2, 0 => 2 / 3 | 2, 1 => 1 / 3 | 2, 2 => 0 | _, _ => 0 := by
  unfold asymmetricChainFinThree
  rfl

/-- Pointwise evaluation formula for `asymmetricChainFinThree`. -/
@[simp]
theorem asymmetricChainFinThree_apply (i j : Fin 3) :
    asymmetricChainFinThree i j =
      match i.val, j.val with
      | 0, 0 => (1 : ℝ) / 2 | 0, 1 => 1 / 2 | 0, 2 => 0
      | 1, 0 => 0 | 1, 1 => 1 / 3 | 1, 2 => 2 / 3
      | 2, 0 => 2 / 3 | 2, 1 => 1 / 3 | 2, 2 => 0 | _, _ => 0 := by
  rw [asymmetricChainFinThree_def]
  rfl

/-- `asymmetricChainFinThree` is row-stochastic. -/
theorem asymmetricChainFinThree_mem_rowStochastic :
    asymmetricChainFinThree ∈ rowStochastic ℝ (Fin 3) := by
  rw [mem_rowStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · fin_cases i <;> simp [Fin.sum_univ_three] <;> norm_num

/-- `asymmetricChainFinThree` is a stochastic matrix in the sense of
`ProbabilityTheory.IsStochasticMatrix`. -/
theorem asymmetricChainFinThree_isStochasticMatrix :
    IsStochasticMatrix asymmetricChainFinThree :=
  (isStochasticMatrix_iff_mem_rowStochastic asymmetricChainFinThree).mpr
    asymmetricChainFinThree_mem_rowStochastic

/-- `asymmetricChainFinThree` is irreducible (`asymmetricChainFinThree ^ 2` is strictly positive
entrywise). -/
theorem asymmetricChainFinThree_isIrreducible :
    asymmetricChainFinThree.IsIrreducible := by
  rw [isIrreducible_iff_exists_ge_one_pow_pos asymmetricChainFinThree_mem_rowStochastic.1]
  intro i j
  refine ⟨2, by omega, ?_⟩
  rw [sq, Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- `asymmetricChainFinThree` is genuinely asymmetric (`P ≠ Pᵀ`). -/
theorem asymmetricChainFinThree_ne_transpose :
    asymmetricChainFinThree ≠ asymmetricChainFinThreeᵀ := by
  intro h
  have h02 := congrFun (congrFun h 0) 2
  simp at h02
  norm_num at h02

/-- The unique stationary distribution of `asymmetricChainFinThree` is `(8/23, 9/23, 6/23)`. -/
theorem irreducibleStationaryDist_asymmetricChainFinThree :
    irreducibleStationaryDist
      asymmetricChainFinThree_mem_rowStochastic asymmetricChainFinThree_isIrreducible =
      ![(8 : ℝ) / 23, 9 / 23, 6 / 23] := by
  symm
  refine eq_irreducibleStationaryDist_of_isProbDist_vecMul_eq
    asymmetricChainFinThree_mem_rowStochastic asymmetricChainFinThree_isIrreducible ?_ ?_
  · rw [isProbDist_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> simp <;> norm_num
    · simp [Fin.sum_univ_three]
      norm_num
  · ext j
    simp only [vecMul, dotProduct, Fin.sum_univ_three]
    fin_cases j <;> simp <;> norm_num

/-- Sharpness witness for `[Nonempty ι]`: on an empty finite state space `ι`, no vector `v : ι → ℝ`
can have coordinates summing to `1`. -/
theorem not_exists_sum_eq_one_of_isEmpty {ι : Type*} [Fintype ι] [IsEmpty ι] :
    ¬ ∃ v : ι → ℝ, ∑ i, v i = 1 := by
  rintro ⟨v, hv⟩
  simp at hv

/-- Sharpness witness for `[NeZero n]` in `existsUnique_stationary_fin`: when `n = 0`, no
`v : Fin 0 → ℝ` has coordinates summing to `1`, even though the unique `0 × 0` matrix vacuously
satisfies hypotheses (1)–(3). -/
theorem not_exists_stationary_fin_zero :
    ∃ P : Matrix (Fin 0) (Fin 0) ℝ,
      (∀ i j, 0 ≤ P i j) ∧ (∀ i, ∑ j, P i j = 1) ∧ (∀ i j, ∃ k : ℕ, 0 < (P ^ k) i j) ∧
      ¬ ∃ v : Fin 0 → ℝ, (∀ i, 0 < v i) ∧ (∑ i, v i = 1) ∧ v ᵥ* P = v := by
  refine ⟨0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, ?_⟩
  rintro ⟨v, -, hvsum, -⟩
  exact not_exists_sum_eq_one_of_isEmpty ⟨v, hvsum⟩

/-- `ProbabilityTheory.swapMatrixFinTwo` is row-stochastic. -/
theorem swapMatrixFinTwo_mem_rowStochastic :
    swapMatrixFinTwo ∈ rowStochastic ℝ (Fin 2) :=
  (isStochasticMatrix_iff_mem_rowStochastic swapMatrixFinTwo).mp isStochasticMatrix_swapMatrixFinTwo

/-- The unique stationary distribution of `ProbabilityTheory.swapMatrixFinTwo` is `(1/2, 1/2)`. -/
theorem irreducibleStationaryDist_swapMatrixFinTwo :
    irreducibleStationaryDist swapMatrixFinTwo_mem_rowStochastic
      Matrix.isIrreducible_swapMatrixFinTwo = fun _ ↦ (1 : ℝ) / 2 := by
  symm
  refine eq_irreducibleStationaryDist_of_isProbDist_vecMul_eq
    swapMatrixFinTwo_mem_rowStochastic Matrix.isIrreducible_swapMatrixFinTwo ?_ ?_
  · rw [isProbDist_iff]
    refine ⟨fun _ ↦ by norm_num, ?_⟩
    simp
  · exact (isStationaryMeasure_iff swapMatrixFinTwo (fun _ : Fin 2 ↦ (1 : ℝ) / 2)).mp
      isStationaryMeasure_swapMatrixFinTwo

/-- General criterion for Source Note 1 (`vP = P` vs `vP = v`): if a matrix `P : Matrix ι ι R` has
two distinct rows `i₀` and `i₁` (`P i₀ ≠ P i₁`), no vector `v` can satisfy `v ᵥ* P = P i` for every
row `i`. -/
theorem not_exists_vecMul_eq_broadcast_of_ne_row {ι R : Type*} [Fintype ι]
    [NonUnitalNonAssocSemiring R] {P : Matrix ι ι R} {i₀ i₁ : ι} (hne : P i₀ ≠ P i₁) :
    ¬ ∃ v : ι → R, ∀ i : ι, v ᵥ* P = P i := by
  rintro ⟨v, hv⟩
  exact hne ((hv i₀).symm.trans (hv i₁))

/-- Source Note 1 counterexample: even if the printed equation `vP = P` (lines 51, 79, 82) is
interpreted row-by-row as `∀ i, v ᵥ* P = P i`, no row vector `v` satisfies it for the irreducible
chain `ProbabilityTheory.swapMatrixFinTwo` because the rows of `swapMatrixFinTwo` are distinct. -/
theorem not_exists_vecMul_eq_broadcast_swapMatrixFinTwo :
    ¬ ∃ v : Fin 2 → ℝ, ∀ i : Fin 2, v ᵥ* swapMatrixFinTwo = swapMatrixFinTwo i := by
  refine not_exists_vecMul_eq_broadcast_of_ne_row (i₀ := (0 : Fin 2)) (i₁ := 1) ?_
  intro h
  have h0 := congrFun h 0
  simp [swapMatrixFinTwo_apply] at h0

/-- Source Note 2 counterexample (odd power): `swapMatrixFinTwo ^ 1` has `(0, 0)`-entry `0`, so
entrywise positivity in line 119 holds in the non-strict sense (`0 ≤ (P ^ j) a b`) rather than
strict positivity (`0 < (P ^ j) a b`). -/
theorem swapMatrixFinTwo_pow_one_zero_zero :
    (swapMatrixFinTwo ^ 1) 0 0 = 0 := by
  simp [swapMatrixFinTwo_apply]

/-- Source Note 2 counterexample (even power): `swapMatrixFinTwo ^ 2` has `(0, 1)`-entry `0`. -/
theorem swapMatrixFinTwo_pow_two_zero_one :
    (swapMatrixFinTwo ^ 2) 0 1 = 0 := by
  simp [sq, Matrix.mul_apply, swapMatrixFinTwo_apply, Fin.sum_univ_two]

/-- Source Note 2 summary counterexample: for `ProbabilityTheory.swapMatrixFinTwo`, it is false that
every positive power `j ≥ 1` has strictly positive entries everywhere. -/
theorem not_forall_pow_pos_swapMatrixFinTwo :
    ¬ ∀ j : ℕ, 1 ≤ j → ∀ a b : Fin 2, 0 < (swapMatrixFinTwo ^ j) a b := by
  intro h
  have h00 := h 1 le_rfl 0 0
  rw [swapMatrixFinTwo_pow_one_zero_zero] at h00
  exact lt_irrefl 0 h00

end ExamplesAndNotes

end Papers.arxiv_2506_13662
