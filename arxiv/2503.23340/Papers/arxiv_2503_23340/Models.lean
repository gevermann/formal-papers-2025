module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheyuan Lai, Michael C. H. Choi,
   "Information-theoretic coordinate subset and partition selection of multivariate Markov
   chains via submodular optimization", arXiv:2503.23340, https://arxiv.org/abs/2503.23340, DOI:
   https://doi.org/10.1007/s10878-026-01417-4. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.FiniteMixing
public import Papers.arxiv_2503_23340.InformationDistances

import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Concrete Multivariate Markov Chain Models, Mixing Distances, and Coupled Flip Benchmarks

This module formalizes the concrete multivariate Markov chain models, spectral quantities, and
total variation mixing metrics from the case-study sections of the paper, together with the
coupled all-coordinate flip chain serving as an intended-domain positivity benchmark for all
subset information functionals under standard Lean axioms:

1. **Curie–Weiss Metropolis–Glauber model**: binary spin embedding
   `cwSpin`, single-coordinate spin flip `flipCoord`, the Curie–Weiss Hamiltonian
   `curieWeissHamiltonian`, partition function `curieWeissPartition`, Gibbs distribution
   `curieWeissGibbs`, and Metropolis–Glauber transition matrix `curieWeissTransition`, with
   row-stochasticity, reversible detailed balance, stationarity, and single-flip positivity.
2. **Bernoulli–Laplace level model**: the general $d$-dimensional level state
   space `BernoulliLaplaceState`, the multivariate hypergeometric stationary distribution
   `bernoulliLaplaceLevelDist` verified as a full-support probability distribution via iterated
   Vandermonde induction, the Khare–Zhou eigenvalues `bernoulliLaplaceEigenvalue` evaluated at
   $n = 0$ and $n = 1$, and the product-hypercube specialization `bernoulliLaplaceCubeDist`
   transported along `bernoulliLaplaceCubeEquiv`.
3. **MCMC total variation mixing**: worst-case $n$-step leave-$S$-out
   mixing distance `leaveOutTVMixingDist` defined via `Matrix.maxTvDist` and
   `ProbabilityTheory.tvDistVec`, its point-mass maximum representation on nonempty projected
   state spaces, bounds in `[0, 1]`, and antitonicity in $n$ under stationarity.
4. **Coupled all-coordinate flip benchmark**: the uniform product distribution
   `uniformBoolCubeDist` and the everywhere-positive reversible chain `coupledFlipMatrix`, proving
   projection closure `keepInMatrix_coupledFlipMatrix_eq` onto every coordinate subset $S$ and
   strict positivity of `distToIndep`, `subsetDistToIndep`, `distToStat`, `distToFact`,
   `markovEntropyRate`, and `keepInEntropyRate`.

## Main declarations

- `cwSpin`, `flipCoord`, `curieWeissHamiltonian`, `curieWeissPartition`, `curieWeissGibbs`,
  `curieWeissTransition`, `curieWeissPartition_pos`, `curieWeissGibbs_pos`,
  `isFullSupportProbDist_curieWeissGibbs`, `isStochasticMatrix_curieWeissTransition`,
  `curieWeiss_detailed_balance`, `isReversibleMeasure_curieWeissTransition`,
  `isStationaryMeasure_curieWeissTransition`, `curieWeissTransition_flipCoord_pos`: Curie–Weiss
  Metropolis–Glauber model.
- `BernoulliLaplaceState`, `bernoulliLaplaceState_nonempty`, `bernoulliLaplaceLevelDist`,
  `bernoulliLaplaceLevelDist_pos`, `isFullSupportProbDist_bernoulliLaplaceLevelDist`,
  `bernoulliLaplaceEigenvalue`, `bernoulliLaplaceEigenvalue_zero`,
  `bernoulliLaplaceEigenvalue_one`, `bernoulliLaplaceCubeDist`, `bernoulliLaplaceCubeEquiv`,
  `bernoulliLaplaceLevelDist_cubeEquiv`, `isFullSupportProbDist_bernoulliLaplaceCubeDist`:
  general and hypercube Bernoulli–Laplace level models and Khare–Zhou eigenvalues.
- `leaveOutTVMixingDist`, `leaveOutTVMixingDist_def`, `leaveOutTVMixingDist_eq_sup'`,
  `leaveOutTVMixingDist_nonneg`, `leaveOutTVMixingDist_le_one`, `leaveOutTVMixingDist_anti`,
  `leaveOutTVMixingDist_succ_le`: worst-case $n$-step leave-$S$-out total variation mixing
  distance (reusing `ProbabilityTheory.tvDistVec` and `Matrix.maxTvDist`).
- `uniformBoolCubeDist`, `allFlip`, `coupledFlipMatrix`,
  `isFullSupportProbDist_uniformBoolCubeDist`, `isProductProbDist_uniformBoolCubeDist`,
  `coupledFlipMatrix_pos`, `isStochasticMatrix_coupledFlipMatrix`,
  `isStationaryMeasure_coupledFlipMatrix`, `keepInMatrix_coupledFlipMatrix_eq`,
  `distToIndep_coupledFlipMatrix_pos`, `subsetDistToIndep_coupledFlipMatrix_pos`,
  `distToStat_coupledFlipMatrix_pos`, `subsetDistToStat_coupledFlipMatrix_pos`,
  `distToFact_coupledFlipMatrix_pos`, `markovEntropyRate_coupledFlipMatrix_pos`,
  `keepInEntropyRate_coupledFlipMatrix_pos`: coupled all-coordinate flip benchmark.

## Source correspondence

Source file: `submodular_untracked.tex` (`arXiv:2503.23340`):

- `\label{sec:curie_weiss}`: `cwSpin`, `flipCoord`, `curieWeissHamiltonian`,
  `curieWeissPartition`, `curieWeissGibbs`, `curieWeissTransition`, `curieWeissPartition_pos`,
  `curieWeissGibbs_pos`, `isFullSupportProbDist_curieWeissGibbs`,
  `isStochasticMatrix_curieWeissTransition`, `curieWeiss_detailed_balance`,
  `isReversibleMeasure_curieWeissTransition`, `isStationaryMeasure_curieWeissTransition`,
  `curieWeissTransition_flipCoord_pos`.
- `\label{sec:BLLM}`, `\label{eq:sta_dist}`: `BernoulliLaplaceState`,
  `bernoulliLaplaceState_nonempty`, `bernoulliLaplaceLevelDist`, `bernoulliLaplaceLevelDist_pos`,
  `isFullSupportProbDist_bernoulliLaplaceLevelDist`, `bernoulliLaplaceEigenvalue`,
  `bernoulliLaplaceEigenvalue_zero`, `bernoulliLaplaceEigenvalue_one`,
  `bernoulliLaplaceCubeDist`, `bernoulliLaplaceCubeEquiv`, `bernoulliLaplaceLevelDist_cubeEquiv`,
  `isFullSupportProbDist_bernoulliLaplaceCubeDist`.
- `\label{subsec:MCMC}`: `leaveOutTVMixingDist`, `leaveOutTVMixingDist_def`,
  `leaveOutTVMixingDist_eq_sup'`, `leaveOutTVMixingDist_nonneg`, `leaveOutTVMixingDist_le_one`,
  `leaveOutTVMixingDist_anti`, `leaveOutTVMixingDist_succ_le` (reusing
  `ProbabilityTheory.tvDistVec` and `Matrix.maxTvDist`).

## Formalization Notes

- **Alternating sign in the Bernoulli–Laplace eigenvalue display**: The
  displayed sum for $\beta_n$ transcribed from Khare and Zhou omits the alternating factor
  $(-1)^k$ (`bernoulliLaplaceUnsignedSum_four_two_one_one` shows that without $(-1)^k$, the $n = 1$
  sum at $(L, N, s) = (4, 2, 1)$ evaluates to $1$ rather than $0$). `bernoulliLaplaceEigenvalue`
  includes `(-1 : ℝ) ^ k`, recovering $\beta_0 = 1$ and $\beta_1 = 1 - s L / (N (L - N))$
  (`bernoulliLaplaceEigenvalue_one`).
-/

@[expose] public section

namespace Papers.arxiv_2503_23340

open Finset Matrix ProbabilityTheory InformationTheory
open scoped BigOperators

/-! ### 1. Curie–Weiss Metropolis–Glauber Model -/

section CurieWeiss

/-- Binary spin embedding `true ↦ 1` and `false ↦ -1` into `ℝ`. -/
def cwSpin (b : Bool) : ℝ := if b then 1 else -1

lemma cwSpin_def (b : Bool) : cwSpin b = if b then 1 else -1 := rfl

@[simp, grind =] lemma cwSpin_true : cwSpin true = 1 := rfl
@[simp, grind =] lemma cwSpin_false : cwSpin false = -1 := rfl

/-- Every binary spin squares to `1`. -/
lemma cwSpin_sq (b : Bool) : cwSpin b ^ 2 = 1 := by cases b <;> norm_num

/-- `cwSpin` is injective on `Bool`. -/
lemma cwSpin_injective : Function.Injective cwSpin := by
  intro a b h; cases a <;> cases b <;> try rfl
  all_goals simp only [cwSpin_true, cwSpin_false] at h; norm_num at h

/-- Every binary spin is nonzero. -/
lemma cwSpin_ne_zero (b : Bool) : cwSpin b ≠ 0 := by cases b <;> norm_num

/-- Single-coordinate spin flip on `CoordSpace fun _ : Fin d ↦ Bool`. -/
def flipCoord {d : ℕ} (x : CoordSpace fun _ : Fin d ↦ Bool) (i : Fin d) :
    CoordSpace fun _ : Fin d ↦ Bool :=
  Function.update x i (!x i)

lemma flipCoord_def {d : ℕ} (x : CoordSpace fun _ : Fin d ↦ Bool) (i : Fin d) :
    flipCoord x i = Function.update x i (!x i) := rfl

@[simp, grind =] lemma flipCoord_apply_self {d : ℕ} (x : CoordSpace fun _ : Fin d ↦ Bool)
    (i : Fin d) : flipCoord x i i = !x i := by simp [flipCoord_def]

@[simp, grind =] lemma flipCoord_apply_ne {d : ℕ} (x : CoordSpace fun _ : Fin d ↦ Bool)
    {i j : Fin d} (hij : j ≠ i) : flipCoord x i j = x j := by simp [flipCoord_def, hij]

@[simp, grind =] lemma flipCoord_flipCoord {d : ℕ} (x : CoordSpace fun _ : Fin d ↦ Bool)
    (i : Fin d) : flipCoord (flipCoord x i) i = x := by
  ext j; by_cases hji : j = i
  · subst hji; simp
  · simp [hji]

/-- Flipping coordinate `i` is an involution on `CoordSpace fun _ : Fin d ↦ Bool`. -/
lemma flipCoord_involutive {d : ℕ} (i : Fin d) :
    Function.Involutive (fun x : CoordSpace fun _ : Fin d ↦ Bool ↦ flipCoord x i) :=
  fun x ↦ flipCoord_flipCoord x i

/-- Flipping coordinate `i` always produces a distinct configuration. -/
lemma flipCoord_ne_self {d : ℕ} (x : CoordSpace fun _ : Fin d ↦ Bool) (i : Fin d) :
    flipCoord x i ≠ x := by
  intro h; have hi := congrFun h i
  rw [flipCoord_apply_self] at hi; cases hx : x i <;> simp [hx] at hi

/-- Flipping distinct coordinates produces distinct configurations. -/
lemma flipCoord_injective {d : ℕ} (x : CoordSpace fun _ : Fin d ↦ Bool) :
    Function.Injective (flipCoord x) := by
  intro i j hij; by_contra hne
  have hi := congrFun hij i
  rw [flipCoord_apply_self, flipCoord_apply_ne x hne] at hi
  cases hx : x i <;> simp [hx] at hi

/-- Equivalence `flipCoord x i = y ↔ flipCoord y i = x`. -/
lemma flipCoord_eq_iff {d : ℕ} (x y : CoordSpace fun _ : Fin d ↦ Bool) (i : Fin d) :
    flipCoord x i = y ↔ flipCoord y i = x :=
  ⟨fun h ↦ by rw [← h, flipCoord_flipCoord], fun h ↦ by rw [← h, flipCoord_flipCoord]⟩

/-- Curie–Weiss Hamiltonian on `CoordSpace fun _ : Fin d ↦ Bool` with interaction decay
$2^{-|j - i|}$ and external magnetic field $h$. -/
noncomputable def curieWeissHamiltonian (d : ℕ) (h : ℝ)
    (x : CoordSpace fun _ : Fin d ↦ Bool) : ℝ :=
  -∑ i : Fin d, ∑ j : Fin d,
    (1 / (2 : ℝ) ^ (Int.natAbs ((j.val : ℤ) - (i.val : ℤ)))) * cwSpin (x i) * cwSpin (x j) -
    h * ∑ i : Fin d, cwSpin (x i)

lemma curieWeissHamiltonian_def (d : ℕ) (h : ℝ) (x : CoordSpace fun _ : Fin d ↦ Bool) :
    curieWeissHamiltonian d h x =
      -∑ i : Fin d, ∑ j : Fin d,
        (1 / (2 : ℝ) ^ (Int.natAbs ((j.val : ℤ) - (i.val : ℤ)))) * cwSpin (x i) * cwSpin (x j) -
        h * ∑ i : Fin d, cwSpin (x i) := rfl

/-- Partition function $Z(d, T, h) = \sum_{z} \exp(-\mathcal{H}(z)/T)$ of the Curie–Weiss Gibbs
distribution (interpreted physically in the positive-temperature domain `0 < T`). -/
noncomputable def curieWeissPartition (d : ℕ) (T h : ℝ) : ℝ :=
  ∑ z : CoordSpace (fun _ : Fin d ↦ Bool), Real.exp (-(1 / T) * curieWeissHamiltonian d h z)

lemma curieWeissPartition_def (d : ℕ) (T h : ℝ) :
    curieWeissPartition d T h =
      ∑ z : CoordSpace (fun _ : Fin d ↦ Bool),
        Real.exp (-(1 / T) * curieWeissHamiltonian d h z) := rfl

/-- The Curie–Weiss partition function is strictly positive. -/
theorem curieWeissPartition_pos (d : ℕ) (T h : ℝ) : 0 < curieWeissPartition d T h := by
  rw [curieWeissPartition_def]
  exact Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨fun _ ↦ false, Finset.mem_univ _⟩

/-- Gibbs probability distribution $\pi(x) = \exp(-\mathcal{H}(x)/T) / Z(d, T, h)$ of the
Curie–Weiss model (for positive temperature `0 < T` where division by `T` is non-degenerate). -/
noncomputable def curieWeissGibbs (d : ℕ) (T h : ℝ)
    (x : CoordSpace fun _ : Fin d ↦ Bool) : ℝ :=
  Real.exp (-(1 / T) * curieWeissHamiltonian d h x) / curieWeissPartition d T h

lemma curieWeissGibbs_def (d : ℕ) (T h : ℝ) (x : CoordSpace fun _ : Fin d ↦ Bool) :
    curieWeissGibbs d T h x =
      Real.exp (-(1 / T) * curieWeissHamiltonian d h x) / curieWeissPartition d T h := rfl

/-- Every configuration has strictly positive Gibbs probability. -/
theorem curieWeissGibbs_pos (d : ℕ) (T h : ℝ) (x : CoordSpace fun _ : Fin d ↦ Bool) :
    0 < curieWeissGibbs d T h x :=
  div_pos (Real.exp_pos _) (curieWeissPartition_pos d T h)

/-- `curieWeissGibbs d T h` is a full-support probability distribution on
`CoordSpace fun _ : Fin d ↦ Bool`. -/
theorem isFullSupportProbDist_curieWeissGibbs (d : ℕ) (T h : ℝ) :
    IsFullSupportProbDist (curieWeissGibbs d T h) := by
  refine isFullSupportProbDist_iff.mpr
    ⟨isProbDist_iff.mpr ⟨fun x ↦ (curieWeissGibbs_pos d T h x).le, ?_⟩, curieWeissGibbs_pos d T h⟩
  simp_rw [curieWeissGibbs_def, ← Finset.sum_div, ← curieWeissPartition_def]
  exact div_self (curieWeissPartition_pos d T h).ne'

/-- Single-coordinate Metropolis–Glauber transition matrix for the Curie–Weiss model on
`CoordSpace fun _ : Fin d ↦ Bool` (row-stochastic in the positive-temperature domain `1 ≤ d` and
`0 < T`). -/
noncomputable def curieWeissTransition (d : ℕ) (T h : ℝ) :
    Matrix (CoordSpace fun _ : Fin d ↦ Bool) (CoordSpace fun _ : Fin d ↦ Bool) ℝ :=
  Matrix.of fun x y ↦
    if x = y then
      1 - ∑ z : CoordSpace (fun _ : Fin d ↦ Bool) with z ≠ x,
        if ∃ i : Fin d, z = flipCoord x i then
          (1 / (d : ℝ)) * Real.exp (-(1 / T) *
            max (curieWeissHamiltonian d h z - curieWeissHamiltonian d h x) 0)
        else 0
    else if ∃ i : Fin d, y = flipCoord x i then
      (1 / (d : ℝ)) * Real.exp (-(1 / T) *
        max (curieWeissHamiltonian d h y - curieWeissHamiltonian d h x) 0)
    else 0

private noncomputable def curieWeissOffDiag (d : ℕ) (T h : ℝ)
    (x y : CoordSpace fun _ : Fin d ↦ Bool) : ℝ :=
  if ∃ i : Fin d, y = flipCoord x i then
    (1 / (d : ℝ)) * Real.exp (-(1 / T) *
      max (curieWeissHamiltonian d h y - curieWeissHamiltonian d h x) 0)
  else 0

lemma curieWeissTransition_def (d : ℕ) (T h : ℝ) :
    curieWeissTransition d T h =
      Matrix.of fun x y ↦
        if x = y then
          1 - ∑ z : CoordSpace (fun _ : Fin d ↦ Bool) with z ≠ x,
            if ∃ i : Fin d, z = flipCoord x i then
              (1 / (d : ℝ)) * Real.exp (-(1 / T) *
                max (curieWeissHamiltonian d h z - curieWeissHamiltonian d h x) 0)
            else 0
        else if ∃ i : Fin d, y = flipCoord x i then
          (1 / (d : ℝ)) * Real.exp (-(1 / T) *
            max (curieWeissHamiltonian d h y - curieWeissHamiltonian d h x) 0)
        else 0 := rfl

private lemma curieWeissTransition_apply_eq (d : ℕ) (T h : ℝ)
    (x y : CoordSpace fun _ : Fin d ↦ Bool) :
    curieWeissTransition d T h x y =
      if x = y then
        1 - ∑ z : CoordSpace (fun _ : Fin d ↦ Bool) with z ≠ x, curieWeissOffDiag d T h x z
      else curieWeissOffDiag d T h x y := rfl

/-- Evaluation of `curieWeissTransition` at a single-coordinate flip `flipCoord x i`. -/
lemma curieWeissTransition_apply_flipCoord (d : ℕ) (T h : ℝ)
    (x : CoordSpace fun _ : Fin d ↦ Bool) (i : Fin d) :
    curieWeissTransition d T h x (flipCoord x i) =
      (1 / (d : ℝ)) * Real.exp (-(1 / T) *
        max (curieWeissHamiltonian d h (flipCoord x i) - curieWeissHamiltonian d h x) 0) := by
  rw [curieWeissTransition_apply_eq]
  have hne : x ≠ flipCoord x i := (flipCoord_ne_self x i).symm
  simp only [hne, ↓reduceIte, curieWeissOffDiag]
  have hex : ∃ j : Fin d, flipCoord x i = flipCoord x j := ⟨i, rfl⟩
  simp [hex]

/-- Evaluation of `curieWeissTransition` off the diagonal when `y` is not a single-spin flip of
`x`. -/
lemma curieWeissTransition_apply_of_ne_of_not_flip (d : ℕ) (T h : ℝ)
    {x y : CoordSpace fun _ : Fin d ↦ Bool} (hne : x ≠ y)
    (hnflip : ¬ ∃ i : Fin d, y = flipCoord x i) :
    curieWeissTransition d T h x y = 0 := by
  rw [curieWeissTransition_apply_eq]; simp [hne, curieWeissOffDiag, hnflip]

private lemma sum_curieWeissOffDiag_ne (d : ℕ) (T h : ℝ)
    (x : CoordSpace fun _ : Fin d ↦ Bool) :
    (∑ z : CoordSpace (fun _ : Fin d ↦ Bool) with z ≠ x, curieWeissOffDiag d T h x z) =
      ∑ i : Fin d, (1 / (d : ℝ)) * Real.exp (-(1 / T) *
        max (curieWeissHamiltonian d h (flipCoord x i) - curieWeissHamiltonian d h x) 0) := by
  have hsub : (∑ z : CoordSpace (fun _ : Fin d ↦ Bool) with z ≠ x,
      curieWeissOffDiag d T h x z) =
      ∑ z ∈ Finset.univ.image (flipCoord x), curieWeissOffDiag d T h x z := by
    refine Finset.sum_bij_ne_zero (fun z _ _ ↦ z) ?_ (fun _ _ _ _ _ _ h ↦ h) ?_ (fun _ _ _ ↦ rfl)
    · intro z _ hne
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      by_contra hn
      exact hne (by simp [curieWeissOffDiag, show ¬ ∃ i, z = flipCoord x i from
        fun ⟨i, hi⟩ ↦ hn ⟨i, hi.symm⟩])
    · intro z hz hne
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hz
      rcases hz with ⟨i, rfl⟩
      exact ⟨flipCoord x i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, flipCoord_ne_self x i⟩,
        hne, rfl⟩
  rw [hsub, Finset.sum_image (fun a _ b _ hab ↦ flipCoord_injective x hab)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [curieWeissOffDiag, show ∃ j : Fin d, flipCoord x i = flipCoord x j from ⟨i, rfl⟩,
    ↓reduceIte]

private lemma curieWeissTransition_row_sum (d : ℕ) (T h : ℝ)
    (x : CoordSpace fun _ : Fin d ↦ Bool) :
    ∑ y : CoordSpace (fun _ : Fin d ↦ Bool), curieWeissTransition d T h x y = 1 := by
  classical
  rw [← Finset.add_sum_erase Finset.univ (curieWeissTransition d T h x) (Finset.mem_univ x)]
  have herase : Finset.univ.erase x =
      Finset.univ.filter (fun y : CoordSpace (fun _ : Fin d ↦ Bool) ↦ y ≠ x) := by
    ext y; simp [Finset.mem_erase, ne_comm]
  have hdiag : curieWeissTransition d T h x x =
      1 - ∑ z : CoordSpace (fun _ : Fin d ↦ Bool) with z ≠ x, curieWeissOffDiag d T h x z := by
    rw [curieWeissTransition_apply_eq]; simp
  have hoff : (∑ y ∈ Finset.univ.erase x, curieWeissTransition d T h x y) =
      ∑ z : CoordSpace (fun _ : Fin d ↦ Bool) with z ≠ x, curieWeissOffDiag d T h x z := by
    rw [herase]; refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hne : x ≠ y := (Finset.mem_filter.mp hy).2.symm
    rw [curieWeissTransition_apply_eq]; simp [hne]
  rw [hdiag, hoff, sub_add_cancel]

/-- For `1 ≤ d` and `0 < T` (the positive-temperature domain where division by `T` is well-defined
and off-diagonal acceptance rates do not exceed `1 / d`), the Curie–Weiss Metropolis–Glauber matrix
is row-stochastic. -/
theorem isStochasticMatrix_curieWeissTransition {d : ℕ} (hd : 1 ≤ d) {T : ℝ} (hT : 0 < T)
    (h : ℝ) : IsStochasticMatrix (curieWeissTransition d T h) := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun x y ↦ ?_, curieWeissTransition_row_sum d T h⟩
  by_cases hxy : x = y
  · subst hxy; rw [curieWeissTransition_apply_eq]
    simp only [↓reduceIte, sub_nonneg, sum_curieWeissOffDiag_ne]
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hterm : ∀ i : Fin d, (1 / (d : ℝ)) * Real.exp (-(1 / T) *
        max (curieWeissHamiltonian d h (flipCoord x i) - curieWeissHamiltonian d h x) 0) ≤
        1 / (d : ℝ) := fun i ↦ by
      have hexp : Real.exp (-(1 / T) * max (curieWeissHamiltonian d h (flipCoord x i) -
          curieWeissHamiltonian d h x) 0) ≤ 1 := Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (one_div_nonneg.mpr hT.le))
          (le_max_right _ _))
      simpa using mul_le_mul_of_nonneg_left hexp (one_div_nonneg.mpr hd_pos.le)
    calc
      ∑ i : Fin d, (1 / (d : ℝ)) * Real.exp (-(1 / T) *
          max (curieWeissHamiltonian d h (flipCoord x i) - curieWeissHamiltonian d h x) 0)
        ≤ ∑ _ : Fin d, (1 / (d : ℝ)) := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = 1 := by simp [Finset.sum_const, mul_inv_cancel₀ hd_pos.ne']
  · rw [curieWeissTransition_apply_eq]
    simp only [hxy, ↓reduceIte, curieWeissOffDiag]
    split_ifs <;> [positivity; exact le_rfl]

/-- Detailed balance for the Curie–Weiss Metropolis–Glauber chain with respect to the Gibbs
distribution `curieWeissGibbs d T h`. -/
theorem curieWeiss_detailed_balance (d : ℕ) (T h : ℝ)
    (x y : CoordSpace fun _ : Fin d ↦ Bool) :
    curieWeissGibbs d T h x * curieWeissTransition d T h x y =
      curieWeissGibbs d T h y * curieWeissTransition d T h y x := by
  by_cases hxy : x = y
  · subst hxy; rfl
  · by_cases hflip : ∃ i : Fin d, y = flipCoord x i
    · rcases hflip with ⟨i, rfl⟩
      rw [curieWeissTransition_apply_flipCoord,
        show curieWeissTransition d T h (flipCoord x i) x =
          curieWeissTransition d T h (flipCoord x i) (flipCoord (flipCoord x i) i) by
            rw [flipCoord_flipCoord],
        curieWeissTransition_apply_flipCoord, flipCoord_flipCoord, curieWeissGibbs_def,
        curieWeissGibbs_def]
      set Hx := curieWeissHamiltonian d h x
      set Hy := curieWeissHamiltonian d h (flipCoord x i)
      have hmax : -(1 / T) * Hx + -(1 / T) * max (Hy - Hx) 0 =
          -(1 / T) * Hy + -(1 / T) * max (Hx - Hy) 0 := by
        rcases le_total Hx Hy with hle | hle
        · rw [max_eq_left (sub_nonneg.mpr hle), max_eq_right (sub_nonpos.mpr hle)]; ring
        · rw [max_eq_right (sub_nonpos.mpr hle), max_eq_left (sub_nonneg.mpr hle)]; ring
      have hexp : Real.exp (-(1 / T) * Hx) * Real.exp (-(1 / T) * max (Hy - Hx) 0) =
          Real.exp (-(1 / T) * Hy) * Real.exp (-(1 / T) * max (Hx - Hy) 0) := by
        rw [← Real.exp_add, hmax, Real.exp_add]
      linear_combination ((1 / (d : ℝ)) / curieWeissPartition d T h) * hexp
    · have hflip_symm : ¬ ∃ i : Fin d, x = flipCoord y i := fun ⟨i, hi⟩ ↦
        hflip ⟨i, ((flipCoord_eq_iff y x i).mp hi.symm).symm⟩
      rw [curieWeissTransition_apply_of_ne_of_not_flip d T h hxy hflip,
        curieWeissTransition_apply_of_ne_of_not_flip d T h (Ne.symm hxy) hflip_symm,
        mul_zero, mul_zero]

/-- `curieWeissGibbs d T h` is a reversible measure for `curieWeissTransition d T h`. -/
theorem isReversibleMeasure_curieWeissTransition (d : ℕ) (T h : ℝ) :
    IsReversibleMeasure (curieWeissTransition d T h) (curieWeissGibbs d T h) :=
  (isReversibleMeasure_iff _ _).mpr (curieWeiss_detailed_balance d T h)

/-- For `1 ≤ d` and `0 < T`, `curieWeissGibbs d T h` is a stationary distribution of
`curieWeissTransition d T h`. -/
theorem isStationaryMeasure_curieWeissTransition {d : ℕ} (hd : 1 ≤ d) {T : ℝ} (hT : 0 < T)
    (h : ℝ) : IsStationaryMeasure (curieWeissTransition d T h) (curieWeissGibbs d T h) :=
  (isReversibleMeasure_curieWeissTransition d T h).isStationaryMeasure
    (isStochasticMatrix_curieWeissTransition hd hT h)

/-- For `1 ≤ d`, every single-coordinate flip transition in `curieWeissTransition d T h` has
strictly positive probability. -/
theorem curieWeissTransition_flipCoord_pos {d : ℕ} (hd : 1 ≤ d) (T h : ℝ)
    (x : CoordSpace fun _ : Fin d ↦ Bool) (i : Fin d) :
    0 < curieWeissTransition d T h x (flipCoord x i) := by
  rw [curieWeissTransition_apply_flipCoord]
  exact mul_pos (one_div_pos.mpr (Nat.cast_pos.mpr hd)) (Real.exp_pos _)

end CurieWeiss

/-! ### 2. Bernoulli–Laplace Level Model and Khare–Zhou Eigenvalues -/

section BernoulliLaplace

/-- Level state space $\mathcal{X} = \{ x \in \mathbb{N}^d : (\forall i,\, x_i \le l_i) \land
\sum_{i=1}^d x_i = N \}$ of the $d$-dimensional Bernoulli–Laplace level model with coordinate
capacities $l$ and total particle count $N$. -/
def BernoulliLaplaceState (d : ℕ) (l : Fin d → ℕ) (N : ℕ) : Type :=
  { x : Fin d → ℕ // (∀ i, x i ≤ l i) ∧ ∑ i, x i = N }

/-- Decidable equality on `BernoulliLaplaceState d l N`. -/
instance instDecidableEqBernoulliLaplaceState (d : ℕ) (l : Fin d → ℕ) (N : ℕ) :
    DecidableEq (BernoulliLaplaceState d l N) :=
  Subtype.instDecidableEq

@[ext] lemma BernoulliLaplaceState.ext {d : ℕ} {l : Fin d → ℕ} {N : ℕ}
    {x y : BernoulliLaplaceState d l N} (h : ∀ i, x.1 i = y.1 i) : x = y :=
  Subtype.ext (funext h)

/-- Finite-type structure on `BernoulliLaplaceState d l N`. -/
instance instFintypeBernoulliLaplaceState (d : ℕ) (l : Fin d → ℕ) (N : ℕ) :
    Fintype (BernoulliLaplaceState d l N) :=
  Fintype.ofEquiv { y : ∀ i : Fin d, Fin (l i + 1) // ∑ i, (y i : ℕ) = N }
    { toFun := fun y ↦ ⟨fun i ↦ (y.1 i : ℕ), ⟨fun i ↦ Nat.lt_succ_iff.mp (y.1 i).isLt, y.2⟩⟩
      invFun := fun x ↦ ⟨fun i ↦ ⟨x.1 i, Nat.lt_succ_of_le (x.2.1 i)⟩, x.2.2⟩
      left_inv := fun y ↦ by ext1; ext i; rfl
      right_inv := fun x ↦ by ext i; rfl }

private def bernoulliLaplaceConsEquiv (d : ℕ) (l : Fin (d + 1) → ℕ) (N : ℕ) :
    BernoulliLaplaceState (d + 1) l N ≃
      Σ k : Fin (min (l 0) N + 1), BernoulliLaplaceState d (fun j ↦ l j.succ) (N - k.1) where
  toFun x :=
    have hx0_sum : x.1 0 + ∑ j : Fin d, x.1 j.succ = N := by
      simpa only [Fin.sum_univ_succ] using x.2.2
    ⟨⟨x.1 0, Nat.lt_succ_of_le (le_min (x.2.1 0) (Nat.le.intro hx0_sum))⟩,
      ⟨fun j ↦ x.1 j.succ, ⟨fun j ↦ x.2.1 j.succ, Nat.eq_sub_of_add_eq' hx0_sum⟩⟩⟩
  invFun p :=
    have hk_le : p.1.1 ≤ min (l 0) N := Nat.lt_succ_iff.mp p.1.isLt
    ⟨Fin.cons p.1.1 p.2.1,
      ⟨Fin.cases (le_trans hk_le (min_le_left _ _)) (fun j ↦ p.2.2.1 j),
        by
          rw [Fin.sum_univ_succ, Fin.cons_zero]
          simp only [Fin.cons_succ]
          have h2 := p.2.2.2
          omega⟩⟩
  left_inv x := by
    ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
  right_inv p := by
    ext1
    · ext; simp
    · ext j; simp

private lemma sum_prod_choose_bernoulliLaplaceState :
    ∀ (d : ℕ) (l : Fin d → ℕ) (N : ℕ),
      (∑ x : BernoulliLaplaceState d l N, ∏ i : Fin d, (l i).choose (x.1 i)) =
        (∑ i : Fin d, l i).choose N
  | 0, l, 0 => by
      let x₀ : BernoulliLaplaceState 0 l 0 := ⟨Fin.elim0, ⟨fun i ↦ i.elim0, rfl⟩⟩
      rw [Finset.sum_eq_single x₀]
      · simp
      · intro x _ hx; exact False.elim (hx (BernoulliLaplaceState.ext fun i ↦ i.elim0))
      · intro hmem; exact False.elim (hmem (Finset.mem_univ x₀))
  | 0, l, N + 1 => by
      have hempty : IsEmpty (BernoulliLaplaceState 0 l (N + 1)) :=
        ⟨fun x ↦ by have h := x.2.2; simp at h⟩
      simp
  | d + 1, l, N => by
      rw [← Equiv.sum_comp (bernoulliLaplaceConsEquiv d l N).symm, Fintype.sum_sigma]
      have hterm : ∀ k : Fin (min (l 0) N + 1),
          (∑ y : BernoulliLaplaceState d (fun j ↦ l j.succ) (N - k.1),
            ∏ i : Fin (d + 1),
              (l i).choose (((bernoulliLaplaceConsEquiv d l N).symm ⟨k, y⟩).1 i)) =
            (l 0).choose k.1 * (∑ j : Fin d, l j.succ).choose (N - k.1) := fun k ↦ by
        have hprod : ∀ y : BernoulliLaplaceState d (fun j ↦ l j.succ) (N - k.1),
            (∏ i : Fin (d + 1),
              (l i).choose (((bernoulliLaplaceConsEquiv d l N).symm ⟨k, y⟩).1 i)) =
            (l 0).choose k.1 * ∏ j : Fin d, (l j.succ).choose (y.1 j) := fun y ↦ by
          rw [Fin.prod_univ_succ]; rfl
        simp_rw [hprod, ← Finset.mul_sum,
          sum_prod_choose_bernoulliLaplaceState d (fun j ↦ l j.succ) (N - k.1)]
      simp_rw [hterm]
      rw [Fin.sum_univ_eq_sum_range
          (fun k ↦ (l 0).choose k * (∑ j : Fin d, l j.succ).choose (N - k)),
        Fin.sum_univ_succ, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun k hk hnot ↦ ?_
      have hgt : l 0 < k := by
        simp only [Finset.mem_range] at hk hnot; omega
      rw [Nat.choose_eq_zero_of_lt hgt, zero_mul]

/-- Multivariate hypergeometric stationary distribution
$\pi(x) = \bigl(\prod_{i=1}^d \binom{l_i}{x_i}\bigr) / \binom{\sum_{i=1}^d l_i}{N}$ on
`BernoulliLaplaceState d l N`. -/
noncomputable def bernoulliLaplaceLevelDist (d : ℕ) (l : Fin d → ℕ) (N : ℕ)
    (x : BernoulliLaplaceState d l N) : ℝ :=
  (∏ i : Fin d, ((l i).choose (x.1 i) : ℝ)) / (((∑ i : Fin d, l i).choose N : ℕ) : ℝ)

lemma bernoulliLaplaceLevelDist_def (d : ℕ) (l : Fin d → ℕ) (N : ℕ)
    (x : BernoulliLaplaceState d l N) :
    bernoulliLaplaceLevelDist d l N x =
      (∏ i : Fin d, ((l i).choose (x.1 i) : ℝ)) / (((∑ i : Fin d, l i).choose N : ℕ) : ℝ) := rfl

@[simp, grind =] lemma bernoulliLaplaceLevelDist_apply (d : ℕ) (l : Fin d → ℕ) (N : ℕ)
    (x : BernoulliLaplaceState d l N) :
    bernoulliLaplaceLevelDist d l N x =
      (∏ i : Fin d, ((l i).choose (x.1 i) : ℝ)) / (((∑ i : Fin d, l i).choose N : ℕ) : ℝ) := rfl

/-- When `N ≤ ∑ i, l i`, every configuration in `BernoulliLaplaceState d l N` has strictly positive
mass under `bernoulliLaplaceLevelDist d l N`. -/
theorem bernoulliLaplaceLevelDist_pos {d : ℕ} {l : Fin d → ℕ} {N : ℕ} (hN : N ≤ ∑ i, l i)
    (x : BernoulliLaplaceState d l N) : 0 < bernoulliLaplaceLevelDist d l N x := by
  rw [bernoulliLaplaceLevelDist_def]
  exact div_pos (Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (Nat.choose_pos (x.2.1 i)))
    (Nat.cast_pos.mpr (Nat.choose_pos hN))

/-- When `N ≤ ∑ i, l i`, the entries of `bernoulliLaplaceLevelDist d l N` sum to `1` by iterated
Vandermonde convolution. -/
theorem sum_bernoulliLaplaceLevelDist {d : ℕ} {l : Fin d → ℕ} {N : ℕ} (hN : N ≤ ∑ i, l i) :
    ∑ x : BernoulliLaplaceState d l N, bernoulliLaplaceLevelDist d l N x = 1 := by
  simp_rw [bernoulliLaplaceLevelDist_def, ← Finset.sum_div]
  have hden : (0 : ℝ) < (((∑ i : Fin d, l i).choose N : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hN)
  rw [div_eq_one_iff_eq hden.ne']
  exact_mod_cast sum_prod_choose_bernoulliLaplaceState d l N

/-- When `N ≤ ∑ i, l i`, `bernoulliLaplaceLevelDist d l N` is a full-support probability
distribution on `BernoulliLaplaceState d l N`. -/
theorem isFullSupportProbDist_bernoulliLaplaceLevelDist {d : ℕ} {l : Fin d → ℕ} {N : ℕ}
    (hN : N ≤ ∑ i, l i) : IsFullSupportProbDist (bernoulliLaplaceLevelDist d l N) :=
  isFullSupportProbDist_iff.mpr
    ⟨isProbDist_iff.mpr ⟨fun x ↦ (bernoulliLaplaceLevelDist_pos hN x).le,
      sum_bernoulliLaplaceLevelDist hN⟩, bernoulliLaplaceLevelDist_pos hN⟩

/-- Whenever `N ≤ ∑ i, l i`, the level state space `BernoulliLaplaceState d l N` is nonempty. -/
theorem bernoulliLaplaceState_nonempty {d : ℕ} {l : Fin d → ℕ} {N : ℕ} (hN : N ≤ ∑ i, l i) :
    Nonempty (BernoulliLaplaceState d l N) :=
  (isFullSupportProbDist_bernoulliLaplaceLevelDist hN).nonempty

/-- Khare–Zhou eigenvalue $\beta_n$ of polynomial degree $n$ for the Bernoulli–Laplace level model
with total capacity $L = \sum_{i=1}^d l_i$, total particle count $N$, and swap size $s$:
$\beta_n = \sum_{k=0}^n (-1)^k \binom{n}{k}
\frac{(N - s)_{[n - k]}\, s_{[k]}}{N_{[n - k]}\, (L - N)_{[k]}}$. -/
noncomputable def bernoulliLaplaceEigenvalue (L N s n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    (-1 : ℝ) ^ k * (n.choose k : ℝ) *
      ((Nat.descFactorial (N - s) (n - k) * Nat.descFactorial s k : ℕ) : ℝ) /
      ((Nat.descFactorial N (n - k) * Nat.descFactorial (L - N) k : ℕ) : ℝ)

lemma bernoulliLaplaceEigenvalue_def (L N s n : ℕ) :
    bernoulliLaplaceEigenvalue L N s n =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ k * (n.choose k : ℝ) *
          ((Nat.descFactorial (N - s) (n - k) * Nat.descFactorial s k : ℕ) : ℝ) /
          ((Nat.descFactorial N (n - k) * Nat.descFactorial (L - N) k : ℕ) : ℝ) := rfl

/-- The zeroth Khare–Zhou eigenvalue of the Bernoulli–Laplace level model equals `1`. -/
@[simp, grind =] theorem bernoulliLaplaceEigenvalue_zero (L N s : ℕ) :
    bernoulliLaplaceEigenvalue L N s 0 = 1 := by
  simp [bernoulliLaplaceEigenvalue_def]

/-- For `0 < N`, `N < L`, and `s ≤ N` (in particular whenever `1 ≤ s`, `s ≤ N`, and `s ≤ L - N`),
the first Khare–Zhou eigenvalue equals $1 - s L / (N (L - N))$. -/
theorem bernoulliLaplaceEigenvalue_one {L N s : ℕ} (hN : 0 < N) (hNL : N < L) (hsN : s ≤ N) :
    bernoulliLaplaceEigenvalue L N s 1 =
      1 - (s : ℝ) * (L : ℝ) / ((N : ℝ) * ((L : ℝ) - (N : ℝ))) := by
  rw [bernoulliLaplaceEigenvalue_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [pow_zero, pow_one, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, mul_one,
    Nat.sub_zero, Nat.sub_self, Nat.descFactorial_zero, Nat.descFactorial_one, one_mul,
    Nat.cast_sub hsN, Nat.cast_sub hNL.le]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hLN_ne : (L : ℝ) - (N : ℝ) ≠ 0 := sub_ne_zero.mpr (Nat.cast_lt.mpr hNL).ne'
  field_simp [hN_ne, hLN_ne]
  ring

/-- Concrete witness for the alternating sign in `bernoulliLaplaceEigenvalue`: at
$(L, N, s, n) = (4, 2, 1, 1)$, omitting $(-1)^k$ produces $1/2 + 1/2 = 1$ whereas the true linear
eigenvalue is $\beta_1 = 1 - 1 \cdot 4 / (2 \cdot 2) = 0$. -/
theorem bernoulliLaplaceUnsignedSum_four_two_one_one :
    (∑ k ∈ Finset.range 2,
      ((1 : ℕ).choose k : ℝ) *
        ((Nat.descFactorial (2 - 1) (1 - k) * Nat.descFactorial 1 k : ℕ) : ℝ) /
        ((Nat.descFactorial 2 (1 - k) * Nat.descFactorial (4 - 2) k : ℕ) : ℝ)) = 1 ∧
      bernoulliLaplaceEigenvalue 4 2 1 1 = 0 := by
  refine ⟨?_, ?_⟩
  · rw [Finset.sum_range_succ, Finset.sum_range_one]; norm_num
  · rw [bernoulliLaplaceEigenvalue_one (by omega) (by omega) (by omega)]; norm_num

/-- Product-cube specialization of the Bernoulli–Laplace multivariate hypergeometric stationary
distribution on `CoordSpace fun _ : Fin d ↦ Bool` (`l_1 = ⋯ = l_d = 1`, total particles `N = d`,
reservoir capacity `l_{d+1} = M`). -/
noncomputable def bernoulliLaplaceCubeDist (d M : ℕ)
    (x : CoordSpace fun _ : Fin d ↦ Bool) : ℝ :=
  (Nat.choose M (d - (Finset.univ.filter fun i : Fin d ↦ x i = true).card) : ℝ) /
    (Nat.choose (d + M) d : ℝ)

lemma bernoulliLaplaceCubeDist_def (d M : ℕ) (x : CoordSpace fun _ : Fin d ↦ Bool) :
    bernoulliLaplaceCubeDist d M x =
      (Nat.choose M (d - (Finset.univ.filter fun i : Fin d ↦ x i = true).card) : ℝ) /
        (Nat.choose (d + M) d : ℝ) := rfl

private lemma sum_bool_indicator_eq_filter_card {d : ℕ} (x : CoordSpace fun _ : Fin d ↦ Bool) :
    (∑ i : Fin d, if x i = true then 1 else 0) =
      (Finset.univ.filter fun i : Fin d ↦ x i = true).card := by
  rw [Finset.sum_boole]; simp

/-- Canonical equivalence between the binary hypercube `CoordSpace (fun _ : Fin d ↦ Bool)` and the
`(d + 1)`-coordinate Bernoulli–Laplace level state space with `d` unit-capacity coordinates,
reservoir capacity `M ≥ d`, and total particle count `N = d`. -/
def bernoulliLaplaceCubeEquiv {d M : ℕ} (hdM : d ≤ M) :
    (CoordSpace fun _ : Fin d ↦ Bool) ≃
      BernoulliLaplaceState (d + 1) (Fin.snoc (fun _ : Fin d ↦ 1) M) d where
  toFun x :=
    have hcard : (Finset.univ.filter fun i : Fin d ↦ x i = true).card ≤ d :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin d)
    ⟨Fin.snoc (fun i : Fin d ↦ if x i = true then 1 else 0)
        (d - (Finset.univ.filter fun i : Fin d ↦ x i = true).card),
      ⟨Fin.lastCases (by simp; omega) (fun i ↦ by simp; split_ifs <;> omega),
        by
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.snoc_castSucc, Fin.snoc_last, sum_bool_indicator_eq_filter_card]
          omega⟩⟩
  invFun y i := decide (y.1 (Fin.castSucc i) = 1)
  left_inv x := by
    ext i; simp only [Fin.snoc_castSucc]
    cases x i <;> simp
  right_inv y := by
    have h01 : ∀ i : Fin d,
        (if decide (y.1 (Fin.castSucc i) = 1) = true then 1 else 0) = y.1 (Fin.castSucc i) :=
      fun i ↦ by
        have hi : y.1 (Fin.castSucc i) ≤ 1 := by
          simpa only [Fin.snoc_castSucc] using y.2.1 (Fin.castSucc i)
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with h | h <;> simp [h]
    ext k; refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · have hsum : (∑ i : Fin d, y.1 (Fin.castSucc i)) + y.1 (Fin.last d) = d := by
        simpa only [Fin.sum_univ_castSucc] using y.2.2
      simp only [Fin.snoc_last, ← sum_bool_indicator_eq_filter_card, Finset.sum_congr rfl
        fun i _ ↦ h01 i]
      omega
    · simpa only [Fin.snoc_castSucc] using h01 i

@[simp, grind =] lemma bernoulliLaplaceCubeEquiv_apply_castSucc {d M : ℕ} (hdM : d ≤ M)
    (x : CoordSpace fun _ : Fin d ↦ Bool) (i : Fin d) :
    (bernoulliLaplaceCubeEquiv hdM x).1 (Fin.castSucc i) = if x i = true then 1 else 0 := by
  change Fin.snoc (α := fun _ ↦ ℕ) (fun j : Fin d ↦ if x j = true then 1 else 0)
    (d - (Finset.univ.filter fun j : Fin d ↦ x j = true).card) (Fin.castSucc i) = _
  exact Fin.snoc_castSucc _ _ i

@[simp, grind =] lemma bernoulliLaplaceCubeEquiv_apply_last {d M : ℕ} (hdM : d ≤ M)
    (x : CoordSpace fun _ : Fin d ↦ Bool) :
    (bernoulliLaplaceCubeEquiv hdM x).1 (Fin.last d) =
      d - (Finset.univ.filter fun i : Fin d ↦ x i = true).card := by
  change Fin.snoc (α := fun _ ↦ ℕ) (fun j : Fin d ↦ if x j = true then 1 else 0)
    (d - (Finset.univ.filter fun j : Fin d ↦ x j = true).card) (Fin.last d) = _
  exact Fin.snoc_last _ _

@[simp, grind =] lemma bernoulliLaplaceCubeEquiv_symm_apply {d M : ℕ} (hdM : d ≤ M)
    (y : BernoulliLaplaceState (d + 1) (Fin.snoc (fun _ : Fin d ↦ 1) M) d) (i : Fin d) :
    (bernoulliLaplaceCubeEquiv hdM).symm y i = decide (y.1 (Fin.castSucc i) = 1) := rfl

/-- Under `bernoulliLaplaceCubeEquiv hdM`, the `(d + 1)`-coordinate level distribution
`bernoulliLaplaceLevelDist` coincides pointwise with `bernoulliLaplaceCubeDist d M`. -/
theorem bernoulliLaplaceLevelDist_cubeEquiv {d M : ℕ} (hdM : d ≤ M)
    (x : CoordSpace fun _ : Fin d ↦ Bool) :
    bernoulliLaplaceLevelDist (d + 1) (Fin.snoc (fun _ : Fin d ↦ 1) M) d
        (bernoulliLaplaceCubeEquiv hdM x) =
      bernoulliLaplaceCubeDist d M x := by
  rw [bernoulliLaplaceLevelDist_def, bernoulliLaplaceCubeDist_def]
  have hsum : (∑ i : Fin (d + 1), Fin.snoc (α := fun _ ↦ ℕ) (fun _ : Fin d ↦ 1) M i) = d + M := by
    rw [Fin.sum_univ_castSucc]; simp
  have hprod : (∏ i : Fin (d + 1),
      (Nat.choose (Fin.snoc (α := fun _ ↦ ℕ) (fun _ : Fin d ↦ 1) M i)
        ((bernoulliLaplaceCubeEquiv hdM x).1 i) : ℝ)) =
      (M.choose (d - (Finset.univ.filter fun i : Fin d ↦ x i = true).card) : ℝ) := by
    rw [Fin.prod_univ_castSucc]
    have h1 : ∀ i : Fin d,
        (Nat.choose (Fin.snoc (α := fun _ ↦ ℕ) (fun _ : Fin d ↦ 1) M (Fin.castSucc i))
          ((bernoulliLaplaceCubeEquiv hdM x).1 (Fin.castSucc i)) : ℝ) = 1 := fun i ↦ by
      rw [Fin.snoc_castSucc, bernoulliLaplaceCubeEquiv_apply_castSucc]
      split_ifs <;> norm_num
    rw [Finset.prod_eq_one fun i _ ↦ h1 i, one_mul, Fin.snoc_last,
      bernoulliLaplaceCubeEquiv_apply_last]
  rw [hsum, hprod]

private def boolCubeEquivFinset (d : ℕ) :
    (CoordSpace fun _ : Fin d ↦ Bool) ≃ Finset (Fin d) where
  toFun x := Finset.univ.filter fun i : Fin d ↦ x i = true
  invFun S i := decide (i ∈ S)
  left_inv x := by ext i; by_cases h : x i = true <;> simp [h]
  right_inv S := by ext i; simp

/-- Every entry of `bernoulliLaplaceCubeDist d M` is nonnegative. -/
lemma bernoulliLaplaceCubeDist_nonneg (d M : ℕ) (x : CoordSpace fun _ : Fin d ↦ Bool) :
    0 ≤ bernoulliLaplaceCubeDist d M x := by
  rw [bernoulliLaplaceCubeDist_def]; positivity

/-- The entries of `bernoulliLaplaceCubeDist d M` sum to `1` via Vandermonde's identity. -/
theorem sum_bernoulliLaplaceCubeDist (d M : ℕ) :
    ∑ x : CoordSpace (fun _ : Fin d ↦ Bool), bernoulliLaplaceCubeDist d M x = 1 := by
  simp_rw [bernoulliLaplaceCubeDist_def, ← Finset.sum_div]
  have hdenom : (0 : ℝ) < (Nat.choose (d + M) d : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_right d M))
  rw [div_eq_one_iff_eq hdenom.ne']
  have hnat : ∑ x : CoordSpace (fun _ : Fin d ↦ Bool),
      Nat.choose M (d - (Finset.univ.filter fun i : Fin d ↦ x i = true).card) =
      Nat.choose (d + M) d := by
    have hcomp := Equiv.sum_comp (boolCubeEquivFinset d)
      (fun S : Finset (Fin d) ↦ Nat.choose M (d - S.card))
    have hleft : (∑ x : CoordSpace (fun _ : Fin d ↦ Bool),
        Nat.choose M (d - (Finset.univ.filter fun i : Fin d ↦ x i = true).card)) =
        ∑ S : Finset (Fin d), Nat.choose M (d - S.card) := by
      simpa [boolCubeEquivFinset] using hcomp
    have hmaps : ∀ S ∈ (Finset.univ : Finset (Finset (Fin d))), S.card ∈ Finset.range (d + 1) :=
      fun S _ ↦ Finset.mem_range.mpr
        (Nat.lt_succ_of_le (S.card_le_univ.trans_eq (Fintype.card_fin d)))
    rw [hleft, ← Finset.sum_fiberwise_of_maps_to hmaps
      (fun S : Finset (Fin d) ↦ Nat.choose M (d - S.card))]
    have hfib : ∀ k ∈ Finset.range (d + 1),
        (∑ S ∈ (Finset.univ : Finset (Finset (Fin d))) with S.card = k,
          Nat.choose M (d - S.card)) =
          d.choose k * M.choose (d - k) := fun k _ ↦ by
      have hcard :
          (Finset.univ.filter (fun S : Finset (Fin d) ↦ S.card = k)).card = d.choose k := by
        rw [show (Finset.univ.filter (fun S : Finset (Fin d) ↦ S.card = k)) =
            Finset.powersetCard k (Finset.univ : Finset (Fin d)) by
          ext S; simp [Finset.mem_powersetCard]]
        simp
      rw [Finset.sum_congr rfl (fun S hS ↦ by rw [(Finset.mem_filter.mp hS).2]),
        Finset.sum_const, smul_eq_mul, hcard]
    rw [Finset.sum_congr rfl hfib, Nat.add_choose_eq,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact_mod_cast hnat

/-- For all `d, M : ℕ`, `bernoulliLaplaceCubeDist d M` is a probability distribution. -/
theorem isProbDist_bernoulliLaplaceCubeDist (d M : ℕ) :
    IsProbDist (bernoulliLaplaceCubeDist d M) :=
  isProbDist_iff.mpr ⟨bernoulliLaplaceCubeDist_nonneg d M, sum_bernoulliLaplaceCubeDist d M⟩

/-- When `d ≤ M`, `bernoulliLaplaceCubeDist d M` is strictly positive everywhere. -/
theorem bernoulliLaplaceCubeDist_pos {d M : ℕ} (hdM : d ≤ M)
    (x : CoordSpace fun _ : Fin d ↦ Bool) : 0 < bernoulliLaplaceCubeDist d M x := by
  rw [bernoulliLaplaceCubeDist_def]
  exact div_pos (Nat.cast_pos.mpr (Nat.choose_pos ((Nat.sub_le d _).trans hdM)))
    (Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_right d M)))

/-- When `d ≤ M`, `bernoulliLaplaceCubeDist d M` is a full-support probability distribution. -/
theorem isFullSupportProbDist_bernoulliLaplaceCubeDist {d M : ℕ} (hdM : d ≤ M) :
    IsFullSupportProbDist (bernoulliLaplaceCubeDist d M) :=
  ⟨isProbDist_bernoulliLaplaceCubeDist d M, bernoulliLaplaceCubeDist_pos hdM⟩

end BernoulliLaplace

/-! ### 3. MCMC Total Variation Mixing -/

section MCMCMixing

variable {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

/-- Worst-case $n$-step total variation distance from equilibrium of the leave-$S$-out chain:
$\sup_{\nu} \|\nu (P_\pi^{(-S)})^n - \pi^{(-S)}\|_{\mathrm{TV}}$, defined via `Matrix.maxTvDist`. -/
noncomputable def leaveOutTVMixingDist (π : CoordSpace X → ℝ)
    (P : Matrix (CoordSpace X) (CoordSpace X) ℝ) (S : Finset I) (n : ℕ) : ℝ :=
  (leaveOutMatrix π P S).maxTvDist (marginalDist π (Finset.univ \ S)) n

lemma leaveOutTVMixingDist_def (π : CoordSpace X → ℝ)
    (P : Matrix (CoordSpace X) (CoordSpace X) ℝ) (S : Finset I) (n : ℕ) :
    leaveOutTVMixingDist π P S n =
      (leaveOutMatrix π P S).maxTvDist (marginalDist π (Finset.univ \ S)) n := rfl

/-- Under `IsFullSupportProbDist π`, `leaveOutTVMixingDist π P S n` equals the `Finset.univ.sup'`
maximum over all starting states $x^{(-S)} \in \mathcal{X}^{(-S)}$. -/
theorem leaveOutTVMixingDist_eq_sup' {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    (P : Matrix (CoordSpace X) (CoordSpace X) ℝ) (S : Finset I) (n : ℕ) :
    leaveOutTVMixingDist π P S n =
      Finset.univ.sup'
        (Finset.univ_nonempty_iff.mpr (hπ.marginalDist (Finset.univ \ S)).nonempty)
        fun x ↦ tvDistVec (((leaveOutMatrix π P S) ^ n) x) (marginalDist π (Finset.univ \ S)) := by
  have : Nonempty (SubCoordSpace X (Finset.univ \ S)) :=
    (hπ.marginalDist (Finset.univ \ S)).nonempty
  exact Matrix.maxTvDist_eq_sup' (leaveOutMatrix π P S) (marginalDist π (Finset.univ \ S)) n

/-- Nonnegativity of `leaveOutTVMixingDist`. -/
theorem leaveOutTVMixingDist_nonneg (π : CoordSpace X → ℝ)
    (P : Matrix (CoordSpace X) (CoordSpace X) ℝ) (S : Finset I) (n : ℕ) :
    0 ≤ leaveOutTVMixingDist π P S n :=
  Matrix.maxTvDist_nonneg (leaveOutMatrix π P S) (marginalDist π (Finset.univ \ S)) n

/-- Under `IsFullSupportProbDist π` and `IsStochasticMatrix P`, `leaveOutTVMixingDist π P S n ≤ 1`
for every step count `n`. -/
theorem leaveOutTVMixingDist_le_one {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P) (S : Finset I)
    (n : ℕ) : leaveOutTVMixingDist π P S n ≤ 1 := by
  have hQ : IsStochasticMatrix (leaveOutMatrix π P S) := isStochasticMatrix_leaveOutMatrix hπ hP S
  exact Matrix.maxTvDist_le_of_forall zero_le_one fun _ hν ↦
    tvDistVec_le_one ((hQ.pow n).vecMul_isProbDist hν)
      (isProbDist_marginalDist hπ.isProbDist (Finset.univ \ S))

/-- Antitonicity of `leaveOutTVMixingDist π P S` in the step count `n` when `π` has full support
and is stationary for row-stochastic `P`. -/
theorem leaveOutTVMixingDist_anti {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P)
    (hstat : IsStationaryMeasure P π) (S : Finset I) :
    Antitone (leaveOutTVMixingDist π P S) :=
  Matrix.maxTvDist_antitone (isStochasticMatrix_leaveOutMatrix hπ hP S)
    (isStationaryMeasure_leaveOutMatrix hπ hstat S)

/-- One-step contraction of `leaveOutTVMixingDist`: when `π` has full support and is stationary
for row-stochastic `P`, `leaveOutTVMixingDist π P S (n + 1) ≤ leaveOutTVMixingDist π P S n`. -/
theorem leaveOutTVMixingDist_succ_le {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P)
    (hstat : IsStationaryMeasure P π) (S : Finset I) (n : ℕ) :
    leaveOutTVMixingDist π P S (n + 1) ≤ leaveOutTVMixingDist π P S n :=
  leaveOutTVMixingDist_anti hπ hP hstat S (Nat.le_succ n)

end MCMCMixing

/-! ### 4. Coupled All-Coordinate Flip Chain -/

section CoupledFlip

private lemma isStochasticMatrix_involution_mix {α : Type*} [Fintype α] [DecidableEq α]
    (σ : α → α) {π : α → ℝ} (hπ_nn : ∀ x, 0 ≤ π x) (hπ_sum : ∑ x, π x = 1)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    IsStochasticMatrix (Matrix.of fun x y ↦ (1 - t) * (if y = σ x then 1 else 0) + t * π y) := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun x y ↦ add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (by split_ifs <;> norm_num))
    (mul_nonneg ht.1 (hπ_nn y)), fun x ↦ ?_⟩
  simp_rw [Matrix.of_apply, Finset.sum_add_distrib, ← Finset.mul_sum, hπ_sum]
  have h1 : (∑ y : α, if y = σ x then (1 : ℝ) else 0) = 1 := by simp
  rw [h1]; ring

private lemma isStationaryMeasure_involution_mix {α : Type*} [Fintype α] [DecidableEq α]
    {σ : α → α} (hσ : Function.Involutive σ) {π : α → ℝ} (hπ_inv : ∀ x, π (σ x) = π x)
    (hπ_sum : ∑ x, π x = 1) (t : ℝ) :
    IsStationaryMeasure
      (Matrix.of fun x y ↦ (1 - t) * (if y = σ x then 1 else 0) + t * π y) π := by
  rw [isStationaryMeasure_iff]; ext y
  simp only [vecMul, dotProduct, Matrix.of_apply]
  have hswap : ∀ x : α, (if y = σ x then (1 : ℝ) else 0) = if x = σ y then 1 else 0 := fun x ↦ by
    have heq : y = σ x ↔ x = σ y := ⟨fun h ↦ by rw [h, hσ x], fun h ↦ by rw [h, hσ y]⟩
    simp only [heq]
  have hrow : (∑ x : α, π x * ((1 - t) * (if y = σ x then 1 else 0) + t * π y)) =
      (1 - t) * (∑ x : α, π x * (if x = σ y then 1 else 0)) + t * π y * ∑ x : α, π x := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [hswap x]; ring
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
  have hs : (∑ x : α, π x * (if x = σ y then (1 : ℝ) else 0)) = π (σ y) := by
    rw [Finset.sum_eq_single (σ y)]
    · simp
    · intro x _ hx; simp [hx]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  rw [hrow, hs, hπ_inv y, hπ_sum]; ring

/-- Uniform product probability distribution $x \mapsto 2^{-d}$ on
`CoordSpace fun _ : Fin d ↦ Bool`. -/
noncomputable def uniformBoolCubeDist (d : ℕ) : (CoordSpace fun _ : Fin d ↦ Bool) → ℝ :=
  fun _ ↦ (1 / 2 : ℝ) ^ d

lemma uniformBoolCubeDist_def (d : ℕ) :
    uniformBoolCubeDist d = fun _ ↦ (1 / 2 : ℝ) ^ d := rfl

@[simp, grind =] lemma uniformBoolCubeDist_apply (d : ℕ)
    (x : CoordSpace fun _ : Fin d ↦ Bool) : uniformBoolCubeDist d x = (1 / 2 : ℝ) ^ d := rfl

/-- `uniformBoolCubeDist d` is strictly positive everywhere. -/
lemma uniformBoolCubeDist_pos (d : ℕ) (x : CoordSpace fun _ : Fin d ↦ Bool) :
    0 < uniformBoolCubeDist d x := by rw [uniformBoolCubeDist_apply]; positivity

/-- `uniformBoolCubeDist d` is a full-support probability distribution on
`CoordSpace fun _ : Fin d ↦ Bool`. -/
theorem isFullSupportProbDist_uniformBoolCubeDist (d : ℕ) :
    IsFullSupportProbDist (uniformBoolCubeDist d) := by
  refine isFullSupportProbDist_iff.mpr
    ⟨isProbDist_iff.mpr ⟨fun x ↦ (uniformBoolCubeDist_pos d x).le, ?_⟩, uniformBoolCubeDist_pos d⟩
  simp only [uniformBoolCubeDist_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
  rw [one_div, inv_pow]; push_cast
  rw [mul_inv_cancel₀ (pow_ne_zero d (by norm_num : (2 : ℝ) ≠ 0))]

/-- `uniformBoolCubeDist d` has product form on `CoordSpace fun _ : Fin d ↦ Bool`. -/
theorem isProductProbDist_uniformBoolCubeDist (d : ℕ) :
    IsProductProbDist (uniformBoolCubeDist d) := by
  rw [isProductProbDist_iff]
  refine ⟨fun _ _ ↦ (1 / 2 : ℝ), fun _ ↦ isProbDist_iff.mpr ⟨fun _ ↦ by norm_num, by simp⟩,
    fun x ↦ ?_⟩
  simp only [uniformBoolCubeDist_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Simultaneous bit-flip map `x ↦ (i ↦ !x i)` on `CoordSpace fun _ : Fin d ↦ Bool`. -/
def allFlip {d : ℕ} (x : CoordSpace fun _ : Fin d ↦ Bool) :
    CoordSpace fun _ : Fin d ↦ Bool :=
  fun i ↦ !x i

lemma allFlip_def {d : ℕ} (x : CoordSpace fun _ : Fin d ↦ Bool) :
    allFlip x = fun i ↦ !x i := rfl

@[simp, grind =] lemma allFlip_apply {d : ℕ} (x : CoordSpace fun _ : Fin d ↦ Bool) (i : Fin d) :
    allFlip x i = !x i := rfl

@[simp, grind =] lemma allFlip_allFlip {d : ℕ} (x : CoordSpace fun _ : Fin d ↦ Bool) :
    allFlip (allFlip x) = x := by ext i; simp

/-- `allFlip` is an involution. -/
lemma allFlip_involutive (d : ℕ) :
    Function.Involutive (allFlip (d := d)) := fun x ↦ allFlip_allFlip x

/-- Coupled all-coordinate flip transition matrix with uniform mixing weight `p`:
$P(x, y) = (1 - p) \mathbf{1}_{y = \overline{x}} + p \cdot 2^{-d}$. -/
noncomputable def coupledFlipMatrix (d : ℕ) (p : ℝ) :
    Matrix (CoordSpace fun _ : Fin d ↦ Bool) (CoordSpace fun _ : Fin d ↦ Bool) ℝ :=
  Matrix.of fun x y ↦ (1 - p) * (if y = allFlip x then 1 else 0) + p * uniformBoolCubeDist d y

lemma coupledFlipMatrix_def (d : ℕ) (p : ℝ) :
    coupledFlipMatrix d p =
      Matrix.of fun x y ↦
        (1 - p) * (if y = allFlip x then 1 else 0) + p * uniformBoolCubeDist d y := rfl

@[simp, grind =] lemma coupledFlipMatrix_apply (d : ℕ) (p : ℝ)
    (x y : CoordSpace fun _ : Fin d ↦ Bool) :
    coupledFlipMatrix d p x y =
      (1 - p) * (if y = allFlip x then 1 else 0) + p * uniformBoolCubeDist d y := rfl

/-- For `p ∈ Set.Ioo 0 1`, every entry of `coupledFlipMatrix d p` is strictly positive. -/
theorem coupledFlipMatrix_pos (d : ℕ) {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (x y : CoordSpace fun _ : Fin d ↦ Bool) : 0 < coupledFlipMatrix d p x y := by
  rw [coupledFlipMatrix_apply]
  have h1 : 0 ≤ (1 - p) * (if y = allFlip x then (1 : ℝ) else 0) :=
    mul_nonneg (sub_nonneg.mpr hp.2.le) (by split_ifs <;> norm_num)
  linarith [mul_pos hp.1 (uniformBoolCubeDist_pos d y)]

/-- For `p ∈ Set.Icc 0 1`, `coupledFlipMatrix d p` is row-stochastic. -/
theorem isStochasticMatrix_coupledFlipMatrix (d : ℕ) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    IsStochasticMatrix (coupledFlipMatrix d p) := by
  have hπ := isFullSupportProbDist_uniformBoolCubeDist d
  simpa only [coupledFlipMatrix_def] using
    isStochasticMatrix_involution_mix (allFlip (d := d)) hπ.isProbDist.nonneg
      hπ.isProbDist.sum_eq_one hp

/-- `uniformBoolCubeDist d` is a stationary distribution for `coupledFlipMatrix d p`. -/
theorem isStationaryMeasure_coupledFlipMatrix (d : ℕ) (p : ℝ) :
    IsStationaryMeasure (coupledFlipMatrix d p) (uniformBoolCubeDist d) := by
  have hπ := isFullSupportProbDist_uniformBoolCubeDist d
  simpa only [coupledFlipMatrix_def] using
    isStationaryMeasure_involution_mix (allFlip_involutive d) (fun _ ↦ rfl)
      hπ.isProbDist.sum_eq_one p

/-- Canonical coordinate equivalence identifying `SubCoordSpace (fun _ : Fin d ↦ Bool) S` with
`CoordSpace (fun _ : Fin S.card ↦ Bool)` along the order-preserving bijection `S.equivFin`. -/
noncomputable def subCoordBoolFinEquiv {d : ℕ} (S : Finset (Fin d)) :
    SubCoordSpace (fun _ : Fin d ↦ Bool) S ≃ CoordSpace (fun _ : Fin S.card ↦ Bool) where
  toFun xS k := xS (S.equivFin.symm k)
  invFun z j := z (S.equivFin j)
  left_inv xS := funext fun j ↦ congrArg xS (S.equivFin.symm_apply_apply j)
  right_inv z := funext fun k ↦ congrArg z (S.equivFin.apply_symm_apply k)

@[simp, grind =] lemma subCoordBoolFinEquiv_apply {d : ℕ} (S : Finset (Fin d))
    (xS : SubCoordSpace (fun _ : Fin d ↦ Bool) S) (k : Fin S.card) :
    subCoordBoolFinEquiv S xS k = xS (S.equivFin.symm k) := rfl

@[simp, grind =] lemma subCoordBoolFinEquiv_symm_apply {d : ℕ} (S : Finset (Fin d))
    (z : CoordSpace (fun _ : Fin S.card ↦ Bool)) (j : ↥S) :
    (subCoordBoolFinEquiv S).symm z j = z (S.equivFin j) := rfl

/-- Every coordinate marginal of `uniformBoolCubeDist d` on `S` is uniform with weight
`(1 / 2) ^ S.card`. -/
theorem marginalDist_uniformBoolCubeDist (d : ℕ) (S : Finset (Fin d))
    (xS : SubCoordSpace (fun _ : Fin d ↦ Bool) S) :
    marginalDist (uniformBoolCubeDist d) S xS = (1 / 2 : ℝ) ^ S.card := by
  rw [marginalDist_eq_sum_compl]
  have hcard_le : S.card ≤ d := S.card_le_univ.trans_eq (Fintype.card_fin d)
  have hsdiff : (Finset.univ \ S).card = d - S.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
  simp only [uniformBoolCubeDist_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_coe, hsdiff, nsmul_eq_mul]
  have hpow : (1 / 2 : ℝ) ^ d = (1 / 2 : ℝ) ^ S.card * (1 / 2 : ℝ) ^ (d - S.card) := by
    rw [← pow_add, Nat.add_sub_of_le hcard_le]
  rw [hpow]
  have hcancel : ((2 ^ (d - S.card) : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (d - S.card) = 1 := by
    rw [one_div, inv_pow]; push_cast
    exact mul_inv_cancel₀ (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0))
  linear_combination ((1 / 2 : ℝ) ^ S.card) * hcancel

private lemma marginalDistCoord_uniformBoolCubeDist (d : ℕ) (i : Fin d) (b : Bool) :
    marginalDistCoord (uniformBoolCubeDist d) i b = 1 / 2 := by
  rw [marginalDistCoord_apply, marginalDist_uniformBoolCubeDist, Finset.card_singleton, pow_one]

/-- Pointwise evaluation of `keepInMatrix (uniformBoolCubeDist d) (coupledFlipMatrix d p) S`:
projecting the coupled flip chain onto any subset `S` yields the coupled flip kernel on `S`. -/
theorem keepInMatrix_coupledFlipMatrix_apply (d : ℕ) (p : ℝ) (S : Finset (Fin d))
    (xS yS : SubCoordSpace (fun _ : Fin d ↦ Bool) S) :
    keepInMatrix (uniformBoolCubeDist d) (coupledFlipMatrix d p) S xS yS =
      (1 - p) * (if yS = (fun j : ↥S ↦ !xS j) then 1 else 0) + p * (1 / 2 : ℝ) ^ S.card := by
  rw [keepInMatrix_apply]
  have hinner : ∀ x ∈ Finset.univ.filter
      (fun x : CoordSpace (fun _ : Fin d ↦ Bool) ↦ S.restrict x = xS),
      (∑ y : CoordSpace (fun _ : Fin d ↦ Bool) with S.restrict y = yS,
        uniformBoolCubeDist d x * coupledFlipMatrix d p x y) =
      uniformBoolCubeDist d x *
        ((1 - p) * (if yS = (fun j : ↥S ↦ !xS j) then 1 else 0) +
          p * (1 / 2 : ℝ) ^ S.card) := fun x hx ↦ by
    have hxS : S.restrict x = xS := (Finset.mem_filter.mp hx).2
    simp_rw [coupledFlipMatrix_apply, mul_add, Finset.sum_add_distrib]
    have h1 : (∑ y : CoordSpace (fun _ : Fin d ↦ Bool) with S.restrict y = yS,
        uniformBoolCubeDist d x * ((1 - p) * (if y = allFlip x then 1 else 0))) =
        uniformBoolCubeDist d x *
          ((1 - p) * (if yS = (fun j : ↥S ↦ !xS j) then 1 else 0)) := by
      rw [← Finset.mul_sum, ← Finset.mul_sum]; congr 2
      have hflip_rest : S.restrict (allFlip x) = fun j : ↥S ↦ !xS j := by
        ext j; simp [← hxS]
      by_cases hy : yS = fun j : ↥S ↦ !xS j
      · simp only [hy, ↓reduceIte]
        rw [Finset.sum_eq_single (allFlip x)]
        · simp
        · intro y _ hne; simp [hne]
        · intro hm
          exact False.elim (hm (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hflip_rest⟩))
      · simp only [hy, ↓reduceIte]
        exact Finset.sum_eq_zero fun y hyf ↦ by
          have hne : y ≠ allFlip x := fun h ↦ hy (by
            rw [← (Finset.mem_filter.mp hyf).2, h, hflip_rest])
          simp [hne]
    have h2 : (∑ y : CoordSpace (fun _ : Fin d ↦ Bool) with S.restrict y = yS,
        uniformBoolCubeDist d x * (p * uniformBoolCubeDist d y)) =
        uniformBoolCubeDist d x * (p * (1 / 2 : ℝ) ^ S.card) := by
      simp_rw [← mul_assoc, ← Finset.mul_sum]
      rw [← marginalDist_apply (uniformBoolCubeDist d) S yS, marginalDist_uniformBoolCubeDist]
    rw [h1, h2]
  have hnz : marginalDist (uniformBoolCubeDist d) S xS ≠ 0 :=
    ((isFullSupportProbDist_uniformBoolCubeDist d).marginalDist S).ne_zero xS
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul, ← marginalDist_apply (uniformBoolCubeDist d) S,
    mul_div_cancel_left₀ _ hnz]

/-- Keep-$S$-in projection closure: for every coordinate subset `S : Finset (Fin d)`,
`keepInMatrix (uniformBoolCubeDist d) (coupledFlipMatrix d p) S` is `coupledFlipMatrix S.card p`
reindexed along `subCoordBoolFinEquiv S`. -/
theorem keepInMatrix_coupledFlipMatrix_eq (d : ℕ) (p : ℝ) (S : Finset (Fin d)) :
    keepInMatrix (uniformBoolCubeDist d) (coupledFlipMatrix d p) S =
      Matrix.reindex (subCoordBoolFinEquiv S).symm (subCoordBoolFinEquiv S).symm
        (coupledFlipMatrix S.card p) := by
  ext xS yS
  rw [keepInMatrix_coupledFlipMatrix_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_symm, coupledFlipMatrix_apply, uniformBoolCubeDist_apply]
  have hiff : (subCoordBoolFinEquiv S yS = allFlip (subCoordBoolFinEquiv S xS)) ↔
      (yS = fun j : ↥S ↦ !xS j) := by
    rw [← (subCoordBoolFinEquiv S).injective.eq_iff]
    exact iff_of_eq (congrArg (subCoordBoolFinEquiv S yS = ·) (by ext k; rfl))
  simp only [hiff]

private lemma keepInCoord_coupledFlipMatrix (d : ℕ) (p : ℝ) (i : Fin d) (u v : Bool) :
    keepInCoord (uniformBoolCubeDist d) (coupledFlipMatrix d p) i u v =
      (1 - p) * (if v = !u then 1 else 0) + p * (1 / 2) := by
  rw [keepInCoord_apply, keepInMatrix_coupledFlipMatrix_apply, Finset.card_singleton, pow_one]
  have hiff : ((subCoordSingletonEquiv (X := fun _ : Fin d ↦ Bool) i).symm v =
      fun j : ↥({i} : Finset (Fin d)) ↦
        !(subCoordSingletonEquiv (X := fun _ : Fin d ↦ Bool) i).symm u j) ↔ v = !u := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hj := congrArg (subCoordSingletonEquiv (X := fun _ : Fin d ↦ Bool) i) h
      rw [Equiv.apply_symm_apply, subCoordSingletonEquiv_apply] at hj
      exact hj.trans (congrArg Bool.not
        ((subCoordSingletonEquiv (X := fun _ : Fin d ↦ Bool) i).apply_symm_apply u))
    · subst h; ext ⟨j, hj⟩; obtain rfl := Finset.mem_singleton.mp hj; rfl
  rw [if_congr hiff rfl rfl]

/-- For `2 ≤ d` and `p ∈ Set.Ioo 0 1`, `coupledFlipMatrix d p` is strictly non-factorizable:
`0 < distToIndep (uniformBoolCubeDist d) (coupledFlipMatrix d p)`. -/
theorem distToIndep_coupledFlipMatrix_pos {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    0 < distToIndep (uniformBoolCubeDist d) (coupledFlipMatrix d p) := by
  have hπ := isFullSupportProbDist_uniformBoolCubeDist d
  have hP := isStochasticMatrix_coupledFlipMatrix d (Set.Ioo_subset_Icc_self hp)
  refine lt_of_le_of_ne (distToIndep_nonneg hπ hP) (Ne.symm ?_)
  rw [ne_eq, distToIndep_eq_zero_iff hπ hP]; intro heq
  let x : CoordSpace (fun _ : Fin d ↦ Bool) := fun _ ↦ false
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  let y : CoordSpace (fun _ : Fin d ↦ Bool) := flipCoord x i₀
  have hxy := congrFun (congrFun heq x) y
  have hy_ne : y ≠ allFlip x := fun h ↦ by
    have hi₁ := congrFun h i₁
    have h01 : i₁ ≠ i₀ := by simp [Fin.ext_iff, i₀, i₁]
    simp [y, x, flipCoord_apply_ne x h01] at hi₁
  rw [coupledFlipMatrix_apply] at hxy
  simp only [hy_ne, ↓reduceIte, mul_zero, zero_add, uniformBoolCubeDist_apply,
    coordTensorMatrix_apply] at hxy
  have hprod : (∏ i : Fin d, keepInCoord (uniformBoolCubeDist d) (coupledFlipMatrix d p) i (x i)
      (y i)) = (1 - p / 2) * (p / 2) ^ (d - 1) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    have h0 : keepInCoord (uniformBoolCubeDist d) (coupledFlipMatrix d p) i₀ (x i₀) (y i₀) =
        1 - p / 2 := by
      rw [keepInCoord_coupledFlipMatrix]; simp only [y, flipCoord_apply_self, ↓reduceIte, mul_one]
      ring
    have hrest : (∏ i ∈ Finset.univ.erase i₀,
        keepInCoord (uniformBoolCubeDist d) (coupledFlipMatrix d p) i (x i) (y i)) =
        (p / 2) ^ (d - 1) := by
      have hterm : ∀ i ∈ Finset.univ.erase i₀,
          keepInCoord (uniformBoolCubeDist d) (coupledFlipMatrix d p) i (x i) (y i) = p / 2 :=
        fun i hi ↦ by
          rw [keepInCoord_coupledFlipMatrix]
          simp only [y, flipCoord_apply_ne x (Finset.ne_of_mem_erase hi), x, Bool.not_false,
            Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add]; ring
      rw [Finset.prod_congr rfl hterm, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
    rw [h0, hrest]
  rw [hprod] at hxy
  have h2pow : (p / 2) ^ (d - 1) = p ^ (d - 1) * (1 / 2 : ℝ) ^ (d - 1) := by
    rw [div_eq_mul_inv, mul_pow, one_div]
  have hcancel : p * (1 / 2 : ℝ) ^ d = p * (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (d - 1) := by
    have hd1 : d = (d - 1) + 1 := by omega
    conv_lhs => rw [hd1, pow_succ]
    ring
  rw [h2pow, hcancel] at hxy
  have hmul : (1 - p / 2) * p ^ (d - 1) = p * (1 / 2 : ℝ) := by
    nlinarith [hxy, pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (d - 1)]
  have hmul2 : (2 - p) * p ^ (d - 1) = p := by linarith
  by_cases hd2 : d = 2
  · subst hd2; norm_num at hmul2; nlinarith [hp.1, hp.2]
  · have hp_pow : p ^ (d - 2) ≤ p := by
      simpa using pow_le_pow_of_le_one hp.1.le hp.2.le (by omega : 1 ≤ d - 2)
    have hsplit : p ^ (d - 1) = p * p ^ (d - 2) := by
      have hd1 : d - 1 = (d - 2) + 1 := by omega
      rw [hd1, pow_succ']
    have hlt : (2 - p) * p ^ (d - 1) < p := by
      rw [hsplit, ← mul_assoc]
      exact (mul_lt_mul_of_pos_right (by nlinarith [hp.1, hp.2] : (2 - p) * p < 1)
        (pow_pos hp.1 _)).trans_le (by simpa using hp_pow)
    linarith

/-- On any subset `S : Finset (Fin d)`, `subsetDistToIndep` of `coupledFlipMatrix d p` equals
`distToIndep` of `coupledFlipMatrix S.card p`. -/
theorem subsetDistToIndep_coupledFlipMatrix_eq (d : ℕ) (p : ℝ) (S : Finset (Fin d)) :
    subsetDistToIndep (uniformBoolCubeDist d) (coupledFlipMatrix d p) S =
      distToIndep (uniformBoolCubeDist S.card) (coupledFlipMatrix S.card p) := by
  have hπ := isFullSupportProbDist_uniformBoolCubeDist d
  rw [subsetDistToIndep_eq_markovKLDiv hπ (coupledFlipMatrix d p) S,
    keepInMatrix_coupledFlipMatrix_eq, distToIndep_def]
  have hmarg : marginalDist (uniformBoolCubeDist d) S =
      uniformBoolCubeDist S.card ∘ subCoordBoolFinEquiv S := by
    ext xS
    rw [Function.comp_apply, marginalDist_uniformBoolCubeDist, uniformBoolCubeDist_apply]
  have htens : coordTensorMatrix
      (fun j : ↥S ↦ keepInCoord (uniformBoolCubeDist d) (coupledFlipMatrix d p) j.1) =
      Matrix.reindex (subCoordBoolFinEquiv S).symm (subCoordBoolFinEquiv S).symm
        (coordTensorMatrix
          (keepInCoord (uniformBoolCubeDist S.card) (coupledFlipMatrix S.card p))) := by
    ext xS yS
    rw [coordTensorMatrix_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      coordTensorMatrix_apply]
    refine Finset.prod_bij (fun j _ ↦ S.equivFin j) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ S.equivFin.injective h)
      (fun k _ ↦ ⟨S.equivFin.symm k, Finset.mem_univ _, S.equivFin.apply_symm_apply k⟩)
      (fun j _ ↦ ?_)
    rw [keepInCoord_coupledFlipMatrix, keepInCoord_coupledFlipMatrix, subCoordBoolFinEquiv_apply,
      subCoordBoolFinEquiv_apply, S.equivFin.symm_apply_apply]
  rw [hmarg, htens]
  exact markovKLDiv_reindex (subCoordBoolFinEquiv S) (uniformBoolCubeDist S.card)
    (coupledFlipMatrix S.card p)
    (coordTensorMatrix (keepInCoord (uniformBoolCubeDist S.card) (coupledFlipMatrix S.card p)))

/-- For any coordinate subset `S : Finset (Fin d)` with `2 ≤ S.card` and `p ∈ Set.Ioo 0 1`,
`0 < subsetDistToIndep (uniformBoolCubeDist d) (coupledFlipMatrix d p) S`. -/
theorem subsetDistToIndep_coupledFlipMatrix_pos {d : ℕ} {S : Finset (Fin d)} (hS : 2 ≤ S.card)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    0 < subsetDistToIndep (uniformBoolCubeDist d) (coupledFlipMatrix d p) S := by
  rw [subsetDistToIndep_coupledFlipMatrix_eq]
  exact distToIndep_coupledFlipMatrix_pos hS hp

/-- For any nonempty coordinate subset `S : Finset (Fin d)` (`1 ≤ S.card`, including every subset
with `2 ≤ S.card`) and `p ∈ Set.Ioo 0 1`, `coupledFlipMatrix d p` is strictly away from its
stationary projection on `S`. -/
theorem subsetDistToStat_coupledFlipMatrix_pos {d : ℕ} {S : Finset (Fin d)} (hS : 1 ≤ S.card)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    0 < distToStat (uniformBoolCubeDist d) (coupledFlipMatrix d p) S := by
  have hπ := isFullSupportProbDist_uniformBoolCubeDist d
  have hP := isStochasticMatrix_coupledFlipMatrix d (Set.Ioo_subset_Icc_self hp)
  refine lt_of_le_of_ne (distToStat_nonneg hπ hP S) (Ne.symm ?_)
  rw [ne_eq, distToStat_eq_zero_iff hπ hP S]; intro heq
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hS
  let xS : SubCoordSpace (fun _ : Fin d ↦ Bool) S := fun _ ↦ false
  have hxx := congrFun (congrFun heq xS) xS
  rw [keepInMatrix_coupledFlipMatrix_apply, stationaryProj_apply,
    marginalDist_uniformBoolCubeDist] at hxx
  have hne : xS ≠ fun j : ↥S ↦ !xS j := fun h ↦ by
    have hj := congrFun h ⟨i₀, hi₀⟩; simp [xS] at hj
  simp only [hne, ↓reduceIte, mul_zero, zero_add] at hxx
  linarith [mul_lt_iff_lt_one_left (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) S.card) |>.mpr hp.2]

/-- For `1 ≤ d` and `p ∈ Set.Ioo 0 1`, `coupledFlipMatrix d p` is strictly away from its
stationary projection on `Finset.univ`. -/
theorem distToStat_coupledFlipMatrix_pos {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    0 < distToStat (uniformBoolCubeDist d) (coupledFlipMatrix d p) Finset.univ := by
  refine subsetDistToStat_coupledFlipMatrix_pos ?_ hp
  simpa using hd

/-- For any proper nontrivial subset `S : Finset (Fin d)` (`1 ≤ S.card` and `S.card < d`) and
`p ∈ Set.Ioo 0 1`, `coupledFlipMatrix d p` has strictly positive distance to
`(S, Finset.univ \ S)`-factorizability. -/
theorem distToFact_coupledFlipMatrix_pos {d : ℕ} {S : Finset (Fin d)} (hS1 : 1 ≤ S.card)
    (hSd : S.card < d) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    0 < distToFact (uniformBoolCubeDist d) (coupledFlipMatrix d p) S := by
  have hπ := isFullSupportProbDist_uniformBoolCubeDist d
  have hP := isStochasticMatrix_coupledFlipMatrix d (Set.Ioo_subset_Icc_self hp)
  refine lt_of_le_of_ne (distToFact_nonneg hπ hP S) (Ne.symm ?_)
  rw [ne_eq, distToFact_eq_zero_iff hπ hP S]; intro heq
  have hSc_card : (Finset.univ \ S).card = d - S.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
  obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ \ S).card)
  let x : CoordSpace (fun _ : Fin d ↦ Bool) := fun _ ↦ false
  let y : CoordSpace (fun _ : Fin d ↦ Bool) :=
    (coordSplitEquiv (X := fun _ : Fin d ↦ Bool) S).symm ((fun _ ↦ true), (fun _ ↦ false))
  have hSc_y : (Finset.univ \ S).restrict y = fun _ ↦ false :=
    restrict_coordSplitEquiv_symm_right (X := fun _ : Fin d ↦ Bool) S
      ((fun _ ↦ true), (fun _ ↦ false))
  have hxy := congrFun (congrFun heq x) y
  have hy_ne : y ≠ allFlip x := fun h ↦ by
    have hj := congrFun (congrArg (Finset.univ \ S).restrict h) ⟨j₀, hj₀⟩
    rw [hSc_y] at hj; simp [x] at hj
  rw [coupledFlipMatrix_apply, bipartiteTensorMatrix_apply, leaveOutMatrix_apply,
    keepInMatrix_coupledFlipMatrix_apply, keepInMatrix_coupledFlipMatrix_apply, hSc_card] at hxy
  have hS_eq : S.restrict y = (fun j : ↥S ↦ !(S.restrict x) j) := by
    simp [y, x]
  have hSc_ne : (Finset.univ \ S).restrict y ≠
      (fun j : ↥(Finset.univ \ S) ↦ !((Finset.univ \ S).restrict x) j) := fun h ↦ by
    have hj := congrFun h ⟨j₀, hj₀⟩
    rw [hSc_y] at hj; simp [x] at hj
  simp only [hy_ne, hS_eq, hSc_ne, ↓reduceIte, mul_one, mul_zero, zero_add,
    uniformBoolCubeDist_apply] at hxy
  have hd_split : (1 / 2 : ℝ) ^ d = (1 / 2 : ℝ) ^ S.card * (1 / 2 : ℝ) ^ (d - S.card) := by
    rw [← pow_add, show S.card + (d - S.card) = d by omega]
  rw [hd_split] at hxy
  have hpos_Sc : (0 : ℝ) < (1 / 2 : ℝ) ^ (d - S.card) := pow_pos (by norm_num) _
  have hpow_lt : (1 / 2 : ℝ) ^ S.card < 1 :=
    pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  nlinarith [mul_pos hp.1 (sub_pos.mpr hp.2), mul_pos (mul_pos hp.1 (sub_pos.mpr hp.2)) hpos_Sc,
    mul_lt_mul_of_pos_right hpow_lt (mul_pos (mul_pos hp.1 (sub_pos.mpr hp.2)) hpos_Sc)]

/-- For `1 ≤ d` and `p ∈ Set.Ioo 0 1`, `coupledFlipMatrix d p` has strictly positive Markov entropy
rate. -/
theorem markovEntropyRate_coupledFlipMatrix_pos {d : ℕ} (hd : 1 ≤ d) {p : ℝ}
    (hp : p ∈ Set.Ioo 0 1) :
    0 < markovEntropyRate (uniformBoolCubeDist d) (coupledFlipMatrix d p) := by
  have hπ := isFullSupportProbDist_uniformBoolCubeDist d
  have hP := isStochasticMatrix_coupledFlipMatrix d (Set.Ioo_subset_Icc_self hp)
  rw [markovEntropyRate_eq_sum_finiteShannonEntropy]
  let x₀ : CoordSpace (fun _ : Fin d ↦ Bool) := fun _ ↦ false
  have hterm_nonneg : ∀ x : CoordSpace (fun _ : Fin d ↦ Bool),
      0 ≤ uniformBoolCubeDist d x * finiteShannonEntropy (coupledFlipMatrix d p x) := fun x ↦
    mul_nonneg (hπ.pos x).le (finiteShannonEntropy_nonneg
      (isProbDist_iff.mpr ⟨hP.nonneg x, hP.row_sum x⟩))
  have hrow_lt_one : ∀ y : CoordSpace (fun _ : Fin d ↦ Bool),
      coupledFlipMatrix d p x₀ y < 1 := fun y ↦ by
    let z : CoordSpace (fun _ : Fin d ↦ Bool) := flipCoord y ⟨0, hd⟩
    have hsum : coupledFlipMatrix d p x₀ y + coupledFlipMatrix d p x₀ z ≤ 1 := by
      rw [← hP.row_sum x₀]
      exact Finset.add_le_sum (fun _ _ ↦ hP.nonneg x₀ _) (Finset.mem_univ y)
        (Finset.mem_univ z) (flipCoord_ne_self y ⟨0, hd⟩).symm
    linarith [coupledFlipMatrix_pos d hp x₀ z]
  have hent_pos : 0 < finiteShannonEntropy (coupledFlipMatrix d p x₀) := by
    rw [finiteShannonEntropy_def, neg_pos]
    exact Finset.sum_neg (fun y _ ↦ mul_neg_of_pos_of_neg (coupledFlipMatrix_pos d hp x₀ y)
      (Real.log_neg (coupledFlipMatrix_pos d hp x₀ y) (hrow_lt_one y)))
      ⟨x₀, Finset.mem_univ x₀⟩
  exact lt_of_lt_of_le (mul_pos (hπ.pos x₀) hent_pos)
    (Finset.single_le_sum (fun x _ ↦ hterm_nonneg x) (Finset.mem_univ x₀))

/-- On any subset `S : Finset (Fin d)`, `keepInEntropyRate` of `coupledFlipMatrix d p` equals
`markovEntropyRate` of `coupledFlipMatrix S.card p`. -/
theorem keepInEntropyRate_coupledFlipMatrix_eq (d : ℕ) (p : ℝ) (S : Finset (Fin d)) :
    keepInEntropyRate (uniformBoolCubeDist d) (coupledFlipMatrix d p) S =
      markovEntropyRate (uniformBoolCubeDist S.card) (coupledFlipMatrix S.card p) := by
  rw [keepInEntropyRate_def, keepInMatrix_coupledFlipMatrix_eq,
    markovEntropyRate_eq_sum_finiteShannonEntropy, markovEntropyRate_eq_sum_finiteShannonEntropy,
    ← Equiv.sum_comp (subCoordBoolFinEquiv S).symm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [marginalDist_uniformBoolCubeDist, uniformBoolCubeDist_apply]
  congr 1
  have hrow : Matrix.reindex (subCoordBoolFinEquiv S).symm (subCoordBoolFinEquiv S).symm
      (coupledFlipMatrix S.card p) ((subCoordBoolFinEquiv S).symm x) =
      coupledFlipMatrix S.card p x ∘ subCoordBoolFinEquiv S := by
    ext yS; simp
  rw [hrow]
  exact finiteShannonEntropy_comp_equiv (subCoordBoolFinEquiv S)
    (coupledFlipMatrix S.card p x)

/-- For any nonempty subset `S : Finset (Fin d)` (`1 ≤ S.card`) and `p ∈ Set.Ioo 0 1`,
`0 < keepInEntropyRate (uniformBoolCubeDist d) (coupledFlipMatrix d p) S`. -/
theorem keepInEntropyRate_coupledFlipMatrix_pos {d : ℕ} {S : Finset (Fin d)} (hS : 1 ≤ S.card)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    0 < keepInEntropyRate (uniformBoolCubeDist d) (coupledFlipMatrix d p) S := by
  rw [keepInEntropyRate_coupledFlipMatrix_eq]
  exact markovEntropyRate_coupledFlipMatrix_pos hS hp

end CoupledFlip

end Papers.arxiv_2503_23340
