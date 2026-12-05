module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Xuzhe Xia, Nicholas Kwan, and Lele Wang,
"On the Worst-Case Complexity of Gibbs Decoding for Reed--Muller Codes", arXiv:2505.00974 (v1),
https://arxiv.org/abs/2505.00974. Original paper copyright (c) 2025 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See Papers/arxiv-2505.00974/README.md.
-/

public import PaperLib.Probability.MarkovChain.RelaxationTime
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2505_00974.BottleneckMixing
public import Papers.arxiv_2505_00974.ReedMullerBSC
public import TauCeti.InformationTheory.Hamming

/-!
# Single-Site Gibbs Decoder, Lemma 2 (Ergodicity), and Remark 2 (Annealed Posterior)

This module formalizes Section II-C (`\label{sec:GD}`, lines 268–292) and Remark 2 (line 316) of
`arXiv:2505.00974v1`: the coordinate bit-flip operation $\mathbf{m}^{\oplus i}$, the random-scan
single-site Gibbs sampler transition matrix $P$, detailed balance, row-stochasticity, stationarity
($\mu P = \mu$), **Lemma 2** (ergodicity for any strictly positive target distribution and
explicitly for the BSC posterior $p(\mathbf{m} \mid \mathbf{y})$ for every received vector
$\mathbf{y}$), the singleton mixing-time lower bound, the Remark 2 annealed posterior, the
one-step mixing theorem for $|K| = 1$, and a spectral-gap mixing-time upper bound via
`PaperLib.Probability.MarkovChain.RelaxationTime`.

## Main declarations

* `Papers.«arxiv-2505.00974».flipCoord`, `Papers.«arxiv-2505.00974».flipCoord_vecMul`,
  `Papers.«arxiv-2505.00974».hammingDist_eq_one_iff_exists_flipCoord`.
* `Papers.«arxiv-2505.00974».gibbsTransitionMatrix`,
  `Papers.«arxiv-2505.00974».gibbsTransitionMatrix_flipCoord`,
  `Papers.«arxiv-2505.00974».gibbsTransitionMatrix_self`,
  `Papers.«arxiv-2505.00974».one_sub_gibbsTransitionMatrix_self`,
  `Papers.«arxiv-2505.00974».one_sub_gibbsTransitionMatrix_self_le`,
  `Papers.«arxiv-2505.00974».isReversibleMeasure_gibbsTransitionMatrix`,
  `Papers.«arxiv-2505.00974».isStochasticMatrix_gibbsTransitionMatrix`,
  `Papers.«arxiv-2505.00974».isStationaryMeasure_gibbsTransitionMatrix`.
* `Papers.«arxiv-2505.00974».isErgodicChain_gibbsTransitionMatrix`,
  `Papers.«arxiv-2505.00974».isErgodicChain_gibbs_bscPosterior`,
  `Papers.«arxiv-2505.00974».isErgodicChain_gibbs_rm_bscPosterior`,
  `Papers.«arxiv-2505.00974».tvMixingTime_gibbsTransitionMatrix_ge_of_le_half`,
  `Papers.«arxiv-2505.00974».tvMixingTime_gibbsTransitionMatrix_of_card_eq_one`,
  `Papers.«arxiv-2505.00974».tvMixingTime_gibbsTransitionMatrix_le`: **Lemma 2**,
  bottleneck mixing lower bound, $|K| = 1$ one-step mixing, and spectral-gap mixing upper bound.
* `Papers.«arxiv-2505.00974».annealedDistribution`,
  `Papers.«arxiv-2505.00974».isProbDist_annealedDistribution`,
  `Papers.«arxiv-2505.00974».isErgodicChain_gibbsTransitionMatrix_annealedDistribution`:
  Remark 2 annealed posterior distribution.

## Source correspondence

* `main.tex` (Section II-C `\label{sec:GD}`, lines 268–292,
  Lemma 2; Remark 2, line 316; Section IV, lines 361–368).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_00974

open Finset Matrix ProbabilityTheory
open scoped BigOperators Matrix

/-! ### 1. Coordinate Bit-Flip Operation $\mathbf{m}^{\oplus i}$ on $\mathbb{F}_2^K$ -/

section FlipCoord

variable {K : Type*} [DecidableEq K]

/-- Single-coordinate bit-flip operation $\mathbf{m}^{\oplus i}$ on a binary message
$\mathbf{m} \in \mathbb{F}_2^K$ (`K → ZMod 2`), adding $1 \pmod 2$ at coordinate $i$ and leaving
all other coordinates unchanged. -/
def flipCoord (m : K → ZMod 2) (i : K) : K → ZMod 2 :=
  Function.update m i (m i + 1)

/-- Definitional unfolding of `flipCoord`. -/
theorem flipCoord_def (m : K → ZMod 2) (i : K) :
    flipCoord m i = Function.update m i (m i + 1) := by rfl

/-- Evaluating `flipCoord m i` at coordinate $i$ yields `m i + 1`. -/
@[simp, grind =]
theorem flipCoord_apply_self (m : K → ZMod 2) (i : K) :
    flipCoord m i i = m i + 1 := by
  simp [flipCoord_def]

/-- Evaluating `flipCoord m i` at any coordinate $j \ne i$ yields `m j`. -/
theorem flipCoord_apply_ne (m : K → ZMod 2) {i j : K} (h : j ≠ i) :
    flipCoord m i j = m j := by
  simp [flipCoord_def, h]

private lemma zmod_two_add_one_add_one (x : ZMod 2) : x + 1 + 1 = x := by
  rw [add_assoc, show (1 : ZMod 2) + 1 = 0 from rfl, add_zero]

private lemma zmod_two_add_one_ne_self (x : ZMod 2) : x + 1 ≠ x := by
  intro h
  have h1 : (1 : ZMod 2) = 0 := by simpa using congrArg (fun y ↦ y - x) h
  exact one_ne_zero h1

private lemma zmod_two_eq_add_one_of_ne {x y : ZMod 2} (h : x ≠ y) : y = x + 1 := by
  fin_cases x <;> fin_cases y <;> first | contradiction | rfl

/-- Flipping coordinate $i$ twice recovers the original message:
$(\mathbf{m}^{\oplus i})^{\oplus i} = \mathbf{m}$. -/
@[simp, grind =]
theorem flipCoord_flipCoord (m : K → ZMod 2) (i : K) :
    flipCoord (flipCoord m i) i = m := by
  ext j
  by_cases hj : j = i
  · subst hj; simp [zmod_two_add_one_add_one]
  · simp [flipCoord_apply_ne _ hj]

/-- Coordinate bit flips at any two indices $i, j$ commute:
$(\mathbf{m}^{\oplus i})^{\oplus j} = (\mathbf{m}^{\oplus j})^{\oplus i}$. -/
theorem flipCoord_comm (m : K → ZMod 2) (i j : K) :
    flipCoord (flipCoord m i) j = flipCoord (flipCoord m j) i := by
  by_cases hij : i = j
  · subst hij; rfl
  · ext k
    rcases eq_or_ne k j with rfl | hkj
    · rw [flipCoord_apply_self, flipCoord_apply_ne _ (Ne.symm hij),
        flipCoord_apply_ne _ (Ne.symm hij), flipCoord_apply_self]
    · rcases eq_or_ne k i with rfl | hki
      · rw [flipCoord_apply_ne _ hkj, flipCoord_apply_self,
          flipCoord_apply_self, flipCoord_apply_ne _ hkj]
      · rw [flipCoord_apply_ne _ hkj, flipCoord_apply_ne _ hki,
          flipCoord_apply_ne _ hki, flipCoord_apply_ne _ hkj]

/-- Flipping coordinate $i$ produces a message distinct from $\mathbf{m}$. -/
theorem flipCoord_ne_self (m : K → ZMod 2) (i : K) :
    flipCoord m i ≠ m := by
  intro h
  have hi := congrFun h i
  rw [flipCoord_apply_self] at hi
  exact zmod_two_add_one_ne_self (m i) hi

/-- For a fixed message $\mathbf{m}$, the map $i \mapsto \mathbf{m}^{\oplus i}$ is injective. -/
theorem flipCoord_inj (m : K → ZMod 2) :
    Function.Injective (flipCoord m) := by
  intro i j hij
  by_contra hne
  have hi := congrFun hij i
  rw [flipCoord_apply_self, flipCoord_apply_ne m hne] at hi
  exact zmod_two_add_one_ne_self (m i) hi

/-- Representation of `flipCoord m i` as vector addition `m + Pi.single i 1`. -/
theorem flipCoord_eq_add_single (m : K → ZMod 2) (i : K) :
    flipCoord m i = m + Pi.single i 1 := by
  ext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [flipCoord_apply_ne m hj, Pi.single_eq_of_ne hj]

/-- Multiplying a single-bit flipped message $\mathbf{m}^{\oplus i}$ by a generator matrix $G$
adds the $i$-th row $G_i$ of $G$ to $\mathbf{m} G$. -/
theorem flipCoord_vecMul [Fintype K] {N : Type*} (m : K → ZMod 2) (i : K)
    (G : Matrix K N (ZMod 2)) :
    flipCoord m i ᵥ* G = m ᵥ* G + G i := by
  rw [flipCoord_eq_add_single, add_vecMul]
  congr 1
  ext j
  simp [vecMul, dotProduct, Pi.single_apply]

private lemma filter_ne_flipCoord_eq_singleton [Fintype K] (m : K → ZMod 2) (i : K) :
    Finset.univ.filter (fun j : K ↦ m j ≠ flipCoord m i j) = {i} := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  by_cases hj : j = i
  · subst hj; simp [Ne.symm (zmod_two_add_one_ne_self (m j))]
  · simp [flipCoord_apply_ne m hj, hj]

/-- The Hamming distance between $\mathbf{m}$ and $\mathbf{m}^{\oplus i}$ is $1$. -/
theorem hammingDist_flipCoord_self [Fintype K] (m : K → ZMod 2) (i : K) :
    hammingDist m (flipCoord m i) = 1 := by
  rw [hammingDist, filter_ne_flipCoord_eq_singleton, Finset.card_singleton]

/-- The Hamming distance between $\mathbf{m}^{\oplus i}$ and $\mathbf{m}$ is $1$. -/
theorem hammingDist_self_flipCoord [Fintype K] (m : K → ZMod 2) (i : K) :
    hammingDist (flipCoord m i) m = 1 := by
  rw [hammingDist_comm, hammingDist_flipCoord_self]

/-- Two binary messages $\mathbf{m}, \mathbf{m}' \in \mathbb{F}_2^K$ have Hamming distance $1$
if and only if $\mathbf{m}' = \mathbf{m}^{\oplus i}$ for some coordinate $i \in K$. -/
theorem hammingDist_eq_one_iff_exists_flipCoord [Fintype K] {m m' : K → ZMod 2} :
    hammingDist m m' = 1 ↔ ∃ i : K, m' = flipCoord m i := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rw [hammingDist, Finset.card_eq_one] at h
    obtain ⟨i, hi⟩ := h
    refine ⟨i, ?_⟩
    ext j
    have hmem : j ∈ Finset.univ.filter (fun k : K ↦ m k ≠ m' k) ↔ j = i := by
      rw [hi, Finset.mem_singleton]
    by_cases hj : j = i
    · subst hj
      have hne : m j ≠ m' j := (Finset.mem_filter.mp (hmem.mpr rfl)).2
      rw [flipCoord_apply_self, zmod_two_eq_add_one_of_ne hne]
    · have hnot : j ∉ Finset.univ.filter (fun k : K ↦ m k ≠ m' k) := mt hmem.mp hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
      rw [flipCoord_apply_ne m hj, hnot]
  · rintro ⟨i, rfl⟩
    exact hammingDist_flipCoord_self m i

/-- If `m i ≠ m' i`, flipping coordinate $i$ of $m$ decreases the Hamming distance to $m'$ by $1$:
`hammingDist m m' = hammingDist (flipCoord m i) m' + 1`. -/
theorem hammingDist_eq_hammingDist_flipCoord_add_one [Fintype K] {m m' : K → ZMod 2} {i : K}
    (hi : m i ≠ m' i) :
    hammingDist m m' = hammingDist (flipCoord m i) m' + 1 := by
  simp only [hammingDist]
  have hfilter :
      Finset.univ.filter (fun j : K ↦ flipCoord m i j ≠ m' j) =
        (Finset.univ.filter (fun j : K ↦ m j ≠ m' j)).erase i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    by_cases hj : j = i
    · subst hj; rw [flipCoord_apply_self, ← zmod_two_eq_add_one_of_ne hi]; simp
    · rw [flipCoord_apply_ne m hj]; tauto
  have himem : i ∈ Finset.univ.filter (fun j : K ↦ m j ≠ m' j) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
  rw [hfilter, ← Finset.card_erase_add_one himem]

end FlipCoord

/-! ### 2. Gibbs Sampler Transition Matrix, Detailed Balance, and Lemma 2 -/

section GibbsSampler

variable {K : Type*} [Fintype K] [DecidableEq K]

/-- Transition matrix of the random-scan single-coordinate Gibbs sampler on $\mathbb{F}_2^K$ with
target weight distribution $\mu : (K \to \mathrm{ZMod}\ 2) \to \mathbb{R}$:
- for $\mathbf{m}' = \mathbf{m}^{\oplus i}$,
  $P(\mathbf{m} \to \mathbf{m}^{\oplus i}) =
  \frac{1}{|K|}\frac{\mu(\mathbf{m}^{\oplus i})}{\mu(\mathbf{m}) + \mu(\mathbf{m}^{\oplus i})}$;
- for $\mathbf{m}' = \mathbf{m}$,
  $P(\mathbf{m} \to \mathbf{m}) = 1 - \sum_{i \in K} P(\mathbf{m} \to \mathbf{m}^{\oplus i})$;
- for all other $\mathbf{m}'$, $P(\mathbf{m} \to \mathbf{m}') = 0$. -/
def gibbsTransitionMatrix (μ : (K → ZMod 2) → ℝ) :
    Matrix (K → ZMod 2) (K → ZMod 2) ℝ :=
  Matrix.of fun m m' ↦
    if m' = m then
      1 - ∑ i : K, (1 / (Fintype.card K : ℝ)) * (μ (flipCoord m i) / (μ m + μ (flipCoord m i)))
    else
      ∑ i : K, if m' = flipCoord m i then
        (1 / (Fintype.card K : ℝ)) * (μ (flipCoord m i) / (μ m + μ (flipCoord m i)))
      else 0

/-- Definitional unfolding of `gibbsTransitionMatrix`. -/
theorem gibbsTransitionMatrix_def (μ : (K → ZMod 2) → ℝ) :
    gibbsTransitionMatrix μ =
      Matrix.of fun m m' ↦
        if m' = m then
          1 - ∑ i : K,
            (1 / (Fintype.card K : ℝ)) * (μ (flipCoord m i) / (μ m + μ (flipCoord m i)))
        else
          ∑ i : K, if m' = flipCoord m i then
            (1 / (Fintype.card K : ℝ)) * (μ (flipCoord m i) / (μ m + μ (flipCoord m i)))
          else 0 := by rfl

/-- Entrywise evaluation of `gibbsTransitionMatrix`. -/
theorem gibbsTransitionMatrix_apply (μ : (K → ZMod 2) → ℝ) (m m' : K → ZMod 2) :
    gibbsTransitionMatrix μ m m' =
      if m' = m then
        1 - ∑ i : K,
          (1 / (Fintype.card K : ℝ)) * (μ (flipCoord m i) / (μ m + μ (flipCoord m i)))
      else
        ∑ i : K, if m' = flipCoord m i then
          (1 / (Fintype.card K : ℝ)) * (μ (flipCoord m i) / (μ m + μ (flipCoord m i)))
        else 0 := by rfl

/-- Transition probability of the Gibbs sampler to a single-bit flipped state
$\mathbf{m}^{\oplus i}$:
$P(\mathbf{m} \to \mathbf{m}^{\oplus i}) =
\frac{1}{|K|}\frac{\mu(\mathbf{m}^{\oplus i})}{\mu(\mathbf{m}) + \mu(\mathbf{m}^{\oplus i})}$. -/
@[simp, grind =]
theorem gibbsTransitionMatrix_flipCoord (μ : (K → ZMod 2) → ℝ) (m : K → ZMod 2) (i : K) :
    gibbsTransitionMatrix μ m (flipCoord m i) =
      (1 / (Fintype.card K : ℝ)) * (μ (flipCoord m i) / (μ m + μ (flipCoord m i))) := by
  rw [gibbsTransitionMatrix_apply, ite_eq_right (flipCoord_ne_self m i)]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    rw [ite_eq_right (fun h ↦ hji (flipCoord_inj m h).symm)]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

/-- Self-transition probability of the Gibbs sampler:
$P(\mathbf{m} \to \mathbf{m}) = 1 - \sum_{i \in K} P(\mathbf{m} \to \mathbf{m}^{\oplus i})$. -/
theorem gibbsTransitionMatrix_self (μ : (K → ZMod 2) → ℝ) (m : K → ZMod 2) :
    gibbsTransitionMatrix μ m m =
      1 - ∑ i : K, gibbsTransitionMatrix μ m (flipCoord m i) := by
  rw [gibbsTransitionMatrix_apply, ite_eq_left rfl]
  simp only [gibbsTransitionMatrix_flipCoord]

/-- For any $\mathbf{m}' \ne \mathbf{m}$ that is not a single-bit flip $\mathbf{m}^{\oplus i}$,
$P(\mathbf{m} \to \mathbf{m}') = 0$. -/
theorem gibbsTransitionMatrix_of_ne_of_forall_ne (μ : (K → ZMod 2) → ℝ)
    {m m' : K → ZMod 2} (hne : m' ≠ m) (hflip : ∀ i : K, m' ≠ flipCoord m i) :
    gibbsTransitionMatrix μ m m' = 0 := by
  rw [gibbsTransitionMatrix_apply, ite_eq_right hne]
  exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right (hflip i)

/-- If $d_H(\mathbf{m}, \mathbf{m}') \ge 2$, then $P(\mathbf{m} \to \mathbf{m}') = 0$. -/
theorem gibbsTransitionMatrix_eq_zero_of_two_le_hammingDist (μ : (K → ZMod 2) → ℝ)
    {m m' : K → ZMod 2} (hd : 2 ≤ hammingDist m m') :
    gibbsTransitionMatrix μ m m' = 0 := by
  refine gibbsTransitionMatrix_of_ne_of_forall_ne μ ?_ ?_
  · rintro rfl; simp at hd
  · rintro i rfl; rw [hammingDist_flipCoord_self] at hd; omega

/-- Escape probability from state $\mathbf{m}$:
$1 - P(\mathbf{m} \to \mathbf{m}) = \frac{1}{|K|} \sum_{i \in K}
\frac{\mu(\mathbf{m}^{\oplus i})}{\mu(\mathbf{m}) + \mu(\mathbf{m}^{\oplus i})}$. -/
theorem one_sub_gibbsTransitionMatrix_self (μ : (K → ZMod 2) → ℝ) (m : K → ZMod 2) :
    1 - gibbsTransitionMatrix μ m m =
      (1 / (Fintype.card K : ℝ)) *
        ∑ i : K, (μ (flipCoord m i) / (μ m + μ (flipCoord m i))) := by
  rw [gibbsTransitionMatrix_apply, ite_eq_left rfl, sub_sub_cancel, Finset.mul_sum]

/-- Upper bound on the escape probability $1 - P(\mathbf{m} \to \mathbf{m})$ for a strictly
positive distribution $\mu > 0$:
$1 - P(\mathbf{m} \to \mathbf{m}) \le \frac{1}{|K|} \sum_{i \in K}
\frac{\mu(\mathbf{m}^{\oplus i})}{\mu(\mathbf{m})}$. -/
theorem one_sub_gibbsTransitionMatrix_self_le {μ : (K → ZMod 2) → ℝ} (hμ : ∀ m, 0 < μ m)
    (m : K → ZMod 2) :
    1 - gibbsTransitionMatrix μ m m ≤
      (1 / (Fintype.card K : ℝ)) * ∑ i : K, (μ (flipCoord m i) / μ m) := by
  rw [one_sub_gibbsTransitionMatrix_self]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
  have h1 : 0 < μ m := hμ m
  have h2 : 0 ≤ μ (flipCoord m i) := (hμ (flipCoord m i)).le
  exact div_le_div_of_nonneg_left h2 h1 (by linarith)

/-- Detailed balance (reversibility) of the Gibbs sampler transition matrix with respect to $\mu$:
$\mu(\mathbf{m}) P(\mathbf{m} \to \mathbf{m}') = \mu(\mathbf{m}') P(\mathbf{m}' \to \mathbf{m})$
for all $\mathbf{m}, \mathbf{m}' \in \mathbb{F}_2^K$. -/
theorem isReversibleMeasure_gibbsTransitionMatrix (μ : (K → ZMod 2) → ℝ) :
    IsReversibleMeasure (gibbsTransitionMatrix μ) μ := by
  intro m m'
  by_cases heq : m' = m
  · subst m'; rfl
  · by_cases hflip : ∃ i : K, m' = flipCoord m i
    · obtain ⟨i, rfl⟩ := hflip
      have h1 := gibbsTransitionMatrix_flipCoord μ m i
      have h2 := gibbsTransitionMatrix_flipCoord μ (flipCoord m i) i
      rw [flipCoord_flipCoord] at h2
      rw [h1, h2, add_comm (μ (flipCoord m i)) (μ m)]
      ring
    · push Not at hflip
      have hflip' : ∀ i : K, m ≠ flipCoord m' i := by
        intro i h
        apply hflip i
        rw [h, flipCoord_flipCoord]
      rw [gibbsTransitionMatrix_of_ne_of_forall_ne μ heq hflip,
        gibbsTransitionMatrix_of_ne_of_forall_ne μ (Ne.symm heq) hflip',
        mul_zero, mul_zero]

/-- For a strictly positive distribution $\mu > 0$ on a nonempty coordinate set $K$, every
single-bit flip transition probability of the Gibbs sampler is strictly positive. -/
theorem gibbsTransitionMatrix_flipCoord_pos [Nonempty K] {μ : (K → ZMod 2) → ℝ}
    (hμ : ∀ m, 0 < μ m) (m : K → ZMod 2) (i : K) :
    0 < gibbsTransitionMatrix μ m (flipCoord m i) := by
  rw [gibbsTransitionMatrix_flipCoord]
  have hcard : (0 : ℝ) < Fintype.card K := Nat.cast_pos.mpr Fintype.card_pos
  have h1 : 0 < μ m := hμ m
  have h2 : 0 < μ (flipCoord m i) := hμ (flipCoord m i)
  positivity

/-- For a strictly positive distribution $\mu > 0$ on a nonempty coordinate set $K$, every
single-bit flip transition probability of the Gibbs sampler is strictly less than $1 / |K|$. -/
theorem gibbsTransitionMatrix_flipCoord_lt_inv_card [Nonempty K] {μ : (K → ZMod 2) → ℝ}
    (hμ : ∀ m, 0 < μ m) (m : K → ZMod 2) (i : K) :
    gibbsTransitionMatrix μ m (flipCoord m i) < 1 / (Fintype.card K : ℝ) := by
  rw [gibbsTransitionMatrix_flipCoord]
  have hcard : (0 : ℝ) < Fintype.card K := Nat.cast_pos.mpr Fintype.card_pos
  have h1 : 0 < μ m := hμ m
  have h2 : 0 < μ (flipCoord m i) := hμ (flipCoord m i)
  have hdiv : μ (flipCoord m i) / (μ m + μ (flipCoord m i)) < 1 :=
    (div_lt_one (by linarith)).mpr (by linarith)
  calc (1 / (Fintype.card K : ℝ)) * (μ (flipCoord m i) / (μ m + μ (flipCoord m i)))
      < (1 / (Fintype.card K : ℝ)) * 1 :=
        mul_lt_mul_of_pos_left hdiv (by positivity)
    _ = 1 / (Fintype.card K : ℝ) := mul_one _

/-- For a strictly positive distribution $\mu > 0$ on a nonempty coordinate set $K$, every
self-transition probability of the Gibbs sampler is strictly positive. -/
theorem gibbsTransitionMatrix_self_pos [Nonempty K] {μ : (K → ZMod 2) → ℝ}
    (hμ : ∀ m, 0 < μ m) (m : K → ZMod 2) :
    0 < gibbsTransitionMatrix μ m m := by
  rw [gibbsTransitionMatrix_self, sub_pos]
  have hcard : (Fintype.card K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc ∑ i : K, gibbsTransitionMatrix μ m (flipCoord m i)
      < ∑ _i : K, (1 / (Fintype.card K : ℝ)) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦
          gibbsTransitionMatrix_flipCoord_lt_inv_card hμ m i
    _ = 1 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div_cancel hcard]

/-- For a strictly positive distribution $\mu > 0$ on a nonempty coordinate set $K$, the Gibbs
sampler transition matrix is row-stochastic. -/
theorem isStochasticMatrix_gibbsTransitionMatrix [Nonempty K] {μ : (K → ZMod 2) → ℝ}
    (hμ : ∀ m, 0 < μ m) :
    IsStochasticMatrix (gibbsTransitionMatrix μ) := by
  refine ⟨fun m m' ↦ ?_, fun m ↦ ?_⟩
  · by_cases heq : m' = m
    · subst m'
      exact (gibbsTransitionMatrix_self_pos hμ m).le
    · rw [gibbsTransitionMatrix_apply, ite_eq_right heq]
      refine Finset.sum_nonneg fun i _ ↦ ?_
      split_ifs
      · have h1 := hμ m
        have h2 := hμ (flipCoord m i)
        positivity
      · exact le_rfl
  · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m)]
    have herase :
        ∑ x ∈ Finset.univ.erase m, gibbsTransitionMatrix μ m x =
          ∑ i : K, (1 / (Fintype.card K : ℝ)) *
            (μ (flipCoord m i) / (μ m + μ (flipCoord m i))) := by
      have hrewrite :
          ∑ x ∈ Finset.univ.erase m, gibbsTransitionMatrix μ m x =
            ∑ x ∈ Finset.univ.erase m, ∑ i : K,
              if x = flipCoord m i then
                (1 / (Fintype.card K : ℝ)) * (μ (flipCoord m i) / (μ m + μ (flipCoord m i)))
              else 0 := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [gibbsTransitionMatrix_apply, ite_eq_right (Finset.mem_erase.mp hx).1]
      rw [hrewrite, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hmem : flipCoord m i ∈ Finset.univ.erase m :=
        Finset.mem_erase.mpr ⟨flipCoord_ne_self m i, Finset.mem_univ _⟩
      rw [Finset.sum_ite_eq' (Finset.univ.erase m) (flipCoord m i), ite_eq_left hmem]
    rw [herase, gibbsTransitionMatrix_apply, ite_eq_left rfl, sub_add_cancel]

/-- For a strictly positive distribution $\mu > 0$ on a nonempty coordinate set $K$, $\mu$ is a
stationary measure for `gibbsTransitionMatrix μ` ($\mu P = \mu$). -/
theorem isStationaryMeasure_gibbsTransitionMatrix [Nonempty K] {μ : (K → ZMod 2) → ℝ}
    (hμ : ∀ m, 0 < μ m) :
    IsStationaryMeasure (gibbsTransitionMatrix μ) μ :=
  (isReversibleMeasure_gibbsTransitionMatrix μ).isStationaryMeasure
    (isStochasticMatrix_gibbsTransitionMatrix hμ)

/-- In the Gibbs sampler for $\mu > 0$, any message $\mathbf{m}'$ is reached from $\mathbf{m}$
with strictly positive probability in exactly $d_H(\mathbf{m}, \mathbf{m}')$ steps. -/
theorem gibbsTransitionMatrix_pow_hammingDist_pos [Nonempty K] {μ : (K → ZMod 2) → ℝ}
    (hμ : ∀ m, 0 < μ m) (m m' : K → ZMod 2) :
    0 < (gibbsTransitionMatrix μ ^ hammingDist m m') m m' := by
  have hnn := (isStochasticMatrix_gibbsTransitionMatrix hμ).nonneg
  suffices ∀ d : ℕ, ∀ a b : K → ZMod 2, hammingDist a b = d →
      0 < (gibbsTransitionMatrix μ ^ d) a b from this (hammingDist m m') m m' rfl
  intro d
  induction d with
  | zero =>
    intro a b hab
    rw [hammingDist_eq_zero] at hab
    subst hab; simp
  | succ d ih =>
    intro a b hab
    have hne : (Finset.univ.filter (fun i : K ↦ a i ≠ b i)).Nonempty := by
      rw [← Finset.card_pos, ← hammingDist, hab]
      exact Nat.succ_pos d
    obtain ⟨i, hi⟩ := hne
    have hai : a i ≠ b i := (Finset.mem_filter.mp hi).2
    have hstep : hammingDist (flipCoord a i) b = d := by
      have h1 := hammingDist_eq_hammingDist_flipCoord_add_one hai
      omega
    have h1 : 0 < (gibbsTransitionMatrix μ ^ 1) a (flipCoord a i) := by
      rw [pow_one]
      exact gibbsTransitionMatrix_flipCoord_pos hμ a i
    have hd : 0 < (gibbsTransitionMatrix μ ^ d) (flipCoord a i) b :=
      ih (flipCoord a i) b hstep
    rw [show d + 1 = 1 + d by omega]
    exact pow_apply_add_pos_of_pos hnn h1 hd

/-- In the Gibbs sampler for $\mu > 0$, for every pair of messages
$\mathbf{m}, \mathbf{m}' \in \mathbb{F}_2^K$ and every step count
$j \ge d_H(\mathbf{m}, \mathbf{m}')$, $P^j(\mathbf{m} \to \mathbf{m}') > 0$. -/
theorem gibbsTransitionMatrix_pow_pos_of_hammingDist_le [Nonempty K] {μ : (K → ZMod 2) → ℝ}
    (hμ : ∀ m, 0 < μ m) {m m' : K → ZMod 2} {j : ℕ} (hj : hammingDist m m' ≤ j) :
    0 < (gibbsTransitionMatrix μ ^ j) m m' := by
  have hnn := (isStochasticMatrix_gibbsTransitionMatrix hμ).nonneg
  have hself : ∀ k : ℕ, 0 < (gibbsTransitionMatrix μ ^ k) m' m' := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : 0 < (gibbsTransitionMatrix μ ^ 1) m' m' := by
        rw [pow_one]
        exact gibbsTransitionMatrix_self_pos hμ m'
      exact pow_apply_add_pos_of_pos hnn ih h1
  rw [show j = hammingDist m m' + (j - hammingDist m m') by omega]
  exact pow_apply_add_pos_of_pos hnn
    (gibbsTransitionMatrix_pow_hammingDist_pos hμ m m')
    (hself (j - hammingDist m m'))

/-- Every state $\mathbf{m} \in \mathbb{F}_2^K$ of the Gibbs sampler for $\mu > 0$ has return-time
greatest common divisor (state period) equal to $1$. -/
theorem statePeriod_gibbsTransitionMatrix_eq_one [Nonempty K] {μ : (K → ZMod 2) → ℝ}
    (hμ : ∀ m, 0 < μ m) (m : K → ZMod 2) :
    statePeriod (gibbsTransitionMatrix μ) m = 1 := by
  refine Nat.dvd_one.mp (statePeriod_dvd_of_pow_pos (k := 1) le_rfl ?_)
  rw [pow_one]
  exact gibbsTransitionMatrix_self_pos hμ m

/-- **Lemma 2 (general form)**: the Gibbs sampler transition matrix `gibbsTransitionMatrix μ` on
$\mathbb{F}_2^K$ is ergodic for any strictly positive target distribution $\mu > 0$. -/
theorem isErgodicChain_gibbsTransitionMatrix [Nonempty K] {μ : (K → ZMod 2) → ℝ}
    (hμ : ∀ m, 0 < μ m) :
    IsErgodicChain (gibbsTransitionMatrix μ) :=
  (isErgodicChain_iff _).mpr
    ⟨(isStochasticMatrix_gibbsTransitionMatrix hμ).nonneg,
      fun m m' ↦ ⟨hammingDist m m', gibbsTransitionMatrix_pow_hammingDist_pos hμ m m'⟩,
      statePeriod_gibbsTransitionMatrix_eq_one hμ⟩

/-- **Lemma 2 (`main.tex` lines 286–288)**: for any linear code with generator matrix $G$,
crossover probability $0 < p < 1$, and any received sequence $\mathbf{y} \in \mathbb{F}_2^N$, the
Gibbs sampler defined through the BSC posterior `bscPosterior G p y` is ergodic (with unique
stationary distribution `bscPosterior G p y`). -/
theorem isErgodicChain_gibbs_bscPosterior [Nonempty K] {N : Type*} [Fintype N]
    (G : Matrix K N (ZMod 2)) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (y : N → ZMod 2) :
    IsErgodicChain (gibbsTransitionMatrix (bscPosterior G p y)) ∧
      IsStationaryMeasure (gibbsTransitionMatrix (bscPosterior G p y)) (bscPosterior G p y) :=
  ⟨isErgodicChain_gibbsTransitionMatrix (bscPosterior_pos G hp0 hp1 y),
    isStationaryMeasure_gibbsTransitionMatrix (bscPosterior_pos G hp0 hp1 y)⟩

/-- **Lemma 2 specialized to binary Reed–Muller codes $\mathrm{RM}(r, m)$**: for any
$0 < p < 1$ and any received sequence $\mathbf{y} \in \mathbb{F}_2^{2^m}$, the Gibbs decoder for
$\mathrm{RM}(r, m)$ is ergodic with stationary distribution
`bscPosterior (rmGeneratorMatrix r m) p y`. -/
theorem isErgodicChain_gibbs_rm_bscPosterior (r m : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (y : (Fin m → ZMod 2) → ZMod 2) :
    IsErgodicChain (gibbsTransitionMatrix (bscPosterior (rmGeneratorMatrix r m) p y)) ∧
      IsStationaryMeasure (gibbsTransitionMatrix (bscPosterior (rmGeneratorMatrix r m) p y))
        (bscPosterior (rmGeneratorMatrix r m) p y) := by
  have : Nonempty {S : Finset (Fin m) // S ∈ rmMonomialSupportLE r m} := ⟨⟨∅, by simp⟩⟩
  exact isErgodicChain_gibbs_bscPosterior (rmGeneratorMatrix r m) hp0 hp1 y

/-- The Gibbs sampler transition matrix `gibbsTransitionMatrix μ` on $\mathbb{F}_2^K$ is primitive
for any strictly positive target distribution $\mu > 0$. -/
theorem isPrimitive_gibbsTransitionMatrix [Nonempty K] {μ : (K → ZMod 2) → ℝ}
    (hμ : ∀ m, 0 < μ m) :
    (gibbsTransitionMatrix μ).IsPrimitive :=
  (isErgodicChain_gibbsTransitionMatrix hμ).isPrimitive

/-- For a strictly positive distribution $\mu > 0$ on $\mathbb{F}_2^K$ and any message $\mathbf{m}$
with $\mu(\mathbf{m}) \le 1/2$, the chain bottleneck ratio of the Gibbs sampler satisfies
$\Phi(P) \le 1 - P(\mathbf{m} \to \mathbf{m})$ and
$\Phi(P) \le \frac{1}{|K|} \sum_{i \in K} \frac{\mu(\mathbf{m}^{\oplus i})}{\mu(\mathbf{m})}$. -/
theorem chainBottleneckRatio_gibbsTransitionMatrix_le [Nonempty K] {μ : (K → ZMod 2) → ℝ}
    (hμ : ∀ m, 0 < μ m) {m : K → ZMod 2} (hm : μ m ≤ 1 / 2) :
    chainBottleneckRatio (gibbsTransitionMatrix μ) μ ≤
        1 - gibbsTransitionMatrix μ m m ∧
      chainBottleneckRatio (gibbsTransitionMatrix μ) μ ≤
        (1 / (Fintype.card K : ℝ)) * ∑ i : K, (μ (flipCoord m i) / μ m) := by
  have h1 : chainBottleneckRatio (gibbsTransitionMatrix μ) μ ≤
      1 - gibbsTransitionMatrix μ m m :=
    chainBottleneckRatio_singleton_le (isStochasticMatrix_gibbsTransitionMatrix hμ) (hμ m) hm
  exact ⟨h1, h1.trans (one_sub_gibbsTransitionMatrix_self_le hμ m)⟩

/-- For a strictly positive probability distribution $\mu$ on $\mathbb{F}_2^K$ and any message
$\mathbf{m}$ with $\mu(\mathbf{m}) \le 1/2$, the mixing time of the Gibbs sampler satisfies
$T_{\mathrm{mix}} \ge \frac{1}{4(1 - P(\mathbf{m} \to \mathbf{m}))}$. -/
theorem tvMixingTime_gibbsTransitionMatrix_ge_of_le_half [Nonempty K] {μ : (K → ZMod 2) → ℝ}
    (hμ_prob : IsProbDist μ) (hμ_pos : ∀ m, 0 < μ m) {m : K → ZMod 2} (hm : μ m ≤ 1 / 2) :
    1 / (4 * (1 - gibbsTransitionMatrix μ m m)) ≤
      (tvMixingTime (gibbsTransitionMatrix μ) μ : ℝ) := by
  have hlt : gibbsTransitionMatrix μ m m < 1 := by
    rw [gibbsTransitionMatrix_self]
    have hsum : 0 < ∑ i : K, gibbsTransitionMatrix μ m (flipCoord m i) :=
      Finset.sum_pos (fun i _ ↦ gibbsTransitionMatrix_flipCoord_pos hμ_pos m i)
        Finset.univ_nonempty
    linarith
  exact (isErgodicChain_gibbsTransitionMatrix hμ_pos).tvMixingTime_ge_inv_four_mul_one_sub_self
    (isStochasticMatrix_gibbsTransitionMatrix hμ_pos) hμ_prob
    (isStationaryMeasure_gibbsTransitionMatrix hμ_pos) (hμ_pos m) hm hlt

/-- When the message dimension is $|K| = 1$, a single step of the random-scan single-coordinate
Gibbs sampler from any state $\mathbf{m} \in \mathbb{F}_2^K$ transitions directly to the exact
stationary distribution $\mu$: $P(\mathbf{m} \to \mathbf{m}') = \mu(\mathbf{m}')$. -/
theorem gibbsTransitionMatrix_apply_eq_of_card_eq_one (hK : Fintype.card K = 1)
    {μ : (K → ZMod 2) → ℝ} (hμ_prob : IsProbDist μ) (m m' : K → ZMod 2) :
    gibbsTransitionMatrix μ m m' = μ m' := by
  obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp (by simpa using hK : #(Finset.univ : Finset K) = 1)
  have hK_eq : ∀ i : K, i = i₀ := fun i ↦ Finset.mem_singleton.mp (hi₀ ▸ Finset.mem_univ i)
  have huniv_msg : (Finset.univ : Finset (K → ZMod 2)) = {m, flipCoord m i₀} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hcases : ∀ a b : ZMod 2, a = b ∨ a = b + 1 := by decide
    rcases hcases (x i₀) (m i₀) with h0 | h1
    · left
      ext i
      rw [hK_eq i, h0]
    · right
      ext i
      rw [hK_eq i, h1, flipCoord_apply_self]
  have hsum_one : μ m + μ (flipCoord m i₀) = 1 := by
    have h1 := hμ_prob.sum_eq_one
    rw [huniv_msg, Finset.sum_pair (flipCoord_ne_self m i₀).symm] at h1
    exact h1
  have hm'_cases : m' = m ∨ m' = flipCoord m i₀ := by
    have hmem : m' ∈ ({m, flipCoord m i₀} : Finset (K → ZMod 2)) :=
      huniv_msg ▸ Finset.mem_univ m'
    simpa using hmem
  rcases hm'_cases with rfl | rfl
  · rw [gibbsTransitionMatrix_self, hi₀, Finset.sum_singleton,
      gibbsTransitionMatrix_flipCoord, hK, Nat.cast_one, div_self one_ne_zero, one_mul,
      hsum_one, div_one]
    linarith
  · rw [gibbsTransitionMatrix_flipCoord, hK, Nat.cast_one, div_self one_ne_zero, one_mul,
      hsum_one, div_one]

/-- **One-step mixing of the Gibbs sampler for $k = 1$**: whenever $|K| = 1$ and $\mu$ is a
probability distribution on $\mathbb{F}_2^K$, the total variation mixing time of the Gibbs sampler
satisfies $T_{\mathrm{mix}} \le 1$. -/
theorem tvMixingTime_gibbsTransitionMatrix_of_card_eq_one (hK : Fintype.card K = 1)
    {μ : (K → ZMod 2) → ℝ} (hμ_prob : IsProbDist μ) :
    tvMixingTime (gibbsTransitionMatrix μ) μ ≤ 1 := by
  rw [tvMixingTime_def, mixingTime_def]
  refine Nat.sInf_le ?_
  have hmax : (gibbsTransitionMatrix μ).maxTvDist μ 1 = 0 := by
    rw [maxTvDist_eq_sup', pow_one]
    have hrow : ∀ m : K → ZMod 2, gibbsTransitionMatrix μ m = μ := fun m ↦ by
      ext m'
      exact gibbsTransitionMatrix_apply_eq_of_card_eq_one hK hμ_prob m m'
    simp_rw [hrow, tvDistVec_self]
    exact Finset.sup'_const Finset.univ_nonempty 0
  change (gibbsTransitionMatrix μ).maxTvDist μ 1 ≤ 1 / 4
  rw [hmax]
  norm_num

end GibbsSampler

/-! ### 3. Annealed Posterior Distribution (Remark 2, `main.tex` line 316) -/

section AnnealedDistribution

variable {K : Type*} [Fintype K] [DecidableEq K]

/-- Annealed distribution $p_\alpha(\mathbf{m}) = \frac{\mu(\mathbf{m})^\alpha}{\sum_{\mathbf{m}'}
\mu(\mathbf{m}')^\alpha}$ associated to a positive distribution $\mu$ on $\mathbb{F}_2^K$ and an
annealing exponent $\alpha \in \mathbb{R}$. -/
def annealedDistribution (μ : (K → ZMod 2) → ℝ) (α : ℝ) (m : K → ZMod 2) : ℝ :=
  (μ m) ^ α / ∑ m' : K → ZMod 2, (μ m') ^ α

/-- Definitional unfolding of `annealedDistribution`. -/
theorem annealedDistribution_def (μ : (K → ZMod 2) → ℝ) (α : ℝ) :
    annealedDistribution μ α =
      fun m ↦ (μ m) ^ α / ∑ m' : K → ZMod 2, (μ m') ^ α := by rfl

/-- Pointwise evaluation of `annealedDistribution`. -/
@[simp, grind =]
theorem annealedDistribution_apply (μ : (K → ZMod 2) → ℝ) (α : ℝ) (m : K → ZMod 2) :
    annealedDistribution μ α m = (μ m) ^ α / ∑ m' : K → ZMod 2, (μ m') ^ α := by rfl

/-- For any strictly positive weight function $\mu > 0$ and any exponent $\alpha \in \mathbb{R}$,
`annealedDistribution μ α` is strictly positive everywhere. -/
theorem annealedDistribution_pos {μ : (K → ZMod 2) → ℝ} (hμ : ∀ m, 0 < μ m) (α : ℝ)
    (m : K → ZMod 2) :
    0 < annealedDistribution μ α m := by
  rw [annealedDistribution_apply]
  have hnum : 0 < (μ m) ^ α := Real.rpow_pos_of_pos (hμ m) α
  have hden : 0 < ∑ m' : K → ZMod 2, (μ m') ^ α :=
    Finset.sum_pos (fun m' _ ↦ Real.rpow_pos_of_pos (hμ m') α) Finset.univ_nonempty
  exact div_pos hnum hden

/-- For any strictly positive weight function $\mu > 0$ and any exponent $\alpha \in \mathbb{R}$,
`annealedDistribution μ α` is a probability distribution on $\mathbb{F}_2^K$. -/
theorem isProbDist_annealedDistribution {μ : (K → ZMod 2) → ℝ} (hμ : ∀ m, 0 < μ m) (α : ℝ) :
    IsProbDist (annealedDistribution μ α) := by
  have hden : 0 < ∑ m' : K → ZMod 2, (μ m') ^ α :=
    Finset.sum_pos (fun m' _ ↦ Real.rpow_pos_of_pos (hμ m') α) Finset.univ_nonempty
  refine ⟨fun m ↦ (annealedDistribution_pos hμ α m).le, ?_⟩
  simp only [annealedDistribution_apply, ← Finset.sum_div]
  exact div_self hden.ne'

/-- For any strictly positive weight function $\mu > 0$ and annealing exponent
$\alpha \in \mathbb{R}$, the Gibbs sampler for `annealedDistribution μ α` is ergodic. -/
theorem isErgodicChain_gibbsTransitionMatrix_annealedDistribution [Nonempty K]
    {μ : (K → ZMod 2) → ℝ} (hμ : ∀ m, 0 < μ m) (α : ℝ) :
    IsErgodicChain (gibbsTransitionMatrix (annealedDistribution μ α)) :=
  isErgodicChain_gibbsTransitionMatrix (annealedDistribution_pos hμ α)

end AnnealedDistribution

/-! ### 4. Spectral-Gap Mixing-Time Upper Bound for the Single-Site Gibbs Sampler -/

section GibbsSpectralUpperBound

variable {K : Type*} [Fintype K] [DecidableEq K]

private lemma gibbsTransitionMatrix_mulVec_apply [Nonempty K] {μ : (K → ZMod 2) → ℝ}
    (hμ : ∀ m, 0 < μ m) (f : (K → ZMod 2) → ℝ) (m : K → ZMod 2) :
    (gibbsTransitionMatrix μ *ᵥ f) m =
      (1 / (Fintype.card K : ℝ)) *
        ∑ i : K, (μ m * f m + μ (flipCoord m i) * f (flipCoord m i)) /
          (μ m + μ (flipCoord m i)) := by
  have hK : (Fintype.card K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum :
      (gibbsTransitionMatrix μ *ᵥ f) m =
        gibbsTransitionMatrix μ m m * f m +
          ∑ i : K, gibbsTransitionMatrix μ m (flipCoord m i) * f (flipCoord m i) := by
    rw [Matrix.mulVec, dotProduct]
    have hmem : m ∈ (Finset.univ : Finset (K → ZMod 2)) := Finset.mem_univ m
    rw [← Finset.add_sum_erase _ _ hmem]
    congr 1
    have hmap :
        ∑ i : K, gibbsTransitionMatrix μ m (flipCoord m i) * f (flipCoord m i) =
          ∑ x ∈ (Finset.univ : Finset K).image (flipCoord m),
            gibbsTransitionMatrix μ m x * f x := by
      rw [Finset.sum_image (fun i _ j _ hij ↦ flipCoord_inj m hij)]
    rw [hmap]
    refine (Finset.sum_subset ?_ ?_).symm
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      exact Finset.mem_erase.mpr ⟨flipCoord_ne_self m i, Finset.mem_univ _⟩
    · intro x hx hnot
      have hne : x ≠ m := (Finset.mem_erase.mp hx).1
      have hnoflip : ∀ i : K, x ≠ flipCoord m i := by
        intro i hi
        exact hnot (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi.symm⟩)
      rw [gibbsTransitionMatrix_of_ne_of_forall_ne μ hne hnoflip, zero_mul]
  rw [hsum, gibbsTransitionMatrix_self]
  have hself :
      1 - ∑ i : K, gibbsTransitionMatrix μ m (flipCoord m i) =
        (1 / (Fintype.card K : ℝ)) *
          ∑ i : K, μ m / (μ m + μ (flipCoord m i)) := by
    have hone : (1 : ℝ) = (1 / (Fintype.card K : ℝ)) * ∑ _i : K, (1 : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, one_div_mul_cancel hK]
    nth_rw 1 [hone]
    simp_rw [gibbsTransitionMatrix_flipCoord]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hpos : 0 < μ m + μ (flipCoord m i) := add_pos (hμ m) (hμ (flipCoord m i))
    field_simp [hpos.ne']
    ring
  rw [hself]
  simp_rw [gibbsTransitionMatrix_flipCoord]
  have h1 :
      (1 / (Fintype.card K : ℝ) * ∑ i : K, μ m / (μ m + μ (flipCoord m i))) * f m =
        ∑ i : K, (1 / (Fintype.card K : ℝ)) * (μ m / (μ m + μ (flipCoord m i)) * f m) := by
    rw [mul_right_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [h1, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpos : 0 < μ m + μ (flipCoord m i) := add_pos (hμ m) (hμ (flipCoord m i))
  field_simp [hpos.ne']

/-- The single-site Gibbs transition operator is positive semidefinite in $L^2(\mu)$. -/
private lemma l2Inner_gibbsTransitionMatrix_mulVec_nonneg [Nonempty K] {μ : (K → ZMod 2) → ℝ}
    (hμ : ∀ m, 0 < μ m) (f : (K → ZMod 2) → ℝ) :
    0 ≤ l2Inner μ f (gibbsTransitionMatrix μ *ᵥ f) := by
  rw [l2Inner_def]
  simp_rw [gibbsTransitionMatrix_mulVec_apply hμ, mul_left_comm (μ _),
    mul_left_comm (f _), ← Finset.mul_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hsum_nonneg :
      0 ≤ ∑ m : K → ZMod 2,
        (1 / (Fintype.card K : ℝ)) *
          (μ m * f m * ((μ m * f m + μ (flipCoord m i) * f (flipCoord m i)) /
            (μ m + μ (flipCoord m i)))) := by
    let e : (K → ZMod 2) ≃ (K → ZMod 2) :=
      ⟨fun m ↦ flipCoord m i, fun m ↦ flipCoord m i,
        fun m ↦ flipCoord_flipCoord m i, fun m ↦ flipCoord_flipCoord m i⟩
    have heq :
        ∑ m : K → ZMod 2,
          (μ m * f m * ((μ m * f m + μ (flipCoord m i) * f (flipCoord m i)) /
            (μ m + μ (flipCoord m i)))) =
        ∑ m : K → ZMod 2,
          (μ (flipCoord m i) * f (flipCoord m i) *
            ((μ m * f m + μ (flipCoord m i) * f (flipCoord m i)) /
              (μ m + μ (flipCoord m i)))) := by
      refine Fintype.sum_equiv e _ _ fun m ↦ ?_
      change μ m * f m * ((μ m * f m + μ (flipCoord m i) * f (flipCoord m i)) /
          (μ m + μ (flipCoord m i))) =
        μ (flipCoord (flipCoord m i) i) * f (flipCoord (flipCoord m i) i) *
          ((μ (flipCoord m i) * f (flipCoord m i) +
            μ (flipCoord (flipCoord m i) i) * f (flipCoord (flipCoord m i) i)) /
            (μ (flipCoord m i) + μ (flipCoord (flipCoord m i) i)))
      rw [flipCoord_flipCoord, add_comm (μ (flipCoord m i) * _), add_comm (μ (flipCoord m i))]
    have h2 :
        2 * ∑ m : K → ZMod 2,
          (μ m * f m * ((μ m * f m + μ (flipCoord m i) * f (flipCoord m i)) /
            (μ m + μ (flipCoord m i)))) =
        ∑ m : K → ZMod 2,
          (μ m * f m + μ (flipCoord m i) * f (flipCoord m i)) ^ 2 /
            (μ m + μ (flipCoord m i)) := by
      rw [two_mul]
      nth_rw 2 [heq]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hpos : 0 < μ m + μ (flipCoord m i) := add_pos (hμ m) (hμ (flipCoord m i))
      field_simp [hpos.ne']
    have hsq_nn :
        0 ≤ ∑ m : K → ZMod 2,
          (μ m * f m + μ (flipCoord m i) * f (flipCoord m i)) ^ 2 /
            (μ m + μ (flipCoord m i)) :=
      Finset.sum_nonneg fun m _ ↦
        div_nonneg (sq_nonneg _) (add_pos (hμ m) (hμ (flipCoord m i))).le
    have hinner_nn :
        0 ≤ ∑ m : K → ZMod 2,
          (μ m * f m * ((μ m * f m + μ (flipCoord m i) * f (flipCoord m i)) /
            (μ m + μ (flipCoord m i)))) := by linarith
    rw [← Finset.mul_sum]
    exact mul_nonneg (by positivity) hinner_nn
  refine hsum_nonneg.trans_eq ?_
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  ring

private lemma gibbs_dirichlet_eq [Nonempty K] {μ : (K → ZMod 2) → ℝ} (hμ : ∀ m, 0 < μ m)
    (f : (K → ZMod 2) → ℝ) :
    l2Inner μ f f - l2Inner μ f (gibbsTransitionMatrix μ *ᵥ f) =
      (1 / (2 * (Fintype.card K : ℝ))) *
        ∑ i : K, ∑ m : K → ZMod 2,
          (μ m * μ (flipCoord m i) / (μ m + μ (flipCoord m i))) *
            (f m - f (flipCoord m i)) ^ 2 := by
  have hK : (Fintype.card K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hdiff :
      l2Inner μ f f - l2Inner μ f (gibbsTransitionMatrix μ *ᵥ f) =
        (1 / (Fintype.card K : ℝ)) *
          ∑ i : K, ∑ m : K → ZMod 2,
            (μ m * μ (flipCoord m i) / (μ m + μ (flipCoord m i))) *
              (f m * (f m - f (flipCoord m i))) := by
    rw [l2Inner_def, l2Inner_def, ← Finset.sum_sub_distrib]
    have hterm : ∀ m : K → ZMod 2,
        μ m * (f m * f m) - μ m * (f m * (gibbsTransitionMatrix μ *ᵥ f) m) =
          (1 / (Fintype.card K : ℝ)) *
            ∑ i : K,
              (μ m * μ (flipCoord m i) / (μ m + μ (flipCoord m i))) *
                (f m * (f m - f (flipCoord m i))) := by
      intro m
      rw [gibbsTransitionMatrix_mulVec_apply hμ]
      have h1 :
          μ m * (f m * f m) =
            (1 / (Fintype.card K : ℝ)) * ∑ _i : K, μ m * (f m * f m) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp [hK]
      have h2 :
          μ m * (f m * ((1 / (Fintype.card K : ℝ)) *
            ∑ i : K, (μ m * f m + μ (flipCoord m i) * f (flipCoord m i)) /
              (μ m + μ (flipCoord m i)))) =
          (1 / (Fintype.card K : ℝ)) *
            ∑ i : K, μ m * (f m * ((μ m * f m + μ (flipCoord m i) * f (flipCoord m i)) /
              (μ m + μ (flipCoord m i)))) := by
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      rw [h2]
      nth_rw 1 [h1]
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hpos : 0 < μ m + μ (flipCoord m i) := add_pos (hμ m) (hμ (flipCoord m i))
      field_simp [hpos.ne']
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [hdiff]
  have hsym : ∀ i : K,
      2 * ∑ m : K → ZMod 2,
        (μ m * μ (flipCoord m i) / (μ m + μ (flipCoord m i))) *
          (f m * (f m - f (flipCoord m i))) =
      ∑ m : K → ZMod 2,
        (μ m * μ (flipCoord m i) / (μ m + μ (flipCoord m i))) *
          (f m - f (flipCoord m i)) ^ 2 := by
    intro i
    let e : (K → ZMod 2) ≃ (K → ZMod 2) :=
      ⟨fun m ↦ flipCoord m i, fun m ↦ flipCoord m i,
        fun m ↦ flipCoord_flipCoord m i, fun m ↦ flipCoord_flipCoord m i⟩
    have heq :
        ∑ m : K → ZMod 2,
          (μ m * μ (flipCoord m i) / (μ m + μ (flipCoord m i))) *
            (f m * (f m - f (flipCoord m i))) =
        ∑ m : K → ZMod 2,
          (μ m * μ (flipCoord m i) / (μ m + μ (flipCoord m i))) *
            (f (flipCoord m i) * (f (flipCoord m i) - f m)) := by
      refine Fintype.sum_equiv e _ _ fun m ↦ ?_
      change (μ m * μ (flipCoord m i) / (μ m + μ (flipCoord m i))) *
          (f m * (f m - f (flipCoord m i))) =
        (μ (flipCoord m i) * μ (flipCoord (flipCoord m i) i) /
          (μ (flipCoord m i) + μ (flipCoord (flipCoord m i) i))) *
          (f (flipCoord (flipCoord m i) i) *
            (f (flipCoord (flipCoord m i) i) - f (flipCoord m i)))
      rw [flipCoord_flipCoord, mul_comm (μ (flipCoord m i)), add_comm (μ (flipCoord m i))]
    rw [two_mul]
    nth_rw 2 [heq]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  have h2 :
      2 * ∑ i : K, ∑ m : K → ZMod 2,
        (μ m * μ (flipCoord m i) / (μ m + μ (flipCoord m i))) *
          (f m * (f m - f (flipCoord m i))) =
      ∑ i : K, ∑ m : K → ZMod 2,
        (μ m * μ (flipCoord m i) / (μ m + μ (flipCoord m i))) *
          (f m - f (flipCoord m i)) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ hsym i
  calc (1 / (Fintype.card K : ℝ)) *
        ∑ i : K, ∑ m : K → ZMod 2,
          (μ m * μ (flipCoord m i) / (μ m + μ (flipCoord m i))) *
            (f m * (f m - f (flipCoord m i)))
      = (1 / (2 * (Fintype.card K : ℝ))) *
          (2 * ∑ i : K, ∑ m : K → ZMod 2,
            (μ m * μ (flipCoord m i) / (μ m + μ (flipCoord m i))) *
              (f m * (f m - f (flipCoord m i)))) := by ring
    _ = _ := by rw [h2]

private lemma sq_sub_le_card_mul_sum_flipCoord (f : (K → ZMod 2) → ℝ) (x y : K → ZMod 2) :
    (f y - f x) ^ 2 ≤
      (Fintype.card K : ℝ) *
        ∑ i : K, ∑ m : K → ZMod 2, (f m - f (flipCoord m i)) ^ 2 := by
  let k := Fintype.card K
  let e : Fin k ≃ K := (Fintype.equivFin K).symm
  let z : ℕ → (K → ZMod 2) := fun t j ↦
    if (e.symm j : ℕ) < t then y j else x j
  have hz0 : z 0 = x := by
    ext j
    simp [z]
  have hzk : z k = y := by
    ext j
    have hlt : (e.symm j : ℕ) < k := (e.symm j).isLt
    simp [z, hlt]
  have htele : f y - f x = ∑ t ∈ Finset.range k, (f (z (t + 1)) - f (z t)) := by
    rw [← hz0, ← hzk]
    exact (Finset.sum_range_sub (fun t ↦ f (z t)) k).symm
  rw [htele]
  have hcs :
      (∑ t ∈ Finset.range k, (f (z (t + 1)) - f (z t))) ^ 2 ≤
        (k : ℝ) * ∑ t ∈ Finset.range k, (f (z (t + 1)) - f (z t)) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range k)
      (fun _ ↦ (1 : ℝ)) (fun t ↦ f (z (t + 1)) - f (z t))
    simpa [Finset.card_range] using h
  refine hcs.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg k))
  have hfin :
      ∑ t ∈ Finset.range k, (f (z (t + 1)) - f (z t)) ^ 2 =
        ∑ t : Fin k, (f (z ((t : ℕ) + 1)) - f (z (t : ℕ))) ^ 2 :=
    (Fin.sum_univ_eq_sum_range (fun t ↦ (f (z (t + 1)) - f (z t)) ^ 2) k).symm
  rw [hfin]
  have hstep : ∀ t : Fin k,
      (f (z ((t : ℕ) + 1)) - f (z (t : ℕ))) ^ 2 ≤
        ∑ m : K → ZMod 2, (f m - f (flipCoord m (e t))) ^ 2 := by
    intro t
    by_cases hxy : x (e t) = y (e t)
    · have hzeq : z ((t : ℕ) + 1) = z (t : ℕ) := by
        ext j
        by_cases hj : j = e t
        · subst hj
          simp [z, hxy]
        · have hne : (e.symm j : ℕ) ≠ (t : ℕ) := by
            intro h
            exact hj (by simpa using congrArg e (Fin.ext h))
          have hiff : ((e.symm j : ℕ) < (t : ℕ) + 1) ↔ ((e.symm j : ℕ) < (t : ℕ)) := by omega
          simp [z, hiff]
      rw [hzeq, sub_self, zero_pow two_ne_zero]
      exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    · have hzflip : z ((t : ℕ) + 1) = flipCoord (z (t : ℕ)) (e t) := by
        ext j
        by_cases hj : j = e t
        · subst hj
          have h1 : (e.symm (e t) : ℕ) = (t : ℕ) := by simp
          simp only [z, h1, lt_add_iff_pos_right, zero_lt_one, ↓reduceIte, lt_self_iff_false,
            flipCoord_apply_self]
          exact zmod_two_eq_add_one_of_ne hxy
        · have hne : (e.symm j : ℕ) ≠ (t : ℕ) := by
            intro h
            exact hj (by simpa using congrArg e (Fin.ext h))
          have hiff : ((e.symm j : ℕ) < (t : ℕ) + 1) ↔ ((e.symm j : ℕ) < (t : ℕ)) := by omega
          simp [z, flipCoord_apply_ne _ hj, hiff]
      rw [hzflip, sub_sq_comm]
      exact Finset.single_le_sum (f := fun m ↦ (f m - f (flipCoord m (e t))) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (z (t : ℕ)))
  calc ∑ t : Fin k, (f (z ((t : ℕ) + 1)) - f (z (t : ℕ))) ^ 2
      ≤ ∑ t : Fin k, ∑ m : K → ZMod 2, (f m - f (flipCoord m (e t))) ^ 2 :=
        Finset.sum_le_sum fun t _ ↦ hstep t
    _ = ∑ i : K, ∑ m : K → ZMod 2, (f m - f (flipCoord m i)) ^ 2 :=
        Fintype.sum_equiv e _ _ (fun _ ↦ rfl)

/-- Spectral-gap lower bound for the single-site Gibbs sampler: for any strictly positive
probability distribution $\mu$ on $\mathbb{F}_2^K$ ($|K| \ge 1$), the absolute spectral gap
satisfies $\gamma_* \ge \frac{\mu_{\min}}{2 |K|^2}$. -/
theorem absSpectralGap_gibbsTransitionMatrix_ge [Nonempty K] {μ : (K → ZMod 2) → ℝ}
    (hμ_prob : IsProbDist μ) (hμ_pos : ∀ m, 0 < μ m) :
    Finset.univ.inf' Finset.univ_nonempty μ / (2 * (Fintype.card K : ℝ) ^ 2) ≤
      (gibbsTransitionMatrix μ).absSpectralGap := by
  have : Nontrivial (K → ZMod 2) := ⟨⟨0, fun _ ↦ 1, fun h ↦ by
    obtain ⟨i₀⟩ := ‹Nonempty K›
    exact zero_ne_one (congrFun h i₀)⟩⟩
  have hP := isStochasticMatrix_gibbsTransitionMatrix hμ_pos
  have hrev := isReversibleMeasure_gibbsTransitionMatrix μ
  obtain ⟨f, r, hf_ne, hf_mean, hPf, hr_abs⟩ :=
    Matrix.exists_meanZero_eigenvector_abs_eq_secondEigenvalueAbs hP hrev hμ_prob hμ_pos
  have hff_pos : 0 < l2Inner μ f f := by
    rw [l2Inner_def]
    obtain ⟨m₀, hm₀⟩ : ∃ m₀, f m₀ ≠ 0 := Function.ne_iff.mp hf_ne
    refine Finset.sum_pos' (fun m _ ↦ mul_nonneg (hμ_pos m).le (mul_self_nonneg (f m))) ?_
    exact ⟨m₀, Finset.mem_univ m₀, mul_pos (hμ_pos m₀) (mul_self_pos.mpr hm₀)⟩
  have hr_nn : 0 ≤ r := by
    have hpsd := l2Inner_gibbsTransitionMatrix_mulVec_nonneg hμ_pos f
    rw [hPf, l2Inner_comm, l2Inner_smul_left, l2Inner_comm] at hpsd
    exact nonneg_of_mul_nonneg_left hpsd hff_pos
  have hr_eq : r = (gibbsTransitionMatrix μ).secondEigenvalueAbs := by
    rw [← hr_abs, abs_of_nonneg hr_nn]
  have hvar_eq :
      l2Inner μ f f = (1 / 2 : ℝ) * ∑ x : K → ZMod 2, ∑ y : K → ZMod 2,
        μ x * μ y * (f y - f x) ^ 2 := by
    have hmean : ∑ x : K → ZMod 2, μ x * f x = 0 := by
      simpa [l2Inner_def] using hf_mean
    have h1 : ∑ x : K → ZMod 2, μ x = 1 := hμ_prob.sum_eq_one
    have hexp :
        ∑ x : K → ZMod 2, ∑ y : K → ZMod 2, μ x * μ y * (f y - f x) ^ 2 =
          2 * l2Inner μ f f := by
      have hpt : ∀ x y : K → ZMod 2,
          μ x * μ y * (f y - f x) ^ 2 =
            μ x * (μ y * (f y * f y)) - 2 * ((μ x * f x) * (μ y * f y)) +
              (μ x * (f x * f x)) * μ y := fun x y ↦ by ring
      simp only [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, h1, hmean, mul_zero, sub_zero, one_mul, mul_one]
      rw [l2Inner_def]
      ring
    linarith
  set μmin : ℝ := Finset.univ.inf' Finset.univ_nonempty μ
  have hμmin_le : ∀ m, μmin ≤ μ m := fun m ↦ Finset.inf'_le μ (Finset.mem_univ m)
  have hμmin_pos : 0 < μmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun m _ ↦ hμ_pos m
  have hvar_le :
      l2Inner μ f f ≤
        ((Fintype.card K : ℝ) / 2) *
          ∑ i : K, ∑ m : K → ZMod 2, (f m - f (flipCoord m i)) ^ 2 := by
    rw [hvar_eq]
    calc (1 / 2 : ℝ) * ∑ x, ∑ y, μ x * μ y * (f y - f x) ^ 2
        ≤ (1 / 2 : ℝ) * ∑ x, ∑ y,
            μ x * μ y * ((Fintype.card K : ℝ) *
              ∑ i : K, ∑ m : K → ZMod 2, (f m - f (flipCoord m i)) ^ 2) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦
            Finset.sum_le_sum fun y _ ↦
              mul_le_mul_of_nonneg_left (sq_sub_le_card_mul_sum_flipCoord f x y)
                (mul_nonneg (hμ_pos x).le (hμ_pos y).le)) (by norm_num)
      _ = ((Fintype.card K : ℝ) / 2) *
            ∑ i : K, ∑ m : K → ZMod 2, (f m - f (flipCoord m i)) ^ 2 := by
          simp only [← Finset.sum_mul, ← Finset.mul_sum, hμ_prob.sum_eq_one, mul_one, one_mul]
          ring
  have hdir_ge :
      (μmin / (4 * (Fintype.card K : ℝ))) *
          ∑ i : K, ∑ m : K → ZMod 2, (f m - f (flipCoord m i)) ^ 2 ≤
        l2Inner μ f f - l2Inner μ f (gibbsTransitionMatrix μ *ᵥ f) := by
    rw [gibbs_dirichlet_eq hμ_pos f]
    have hK_pos : (0 : ℝ) < (Fintype.card K : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    calc (μmin / (4 * (Fintype.card K : ℝ))) *
          ∑ i : K, ∑ m : K → ZMod 2, (f m - f (flipCoord m i)) ^ 2
        = (1 / (2 * (Fintype.card K : ℝ))) *
            ∑ i : K, ∑ m : K → ZMod 2, (μmin / 2) * (f m - f (flipCoord m i)) ^ 2 := by
          simp_rw [← Finset.mul_sum]
          ring
      _ ≤ (1 / (2 * (Fintype.card K : ℝ))) *
            ∑ i : K, ∑ m : K → ZMod 2,
              (μ m * μ (flipCoord m i) / (μ m + μ (flipCoord m i))) *
                (f m - f (flipCoord m i)) ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
            Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
              (by positivity)
          have hpos : 0 < μ m + μ (flipCoord m i) := add_pos (hμ_pos m) (hμ_pos (flipCoord m i))
          rw [div_le_div_iff₀ (by norm_num) hpos]
          nlinarith [hμmin_le m, hμmin_le (flipCoord m i), hμ_pos m, hμ_pos (flipCoord m i)]
  have hdir_eq :
      l2Inner μ f f - l2Inner μ f (gibbsTransitionMatrix μ *ᵥ f) =
        (gibbsTransitionMatrix μ).absSpectralGap * l2Inner μ f f := by
    rw [hPf, l2Inner_comm μ f (r • f), l2Inner_smul_left, l2Inner_comm, hr_eq,
      Matrix.absSpectralGap_def]
    ring
  have hK_pos : (0 : ℝ) < (Fintype.card K : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcomb :
      (μmin / (2 * (Fintype.card K : ℝ) ^ 2)) * l2Inner μ f f ≤
        (gibbsTransitionMatrix μ).absSpectralGap * l2Inner μ f f := by
    rw [← hdir_eq]
    calc (μmin / (2 * (Fintype.card K : ℝ) ^ 2)) * l2Inner μ f f
        ≤ (μmin / (2 * (Fintype.card K : ℝ) ^ 2)) *
            (((Fintype.card K : ℝ) / 2) *
              ∑ i : K, ∑ m : K → ZMod 2, (f m - f (flipCoord m i)) ^ 2) :=
          mul_le_mul_of_nonneg_left hvar_le (by positivity)
      _ = (μmin / (4 * (Fintype.card K : ℝ))) *
            ∑ i : K, ∑ m : K → ZMod 2, (f m - f (flipCoord m i)) ^ 2 := by
          field_simp [hK_pos.ne']
          ring
      _ ≤ l2Inner μ f f - l2Inner μ f (gibbsTransitionMatrix μ *ᵥ f) := hdir_ge
  exact le_of_mul_le_mul_right hcomb hff_pos

/-- **Spectral-gap mixing-time upper bound for the single-site Gibbs sampler**: for any strictly
positive probability distribution $\mu$ on $\mathbb{F}_2^K$ ($|K| \ge 1$),
$T_{\mathrm{mix}} \le \frac{2 |K|^2}{\mu_{\min}} \log\left(\frac{4}{\mu_{\min}}\right)$. -/
theorem tvMixingTime_gibbsTransitionMatrix_le [Nonempty K] {μ : (K → ZMod 2) → ℝ}
    (hμ_prob : IsProbDist μ) (hμ_pos : ∀ m, 0 < μ m) :
    (tvMixingTime (gibbsTransitionMatrix μ) μ : ℝ) ≤
      (2 * (Fintype.card K : ℝ) ^ 2 / Finset.univ.inf' Finset.univ_nonempty μ) *
        Real.log (4 / Finset.univ.inf' Finset.univ_nonempty μ) := by
  have hP := isStochasticMatrix_gibbsTransitionMatrix hμ_pos
  have hPrim := isPrimitive_gibbsTransitionMatrix hμ_pos
  have hrev := isReversibleMeasure_gibbsTransitionMatrix μ
  have hmix := Matrix.mixingTime_le_relaxationTime_mul_log_inv_mul_of_le_one hP hPrim hrev hμ_prob
    (ε := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
  rw [← tvMixingTime_def] at hmix
  set μmin : ℝ := Finset.univ.inf' Finset.univ_nonempty μ
  have hμmin_pos : 0 < μmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun m _ ↦ hμ_pos m
  have hμmin_le1 : μmin ≤ 1 := hμ_prob.inf'_le_one
  have hgap_ge := absSpectralGap_gibbsTransitionMatrix_ge hμ_prob hμ_pos
  have hK_pos : (0 : ℝ) < (Fintype.card K : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hrel_le :
      (gibbsTransitionMatrix μ).relaxationTime ≤ 2 * (Fintype.card K : ℝ) ^ 2 / μmin := by
    rw [Matrix.relaxationTime_def]
    have h1 := one_div_le_one_div_of_le (by positivity) hgap_ge
    rwa [one_div_div] at h1
  have hinv_eq : ((1 / 4 : ℝ) * μmin)⁻¹ = 4 / μmin := by
    field_simp [hμmin_pos.ne']
  rw [hinv_eq] at hmix
  have hlog_nn : 0 ≤ Real.log (4 / μmin) :=
    Real.log_nonneg ((one_le_div hμmin_pos).mpr (by linarith))
  exact hmix.trans (mul_le_mul_of_nonneg_right hrel_le hlog_nn)

end GibbsSpectralUpperBound

end Papers.arxiv_2505_00974
