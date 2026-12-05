module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Bortnovskyi, June Duvivier, Pedro
   Espinosa, Michael Lucas, Steven J. Miller, Tiancheng Pan, Arman Rysmakhanov, Iana Vranesko,
   Ren Watson, Steven Zanetti, "Properties of Multidimensional Vector Zeckendorf
   Representations", arXiv:2510.15923, https://arxiv.org/abs/2510.15923. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2510_15923.VectorRep

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Probability Spaces and Spacing Gap Measures on Vector Zeckendorf Shells

This module constructs the discrete uniform probability spaces on the vector Zeckendorf shells
$D_n \setminus D_{n-1}$ and valid binary words $W_{n,k}$, establishes the pushforward and law
identities between summand counts $K_n$ and word weights $X_n$, and formalizes individual and
average spacing gap measures together with gap-length probabilities under standard Lean axioms.

## Main declarations

- **Shell and word probability spaces**: `ShellVec`, `shellProbMeasure`, `shellSummandRV`,
  `wordProbMeasure`, `wordOnesRV`, `map_wordEquiv_shellProbMeasure`,
  `wordProbMeasure_onesCount_eq_shellProbMeasure_srSummandCount`,
  `integral_wordOnesRV_eq_shellSummandRV`, `variance_wordOnesRV_eq_shellSummandRV`.
- **Spacing gap measures**: `srOrderedIndices`, `srGaps`, `spacingGapMeasure`, `totalGaps`,
  `gapLengthCount`, `gapProb`, `avgSpacingGapMeasure`, `avgSpacingGapMeasure_eq_weighted_sum`,
  `avgSpacingGapMeasure_eq_sum_gapProb_dirac`.

## Source correspondence

- Definitions 1.21, 1.22, 3.7: `shellProbMeasure`, `shellSummandRV`, `spacingGapMeasure`,
  `totalGaps`, `gapProb`, `avgSpacingGapMeasure`, `wordProbMeasure`, `wordOnesRV`,
  `map_wordEquiv_shellProbMeasure`.

## Formalization notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2510_15923

open scoped ENNReal NNReal

/-! ### 1. Discrete Uniform Probability Spaces on Shells and Valid Words -/

/-- Shell subtype `D_n \ D_{n-1}` of vectors in `ℤ^{k-1}` with `J(v) = n`. -/
abbrev ShellVec (k : ℕ) (hk : 2 ≤ k) (n : ℕ) : Type :=
  {v : Fin (k - 1) → ℤ // v ∈ exactIndexFinset k hk n}

theorem card_shellVec {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    Fintype.card (ShellVec k hk n) = kbonacciNat k (n + 2) - kbonacciNat k (n + 1) := by
  rw [Fintype.card_coe, card_exactIndexFinset hk hn]

theorem kbonacciNat_lt_succ_of_one_le {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    kbonacciNat k (n + 1) < kbonacciNat k (n + 2) :=
  kbonacciNat_strictMonoOn hk (by change 2 ≤ n + 1; omega) (by change 2 ≤ n + 2; omega) (by omega)

theorem sub_kbonacciNat_pos {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    0 < kbonacciNat k (n + 2) - kbonacciNat k (n + 1) := by
  have := kbonacciNat_lt_succ_of_one_le hk hn; omega

theorem shellVec_nonempty {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) : Nonempty (ShellVec k hk n) :=
  ⟨⟨kbonacciVec k (-(n : ℤ)),
    (mem_exactIndexFinset hk hn).mpr (maxKbonacciIndex_kbonacciVec_neg hk hn)⟩⟩

theorem validWord_nonempty {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) : Nonempty (ValidWord n k) :=
  (shellVec_nonempty hk hn).map (wordEquiv hk hn)

private def uniformPMFOfCardPos {α : Type*} [Fintype α] (hpos : 0 < Fintype.card α) : PMF α :=
  PMF.ofFintype (fun _ => (Fintype.card α : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top _))

private theorem toMeasure_uniformPMFOfCardPos_apply {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hpos : 0 < Fintype.card α) (A : Set α) :
    (uniformPMFOfCardPos hpos).toMeasure A = (Nat.card A : ℝ≥0∞) / (Fintype.card α : ℝ≥0∞) := by
  classical
  rw [PMF.toMeasure_apply_fintype, uniformPMFOfCardPos]
  simp only [PMF.ofFintype_apply, Set.indicator]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]; congr 1
  have hcard : (Finset.univ.filter (· ∈ A)).card = Nat.card A := by
    rw [Nat.card_eq_fintype_card, Fintype.card_ofFinset]
  exact_mod_cast hcard

private theorem toMeasure_uniformPMFOfCardPos_real_apply {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hpos : 0 < Fintype.card α) (A : Set α) :
    ((uniformPMFOfCardPos hpos).toMeasure).real A = (Nat.card A : ℝ) / (Fintype.card α : ℝ) := by
  rw [MeasureTheory.measureReal_def, toMeasure_uniformPMFOfCardPos_apply,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]

private theorem map_equiv_toMeasure_uniformPMFOfCardPos {α β : Type*} [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace α] [MeasurableSingletonClass β]
    (hα : 0 < Fintype.card α) (hβ : 0 < Fintype.card β) (e : α ≃ β) :
    ((uniformPMFOfCardPos hα).toMeasure).map e = (uniformPMFOfCardPos hβ).toMeasure := by
  refine MeasureTheory.Measure.ext fun s hs => ?_
  rw [MeasureTheory.Measure.map_apply Measurable.of_discrete hs,
    toMeasure_uniformPMFOfCardPos_apply, toMeasure_uniformPMFOfCardPos_apply]
  have hpre : Nat.card (e ⁻¹' s) = Nat.card s := Nat.card_congr
    { toFun := fun x => ⟨e x.1, x.2⟩, invFun := fun y => ⟨e.symm y.1, by simp [y.2]⟩,
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1),
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1) }
  rw [hpre, Fintype.card_congr e]

/-- Discrete uniform probability measure `ℙ_n` on the vector shell `D_n \ D_{n-1}`. -/
def shellProbMeasure (k : ℕ) (hk : 2 ≤ k) (n : ℕ) (hn : 1 ≤ n) :
    MeasureTheory.Measure (ShellVec k hk n) :=
  (uniformPMFOfCardPos (α := ShellVec k hk n)
    (by rw [card_shellVec hk hn]; exact sub_kbonacciNat_pos hk hn)).toMeasure

instance instIsProbabilityMeasureShellProbMeasure (k : ℕ) (hk : 2 ≤ k) (n : ℕ) (hn : 1 ≤ n) :
    MeasureTheory.IsProbabilityMeasure (shellProbMeasure k hk n hn) :=
  PMF.toMeasure.isProbabilityMeasure _

theorem shellProbMeasure_apply {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) (A : Set (ShellVec k hk n)) :
    shellProbMeasure k hk n hn A =
      (Nat.card A : ℝ≥0∞) / ((kbonacciNat k (n + 2) - kbonacciNat k (n + 1) : ℕ) : ℝ≥0∞) := by
  rw [shellProbMeasure, toMeasure_uniformPMFOfCardPos_apply, card_shellVec hk hn]

@[simp, grind =] theorem shellProbMeasure_real_apply {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    (A : Set (ShellVec k hk n)) :
    (shellProbMeasure k hk n hn).real A =
      (Nat.card A : ℝ) / ((kbonacciNat k (n + 2) : ℝ) - (kbonacciNat k (n + 1) : ℝ)) := by
  rw [shellProbMeasure, toMeasure_uniformPMFOfCardPos_real_apply, card_shellVec hk hn,
    Nat.cast_sub (kbonacciNat_lt_succ_of_one_le hk hn).le]

theorem shellProbMeasure_real_finset {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    {A : Finset (Fin (k - 1) → ℤ)} (hA : A ⊆ exactIndexFinset k hk n) :
    (shellProbMeasure k hk n hn).real {v : ShellVec k hk n | v.1 ∈ A} =
      (A.card : ℝ) / ((kbonacciNat k (n + 2) : ℝ) - (kbonacciNat k (n + 1) : ℝ)) := by
  rw [shellProbMeasure_real_apply]; congr 2
  have heq : Nat.card {v : ShellVec k hk n | v.1 ∈ A} = Nat.card {u : Fin (k - 1) → ℤ // u ∈ A} :=
    Nat.card_congr ⟨fun v => ⟨v.1.1, v.2⟩, fun u => ⟨⟨u.1, hA u.2⟩, u.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [heq, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Summand-count random variable `K_n(v) = κ(v)` on `D_n \ D_{n-1}`. -/
def shellSummandRV (k : ℕ) (hk : 2 ≤ k) (n : ℕ) (v : ShellVec k hk n) : ℝ :=
  (srSummandCount k hk v.1 : ℝ)

theorem shellSummandRV_def (k : ℕ) (hk : 2 ≤ k) (n : ℕ) (v : ShellVec k hk n) :
    shellSummandRV k hk n v = (srSummandCount k hk v.1 : ℝ) := by rfl

@[simp, grind =] theorem shellSummandRV_apply (k : ℕ) (hk : 2 ≤ k) (n : ℕ)
    (v : ShellVec k hk n) : shellSummandRV k hk n v = (srSummandCount k hk v.1 : ℝ) := by rfl

/-- Discrete uniform probability measure `ℙ_n^{(W)}` on `W_{n,k}` (`ValidWord n k`). -/
def wordProbMeasure (k : ℕ) (hk : 2 ≤ k) (n : ℕ) (hn : 1 ≤ n) :
    MeasureTheory.Measure (ValidWord n k) :=
  (uniformPMFOfCardPos (α := ValidWord n k)
    (by rw [card_validWord hk hn]; exact sub_kbonacciNat_pos hk hn)).toMeasure

instance instIsProbabilityMeasureWordProbMeasure (k : ℕ) (hk : 2 ≤ k) (n : ℕ) (hn : 1 ≤ n) :
    MeasureTheory.IsProbabilityMeasure (wordProbMeasure k hk n hn) :=
  PMF.toMeasure.isProbabilityMeasure _

theorem wordProbMeasure_apply {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) (A : Set (ValidWord n k)) :
    wordProbMeasure k hk n hn A = (Nat.card A : ℝ≥0∞) / (Fintype.card (ValidWord n k) : ℝ≥0∞) :=
  toMeasure_uniformPMFOfCardPos_apply _ A

@[simp, grind =] theorem wordProbMeasure_real_apply {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    (A : Set (ValidWord n k)) :
    (wordProbMeasure k hk n hn).real A = (Nat.card A : ℝ) / (Fintype.card (ValidWord n k) : ℝ) :=
  toMeasure_uniformPMFOfCardPos_real_apply _ A

/-- Ones-count random variable `X_n(w)` on `W_{n,k}` (`ValidWord n k`). -/
def wordOnesRV (n k : ℕ) (w : ValidWord n k) : ℝ := (w.onesCount : ℝ)

theorem wordOnesRV_def (n k : ℕ) (w : ValidWord n k) : wordOnesRV n k w = (w.onesCount : ℝ) := by
  rfl

@[simp, grind =] theorem wordOnesRV_apply (n k : ℕ) (w : ValidWord n k) :
    wordOnesRV n k w = (w.onesCount : ℝ) := by rfl

/-- Pushforward of the uniform shell measure `ℙ_n` along `wordEquiv` equals `ℙ_n^{(W)}`. -/
@[simp] theorem map_wordEquiv_shellProbMeasure {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    (shellProbMeasure k hk n hn).map (wordEquiv hk hn) = wordProbMeasure k hk n hn :=
  map_equiv_toMeasure_uniformPMFOfCardPos _ _ (wordEquiv hk hn)

@[simp] theorem wordOnesRV_comp_wordEquiv {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    wordOnesRV n k ∘ wordEquiv hk hn = shellSummandRV k hk n := by
  ext v; simp [wordOnesRV_apply, shellSummandRV_apply, onesCount_wordEquiv]

/-- Equality in distribution between `X_n` under `ℙ_n^{(W)}` and `K_n` under `ℙ_n`. -/
theorem wordProbMeasure_onesCount_eq_shellProbMeasure_srSummandCount {k n : ℕ} (hk : 2 ≤ k)
    (hn : 1 ≤ n) (t : ℕ) :
    (wordProbMeasure k hk n hn).real {w : ValidWord n k | w.onesCount = t} =
      (shellProbMeasure k hk n hn).real {v : ShellVec k hk n | srSummandCount k hk v.1 = t} := by
  rw [← map_wordEquiv_shellProbMeasure hk hn,
    MeasureTheory.map_measureReal_apply Measurable.of_discrete MeasurableSet.of_discrete]
  congr 1; ext v; simp [onesCount_wordEquiv]

/-- Expectation equality `𝔼[X_n] = 𝔼[K_n]` induced by the measure-preserving bijection `Φ_n`. -/
theorem integral_wordOnesRV_eq_shellSummandRV {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    ∫ w, wordOnesRV n k w ∂(wordProbMeasure k hk n hn) =
      ∫ v, shellSummandRV k hk n v ∂(shellProbMeasure k hk n hn) := by
  rw [← map_wordEquiv_shellProbMeasure hk hn,
    MeasureTheory.integral_map Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aestronglyMeasurable]
  congr 1 with v; simp [onesCount_wordEquiv]

/-- Variance equality `\mathrm{Var}(X_n) = \mathrm{Var}(K_n)` induced by `Φ_n`. -/
theorem variance_wordOnesRV_eq_shellSummandRV {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    ProbabilityTheory.variance (wordOnesRV n k) (wordProbMeasure k hk n hn) =
      ProbabilityTheory.variance (shellSummandRV k hk n) (shellProbMeasure k hk n hn) := by
  rw [← map_wordEquiv_shellProbMeasure hk hn,
    ProbabilityTheory.variance_map Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable, wordOnesRV_comp_wordEquiv]

/-! ### 2. Spacing Gap Measures and Average Spacing Gap Measures -/

/-- Strictly increasing list `r_1 < r_2 < \cdots < r_{\kappa(v)}` of support indices in `SR(v)`. -/
def srOrderedIndices (k : ℕ) (hk : 2 ≤ k) (v : Fin (k - 1) → ℤ) : List ℕ :=
  (satisfyingRep k hk v).support.sort (· ≤ ·)

theorem srOrderedIndices_def (k : ℕ) (hk : 2 ≤ k) (v : Fin (k - 1) → ℤ) :
    srOrderedIndices k hk v = (satisfyingRep k hk v).support.sort (· ≤ ·) := by rfl

@[simp, grind =] theorem length_srOrderedIndices (k : ℕ) (hk : 2 ≤ k) (v : Fin (k - 1) → ℤ) :
    (srOrderedIndices k hk v).length = srSummandCount k hk v := by
  rw [srOrderedIndices_def, srSummandCount_def, Finset.length_sort]

@[simp] theorem mem_srOrderedIndices {k : ℕ} (hk : 2 ≤ k) {v : Fin (k - 1) → ℤ} {i : ℕ} :
    i ∈ srOrderedIndices k hk v ↔ i ∈ (satisfyingRep k hk v).support := by
  rw [srOrderedIndices_def, Finset.mem_sort]

theorem pairwise_lt_srOrderedIndices (k : ℕ) (hk : 2 ≤ k) (v : Fin (k - 1) → ℤ) :
    (srOrderedIndices k hk v).Pairwise (· < ·) := by
  rw [srOrderedIndices_def]; exact (Finset.sortedLT_sort _).pairwise

theorem srSummandCount_pos_of_mem_exactIndexFinset {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    {v : Fin (k - 1) → ℤ} (hv : v ∈ exactIndexFinset k hk n) :
    1 ≤ srSummandCount k hk v := by
  have hJ : maxKbonacciIndex k hk v = n := (mem_exactIndexFinset hk hn).mp hv
  have hv0 : v ≠ 0 := (maxKbonacciIndex_pos_iff hk).mp (by omega)
  rw [srSummandCount_def]
  exact Finset.card_pos.mpr ⟨maxKbonacciIndex k hk v, mem_support_maxKbonacciIndex hk hv0⟩

/-- List `[r_2 - r_1, \dots, r_\kappa - r_{\kappa-1}]` of consecutive index gaps in `SR(v)`. -/
def srGaps (k : ℕ) (hk : 2 ≤ k) (v : Fin (k - 1) → ℤ) : List ℕ :=
  List.ofFn fun j : Fin ((srOrderedIndices k hk v).length - 1) =>
    (srOrderedIndices k hk v)[j.1 + 1]'(by omega) - (srOrderedIndices k hk v)[j.1]'(by omega)

theorem srGaps_def (k : ℕ) (hk : 2 ≤ k) (v : Fin (k - 1) → ℤ) :
    srGaps k hk v = List.ofFn fun j : Fin ((srOrderedIndices k hk v).length - 1) =>
      (srOrderedIndices k hk v)[j.1 + 1]'(by omega) -
        (srOrderedIndices k hk v)[j.1]'(by omega) := by rfl

@[simp, grind =] theorem length_srGaps (k : ℕ) (hk : 2 ≤ k) (v : Fin (k - 1) → ℤ) :
    (srGaps k hk v).length = srSummandCount k hk v - 1 := by
  rw [srGaps_def, List.length_ofFn, length_srOrderedIndices]

theorem mem_srGaps_bounds {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) {v : Fin (k - 1) → ℤ}
    (hv : v ∈ exactIndexFinset k hk n) {g : ℕ} (hg : g ∈ srGaps k hk v) :
    1 ≤ g ∧ g ≤ n - 1 := by
  rw [srGaps_def, List.mem_ofFn] at hg; obtain ⟨j, rfl⟩ := hg
  have hj0 : j.1 < (srOrderedIndices k hk v).length := by omega
  have hj1 : j.1 + 1 < (srOrderedIndices k hk v).length := by omega
  have hlt : (srOrderedIndices k hk v)[j.1]'hj0 < (srOrderedIndices k hk v)[j.1 + 1]'hj1 :=
    List.pairwise_iff_getElem.mp (pairwise_lt_srOrderedIndices k hk v) j.1 (j.1 + 1)
      hj0 hj1 (by omega)
  have hge1 : 1 ≤ (srOrderedIndices k hk v)[j.1]'hj0 :=
    (isSatisfyingRep_iff.mp (satisfyingRep_isSatisfyingRep hk v)).1 _
      ((mem_srOrderedIndices hk).mp (List.getElem_mem _))
  have hle_n : (srOrderedIndices k hk v)[j.1 + 1]'hj1 ≤ n :=
    (maxKbonacciIndex_le_iff hk).mp (le_of_eq ((mem_exactIndexFinset hk hn).mp hv)) _
      ((mem_srOrderedIndices hk).mp (List.getElem_mem _))
  set r0 := (srOrderedIndices k hk v)[j.1]'hj0; set r1 := (srOrderedIndices k hk v)[j.1 + 1]'hj1
  omega

/-- Individual spacing gap measure `\nu_{v;n}` placing equal point mass `1 / (\kappa(v) - 1)` at
each consecutive index gap `r_{j+1} - r_j` of `SR(v)`. -/
def spacingGapMeasure (k : ℕ) (hk : 2 ≤ k) (v : Fin (k - 1) → ℤ) : MeasureTheory.Measure ℝ :=
  ENNReal.ofReal (1 / ((srSummandCount k hk v - 1 : ℕ) : ℝ)) •
    ∑ j : Fin ((srOrderedIndices k hk v).length - 1), MeasureTheory.Measure.dirac
      ((((srOrderedIndices k hk v)[j.1 + 1]'(by omega) -
        (srOrderedIndices k hk v)[j.1]'(by omega) : ℕ) : ℝ))

theorem spacingGapMeasure_def (k : ℕ) (hk : 2 ≤ k) (v : Fin (k - 1) → ℤ) :
    spacingGapMeasure k hk v = ENNReal.ofReal (1 / ((srSummandCount k hk v - 1 : ℕ) : ℝ)) •
      ∑ j : Fin ((srOrderedIndices k hk v).length - 1), MeasureTheory.Measure.dirac
        ((((srOrderedIndices k hk v)[j.1 + 1]'(by omega) -
          (srOrderedIndices k hk v)[j.1]'(by omega) : ℕ) : ℝ)) := by rfl

private theorem measure_finset_sum_univ {ι α : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → MeasureTheory.Measure α) :
    (∑ i ∈ s, μ i) Set.univ = ∑ i ∈ s, μ i Set.univ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih => rw [Finset.sum_insert has, Finset.sum_insert has, add_apply, ih]

theorem isProbabilityMeasure_spacingGapMeasure {k : ℕ} (hk : 2 ≤ k) {v : Fin (k - 1) → ℤ}
    (hκ : 2 ≤ srSummandCount k hk v) :
    MeasureTheory.IsProbabilityMeasure (spacingGapMeasure k hk v) := by
  refine ⟨?_⟩
  rw [spacingGapMeasure_def, FunLike.coe_smul, Pi.smul_apply, measure_finset_sum_univ, smul_eq_mul]
  simp only [MeasureTheory.Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, length_srOrderedIndices,
    nsmul_eq_mul, mul_one]
  rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr (by omega)), ENNReal.ofReal_one,
    ENNReal.ofReal_natCast, one_div,
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top _)]

/-- Integrating `f : ℝ → ℝ` against `\nu_{v;n}` averages `f` over consecutive gaps `r_{j+1} - r_j`.
-/
theorem integral_spacingGapMeasure (k : ℕ) (hk : 2 ≤ k) (v : Fin (k - 1) → ℤ) (f : ℝ → ℝ) :
    ∫ x, f x ∂(spacingGapMeasure k hk v) =
      (1 / ((srSummandCount k hk v - 1 : ℕ) : ℝ)) *
        ∑ j : Fin ((srOrderedIndices k hk v).length - 1),
          f ((((srOrderedIndices k hk v)[j.1 + 1]'(by omega) -
            (srOrderedIndices k hk v)[j.1]'(by omega) : ℕ) : ℝ)) := by
  rw [spacingGapMeasure_def, MeasureTheory.integral_smul_measure,
    MeasureTheory.integral_finsetSum_measure (fun _ _ => MeasureTheory.integrable_dirac (by simp)),
    ENNReal.toReal_ofReal (by positivity)]
  simp [MeasureTheory.integral_dirac, smul_eq_mul]

theorem smul_spacingGapMeasure (k : ℕ) (hk : 2 ≤ k) (v : Fin (k - 1) → ℤ) :
    ((srSummandCount k hk v - 1 : ℕ) : ℝ≥0∞) • spacingGapMeasure k hk v =
      ∑ j : Fin ((srOrderedIndices k hk v).length - 1), MeasureTheory.Measure.dirac
        ((((srOrderedIndices k hk v)[j.1 + 1]'(by omega) -
          (srOrderedIndices k hk v)[j.1]'(by omega) : ℕ) : ℝ)) := by
  by_cases h0 : srSummandCount k hk v - 1 = 0
  · have hlen : (srOrderedIndices k hk v).length - 1 = 0 := by
      rw [length_srOrderedIndices]; exact h0
    rw [h0, Nat.cast_zero, zero_smul]
    symm; apply Finset.sum_eq_zero; intro j _; exact absurd j.2 (by omega)
  · rw [spacingGapMeasure_def, smul_smul,
      ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)), ENNReal.ofReal_one,
      ENNReal.ofReal_natCast, one_div,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr h0) (ENNReal.natCast_ne_top _), one_smul]

/-- Total number of gaps `N_{\mathrm{gaps}}(n)` across all vectors in `D_n \ D_{n-1}`. -/
def totalGaps (k : ℕ) (hk : 2 ≤ k) (n : ℕ) : ℕ :=
  ∑ v ∈ exactIndexFinset k hk n, (srSummandCount k hk v - 1)

theorem totalGaps_def (k : ℕ) (hk : 2 ≤ k) (n : ℕ) :
    totalGaps k hk n = ∑ v ∈ exactIndexFinset k hk n, (srSummandCount k hk v - 1) := by rfl

/-- Positivity of `N_{\mathrm{gaps}}(n)` whenever `n ≥ 2` and `k + n ≥ 5`. -/
theorem totalGaps_pos {k n : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ n) (hkn : 5 ≤ k + n) :
    0 < totalGaps k hk n := by
  let c : ℕ →₀ ℕ := Finsupp.single 1 1 + Finsupp.single n 1
  have hsupp : c.support = {1, n} := by
    ext i; simp only [c, Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply,
      Finset.mem_insert, Finset.mem_singleton]
    by_cases h1 : 1 = i <;> by_cases hn' : n = i <;> simp [h1, hn'] <;> omega
  have hc_rep : IsSatisfyingRep k c := by
    rw [isSatisfyingRep_iff]
    refine ⟨fun i hi => ?_, fun i => ?_, fun m hm hall => ?_⟩
    · rw [hsupp] at hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi; omega
    · simp only [c, Finsupp.add_apply, Finsupp.single_apply]; split_ifs <;> omega
    · have hm0 : m ∈ c.support :=
        Finsupp.mem_support_iff.mpr (by rw [show m = m + 0 by omega, hall 0 (by omega)]; decide)
      have hm1 : m + 1 ∈ c.support :=
        Finsupp.mem_support_iff.mpr (by rw [hall 1 (by omega)]; decide)
      rw [hsupp] at hm0 hm1; simp only [Finset.mem_insert, Finset.mem_singleton] at hm0 hm1
      by_cases hk3 : 3 ≤ k
      · have hm2 : m + 2 ∈ c.support :=
          Finsupp.mem_support_iff.mpr (by rw [hall 2 (by omega)]; decide)
        rw [hsupp] at hm2; simp only [Finset.mem_insert, Finset.mem_singleton] at hm2; omega
      · omega
  let v := vecRepEval k c
  have hsr : satisfyingRep k hk v = c :=
    (eq_satisfyingRep_of_isSatisfyingRepOf hk (isSatisfyingRepOf_iff.mpr ⟨hc_rep, rfl⟩)).symm
  have hv_mem : v ∈ exactIndexFinset k hk n := by
    rw [mem_exactIndexFinset hk (by omega), maxKbonacciIndex_def, hsr, hsupp]
    simp [show 1 ≤ n by omega]
  have hκ : srSummandCount k hk v = 2 := by
    rw [srSummandCount_def, hsr, hsupp, Finset.card_pair (by omega)]
  exact lt_of_lt_of_le (by rw [hκ]; decide) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hv_mem)

/-- Number of gaps of length `l` across all satisfying representations in `D_n \ D_{n-1}`. -/
def gapLengthCount (k : ℕ) (hk : 2 ≤ k) (n l : ℕ) : ℕ :=
  ∑ v ∈ exactIndexFinset k hk n, (srGaps k hk v).count l

theorem gapLengthCount_def (k : ℕ) (hk : 2 ≤ k) (n l : ℕ) :
    gapLengthCount k hk n l = ∑ v ∈ exactIndexFinset k hk n, (srGaps k hk v).count l := by rfl

/-- Empirical probability `P_n(l)` of observing a gap of length `l` across `D_n \ D_{n-1}`. -/
def gapProb (k : ℕ) (hk : 2 ≤ k) (n l : ℕ) : ℝ :=
  (gapLengthCount k hk n l : ℝ) / (totalGaps k hk n : ℝ)

theorem gapProb_def (k : ℕ) (hk : 2 ≤ k) (n l : ℕ) :
    gapProb k hk n l = (gapLengthCount k hk n l : ℝ) / (totalGaps k hk n : ℝ) := by rfl

@[simp] theorem gapProb_nonneg (k : ℕ) (hk : 2 ≤ k) (n l : ℕ) : 0 ≤ gapProb k hk n l := by
  rw [gapProb_def]; positivity

@[simp] theorem gapProb_zero_length {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    gapProb k hk n 0 = 0 := by
  rw [gapProb_def, gapLengthCount_def]
  have hz : ∑ v ∈ exactIndexFinset k hk n, (srGaps k hk v).count 0 = 0 :=
    Finset.sum_eq_zero fun v hv => List.count_eq_zero.mpr fun h0 => by
      have := (mem_srGaps_bounds hk hn hv h0).1; omega
  rw [hz, Nat.cast_zero, zero_div]

private theorem list_sum_dirac_eq_count_sum {S : Finset ℕ} :
    ∀ (L : List ℕ), (∀ g ∈ L, g ∈ S) →
      (L.map fun g : ℕ => MeasureTheory.Measure.dirac (g : ℝ)).sum =
        ∑ l ∈ S, (L.count l : ℝ≥0∞) • MeasureTheory.Measure.dirac (l : ℝ)
  | [], _ => by simp
  | g :: L, hL => by
    have hgS : g ∈ S := hL g List.mem_cons_self
    rw [List.map_cons, List.sum_cons,
      list_sum_dirac_eq_count_sum L (fun x hx => hL x (List.mem_cons_of_mem g hx))]
    have hsplit : ∑ l ∈ S, ((g :: L).count l : ℝ≥0∞) • MeasureTheory.Measure.dirac (l : ℝ) =
        (∑ l ∈ S, (L.count l : ℝ≥0∞) • MeasureTheory.Measure.dirac (l : ℝ)) +
          ∑ l ∈ S, (if l = g then (1 : ℝ≥0∞) else 0) • MeasureTheory.Measure.dirac (l : ℝ) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hlg : l = g
      · subst hlg; simp [add_smul]
      · simp [List.count_cons, hlg, beq_false_of_ne (Ne.symm hlg)]
    rw [hsplit, add_comm]; congr 1
    rw [Finset.sum_eq_single g]
    · simp
    · intro l _ hne; simp [hne]
    · intro hnot; exact absurd hgS hnot

private theorem fin_sum_dirac_srGaps_eq (k : ℕ) (hk : 2 ≤ k) (v : Fin (k - 1) → ℤ) :
    (∑ j : Fin ((srOrderedIndices k hk v).length - 1), MeasureTheory.Measure.dirac
        ((((srOrderedIndices k hk v)[j.1 + 1]'(by omega) -
          (srOrderedIndices k hk v)[j.1]'(by omega) : ℕ) : ℝ))) =
      ((srGaps k hk v).map fun g : ℕ => MeasureTheory.Measure.dirac (g : ℝ)).sum := by
  rw [srGaps_def, List.map_ofFn, List.sum_ofFn]; rfl

/-- Average spacing gap measure `\nu_n` across all vectors `v ∈ D_n \ D_{n-1}`. -/
def avgSpacingGapMeasure (k : ℕ) (hk : 2 ≤ k) (n : ℕ) : MeasureTheory.Measure ℝ :=
  ENNReal.ofReal (1 / (totalGaps k hk n : ℝ)) • ∑ v ∈ exactIndexFinset k hk n,
    ∑ j : Fin ((srOrderedIndices k hk v).length - 1), MeasureTheory.Measure.dirac
      ((((srOrderedIndices k hk v)[j.1 + 1]'(by omega) -
        (srOrderedIndices k hk v)[j.1]'(by omega) : ℕ) : ℝ))

theorem avgSpacingGapMeasure_def (k : ℕ) (hk : 2 ≤ k) (n : ℕ) :
    avgSpacingGapMeasure k hk n =
      ENNReal.ofReal (1 / (totalGaps k hk n : ℝ)) • ∑ v ∈ exactIndexFinset k hk n,
        ∑ j : Fin ((srOrderedIndices k hk v).length - 1), MeasureTheory.Measure.dirac
          ((((srOrderedIndices k hk v)[j.1 + 1]'(by omega) -
            (srOrderedIndices k hk v)[j.1]'(by omega) : ℕ) : ℝ)) := by rfl

theorem isProbabilityMeasure_avgSpacingGapMeasure {k n : ℕ} (hk : 2 ≤ k)
    (hpos : 0 < totalGaps k hk n) :
    MeasureTheory.IsProbabilityMeasure (avgSpacingGapMeasure k hk n) := by
  refine ⟨?_⟩
  rw [avgSpacingGapMeasure_def, FunLike.coe_smul, Pi.smul_apply, measure_finset_sum_univ,
    smul_eq_mul]
  have hinner : ∀ v ∈ exactIndexFinset k hk n,
      (∑ j : Fin ((srOrderedIndices k hk v).length - 1), MeasureTheory.Measure.dirac
          ((((srOrderedIndices k hk v)[j.1 + 1]'(by omega) -
            (srOrderedIndices k hk v)[j.1]'(by omega) : ℕ) : ℝ))) Set.univ =
        ((srSummandCount k hk v - 1 : ℕ) : ℝ≥0∞) := fun v _ => by
    rw [measure_finset_sum_univ]
    simp [MeasureTheory.Measure.dirac_apply' _ MeasurableSet.univ, length_srOrderedIndices]
  rw [Finset.sum_congr rfl hinner, ← Nat.cast_sum, ← totalGaps_def,
    ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hpos), ENNReal.ofReal_one, ENNReal.ofReal_natCast,
    one_div, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hpos.ne') (ENNReal.natCast_ne_top _)]

/-- Weighted-measure decomposition `\nu_n = (1 / N_{\mathrm{gaps}}(n)) \sum_v (\kappa(v) - 1)
\nu_{v;n}`. -/
theorem avgSpacingGapMeasure_eq_weighted_sum (k : ℕ) (hk : 2 ≤ k) (n : ℕ) :
    avgSpacingGapMeasure k hk n =
      ENNReal.ofReal (1 / (totalGaps k hk n : ℝ)) •
        ∑ v ∈ exactIndexFinset k hk n,
          ((srSummandCount k hk v - 1 : ℕ) : ℝ≥0∞) • spacingGapMeasure k hk v := by
  rw [avgSpacingGapMeasure_def]; congr 1
  exact Finset.sum_congr rfl fun v _ => (smul_spacingGapMeasure k hk v).symm

/-- Gap-length point-mass expansion `\nu_n = \sum_{l = 0}^{n - 1} P_n(l) \delta_l`. -/
theorem avgSpacingGapMeasure_eq_sum_gapProb_dirac {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    avgSpacingGapMeasure k hk n =
      ∑ l ∈ Finset.Icc 0 (n - 1),
        ENNReal.ofReal (gapProb k hk n l) • MeasureTheory.Measure.dirac (l : ℝ) := by
  rw [avgSpacingGapMeasure_def]
  have hinner : ∀ v ∈ exactIndexFinset k hk n,
      (∑ j : Fin ((srOrderedIndices k hk v).length - 1), MeasureTheory.Measure.dirac
          ((((srOrderedIndices k hk v)[j.1 + 1]'(by omega) -
            (srOrderedIndices k hk v)[j.1]'(by omega) : ℕ) : ℝ))) =
        ∑ l ∈ Finset.Icc 0 (n - 1),
          ((srGaps k hk v).count l : ℝ≥0∞) • MeasureTheory.Measure.dirac (l : ℝ) := fun v hv => by
    rw [fin_sum_dirac_srGaps_eq]
    exact list_sum_dirac_eq_count_sum _ fun g hg =>
      Finset.mem_Icc.mpr ⟨Nat.zero_le _, (mem_srGaps_bounds hk hn hv hg).2⟩
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.sum_smul, ← Nat.cast_sum, ← gapLengthCount_def, smul_smul]; congr 1
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), gapProb_def, one_div,
    inv_mul_eq_div]


end Papers.arxiv_2510_15923

end
