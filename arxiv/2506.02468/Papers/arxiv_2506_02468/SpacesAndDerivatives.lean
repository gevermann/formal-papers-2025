module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Puja Sonawane, A. Sathish Kumar, "On
   Hermite type sampling Kantorovich operators in the settings of mixed norm Spaces",
   arXiv:2506.02468, https://arxiv.org/abs/2506.02468. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Function.MixedLp
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.Calculus.IteratedFDeriv.DirectionList

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.LpSeminorm.Count
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Multi-Indices, Mixed-Norm Spaces, Function Spaces, and Mixed Partial Derivatives

Preliminaries on `ℝ × EuclideanSpace ℝ (Fin d)`: multi-indices (`multiAbs`, `multiFact`,
`multiChoose`, `multiPow`), mixed-norm spaces `L^{p,q}(ℝ × ℝ^d)` and `ℓ^{p,q}(ℤ × ℤ^d)`,
continuous and uniformly continuous bounded function spaces (`IsContinuousBounded`,
`IsUniformlyContinuousBounded`, `supNorm`), and higher-order derivative spaces `IsMixedCb` and
`IsMixedCu` via `TauCeti.iteratedFDerivAlong`.

## Main declarations

* `multiAbs`, `multiFact`, `multiChoose`, `multiPow`: multi-index arithmetic and binomial expansion.
* `eMixedLpSpaceNorm`, `mixedLpSpaceNorm`, `memMixedLpSpace`, `eMixedLpSpaceNorm_eq_lintegral`,
  `eMixedLpSpaceNorm_top_top`: mixed-norm Lebesgue spaces `L^{p,q}(ℝ × ℝ^d)`.
* `eMixedSeqNorm`, `mixedSeqNorm`, `memMixedSeqSpace`, `memMixedSeqSpace_iff_summable`,
  `mixedSeqNorm_eq_tsum`, `mixedSeqNorm_top_top`: mixed-norm sequence spaces `ℓ^{p,q}(ℤ × ℤ^d)`.
* `IsContinuousBounded`, `IsUniformlyContinuousBounded`, `supNorm`: bounded (uniformly)
  continuous functions and supremum norm closure lemmas.
* `mixedDirs`, `mixedPartial`, `IsMixedCb`, `IsMixedCu`, `IsMixedCb.isMixedCu_of_lt`:
  mixed partial derivatives `∂_x^l ∂_y^j` and `C_b^n` / `C^n` function spaces.

## Source correspondence

Corresponds to `main.tex` (Section 1.1).

## Formalization Notes

None.
-/

public section
noncomputable section
open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Nat

namespace Papers.arxiv_2506_02468

section MultiIndices

/-- Total order `|j| = ∑ i, j i` of a multi-index `j : Fin d → ℕ`. -/
@[expose, nolint defsWithUnderscore]
def multiAbs {d : ℕ} (j : Fin d → ℕ) : ℕ := ∑ i : Fin d, j i
/-- Multi-factorial `j! = ∏ i, (j i)!` of a multi-index `j : Fin d → ℕ`. -/
@[expose, nolint defsWithUnderscore]
def multiFact {d : ℕ} (j : Fin d → ℕ) : ℕ := ∏ i : Fin d, (j i)!
/-- Multi-index binomial coefficient `∏ i, Nat.choose (j i) (b i)`. -/
@[expose, nolint defsWithUnderscore]
def multiChoose {d : ℕ} (j b : Fin d → ℕ) : ℕ :=
  ∏ i : Fin d, Nat.choose (j i) (b i)
/-- Multi-index power `y ^ j = ∏ i, y i ^ j i` for `y : Fin d → ℝ` and `j : Fin d → ℕ`. -/
@[expose, nolint defsWithUnderscore]
def multiPow {d : ℕ} (y : Fin d → ℝ) (j : Fin d → ℕ) : ℝ := ∏ i : Fin d, y i ^ j i

theorem multiAbs_def {d : ℕ} (j : Fin d → ℕ) : multiAbs j = ∑ i : Fin d, j i := by rfl
theorem multiFact_def {d : ℕ} (j : Fin d → ℕ) : multiFact j = ∏ i : Fin d, (j i)! := by rfl
theorem multiChoose_def {d : ℕ} (j b : Fin d → ℕ) :
    multiChoose j b = ∏ i : Fin d, Nat.choose (j i) (b i) := by rfl
theorem multiPow_def {d : ℕ} (y : Fin d → ℝ) (j : Fin d → ℕ) :
    multiPow y j = ∏ i : Fin d, y i ^ j i := by rfl
@[simp] theorem multiAbs_zero (d : ℕ) : multiAbs (0 : Fin d → ℕ) = 0 := by simp [multiAbs]
@[simp] theorem multiAbs_single {d : ℕ} (i : Fin d) (n : ℕ) :
    multiAbs (Pi.single i n) = n := by simp [multiAbs]
/-- Additivity of multi-index order `|j + k| = |j| + |k|`. -/
theorem multiAbs_add {d : ℕ} (j k : Fin d → ℕ) :
    multiAbs (j + k) = multiAbs j + multiAbs k := by simp [multiAbs, Finset.sum_add_distrib]
/-- Subtractivity of multi-index order `|j - k| = |j| - |k|` when `k ≤ j`. -/
theorem multiAbs_sub {d : ℕ} {j k : Fin d → ℕ} (hk : k ≤ j) :
    multiAbs (j - k) = multiAbs j - multiAbs k := Nat.eq_sub_of_add_eq <| by
  rw [multiAbs, multiAbs, multiAbs, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hk i)
/-- Coordinate bound `j i ≤ |j|`. -/
theorem le_multiAbs {d : ℕ} (j : Fin d → ℕ) (i : Fin d) : j i ≤ multiAbs j :=
  Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
@[simp] theorem multiFact_zero (d : ℕ) : multiFact (0 : Fin d → ℕ) = 1 := by simp [multiFact]
@[simp] theorem multiFact_single {d : ℕ} (i : Fin d) (n : ℕ) :
    multiFact (Pi.single i n) = n ! := by
  rw [multiFact, Finset.prod_eq_single i (fun m _ hm ↦ by simp [Pi.single_eq_of_ne hm])
    (fun hi ↦ absurd (Finset.mem_univ i) hi), Pi.single_eq_same]
/-- Positivity of the multi-factorial `j!`. -/
theorem multiFact_pos {d : ℕ} (j : Fin d → ℕ) : 0 < multiFact j :=
  Finset.prod_pos fun i _ ↦ Nat.factorial_pos (j i)
/-- Nonvanishing of the multi-factorial `j!`. -/
theorem multiFact_ne_zero {d : ℕ} (j : Fin d → ℕ) : multiFact j ≠ 0 := (multiFact_pos j).ne'
@[simp] theorem multiChoose_zero_right {d : ℕ} (j : Fin d → ℕ) :
    multiChoose j 0 = 1 := by simp [multiChoose]
@[simp] theorem multiChoose_self {d : ℕ} (j : Fin d → ℕ) :
    multiChoose j j = 1 := by simp [multiChoose]
/-- Positivity of `multiChoose j b` when `b ≤ j` coordinatewise. -/
theorem multiChoose_pos {d : ℕ} {j b : Fin d → ℕ} (hb : b ≤ j) :
    0 < multiChoose j b := Finset.prod_pos fun i _ ↦ Nat.choose_pos (hb i)
/-- Factorial formula for the multi-index binomial coefficient when `b ≤ j`. -/
theorem multiChoose_eq_div {d : ℕ} {j b : Fin d → ℕ} (hb : b ≤ j) :
    multiChoose j b = multiFact j / (multiFact b * multiFact (j - b)) := by
  rw [← Nat.mul_div_cancel (multiChoose j b) (mul_pos (multiFact_pos b) (multiFact_pos (j - b)))]
  congr 1; simp only [multiFact, multiChoose, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [Pi.sub_apply, ← Nat.choose_mul_factorial_mul_factorial (hb i)]; ring
@[simp] theorem multiPow_zero_exp {d : ℕ} (y : Fin d → ℝ) : multiPow y 0 = 1 := by simp [multiPow]
@[simp] theorem multiPow_single {d : ℕ} (y : Fin d → ℝ) (i : Fin d) (k : ℕ) :
    multiPow y (Pi.single i k) = y i ^ k := by
  rw [multiPow, Finset.prod_eq_single i (fun m _ hm ↦ by simp [Pi.single_eq_of_ne hm])
    (fun hi ↦ absurd (Finset.mem_univ i) hi), Pi.single_eq_same]
/-- Multiplicativity of multi-index powers in the exponent: `y^(j + k) = y^j * y^k`. -/
theorem multiPow_add_exp {d : ℕ} (y : Fin d → ℝ) (j k : Fin d → ℕ) :
    multiPow y (j + k) = multiPow y j * multiPow y k := by
  simp only [multiPow, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
/-- Homogeneous scaling of multi-index powers: `(c • y)^j = c^|j| * y^j`. -/
theorem multiPow_smul {d : ℕ} (c : ℝ) (y : Fin d → ℝ) (j : Fin d → ℕ) :
    multiPow (c • y) j = c ^ multiAbs j * multiPow y j := by
  simp only [multiPow, multiAbs, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
/-- Absolute value of a multi-index power. -/
theorem abs_multiPow {d : ℕ} (y : Fin d → ℝ) (j : Fin d → ℕ) :
    |multiPow y j| = multiPow (fun i ↦ |y i|) j := by simp only [multiPow, Finset.abs_prod, abs_pow]
/-- Nonnegativity of `multiPow y j` when all coordinates of `y` are nonnegative. -/
theorem multiPow_nonneg {d : ℕ} {y : Fin d → ℝ} (hy : ∀ i, 0 ≤ y i) (j : Fin d → ℕ) :
    0 ≤ multiPow y j := Finset.prod_nonneg fun i _ ↦ pow_nonneg (hy i) (j i)
/-- Positivity of `multiPow y j` when all coordinates of `y` are positive. -/
theorem multiPow_pos {d : ℕ} {y : Fin d → ℝ} (hy : ∀ i, 0 < y i) (j : Fin d → ℕ) :
    0 < multiPow y j := Finset.prod_pos fun i _ ↦ pow_pos (hy i) (j i)
/-- Multivariate binomial expansion for `(y + z)^j`. -/
theorem multiPow_add {d : ℕ} (y z : Fin d → ℝ) (j : Fin d → ℕ) :
    multiPow (y + z) j = ∑ b ∈ Fintype.piFinset (fun i ↦ Finset.range (j i + 1)),
      (multiChoose j b : ℝ) * multiPow y b * multiPow z (j - b) := by
  classical
  simp only [multiPow, Pi.add_apply, add_pow, Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [multiChoose, Nat.cast_prod, Pi.sub_apply, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by ring

end MultiIndices

section MixedNormSpaces

/-- Extended `L^{p,q}(ℝ × ℝ^d)` mixed seminorm integrating `y ∈ ℝ^d` (`L^q`) inside and
`x ∈ ℝ` (`L^p`) outside, via `Prod.swap` on `MeasureTheory.eMixedLpNorm`. -/
@[nolint defsWithUnderscore]
def eMixedLpSpaceNorm (d : ℕ) (p q : ℝ≥0∞) (f : ℝ × EuclideanSpace ℝ (Fin d) → ℂ) : ℝ≥0∞ :=
  eMixedLpNorm (f ∘ Prod.swap) q p volume volume
/-- Real-valued `L^{p,q}(ℝ × ℝ^d)` mixed seminorm. -/
@[nolint defsWithUnderscore]
def mixedLpSpaceNorm (d : ℕ) (p q : ℝ≥0∞) (f : ℝ × EuclideanSpace ℝ (Fin d) → ℂ) : ℝ :=
  (eMixedLpSpaceNorm d p q f).toReal
/-- Membership in `L^{p,q}(ℝ × ℝ^d)`. -/
@[nolint defsWithUnderscore]
def memMixedLpSpace (d : ℕ) (p q : ℝ≥0∞) (f : ℝ × EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  MemMixedLp (f ∘ Prod.swap) q p volume volume

theorem eMixedLpSpaceNorm_def (d : ℕ) (p q : ℝ≥0∞) (f : ℝ × EuclideanSpace ℝ (Fin d) → ℂ) :
    eMixedLpSpaceNorm d p q f = eMixedLpNorm (f ∘ Prod.swap) q p volume volume := by rfl
theorem mixedLpSpaceNorm_def (d : ℕ) (p q : ℝ≥0∞) (f : ℝ × EuclideanSpace ℝ (Fin d) → ℂ) :
    mixedLpSpaceNorm d p q f = (eMixedLpSpaceNorm d p q f).toReal := by rfl
theorem memMixedLpSpace_def (d : ℕ) (p q : ℝ≥0∞) (f : ℝ × EuclideanSpace ℝ (Fin d) → ℂ) :
    memMixedLpSpace d p q f ↔ MemMixedLp (f ∘ Prod.swap) q p volume volume := Iff.rfl
theorem memMixedLpSpace_iff {d : ℕ} {p q : ℝ≥0∞} {f : ℝ × EuclideanSpace ℝ (Fin d) → ℂ} :
    memMixedLpSpace d p q f ↔
      AEStronglyMeasurable f volume ∧ eMixedLpSpaceNorm d p q f < ∞ := by
  rw [memMixedLpSpace_def, memMixedLp_iff, eMixedLpSpaceNorm_def]
  exact and_congr_left fun _ ↦ Measure.measurePreserving_swap.aestronglyMeasurable_comp_iff
    MeasurableEquiv.prodComm.measurableEmbedding
@[simp] theorem mixedLpSpaceNorm_nonneg (d : ℕ) (p q : ℝ≥0∞)
    (f : ℝ × EuclideanSpace ℝ (Fin d) → ℂ) : 0 ≤ mixedLpSpaceNorm d p q f := ENNReal.toReal_nonneg
/-- Diagonal identification of `eMixedLpSpaceNorm d p p f` with the isotropic `eLpNorm`. -/
theorem eMixedLpSpaceNorm_same {d : ℕ} {p : ℝ≥0∞} {f : ℝ × EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : AEStronglyMeasurable f volume) : eMixedLpSpaceNorm d p p f = eLpNorm f p volume := by
  have hswap := (Measure.measurePreserving_swap.aestronglyMeasurable_comp_iff
    MeasurableEquiv.prodComm.measurableEmbedding).2 hf
  rw [eMixedLpSpaceNorm_def, eMixedLpNorm_eq_eLpNorm_prod hswap p]
  exact eLpNorm_comp_measurePreserving hf Measure.measurePreserving_swap
/-- Diagonal identification of `mixedLpSpaceNorm d p p f` with the isotropic `lpNorm`. -/
theorem mixedLpSpaceNorm_same {d : ℕ} {p : ℝ≥0∞} {f : ℝ × EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : AEStronglyMeasurable f volume) : mixedLpSpaceNorm d p p f = lpNorm f p volume := by
  rw [mixedLpSpaceNorm_def, eMixedLpSpaceNorm_same hf, lpNorm]
theorem memMixedLpSpace_same_iff {d : ℕ} {p : ℝ≥0∞} {f : ℝ × EuclideanSpace ℝ (Fin d) → ℂ} :
    memMixedLpSpace d p p f ↔ MemLp f p volume :=
  ⟨fun h ↦ by obtain ⟨hm, _⟩ := memMixedLpSpace_iff.1 h
              rwa [memLp_iff, ← eMixedLpSpaceNorm_same hm],
   fun h ↦ memMixedLpSpace_iff.2 ⟨h.aestronglyMeasurable,
    by rw [eMixedLpSpaceNorm_same h.aestronglyMeasurable]; exact h.eLpNorm_lt_top⟩⟩
/-- Iterated Lebesgue integral formula for `eMixedLpSpaceNorm` at finite positive exponents
`p, q ∈ (0, ∞)` on an almost-everywhere strongly measurable function. -/
theorem eMixedLpSpaceNorm_eq_lintegral {d : ℕ} {p q : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞)
    (hq0 : q ≠ 0) (hq : q ≠ ∞) {f : ℝ × EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : AEStronglyMeasurable f volume) :
    eMixedLpSpaceNorm d p q f =
      (∫⁻ x : ℝ, (∫⁻ y : EuclideanSpace ℝ (Fin d), ‖f (x, y)‖ₑ ^ q.toReal) ^
        (p.toReal / q.toReal)) ^ (1 / p.toReal) := by
  rw [eMixedLpSpaceNorm_def, eMixedLpNorm_swap,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hf.eLpNorm_prod_right]
  congr 1; refine lintegral_congr_ae ?_
  filter_upwards [hf.prodMk_left] with x hx
  rw [eNorm_eq_self, eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq hx,
    ← ENNReal.rpow_mul, one_div_mul_eq_div]
/-- Identification of `eMixedLpSpaceNorm d ∞ ∞ f` with `eLpNormEssSup f volume` for
almost-everywhere strongly measurable functions. -/
theorem eMixedLpSpaceNorm_top_top {d : ℕ} {f : ℝ × EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : AEStronglyMeasurable f volume) :
    eMixedLpSpaceNorm d ∞ ∞ f = eLpNormEssSup f volume := by
  rw [eMixedLpSpaceNorm_same hf, eLpNorm_exponent_top hf]

/-- Extended `ℓ^{p,q}(ℤ × ℤ^d)` mixed sequence seminorm via `MeasureTheory.Measure.count`. -/
@[nolint defsWithUnderscore]
def eMixedSeqNorm (d : ℕ) (p q : ℝ≥0∞) (c : ℤ × (Fin d → ℤ) → ℂ) : ℝ≥0∞ :=
  eMixedLpNorm (c ∘ Prod.swap) q p Measure.count Measure.count
/-- Real-valued `ℓ^{p,q}(ℤ × ℤ^d)` mixed sequence seminorm. -/
@[nolint defsWithUnderscore]
def mixedSeqNorm (d : ℕ) (p q : ℝ≥0∞) (c : ℤ × (Fin d → ℤ) → ℂ) : ℝ :=
  (eMixedSeqNorm d p q c).toReal
/-- Membership in `ℓ^{p,q}(ℤ × ℤ^d)`. -/
@[nolint defsWithUnderscore]
def memMixedSeqSpace (d : ℕ) (p q : ℝ≥0∞) (c : ℤ × (Fin d → ℤ) → ℂ) : Prop :=
  MemMixedLp (c ∘ Prod.swap) q p Measure.count Measure.count

theorem eMixedSeqNorm_def (d : ℕ) (p q : ℝ≥0∞) (c : ℤ × (Fin d → ℤ) → ℂ) :
    eMixedSeqNorm d p q c = eMixedLpNorm (c ∘ Prod.swap) q p Measure.count Measure.count := by rfl
theorem mixedSeqNorm_def (d : ℕ) (p q : ℝ≥0∞) (c : ℤ × (Fin d → ℤ) → ℂ) :
    mixedSeqNorm d p q c = (eMixedSeqNorm d p q c).toReal := by rfl
theorem memMixedSeqSpace_def (d : ℕ) (p q : ℝ≥0∞) (c : ℤ × (Fin d → ℤ) → ℂ) :
    memMixedSeqSpace d p q c ↔ MemMixedLp (c ∘ Prod.swap) q p Measure.count Measure.count := Iff.rfl
theorem memMixedSeqSpace_iff {d : ℕ} {p q : ℝ≥0∞} {c : ℤ × (Fin d → ℤ) → ℂ} :
    memMixedSeqSpace d p q c ↔ eMixedSeqNorm d p q c < ∞ := by
  rw [memMixedSeqSpace_def, memMixedLp_iff, eMixedSeqNorm_def]
  exact and_iff_right Measurable.of_discrete.aestronglyMeasurable
@[simp] theorem mixedSeqNorm_nonneg (d : ℕ) (p q : ℝ≥0∞) (c : ℤ × (Fin d → ℤ) → ℂ) :
    0 ≤ mixedSeqNorm d p q c := ENNReal.toReal_nonneg

private lemma count_eq_count_prod_count (d : ℕ) :
    (Measure.count : Measure (ℤ × (Fin d → ℤ))) = Measure.count.prod Measure.count := by
  refine Measure.ext_of_singleton fun ⟨k, m⟩ ↦ ?_
  have hkm : ({(k, m)} : Set (ℤ × (Fin d → ℤ))) = {k} ×ˢ {m} := by ext ⟨a, b⟩; simp
  rw [Measure.count_singleton, hkm, Measure.prod_prod,
    Measure.count_singleton, Measure.count_singleton, mul_one]

/-- Diagonal identification of `eMixedSeqNorm d p p c` with `eLpNorm` on `Measure.count`. -/
theorem eMixedSeqNorm_same {d : ℕ} {p : ℝ≥0∞} {c : ℤ × (Fin d → ℤ) → ℂ} :
    eMixedSeqNorm d p p c = eLpNorm c p Measure.count := by
  rw [eMixedSeqNorm_def, eMixedLpNorm_eq_eLpNorm_prod Measurable.of_discrete.aestronglyMeasurable p,
    eLpNorm_comp_measurePreserving Measurable.of_discrete.aestronglyMeasurable
      Measure.measurePreserving_swap, ← count_eq_count_prod_count d]
theorem memMixedSeqSpace_same_iff {d : ℕ} {p : ℝ≥0∞} {c : ℤ × (Fin d → ℤ) → ℂ} :
    memMixedSeqSpace d p p c ↔ MemLp c p Measure.count := by
  simp [memMixedSeqSpace_iff, eMixedSeqNorm_same, memLp_iff]
/-- Series formula for `eMixedSeqNorm` at finite positive exponents `p, q ∈ (0, ∞)`. -/
theorem eMixedSeqNorm_eq_tsum {d : ℕ} {p q : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞)
    (hq0 : q ≠ 0) (hq : q ≠ ∞) (c : ℤ × (Fin d → ℤ) → ℂ) :
    eMixedSeqNorm d p q c = (∑' k : ℤ, (∑' m : Fin d → ℤ, ‖c (k, m)‖ₑ ^ q.toReal) ^
      (p.toReal / q.toReal)) ^ (1 / p.toReal) := by
  have hsec (k : ℤ) : eLpNorm (fun m : Fin d → ℤ ↦ c (k, m)) q Measure.count =
      (∑' m : Fin d → ℤ, ‖c (k, m)‖ₑ ^ q.toReal) ^ (1 / q.toReal) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq Measurable.of_discrete.aestronglyMeasurable,
      lintegral_count]
  rw [eMixedSeqNorm_def, eMixedLpNorm_swap]; simp_rw [hsec]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp Measurable.of_discrete.aestronglyMeasurable,
    lintegral_count]
  congr 1; exact tsum_congr fun k ↦ by rw [eNorm_eq_self, ← ENNReal.rpow_mul, one_div_mul_eq_div]

private lemma summable_of_tsum_ofReal_ne_top {α : Type*} {f : α → ℝ}
    (hf0 : ∀ a, 0 ≤ f a) (hfin : ∑' a, ENNReal.ofReal (f a) ≠ ∞) : Summable f := by
  lift f to α → ℝ≥0 using hf0; simp only [ENNReal.ofReal_coe_nnreal] at hfin
  exact NNReal.summable_coe.2 (ENNReal.tsum_coe_ne_top_iff_summable.1 hfin)
private lemma ofReal_rpow_tsum {α : Type*} {f : α → ℝ} {p : ℝ}
    (hf0 : ∀ a, 0 ≤ f a) (hf : Summable f) (hp : 0 ≤ p) :
    (∑' a, ENNReal.ofReal (f a)) ^ p = ENNReal.ofReal ((∑' a, f a) ^ p) := by
  rw [← ENNReal.ofReal_tsum_of_nonneg hf0 hf, ENNReal.ofReal_rpow_of_nonneg (tsum_nonneg hf0) hp]
private lemma lt_top_of_rpow_lt_top {x : ℝ≥0∞} {r : ℝ} (hr : 0 < r) (h : x ^ r < ∞) : x < ∞ :=
  lt_top_iff_ne_top.2 fun hx ↦ by rw [hx, ENNReal.top_rpow_of_pos hr] at h; exact lt_irrefl ∞ h

/-- Summability characterization of `memMixedSeqSpace` for finite exponents `1 ≤ p, q < ∞`. -/
theorem memMixedSeqSpace_iff_summable {d : ℕ} {p q : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    (hq1 : 1 ≤ q) (hq : q ≠ ∞) (c : ℤ × (Fin d → ℤ) → ℂ) :
    memMixedSeqSpace d p q c ↔
      (∀ k : ℤ, Summable fun m : Fin d → ℤ ↦ ‖c (k, m)‖ ^ q.toReal) ∧
        Summable fun k : ℤ ↦
          (∑' m : Fin d → ℤ, ‖c (k, m)‖ ^ q.toReal) ^ (p.toReal / q.toReal) := by
  have hp0 := (zero_lt_one.trans_le hp1).ne'; have hq0 := (zero_lt_one.trans_le hq1).ne'
  have hp_pos := ENNReal.toReal_pos hp0 hp; have hq_pos := ENNReal.toReal_pos hq0 hq
  rw [memMixedSeqSpace_iff, eMixedSeqNorm_eq_tsum hp0 hp hq0 hq]
  simp_rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq_pos.le]
  refine ⟨fun hlt ↦ ?_, fun ⟨hin, hout⟩ ↦ ?_⟩
  · have hout_lt := lt_top_of_rpow_lt_top (one_div_pos.2 hp_pos) hlt
    have hin (k : ℤ) : Summable fun m : Fin d → ℤ ↦ ‖c (k, m)‖ ^ q.toReal :=
      summable_of_tsum_ofReal_ne_top (fun _ ↦ by positivity) (lt_top_of_rpow_lt_top
        (div_pos hp_pos hq_pos) ((le_tsum (fun j ↦ (∑' m : Fin d → ℤ, ENNReal.ofReal
          (‖c (j, m)‖ ^ q.toReal)) ^ (p.toReal / q.toReal)) k).trans_lt hout_lt)).ne
    have hrew (k : ℤ) := ofReal_rpow_tsum (fun _ ↦ by positivity) (hin k)
      (div_pos hp_pos hq_pos).le
    exact ⟨hin, summable_of_tsum_ofReal_ne_top (fun _ ↦ by positivity)
      (by simpa only [← hrew] using hout_lt.ne)⟩
  · simp_rw [fun k ↦ ofReal_rpow_tsum (fun _ ↦ by positivity) (hin k) (div_pos hp_pos hq_pos).le]
    exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.2 hp_pos.le) hout.tsum_ofReal_ne_top
/-- Real-valued series formula for `mixedSeqNorm` on elements of `ℓ^{p,q}` with `1 ≤ p, q < ∞`. -/
theorem mixedSeqNorm_eq_tsum {d : ℕ} {p q : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    (hq1 : 1 ≤ q) (hq : q ≠ ∞) {c : ℤ × (Fin d → ℤ) → ℂ} (hc : memMixedSeqSpace d p q c) :
    mixedSeqNorm d p q c = (∑' k : ℤ, (∑' m : Fin d → ℤ, ‖c (k, m)‖ ^ q.toReal) ^
      (p.toReal / q.toReal)) ^ (1 / p.toReal) := by
  have hp0 := (zero_lt_one.trans_le hp1).ne'; have hq0 := (zero_lt_one.trans_le hq1).ne'
  have hp_pos := ENNReal.toReal_pos hp0 hp; have hq_pos := ENNReal.toReal_pos hq0 hq
  obtain ⟨hin, hout⟩ := (memMixedSeqSpace_iff_summable hp1 hp hq1 hq c).1 hc
  rw [mixedSeqNorm_def, eMixedSeqNorm_eq_tsum hp0 hp hq0 hq]
  simp_rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq_pos.le,
    fun k ↦ ofReal_rpow_tsum (fun _ ↦ by positivity) (hin k) (div_pos hp_pos hq_pos).le]
  rw [ofReal_rpow_tsum (fun _ ↦ by positivity) hout (one_div_nonneg.2 hp_pos.le),
    ENNReal.toReal_ofReal (by positivity)]
/-- Supremum formula for `eMixedSeqNorm d ∞ ∞ c`. -/
theorem eMixedSeqNorm_top_top {d : ℕ} (c : ℤ × (Fin d → ℤ) → ℂ) :
    eMixedSeqNorm d ∞ ∞ c = ⨆ k : ℤ × (Fin d → ℤ), ‖c k‖ₑ := by
  rw [eMixedSeqNorm_same, eLpNorm_exponent_top Measurable.of_discrete.aestronglyMeasurable]
  refine le_antisymm (eLpNormEssSup_le_of_ae_eNorm_bound (.of_forall fun k ↦
    le_iSup (fun j ↦ ‖c j‖ₑ) k)) (iSup_le fun k ↦ ?_)
  rw [← eLpNorm_exponent_top Measurable.of_discrete.aestronglyMeasurable]
  exact eNorm_le_eLpNorm_count c k ENNReal.top_ne_zero
theorem memMixedSeqSpace_top_top_iff {d : ℕ} (c : ℤ × (Fin d → ℤ) → ℂ) :
    memMixedSeqSpace d ∞ ∞ c ↔ BddAbove (Set.range fun k : ℤ × (Fin d → ℤ) ↦ ‖c k‖) := by
  rw [memMixedSeqSpace_iff, eMixedSeqNorm_top_top]
  refine ⟨fun h ↦ ⟨(⨆ k, ‖c k‖ₑ).toReal, fun _ ⟨k, hk⟩ ↦
    hk ▸ by simpa using ENNReal.toReal_mono h.ne (le_iSup (fun j ↦ ‖c j‖ₑ) k)⟩,
    fun ⟨C, hC⟩ ↦ (iSup_le fun k ↦ (ofReal_norm (c k)).symm ▸
      ENNReal.ofReal_le_ofReal (hC ⟨k, rfl⟩)).trans_lt ENNReal.ofReal_lt_top⟩
/-- Supremum formula for `mixedSeqNorm d ∞ ∞ c` on `ℓ^{∞,∞}`. -/
theorem mixedSeqNorm_top_top {d : ℕ} {c : ℤ × (Fin d → ℤ) → ℂ} (hc : memMixedSeqSpace d ∞ ∞ c) :
    mixedSeqNorm d ∞ ∞ c = ⨆ k : ℤ × (Fin d → ℤ), ‖c k‖ := by
  have hlt : (⨆ k, ‖c k‖ₑ) < ∞ := eMixedSeqNorm_top_top c ▸ memMixedSeqSpace_iff.1 hc
  have hbdd := (memMixedSeqSpace_top_top_iff c).1 hc
  rw [mixedSeqNorm_def, eMixedSeqNorm_top_top]
  exact le_antisymm (ENNReal.toReal_le_of_le_ofReal (le_ciSup_of_le hbdd (0, 0) (norm_nonneg _))
    (iSup_le fun k ↦ (ofReal_norm (c k)).symm ▸ ENNReal.ofReal_le_ofReal (le_ciSup hbdd k)))
    (ciSup_le fun k ↦ by simpa using ENNReal.toReal_mono hlt.ne (le_iSup (fun j ↦ ‖c j‖ₑ) k))

end MixedNormSpaces

section FunctionSpacesAndDerivatives

/-- `f : α → ℝ` belongs to `C_b(α)`: continuous and bounded. -/
@[expose, nolint defsWithUnderscore]
def IsContinuousBounded {α : Type*} [TopologicalSpace α] (f : α → ℝ) : Prop :=
  Continuous f ∧ BddAbove (Set.range fun x ↦ |f x|)
/-- `f : α → ℝ` belongs to `C(α)` (uniformly continuous and bounded). -/
@[expose, nolint defsWithUnderscore]
def IsUniformlyContinuousBounded {α : Type*} [UniformSpace α] (f : α → ℝ) : Prop :=
  UniformContinuous f ∧ BddAbove (Set.range fun x ↦ |f x|)
/-- Supremum norm `‖f‖_∞ = sup_x |f x|` on `ℝ`-valued functions. -/
@[nolint defsWithUnderscore]
def supNorm {α : Type*} (f : α → ℝ) : ℝ := sSup (Set.range fun x ↦ |f x|)

theorem isContinuousBounded_def {α : Type*} [TopologicalSpace α] (f : α → ℝ) :
    IsContinuousBounded f ↔ Continuous f ∧ BddAbove (Set.range fun x ↦ |f x|) := Iff.rfl
theorem isUniformlyContinuousBounded_def {α : Type*} [UniformSpace α] (f : α → ℝ) :
    IsUniformlyContinuousBounded f ↔
      UniformContinuous f ∧ BddAbove (Set.range fun x ↦ |f x|) := Iff.rfl
theorem supNorm_def {α : Type*} (f : α → ℝ) : supNorm f = sSup (Set.range fun x ↦ |f x|) := by rfl
/-- Every bounded uniformly continuous function is bounded and continuous. -/
theorem IsUniformlyContinuousBounded.isContinuousBounded {α : Type*} [UniformSpace α]
    {f : α → ℝ} (hf : IsUniformlyContinuousBounded f) : IsContinuousBounded f :=
  ⟨hf.1.continuous, hf.2⟩
@[simp] theorem supNorm_nonneg {α : Type*} (f : α → ℝ) : 0 ≤ supNorm f :=
  Real.sSup_nonneg (Set.forall_mem_range.2 fun _ ↦ abs_nonneg _)
/-- Pointwise bound `|f x| ≤ supNorm f` for bounded functions. -/
theorem abs_le_supNorm {α : Type*} {f : α → ℝ}
    (hf : BddAbove (Set.range fun x ↦ |f x|)) (x : α) : |f x| ≤ supNorm f := le_csSup hf ⟨x, rfl⟩
/-- Upper bound `supNorm f ≤ C` from a nonnegative uniform bound `∀ x, |f x| ≤ C`. -/
theorem supNorm_le {α : Type*} {f : α → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x, |f x| ≤ C) : supNorm f ≤ C := Real.sSup_le (Set.forall_mem_range.2 hf) hC
/-- Triangle inequality for `supNorm (f + g)`. -/
theorem supNorm_add_le {α : Type*} {f g : α → ℝ}
    (hf : BddAbove (Set.range fun x ↦ |f x|)) (hg : BddAbove (Set.range fun x ↦ |g x|)) :
    supNorm (f + g) ≤ supNorm f + supNorm g :=
  supNorm_le (add_nonneg (supNorm_nonneg f) (supNorm_nonneg g)) fun x ↦
    (abs_add_le _ _).trans (add_le_add (abs_le_supNorm hf x) (abs_le_supNorm hg x))
/-- Triangle inequality for `supNorm (f - g)`. -/
theorem supNorm_sub_le {α : Type*} {f g : α → ℝ}
    (hf : BddAbove (Set.range fun x ↦ |f x|)) (hg : BddAbove (Set.range fun x ↦ |g x|)) :
    supNorm (f - g) ≤ supNorm f + supNorm g :=
  supNorm_le (add_nonneg (supNorm_nonneg f) (supNorm_nonneg g)) fun x ↦
    (abs_sub _ _).trans (add_le_add (abs_le_supNorm hf x) (abs_le_supNorm hg x))
/-- Positive homogeneity of the supremum norm: `supNorm (c • f) = |c| * supNorm f`. -/
theorem supNorm_smul {α : Type*} (c : ℝ) (f : α → ℝ) :
    supNorm (c • f) = |c| * supNorm f := by
  by_cases hc : c = 0
  · subst hc; rw [zero_smul, abs_zero, zero_mul]
    exact le_antisymm (supNorm_le le_rfl fun _ ↦ by simp) (supNorm_nonneg _)
  by_cases hf : BddAbove (Set.range fun x ↦ |f x|)
  · have hcf : BddAbove (Set.range fun x ↦ |(c • f) x|) :=
      ⟨|c| * supNorm f, Set.forall_mem_range.2 fun x ↦ by
        simpa [abs_mul] using mul_le_mul_of_nonneg_left (abs_le_supNorm hf x) (abs_nonneg c)⟩
    refine le_antisymm (supNorm_le (mul_nonneg (abs_nonneg c) (supNorm_nonneg f)) fun x ↦ by
      simpa [abs_mul] using mul_le_mul_of_nonneg_left (abs_le_supNorm hf x) (abs_nonneg c)) ?_
    refine (mul_le_mul_of_nonneg_left (supNorm_le (mul_nonneg (inv_nonneg.2 (abs_nonneg c))
      (supNorm_nonneg (c • f))) fun x ↦ ?_) (abs_nonneg c)).trans_eq (by
        rw [← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.2 hc), one_mul])
    have hfx : |f x| = |c|⁻¹ * |(c • f) x| := by
      simp [abs_mul, ← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.2 hc)]
    exact hfx ▸ mul_le_mul_of_nonneg_left (abs_le_supNorm hcf x) (inv_nonneg.2 (abs_nonneg c))
  · have hcf : ¬ BddAbove (Set.range fun x ↦ |(c • f) x|) := by
      rintro ⟨C, hC⟩
      refine hf ⟨|c|⁻¹ * C, Set.forall_mem_range.2 fun x ↦ ?_⟩
      have hfx : |f x| = |c|⁻¹ * |(c • f) x| := by
        simp [abs_mul, ← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.2 hc)]
      exact hfx ▸ mul_le_mul_of_nonneg_left (hC ⟨x, rfl⟩) (inv_nonneg.2 (abs_nonneg c))
    rw [supNorm, Real.sSup_of_not_bddAbove hcf, supNorm, Real.sSup_of_not_bddAbove hf, mul_zero]
/-- Closure of `IsContinuousBounded` under addition. -/
theorem IsContinuousBounded.add {α : Type*} [TopologicalSpace α] {f g : α → ℝ}
    (hf : IsContinuousBounded f) (hg : IsContinuousBounded g) : IsContinuousBounded (f + g) :=
  ⟨hf.1.add hg.1, ⟨supNorm f + supNorm g, Set.forall_mem_range.2 fun x ↦
    (abs_add_le _ _).trans (add_le_add (abs_le_supNorm hf.2 x) (abs_le_supNorm hg.2 x))⟩⟩
/-- Closure of `IsContinuousBounded` under subtraction. -/
theorem IsContinuousBounded.sub {α : Type*} [TopologicalSpace α] {f g : α → ℝ}
    (hf : IsContinuousBounded f) (hg : IsContinuousBounded g) : IsContinuousBounded (f - g) :=
  ⟨hf.1.sub hg.1, ⟨supNorm f + supNorm g, Set.forall_mem_range.2 fun x ↦
    (abs_sub _ _).trans (add_le_add (abs_le_supNorm hf.2 x) (abs_le_supNorm hg.2 x))⟩⟩
/-- Closure of `IsContinuousBounded` under scalar multiplication. -/
theorem IsContinuousBounded.const_smul {α : Type*} [TopologicalSpace α] (c : ℝ) {f : α → ℝ}
    (hf : IsContinuousBounded f) : IsContinuousBounded (c • f) :=
  ⟨hf.1.const_smul c, ⟨|c| * supNorm f, Set.forall_mem_range.2 fun x ↦ by
    simpa [abs_mul] using mul_le_mul_of_nonneg_left (abs_le_supNorm hf.2 x) (abs_nonneg c)⟩⟩
/-- Closure of `IsUniformlyContinuousBounded` under addition. -/
theorem IsUniformlyContinuousBounded.add {α : Type*} [UniformSpace α] {f g : α → ℝ}
    (hf : IsUniformlyContinuousBounded f) (hg : IsUniformlyContinuousBounded g) :
    IsUniformlyContinuousBounded (f + g) :=
  ⟨hf.1.add hg.1, (hf.isContinuousBounded.add hg.isContinuousBounded).2⟩
/-- Closure of `IsUniformlyContinuousBounded` under subtraction. -/
theorem IsUniformlyContinuousBounded.sub {α : Type*} [UniformSpace α] {f g : α → ℝ}
    (hf : IsUniformlyContinuousBounded f) (hg : IsUniformlyContinuousBounded g) :
    IsUniformlyContinuousBounded (f - g) :=
  ⟨hf.1.sub hg.1, (hf.isContinuousBounded.sub hg.isContinuousBounded).2⟩
/-- Closure of `IsUniformlyContinuousBounded` under scalar multiplication. -/
theorem IsUniformlyContinuousBounded.const_smul {α : Type*} [UniformSpace α] (c : ℝ)
    {f : α → ℝ} (hf : IsUniformlyContinuousBounded f) :
    IsUniformlyContinuousBounded (c • f) :=
  ⟨hf.1.const_smul c, (hf.isContinuousBounded.const_smul c).2⟩

/-- Direction list on `ℝ × EuclideanSpace ℝ (Fin d)` for `∂_x^l ∂_y^j`. -/
@[nolint defsWithUnderscore]
def mixedDirs {d : ℕ} (l : ℕ) (j : Fin d → ℕ) : List (ℝ × EuclideanSpace ℝ (Fin d)) :=
  List.replicate l ((1 : ℝ), 0) ++
    (List.finRange d).flatMap fun i ↦ List.replicate (j i) (0, EuclideanSpace.single i 1)
/-- Mixed partial derivative `∂_x^l ∂_y^j f` on `ℝ × EuclideanSpace ℝ (Fin d)`. -/
@[nolint defsWithUnderscore]
def mixedPartial {d : ℕ} (l : ℕ) (j : Fin d → ℕ)
    (f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) : ℝ × EuclideanSpace ℝ (Fin d) → ℝ :=
  TauCeti.iteratedFDerivAlong ℝ (mixedDirs l j) f

theorem mixedPartial_def {d : ℕ} (l : ℕ) (j : Fin d → ℕ)
    (f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) :
    mixedPartial l j f = TauCeti.iteratedFDerivAlong ℝ (mixedDirs l j) f := by rfl
/-- Length of `mixedDirs l j` equals the total derivative order `l + |j|`. -/
theorem mixedDirs_length {d : ℕ} (l : ℕ) (j : Fin d → ℕ) :
    (mixedDirs l j).length = l + multiAbs j := by
  have hsum : ((List.finRange d).map j).sum = multiAbs j := by
    rw [← List.ofFn_eq_map, List.sum_ofFn]; rfl
  simp only [mixedDirs, List.length_append, List.length_replicate, List.length_flatMap, hsum]

private lemma flatMap_replicate_single {α β : Type*} [DecidableEq α] (xs : List α)
    (hxs : xs.Nodup) (g : α → β) (a : α) :
    xs.flatMap (fun x ↦ List.replicate ((Pi.single a 1 : α → ℕ) x) (g x)) =
      if a ∈ xs then [g a] else [] := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rcases List.nodup_cons.1 hxs with ⟨hx, hxs'⟩
    by_cases hxa : x = a
    · subst hxa; simp [ih hxs', hx]
    · simp [ih hxs', Ne.symm hxa]
private lemma flatMap_append_perm {α β : Type*} (xs : List α) (f g : α → List β) :
    (xs.flatMap f ++ xs.flatMap g).Perm (xs.flatMap fun x ↦ f x ++ g x) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.append_assoc]
    refine List.Perm.append_left (f x) (List.Perm.trans ?_ (ih.append_left (g x)))
    simpa [List.append_assoc] using List.Perm.append_right (xs.flatMap g) List.perm_append_comm

/-- Permutation equivalence between `mixedDirs (l₁ + l₂) (j₁ + j₂)` and
`mixedDirs l₁ j₁ ++ mixedDirs l₂ j₂`. -/
theorem mixedDirs_add_perm {d : ℕ} (l₁ l₂ : ℕ) (j₁ j₂ : Fin d → ℕ) :
    (mixedDirs (l₁ + l₂) (j₁ + j₂)).Perm (mixedDirs l₁ j₁ ++ mixedDirs l₂ j₂) := by
  let e : Fin d → ℝ × EuclideanSpace ℝ (Fin d) := fun i ↦ (0, EuclideanSpace.single i 1)
  let r₁ := List.replicate l₁ ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d)))
  let r₂ := List.replicate l₂ ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d)))
  let f₁ := (List.finRange d).flatMap fun i ↦ List.replicate (j₁ i) (e i)
  let f₂ := (List.finRange d).flatMap fun i ↦ List.replicate (j₂ i) (e i)
  have hsnd : (List.finRange d).flatMap (fun i ↦ List.replicate ((j₁ + j₂) i) (e i)) =
      (List.finRange d).flatMap
        (fun i ↦ List.replicate (j₁ i) (e i) ++ List.replicate (j₂ i) (e i)) := by
    congr 1; exact funext fun i ↦ List.replicate_add _ _ _
  change ((List.replicate (l₁ + l₂) ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d))) ++
    (List.finRange d).flatMap (fun i ↦ List.replicate ((j₁ + j₂) i) (e i)))).Perm
      ((r₁ ++ f₁) ++ (r₂ ++ f₂))
  rw [List.replicate_add, hsnd]
  refine ((flatMap_append_perm _ _ _).symm.append_left _).trans ?_
  change ((r₁ ++ r₂) ++ (f₁ ++ f₂)).Perm ((r₁ ++ f₁) ++ (r₂ ++ f₂))
  rw [List.append_assoc r₁ r₂ (f₁ ++ f₂), ← List.append_assoc r₂ f₁ f₂,
    List.append_assoc r₁ f₁ (r₂ ++ f₂), ← List.append_assoc f₁ r₂ f₂]
  exact ((List.perm_append_comm (l₁ := r₂) (l₂ := f₁)).append_right f₂).append_left r₁

@[simp] theorem mixedPartial_zero {d : ℕ} (f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) :
    mixedPartial 0 (0 : Fin d → ℕ) f = f := by
  have h0 : mixedDirs 0 (0 : Fin d → ℕ) = [] := by simp [mixedDirs]
  rw [mixedPartial_def, h0, TauCeti.iteratedFDerivAlong_nil]
/-- Stepping one derivative in the first variable `x`. -/
theorem mixedPartial_succ_fst {d : ℕ} (l : ℕ) (j : Fin d → ℕ)
    (f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    mixedPartial (l + 1) j f p = fderiv ℝ (mixedPartial l j f) p ((1 : ℝ), 0) := by
  have hcons : mixedDirs (l + 1) j = ((1 : ℝ), 0) :: mixedDirs l j := rfl
  rw [mixedPartial_def, hcons, TauCeti.iteratedFDerivAlong_cons_apply, mixedPartial_def]
/-- Composition identity for mixed partial derivatives of `C^n` functions. -/
theorem mixedPartial_add {d : ℕ} {l₁ l₂ : ℕ} {j₁ j₂ : Fin d → ℕ}
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {n : WithTop ℕ∞} (hf : ContDiff ℝ n f)
    (hn : ((l₁ + l₂ + multiAbs (j₁ + j₂) : ℕ) : WithTop ℕ∞) ≤ n) :
    mixedPartial (l₁ + l₂) (j₁ + j₂) f = mixedPartial l₁ j₁ (mixedPartial l₂ j₂ f) := by
  rw [mixedPartial_def, mixedPartial_def, mixedPartial_def, ← TauCeti.iteratedFDerivAlong_append]
  exact (mixedDirs_add_perm l₁ l₂ j₁ j₂).iteratedFDerivAlong_eq hf
    (by simpa [mixedDirs_length] using hn)
theorem mixedPartial_add_apply {d : ℕ} {l₁ l₂ : ℕ} {j₁ j₂ : Fin d → ℕ}
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {n : WithTop ℕ∞} (hf : ContDiff ℝ n f)
    (hn : ((l₁ + l₂ + multiAbs (j₁ + j₂) : ℕ) : WithTop ℕ∞) ≤ n)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    mixedPartial (l₁ + l₂) (j₁ + j₂) f p = mixedPartial l₁ j₁ (mixedPartial l₂ j₂ f) p :=
  congrFun (mixedPartial_add hf hn) p
/-- Commutativity of mixed partial derivatives on `C^n` functions. -/
theorem mixedPartial_add_comm {d : ℕ} {l₁ l₂ : ℕ} {j₁ j₂ : Fin d → ℕ}
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {n : WithTop ℕ∞} (hf : ContDiff ℝ n f)
    (hn : ((l₁ + l₂ + multiAbs (j₁ + j₂) : ℕ) : WithTop ℕ∞) ≤ n) :
    mixedPartial l₁ j₁ (mixedPartial l₂ j₂ f) = mixedPartial l₂ j₂ (mixedPartial l₁ j₁ f) := by
  rw [← mixedPartial_add hf hn, add_comm l₁ l₂, add_comm j₁ j₂,
    mixedPartial_add hf (by simpa [add_comm l₂ l₁, add_comm j₂ j₁] using hn)]
/-- Stepping one derivative in the `i`-th spatial coordinate `y_i`. -/
theorem mixedPartial_succ_snd {d : ℕ} {l : ℕ} {j : Fin d → ℕ} (i : Fin d)
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {n : WithTop ℕ∞} (hf : ContDiff ℝ n f)
    (hn : ((l + multiAbs j + 1 : ℕ) : WithTop ℕ∞) ≤ n) (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    mixedPartial l (j + Pi.single i 1) f p =
      fderiv ℝ (mixedPartial l j f) p (0, EuclideanSpace.single i 1) := by
  have hord : l + multiAbs (Pi.single i 1 + j) = l + multiAbs j + 1 := by
    rw [multiAbs_add, multiAbs_single]; omega
  have hsingle : mixedDirs 0 (Pi.single i 1) = [((0 : ℝ), EuclideanSpace.single i (1 : ℝ))] := by
    simpa [mixedDirs, List.mem_finRange] using flatMap_replicate_single (List.finRange d)
      (List.nodup_finRange d) (fun k ↦ ((0 : ℝ), EuclideanSpace.single k (1 : ℝ))) i
  conv_lhs =>
    rw [add_comm j (Pi.single i 1), ← zero_add l, mixedPartial_add hf (by simpa [hord] using hn)]
  rw [mixedPartial_def, hsingle, TauCeti.iteratedFDerivAlong_cons_apply,
    TauCeti.iteratedFDerivAlong_nil]
/-- Smoothness preservation under `mixedPartial`: differentiating a `C^n` map to order `l + |j|`
yields a `C^m` map when `m + (l + |j|) ≤ n`. -/
theorem mixedPartial_contDiff {d : ℕ} (l : ℕ) (j : Fin d → ℕ)
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {m n : WithTop ℕ∞} (hf : ContDiff ℝ n f)
    (hmn : m + ((l + multiAbs j : ℕ) : WithTop ℕ∞) ≤ n) :
    ContDiff ℝ m (mixedPartial l j f) :=
  hf.iteratedFDerivAlong (mixedDirs l j) (by simpa [mixedDirs_length] using hmn)
/-- Locality of `mixedPartial` for germs agreeing on a neighborhood. -/
theorem mixedPartial_congr {d : ℕ} (l : ℕ) (j : Fin d → ℕ)
    {f g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {p : ℝ × EuclideanSpace ℝ (Fin d)}
    (h : f =ᶠ[𝓝 p] g) : mixedPartial l j f p = mixedPartial l j g p :=
  (h.iteratedFDerivAlong (𝕜 := ℝ) (mixedDirs l j)).eq_of_nhds
/-- Additivity of `mixedPartial` on `C^n` functions. -/
theorem mixedPartial_fun_add {d : ℕ} (l : ℕ) (j : Fin d → ℕ)
    {f g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {n : WithTop ℕ∞}
    (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g)
    (hn : ((l + multiAbs j : ℕ) : WithTop ℕ∞) ≤ n) :
    mixedPartial l j (f + g) = mixedPartial l j f + mixedPartial l j g :=
  TauCeti.iteratedFDerivAlong_add hf hg (mixedDirs l j) (by simpa [mixedDirs_length] using hn)
/-- Subtracting mixed partial derivatives of `C^n` functions. -/
theorem mixedPartial_sub {d : ℕ} (l : ℕ) (j : Fin d → ℕ)
    {f g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {n : WithTop ℕ∞}
    (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g)
    (hn : ((l + multiAbs j : ℕ) : WithTop ℕ∞) ≤ n) :
    mixedPartial l j (f - g) = mixedPartial l j f - mixedPartial l j g :=
  TauCeti.iteratedFDerivAlong_sub hf hg (mixedDirs l j) (by simpa [mixedDirs_length] using hn)
/-- Scalar linearity of `mixedPartial` on `C^n` functions. -/
theorem mixedPartial_const_smul {d : ℕ} (l : ℕ) (j : Fin d → ℕ) (c : ℝ)
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {n : WithTop ℕ∞} (hf : ContDiff ℝ n f)
    (hn : ((l + multiAbs j : ℕ) : WithTop ℕ∞) ≤ n) :
    mixedPartial l j (c • f) = c • mixedPartial l j f :=
  TauCeti.iteratedFDerivAlong_const_smul hf c (mixedDirs l j)
    (by simpa [mixedDirs_length] using hn)

/-- `f ∈ C_b^n(ℝ × ℝ^d)`: `C^n` with all mixed partials of order `≤ n` continuous and bounded. -/
@[expose, nolint defsWithUnderscore]
def IsMixedCb (d n : ℕ) (f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContDiff ℝ n f ∧
    ∀ l : ℕ, ∀ j : Fin d → ℕ, l + multiAbs j ≤ n → IsContinuousBounded (mixedPartial l j f)
/-- `f ∈ C^n(ℝ × ℝ^d)`: `C^n` with top-order partials uniformly continuous and bounded. -/
@[expose, nolint defsWithUnderscore]
def IsMixedCu (d n : ℕ) (f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContDiff ℝ n f ∧
    ∀ l : ℕ, ∀ j : Fin d → ℕ, l + multiAbs j = n →
      IsUniformlyContinuousBounded (mixedPartial l j f)

theorem isMixedCb_def (d n : ℕ) (f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) :
    IsMixedCb d n f ↔ ContDiff ℝ n f ∧
      ∀ l j, l + multiAbs j ≤ n → IsContinuousBounded (mixedPartial l j f) := Iff.rfl
theorem isMixedCu_def (d n : ℕ) (f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) :
    IsMixedCu d n f ↔ ContDiff ℝ n f ∧
      ∀ l j, l + multiAbs j = n → IsUniformlyContinuousBounded (mixedPartial l j f) := Iff.rfl
/-- Downward monotonicity `C_b^n ⊆ C_b^m` for `m ≤ n`. -/
theorem IsMixedCb.mono {d m n : ℕ} (hmn : m ≤ n) {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsMixedCb d n f) : IsMixedCb d m f :=
  ⟨hf.1.of_le (by exact_mod_cast hmn), fun l j hlj ↦ hf.2 l j (hlj.trans hmn)⟩
/-- Top-order derivatives of `f ∈ C^n` are continuous and bounded. -/
theorem IsMixedCu.isContinuousBounded_mixedPartial {d n : ℕ}
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsMixedCu d n f)
    (l : ℕ) (j : Fin d → ℕ) (hlj : l + multiAbs j = n) :
    IsContinuousBounded (mixedPartial l j f) := (hf.2 l j hlj).isContinuousBounded
/-- Closure of `IsMixedCb d n` under addition. -/
theorem IsMixedCb.add {d n : ℕ} {f g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsMixedCb d n f) (hg : IsMixedCb d n g) : IsMixedCb d n (f + g) :=
  ⟨hf.1.add hg.1, fun l j hlj ↦
    (mixedPartial_fun_add l j hf.1 hg.1 (by exact_mod_cast hlj)).symm ▸
      (hf.2 l j hlj).add (hg.2 l j hlj)⟩
/-- Closure of `IsMixedCb d n` under subtraction. -/
theorem IsMixedCb.sub {d n : ℕ} {f g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsMixedCb d n f) (hg : IsMixedCb d n g) : IsMixedCb d n (f - g) :=
  ⟨hf.1.sub hg.1, fun l j hlj ↦
    (mixedPartial_sub l j hf.1 hg.1 (by exact_mod_cast hlj)).symm ▸
      (hf.2 l j hlj).sub (hg.2 l j hlj)⟩
/-- Closure of `IsMixedCb d n` under scalar multiplication. -/
theorem IsMixedCb.const_smul {d n : ℕ} (c : ℝ) {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsMixedCb d n f) : IsMixedCb d n (c • f) :=
  ⟨hf.1.const_smul c, fun l j hlj ↦
    (mixedPartial_const_smul l j c hf.1 (by exact_mod_cast hlj)).symm ▸
      (hf.2 l j hlj).const_smul c⟩
/-- Mixed partial derivative shift on `IsMixedCb`: `∂_x^l ∂_y^j f ∈ C_b^{n - (l + |j|)}`. -/
theorem IsMixedCb.mixedPartial {d n : ℕ} {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsMixedCb d n f) {l : ℕ} {j : Fin d → ℕ} (hlj : l + multiAbs j ≤ n) :
    IsMixedCb d (n - (l + multiAbs j)) (mixedPartial l j f) := by
  refine ⟨mixedPartial_contDiff l j hf.1 (by exact_mod_cast (Nat.sub_add_cancel hlj).le),
    fun l' j' hlj' ↦ ?_⟩
  have hord : l' + l + multiAbs (j' + j) ≤ n := by rw [multiAbs_add]; omega
  rw [← mixedPartial_add hf.1 (by exact_mod_cast hord)]
  exact hf.2 (l' + l) (j' + j) hord
/-- Closure of `IsMixedCu d n` under addition. -/
theorem IsMixedCu.add {d n : ℕ} {f g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsMixedCu d n f) (hg : IsMixedCu d n g) : IsMixedCu d n (f + g) :=
  ⟨hf.1.add hg.1, fun l j hlj ↦
    (mixedPartial_fun_add l j hf.1 hg.1 (by exact_mod_cast hlj.le)).symm ▸
      (hf.2 l j hlj).add (hg.2 l j hlj)⟩
/-- Closure of `IsMixedCu d n` under subtraction. -/
theorem IsMixedCu.sub {d n : ℕ} {f g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsMixedCu d n f) (hg : IsMixedCu d n g) : IsMixedCu d n (f - g) :=
  ⟨hf.1.sub hg.1, fun l j hlj ↦
    (mixedPartial_sub l j hf.1 hg.1 (by exact_mod_cast hlj.le)).symm ▸
      (hf.2 l j hlj).sub (hg.2 l j hlj)⟩
/-- Closure of `IsMixedCu d n` under scalar multiplication. -/
theorem IsMixedCu.const_smul {d n : ℕ} (c : ℝ) {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsMixedCu d n f) : IsMixedCu d n (c • f) :=
  ⟨hf.1.const_smul c, fun l j hlj ↦
    (mixedPartial_const_smul l j c hf.1 (by exact_mod_cast hlj.le)).symm ▸
      (hf.2 l j hlj).const_smul c⟩
/-- Mixed partial derivative shift on `IsMixedCu`: `∂_x^l ∂_y^j f ∈ C^{n - (l + |j|)}`. -/
theorem IsMixedCu.mixedPartial {d n : ℕ} {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsMixedCu d n f) {l : ℕ} {j : Fin d → ℕ} (hlj : l + multiAbs j ≤ n) :
    IsMixedCu d (n - (l + multiAbs j)) (mixedPartial l j f) := by
  refine ⟨mixedPartial_contDiff l j hf.1 (by exact_mod_cast (Nat.sub_add_cancel hlj).le),
    fun l' j' hlj' ↦ ?_⟩
  have hord : l' + l + multiAbs (j' + j) = n := by rw [multiAbs_add]; omega
  rw [← mixedPartial_add hf.1 (by exact_mod_cast hord.le)]
  exact hf.2 (l' + l) (j' + j) hord

/-- Orthogonal coordinate decomposition of `v : ℝ × EuclideanSpace ℝ (Fin d)` along `(1, 0)` and
`(0, e_i)`. -/
theorem prod_euclidean_decomp {d : ℕ} (v : ℝ × EuclideanSpace ℝ (Fin d)) :
    v = v.1 • ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d))) +
      ∑ i : Fin d, v.2 i • ((0 : ℝ), EuclideanSpace.single i 1) := by
  refine Prod.ext (by simp [Prod.fst_sum]) ?_
  have hv2 := ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v.2).symm
  simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] at hv2
  simpa [Prod.snd_sum] using hv2

/-- Every function in `C_b^{n+1}(ℝ × ℝ^d)` belongs to `C^n(ℝ × ℝ^d)` by mean-value Lipschitz
bounds on order-`n` partial derivatives. -/
theorem IsMixedCb.isMixedCu_of_lt {d n : ℕ} {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsMixedCb d (n + 1) f) : IsMixedCu d n f := by
  refine ⟨hf.1.of_le (by exact_mod_cast Nat.le_succ n), fun l j hlj ↦
    ⟨?_, (hf.2 l j (by omega)).2⟩⟩
  set g := arxiv_2506_02468.mixedPartial l j f
  set D0 := arxiv_2506_02468.mixedPartial (l + 1) j f
  set Di := fun i : Fin d ↦ arxiv_2506_02468.mixedPartial l (j + Pi.single i 1) f
  set C : ℝ := supNorm D0 + ∑ i : Fin d, supNorm (Di i)
  have hC0 : 0 ≤ C :=
    add_nonneg (supNorm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ supNorm_nonneg _)
  have hbound (p : ℝ × EuclideanSpace ℝ (Fin d)) : ‖fderiv ℝ g p‖₊ ≤ C.toNNReal := by
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal C hC0]
    refine ContinuousLinearMap.opNorm_le_bound _ hC0 fun v ↦ ?_
    have heval : fderiv ℝ g p v = v.1 * D0 p + ∑ i : Fin d, v.2 i * Di i p := by
      conv_lhs => rw [prod_euclidean_decomp v]
      simp only [map_add, map_sum, map_smul, smul_eq_mul, mixedPartial_succ_fst, D0, g]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← mixedPartial_succ_snd i hf.1
        (by exact_mod_cast (by omega : l + multiAbs j + 1 ≤ n + 1))]
    have h0 : |v.1 * D0 p| ≤ ‖v‖ * supNorm D0 := by
      rw [abs_mul]; exact mul_le_mul ((le_max_left _ _).trans_eq (Prod.norm_def v).symm)
        (abs_le_supNorm (hf.2 (l + 1) j (by omega)).2 p) (abs_nonneg _) (norm_nonneg _)
    have hi (i : Fin d) : |v.2 i * Di i p| ≤ ‖v‖ * supNorm (Di i) := by
      rw [abs_mul]; exact mul_le_mul ((PiLp.norm_apply_le v.2 i).trans
        ((le_max_right _ _).trans_eq (Prod.norm_def v).symm)) (abs_le_supNorm (hf.2 l
          (j + Pi.single i 1) (by rw [multiAbs_add, multiAbs_single]; omega)).2 p)
        (abs_nonneg _) (norm_nonneg _)
    rw [Real.norm_eq_abs, heval]
    refine (abs_add_le _ _).trans ((add_le_add h0 ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ ↦ hi i))).trans_eq ?_)
    simp only [C, ← Finset.mul_sum]; ring
  exact (lipschitzWith_of_nnNorm_fderiv_le ((mixedPartial_contDiff l j hf.1
    (by exact_mod_cast (by omega : 1 + (l + multiAbs j) ≤ n + 1))).differentiable one_ne_zero)
    hbound).uniformContinuous

end FunctionSpacesAndDerivatives

end Papers.arxiv_2506_02468
