module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mumtaz Hussain, Benjamin Ward, "A note on
   limsup sets of annuli", arXiv:2502.09807, https://arxiv.org/abs/2502.09807v1, DOI:
   https://doi.org/10.1112/mtk.70023. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2502_09807.SimultaneousKhintchine

import PaperLib.MeasureTheory.Covering.RectangleUbiquity
import PaperLib.NumberTheory.ArithmeticFunction.TotientSum
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.Real.Irrational
import TauCeti.NumberTheory.DiophantineApproximation.Dirichlet
import TauCeti.NumberTheory.SumPrimeReciprocals

/-!
# Full-Measure Rational Ubiquity and Shifted Weighted Approximation on `[0, 1]^n`

This module establishes the full Lebesgue measure input theorems on the unit cube `[0, 1]^n`
(`Fin n → ℝ` with supremum norm) required for Mumtaz Hussain and Benjamin Ward, *A note on limsup
sets of annuli* (`arXiv:2502.09807`, *Mathematika*, DOI `10.1112/mtk.70023`):

1. **Shifted weighted rational full-measure theorem** (`2 ≤ n`): for positive weights
   `b : Fin n → ℝ` summing to `1` and any deterministic shift sequence `γ : ℕ → Fin n → ℝ`
   eventually bounded coordinatewise by `1 / (2 * q)`, the `limsup` set of shifted axis-aligned
   rectangles centered at `(p_i / q) + γ_q(i)` (`1 ≤ p_i ≤ q - 1`, hence also `0 ≤ p_i ≤ q`) with
   radii `q ^ (-(1 + b_i))` has full Lebesgue measure `1` on `[0, 1]^n`, via the Chung–Erdős
   inequality along prime denominators and Euler's prime reciprocal divergence.
2. **Simultaneous Khintchine full-measure theorem with interior numerators** (`1 ≤ n`): for any
   nonnegative sequence `r : ℕ → ℝ` antitone on `[1, ∞)` with `∑ q ^ n * r(q) ^ n = ∞`, the
   `limsup` set of supremum-norm open balls centered at `p / q` (`1 ≤ p_i ≤ q - 1`) with radius
   `r(q)` has full Lebesgue measure `1` on `[0, 1]^n`, proved via coprime numerator second-moment
   bounds, geometric-block totient summation, cube translation, and local doubling density.
3. **Weighted Minkowski full-measure consequence** (`1 ≤ n`): specialization at zero shift for
   `2 ≤ n` and to `r(q) = 1 / q ^ 2` at `n = 1` yields full Lebesgue measure `1` on `[0, 1]^n` for
   weighted simultaneous rational approximation with exponents `1 + b_i` (`∑ b_i = 1`).

## Main declarations

- `Papers.arxiv_2502_09807.shiftedInteriorWeightedRectLimsup`,
  `Papers.arxiv_2502_09807.shiftedWeightedRectLimsup`,
  `Papers.arxiv_2502_09807.weightedRectLimsup`,
  `Papers.arxiv_2502_09807.interiorBallLimsup`.
- `Papers.arxiv_2502_09807.volume_Icc_diff_shiftedInteriorWeightedRectLimsup_eq_zero`,
  `Papers.arxiv_2502_09807.volume_Icc_inter_shiftedInteriorWeightedRectLimsup_eq_one`,
  `Papers.arxiv_2502_09807.volume_Icc_diff_shiftedWeightedRectLimsup_eq_zero`,
  `Papers.arxiv_2502_09807.volume_Icc_inter_shiftedWeightedRectLimsup_eq_one`,
  `Papers.arxiv_2502_09807.volume_restrict_ball_inter_shiftedWeightedRectLimsup_eq`.
- `Papers.arxiv_2502_09807.volume_Icc_diff_interiorBallLimsup_eq_zero`,
  `Papers.arxiv_2502_09807.volume_Icc_inter_interiorBallLimsup_eq_one`,
  `Papers.arxiv_2502_09807.volume_restrict_ball_inter_interiorBallLimsup_eq`.
- `Papers.arxiv_2502_09807.volume_Icc_diff_weightedRectLimsup_eq_zero`,
  `Papers.arxiv_2502_09807.volume_Icc_inter_weightedRectLimsup_eq_one`,
  `Papers.arxiv_2502_09807.volume_weightedRectLimsup_inter_Icc_eq_volume_Icc`,
  `Papers.arxiv_2502_09807.volume_restrict_ball_inter_weightedRectLimsup_eq`.

## Source correspondence

- `main.tex`:
  - Section 4, `\label{minkowksi full measure consequence}` and `\label{gamma sequence}`
    (lines 630–678): `shiftedInteriorWeightedRectLimsup`,
    `shiftedWeightedRectLimsup`, `weightedRectLimsup`,
    `volume_Icc_diff_shiftedInteriorWeightedRectLimsup_eq_zero`,
    `volume_Icc_inter_shiftedInteriorWeightedRectLimsup_eq_one`,
    `volume_Icc_diff_shiftedWeightedRectLimsup_eq_zero`,
    `volume_Icc_inter_shiftedWeightedRectLimsup_eq_one`,
    `volume_restrict_ball_inter_shiftedWeightedRectLimsup_eq`,
    `volume_Icc_diff_weightedRectLimsup_eq_zero`,
    `volume_Icc_inter_weightedRectLimsup_eq_one`,
    `volume_weightedRectLimsup_inter_Icc_eq_volume_Icc`,
    `volume_restrict_ball_inter_weightedRectLimsup_eq`.
  - Sections 2–3, simultaneous Khintchine input with interior numerators (lines 140, 227,
    380–388): `interiorBallLimsup`,
    `volume_Icc_diff_interiorBallLimsup_eq_zero`,
    `volume_Icc_inter_interiorBallLimsup_eq_one`,
    `volume_restrict_ball_inter_interiorBallLimsup_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2502_09807

/-! ### 1. Limsup Sets of Shifted Rectangles, Weighted Rectangles, and Interior Balls -/

section Definitions

/-- The `limsup` set as `q → ∞` of shifted weighted rational open rectangles on `Fin n → ℝ` with
interior numerators `1 ≤ p_i ≤ q - 1`, centers `(p_i / q) + γ_q(i)`, and coordinate half-widths
`q ^ (-(1 + b_i))`. -/
def shiftedInteriorWeightedRectLimsup {n : ℕ} (b : Fin n → ℝ) (γ : ℕ → Fin n → ℝ) :
    Set (Fin n → ℝ) :=
  Filter.limsup
    (fun q : ℕ ↦ ⋃ (p : Fin n → ℤ) (_ : ∀ i, 1 ≤ p i ∧ p i ≤ (q : ℤ) - 1),
      {x : Fin n → ℝ | ∀ i, |x i - ((p i : ℝ) / (q : ℝ) + γ q i)| < (q : ℝ) ^ (-(1 + b i))})
    Filter.atTop

/-- Explicit `Filter.limsup` formula for `MeasureTheory.shiftedInteriorWeightedRectLimsup`. -/
theorem shiftedInteriorWeightedRectLimsup_def {n : ℕ} (b : Fin n → ℝ) (γ : ℕ → Fin n → ℝ) :
    shiftedInteriorWeightedRectLimsup b γ =
      Filter.limsup
        (fun q : ℕ ↦ ⋃ (p : Fin n → ℤ) (_ : ∀ i, 1 ≤ p i ∧ p i ≤ (q : ℤ) - 1),
          {x : Fin n → ℝ | ∀ i, |x i - ((p i : ℝ) / (q : ℝ) + γ q i)| < (q : ℝ) ^ (-(1 + b i))})
        Filter.atTop := rfl

/-- Filter-frequent membership characterization of
`MeasureTheory.shiftedInteriorWeightedRectLimsup`. -/
@[simp, grind =]
theorem mem_shiftedInteriorWeightedRectLimsup_iff {n : ℕ} {b : Fin n → ℝ} {γ : ℕ → Fin n → ℝ}
    {x : Fin n → ℝ} :
    x ∈ shiftedInteriorWeightedRectLimsup b γ ↔
      ∃ᶠ q : ℕ in Filter.atTop, ∃ p : Fin n → ℤ, (∀ i, 1 ≤ p i ∧ p i ≤ (q : ℤ) - 1) ∧
        ∀ i, |x i - ((p i : ℝ) / (q : ℝ) + γ q i)| < (q : ℝ) ^ (-(1 + b i)) := by
  simp [shiftedInteriorWeightedRectLimsup_def, mem_limsup_iff_frequently_mem]

/-- The `limsup` set as `q → ∞` of shifted weighted rational open rectangles on `Fin n → ℝ` with
numerators `0 ≤ p_i ≤ q`, centers `(p_i / q) + γ_q(i)`, and coordinate half-widths
`q ^ (-(1 + b_i))`. -/
def shiftedWeightedRectLimsup {n : ℕ} (b : Fin n → ℝ) (γ : ℕ → Fin n → ℝ) : Set (Fin n → ℝ) :=
  Filter.limsup
    (fun q : ℕ ↦ ⋃ (p : Fin n → ℤ) (_ : ∀ i, 0 ≤ p i ∧ p i ≤ (q : ℤ)),
      {x : Fin n → ℝ | ∀ i, |x i - ((p i : ℝ) / (q : ℝ) + γ q i)| < (q : ℝ) ^ (-(1 + b i))})
    Filter.atTop

/-- Explicit `Filter.limsup` formula for `MeasureTheory.shiftedWeightedRectLimsup`. -/
theorem shiftedWeightedRectLimsup_def {n : ℕ} (b : Fin n → ℝ) (γ : ℕ → Fin n → ℝ) :
    shiftedWeightedRectLimsup b γ =
      Filter.limsup
        (fun q : ℕ ↦ ⋃ (p : Fin n → ℤ) (_ : ∀ i, 0 ≤ p i ∧ p i ≤ (q : ℤ)),
          {x : Fin n → ℝ | ∀ i, |x i - ((p i : ℝ) / (q : ℝ) + γ q i)| < (q : ℝ) ^ (-(1 + b i))})
        Filter.atTop := rfl

/-- Filter-frequent membership characterization of `MeasureTheory.shiftedWeightedRectLimsup`. -/
@[simp, grind =]
theorem mem_shiftedWeightedRectLimsup_iff {n : ℕ} {b : Fin n → ℝ} {γ : ℕ → Fin n → ℝ}
    {x : Fin n → ℝ} :
    x ∈ shiftedWeightedRectLimsup b γ ↔
      ∃ᶠ q : ℕ in Filter.atTop, ∃ p : Fin n → ℤ, (∀ i, 0 ≤ p i ∧ p i ≤ (q : ℤ)) ∧
        ∀ i, |x i - ((p i : ℝ) / (q : ℝ) + γ q i)| < (q : ℝ) ^ (-(1 + b i)) := by
  simp [shiftedWeightedRectLimsup_def, mem_limsup_iff_frequently_mem]

/-- Every point approximated infinitely often using interior numerators `1 ≤ p_i ≤ q - 1` is also
approximated infinitely often using numerators `0 ≤ p_i ≤ q`. -/
theorem shiftedInteriorWeightedRectLimsup_subset_shiftedWeightedRectLimsup {n : ℕ}
    (b : Fin n → ℝ) (γ : ℕ → Fin n → ℝ) :
    shiftedInteriorWeightedRectLimsup b γ ⊆ shiftedWeightedRectLimsup b γ := fun _ hx ↦ by
  rw [mem_shiftedInteriorWeightedRectLimsup_iff] at hx
  exact mem_shiftedWeightedRectLimsup_iff.mpr <| hx.mono fun _ ⟨p, hp, happrox⟩ ↦
    ⟨p, fun i ↦ ⟨by linarith [(hp i).1], by linarith [(hp i).2]⟩, happrox⟩

/-- The unshifted `limsup` set as `q → ∞` of weighted rational open rectangles on `Fin n → ℝ` with
numerators `0 ≤ p_i ≤ q`, centers `p_i / q`, and coordinate half-widths `q ^ (-(1 + b_i))`. -/
def weightedRectLimsup {n : ℕ} (b : Fin n → ℝ) : Set (Fin n → ℝ) :=
  Filter.limsup
    (fun q : ℕ ↦ ⋃ (p : Fin n → ℤ) (_ : ∀ i, 0 ≤ p i ∧ p i ≤ (q : ℤ)),
      {x : Fin n → ℝ | ∀ i, |x i - (p i : ℝ) / (q : ℝ)| < (q : ℝ) ^ (-(1 + b i))})
    Filter.atTop

/-- Explicit `Filter.limsup` formula for `MeasureTheory.weightedRectLimsup`. -/
theorem weightedRectLimsup_def {n : ℕ} (b : Fin n → ℝ) :
    weightedRectLimsup b =
      Filter.limsup
        (fun q : ℕ ↦ ⋃ (p : Fin n → ℤ) (_ : ∀ i, 0 ≤ p i ∧ p i ≤ (q : ℤ)),
          {x : Fin n → ℝ | ∀ i, |x i - (p i : ℝ) / (q : ℝ)| < (q : ℝ) ^ (-(1 + b i))})
        Filter.atTop := rfl

/-- Filter-frequent membership characterization of `MeasureTheory.weightedRectLimsup`. -/
@[simp, grind =]
theorem mem_weightedRectLimsup_iff {n : ℕ} {b : Fin n → ℝ} {x : Fin n → ℝ} :
    x ∈ weightedRectLimsup b ↔
      ∃ᶠ q : ℕ in Filter.atTop, ∃ p : Fin n → ℤ, (∀ i, 0 ≤ p i ∧ p i ≤ (q : ℤ)) ∧
        ∀ i, |x i - (p i : ℝ) / (q : ℝ)| < (q : ℝ) ^ (-(1 + b i)) := by
  simp [weightedRectLimsup_def, mem_limsup_iff_frequently_mem]

/-- Specializing `MeasureTheory.shiftedWeightedRectLimsup` to the zero shift recovers
`MeasureTheory.weightedRectLimsup`. -/
@[simp]
theorem shiftedWeightedRectLimsup_zero {n : ℕ} (b : Fin n → ℝ) :
    shiftedWeightedRectLimsup b 0 = weightedRectLimsup b := by
  simp [shiftedWeightedRectLimsup_def, weightedRectLimsup_def]

private lemma isOpen_coordRect {n : ℕ} (c rad : Fin n → ℝ) :
    IsOpen {x : Fin n → ℝ | ∀ i, |x i - c i| < rad i} := by
  rw [show {x : Fin n → ℝ | ∀ i, |x i - c i| < rad i} =
      ⋂ i : Fin n, (fun x : Fin n → ℝ ↦ |x i - c i|) ⁻¹' Iio (rad i) by ext; simp]
  exact isOpen_iInter_of_finite fun i ↦
    isOpen_Iio.preimage (((continuous_apply i).sub continuous_const).abs)

/-- Borel measurability of `MeasureTheory.shiftedInteriorWeightedRectLimsup`. -/
theorem measurableSet_shiftedInteriorWeightedRectLimsup {n : ℕ} (b : Fin n → ℝ)
    (γ : ℕ → Fin n → ℝ) :
    MeasurableSet (shiftedInteriorWeightedRectLimsup b γ) := by
  rw [shiftedInteriorWeightedRectLimsup_def, limsup_eq_iInf_iSup_of_nat]
  exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦
    MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦ (isOpen_coordRect _ _).measurableSet

/-- Borel measurability of `MeasureTheory.shiftedWeightedRectLimsup`. -/
theorem measurableSet_shiftedWeightedRectLimsup {n : ℕ} (b : Fin n → ℝ) (γ : ℕ → Fin n → ℝ) :
    MeasurableSet (shiftedWeightedRectLimsup b γ) := by
  rw [shiftedWeightedRectLimsup_def, limsup_eq_iInf_iSup_of_nat]
  exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦
    MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦ (isOpen_coordRect _ _).measurableSet

/-- Borel measurability of `MeasureTheory.weightedRectLimsup`. -/
theorem measurableSet_weightedRectLimsup {n : ℕ} (b : Fin n → ℝ) :
    MeasurableSet (weightedRectLimsup b) := by
  rw [← shiftedWeightedRectLimsup_zero]; exact measurableSet_shiftedWeightedRectLimsup b 0

private lemma volume_unitCube_eq_one (n : ℕ) :
    volume (Set.Icc (0 : Fin n → ℝ) 1) = 1 := by
  rw [Real.volume_Icc_pi]; simp

private lemma volume_Icc_inter_eq_one_of_diff_eq_zero {n : ℕ} {L : Set (Fin n → ℝ)}
    (hL : MeasurableSet L) (hdiff : volume (Set.Icc (0 : Fin n → ℝ) 1 \ L) = 0) :
    volume (Set.Icc (0 : Fin n → ℝ) 1 ∩ L) = 1 := by
  have hadd := measure_inter_add_sdiff (μ := volume) (s := Set.Icc (0 : Fin n → ℝ) 1) hL
  rwa [hdiff, add_zero, volume_unitCube_eq_one] at hadd

private lemma volume_restrict_Icc_ball_inter_eq_of_diff_eq_zero {n : ℕ} {L : Set (Fin n → ℝ)}
    (hdiff : volume (Set.Icc (0 : Fin n → ℝ) 1 \ L) = 0) (z : Fin n → ℝ) (ρ : ℝ) :
    ((volume : Measure (Fin n → ℝ)).restrict (Set.Icc 0 1)) (Metric.ball z ρ ∩ L) =
      ((volume : Measure (Fin n → ℝ)).restrict (Set.Icc 0 1)) (Metric.ball z ρ) := by
  have hcompl : ((volume : Measure (Fin n → ℝ)).restrict (Set.Icc 0 1)) Lᶜ = 0 := by
    rw [Measure.restrict_apply' measurableSet_Icc]
    rwa [show Lᶜ ∩ Set.Icc (0 : Fin n → ℝ) 1 = Set.Icc (0 : Fin n → ℝ) 1 \ L by
      ext x; simp [and_comm]]
  rw [show Metric.ball z ρ ∩ L = Metric.ball z ρ \ Lᶜ by ext x; simp, measure_sdiff_null hcompl]

end Definitions

/-! ### 2. Shifted Weighted Rational Full-Measure Theorem on `[0, 1]^n` (`2 ≤ n`) -/

section ShiftedWeightedRectangles

private lemma rpow_sum_finset {α : Type*} (s : Finset α) {x : ℝ} (hx : 0 < x) (f : α → ℝ) :
    ∏ i ∈ s, x ^ f i = x ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, Real.rpow_add hx, ih]

private lemma volumeReal_univ_pi {n : ℕ} (s : Fin n → Set ℝ) :
    volume.real (Set.univ.pi s) = ∏ i : Fin n, volume.real (s i) := by
  change (Measure.pi (fun _ : Fin n ↦ (volume : Measure ℝ)) (Set.univ.pi s)).toReal = _
  rw [Measure.pi_pi, ENNReal.toReal_prod]; rfl

private lemma sum_filter_lt_swap {P : Finset ℕ} (g : ℕ → ℕ → ℝ) :
    ∑ p ∈ P, ∑ p' ∈ P.filter (p < ·), g p p' =
      ∑ p' ∈ P, ∑ p ∈ P.filter (· < p'), g p p' := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun x _ ↦ ⟨x.2, x.1⟩) (fun x hx ↦ ?_) (fun x₁ _ x₂ _ h ↦ ?_)
    (fun y hy ↦ ⟨⟨y.2, y.1⟩, ?_, rfl⟩) fun _ _ ↦ rfl
  · simp only [Finset.mem_sigma, Finset.mem_filter] at hx ⊢; exact ⟨hx.2.1, hx.1, hx.2.2⟩
  · rcases x₁ with ⟨a₁, b₁⟩; rcases x₂ with ⟨a₂, b₂⟩
    simp only [Sigma.mk.injEq, heq_eq_eq] at h; exact Sigma.ext h.2 (heq_of_eq h.1)
  · simp only [Finset.mem_sigma, Finset.mem_filter] at hy ⊢; exact ⟨hy.2.1, hy.1, hy.2.2⟩

private lemma double_sum_split_lt {P : Finset ℕ} {g : ℕ → ℕ → ℝ}
    (hsym : ∀ a b, g a b = g b a) :
    ∑ p ∈ P, ∑ p' ∈ P, g p p' =
      (∑ p ∈ P, g p p) + 2 * ∑ p ∈ P, ∑ p' ∈ P.filter (p < ·), g p p' := by
  have hrow : ∀ p ∈ P, ∑ p' ∈ P, g p p' =
      g p p + ∑ p' ∈ P.filter (p < ·), g p p' + ∑ p' ∈ P.filter (· < p), g p p' := by
    intro p hp
    rw [← Finset.sum_erase_add _ _ hp]
    have herase : P.erase p = P.filter (p < ·) ∪ P.filter (· < p) := by
      ext p'; by_cases hp' : p' ∈ P <;> simp [hp']; omega
    rw [herase, Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ Nat.lt_asymm h1 h2)]
    ring
  rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← sum_filter_lt_swap (fun a b ↦ g b a)]
  have hsym_sum : ∑ p ∈ P, ∑ p' ∈ P.filter (p < ·), g p' p =
      ∑ p ∈ P, ∑ p' ∈ P.filter (p < ·), g p p' :=
    Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun p' _ ↦ hsym p' p
  rw [hsym_sum]; ring

private noncomputable def shiftedPrimeUnion1D (p : ℕ) (δ r : ℝ) : Set ℝ :=
  ⋃ k ∈ Finset.Icc (1 : ℤ) ((p : ℤ) - 1), Metric.ball ((k : ℝ) / (p : ℝ) + δ) r

private lemma measurableSet_shiftedPrimeUnion1D (p : ℕ) (δ r : ℝ) :
    MeasurableSet (shiftedPrimeUnion1D p δ r) :=
  (Finset.Icc (1 : ℤ) ((p : ℤ) - 1)).measurableSet_biUnion fun _ _ ↦
    Metric.isOpen_ball.measurableSet

private lemma shiftedPrimeUnion1D_subset_Ioo {p : ℕ} (hp : 3 ≤ p) {δ r : ℝ}
    (hδ : |δ| < 1 / (2 * (p : ℝ))) (hr : r < 1 / (2 * (p : ℝ))) :
    shiftedPrimeUnion1D p δ r ⊆ Set.Ioo 0 1 := by
  intro x hx
  simp only [shiftedPrimeUnion1D, mem_iUnion, Finset.mem_Icc, Metric.mem_ball,
    Real.dist_eq] at hx
  obtain ⟨k, ⟨hk1, hkp⟩, hdist⟩ := hx
  have hpR : (0 : ℝ) < (p : ℝ) := by positivity
  have hk_lo : 1 / (p : ℝ) ≤ (k : ℝ) / (p : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hk1) hpR.le
  have hk_hi : (k : ℝ) / (p : ℝ) ≤ 1 - 1 / (p : ℝ) := by
    rw [show 1 - 1 / (p : ℝ) = ((p : ℝ) - 1) / (p : ℝ) by field_simp [hpR.ne']]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hkp) hpR.le
  have hhalf : 1 / (2 * (p : ℝ)) + 1 / (2 * (p : ℝ)) = 1 / (p : ℝ) := by ring
  have hδ_abs := abs_lt.mp hδ; have hx_abs := abs_lt.mp hdist
  exact ⟨by linarith, by linarith⟩

private lemma volumeReal_shiftedPrimeUnion1D {p : ℕ} (hp : 3 ≤ p) {δ r : ℝ}
    (hr0 : 0 < r) (hr : r < 1 / (2 * (p : ℝ))) :
    volume.real (shiftedPrimeUnion1D p δ r) = ((p : ℝ) - 1) * (2 * r) := by
  have hpR : (0 : ℝ) < (p : ℝ) := by positivity
  have hhalf : 2 * (1 / (2 * (p : ℝ))) = 1 / (p : ℝ) := by ring
  have hdisj : Set.PairwiseDisjoint (Finset.Icc (1 : ℤ) ((p : ℤ) - 1) : Set ℤ)
      (fun k : ℤ ↦ Metric.ball ((k : ℝ) / (p : ℝ) + δ) r) := by
    intro k₁ _ k₂ _ hne
    refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    rw [Metric.mem_ball, Real.dist_eq] at hx₁ hx₂
    have hdiff : |(k₁ : ℝ) / (p : ℝ) - (k₂ : ℝ) / (p : ℝ)| < 2 * r := by
      have h1 := abs_lt.mp hx₁; have h2 := abs_lt.mp hx₂
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    have hge1 : (1 : ℝ) ≤ |(k₁ : ℝ) - (k₂ : ℝ)| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne)
    have hge : 1 / (p : ℝ) ≤ |(k₁ : ℝ) / (p : ℝ) - (k₂ : ℝ) / (p : ℝ)| := by
      rw [← sub_div, abs_div, abs_of_pos hpR]
      exact div_le_div_of_nonneg_right hge1 hpR.le
    linarith
  have hfin : ∀ k ∈ Finset.Icc (1 : ℤ) ((p : ℤ) - 1),
      volume (Metric.ball ((k : ℝ) / (p : ℝ) + δ) r) ≠ ⊤ := fun _ _ ↦ by
    rw [Real.volume_ball]; exact ENNReal.ofReal_ne_top
  rw [shiftedPrimeUnion1D, measureReal_biUnion_finset hdisj
    (fun _ _ ↦ Metric.isOpen_ball.measurableSet) hfin]
  have hball : ∀ k : ℤ, volume.real (Metric.ball ((k : ℝ) / (p : ℝ) + δ) r) = 2 * r := fun _ ↦ by
    rw [measureReal_def, Real.volume_ball, ENNReal.toReal_ofReal (by positivity)]
  simp_rw [hball, Finset.sum_const, nsmul_eq_mul, Int.card_Icc]
  congr 1
  have hpz : 0 ≤ (p : ℤ) - 1 + 1 - 1 := by omega
  have hcard : (((((p : ℤ) - 1 + 1 - 1).toNat : ℕ) : ℤ) : ℝ) = (p : ℝ) - 1 := by
    rw [Int.toNat_of_nonneg hpz]; push_cast; ring
  simpa using hcard

private lemma card_cross_numerator_pairs_le {p p' : ℕ} (hp : 3 ≤ p) (hpp' : p < p')
    (hcop : Nat.Coprime p p') {r : ℝ} (hr0 : 0 < r) (γ : ℝ) :
    (((Finset.Icc (1 : ℤ) ((p : ℤ) - 1) ×ˢ Finset.Icc (1 : ℤ) ((p' : ℤ) - 1)).filter
        (fun x : ℤ × ℤ ↦ |((x.2 : ℝ) / (p' : ℝ) - (x.1 : ℝ) / (p : ℝ)) + γ| < r)).card : ℝ) ≤
      2 * (p : ℝ) * (p' : ℝ) * r + 1 := by
  let S := (Finset.Icc (1 : ℤ) ((p : ℤ) - 1) ×ˢ Finset.Icc (1 : ℤ) ((p' : ℤ) - 1)).filter
    (fun x : ℤ × ℤ ↦ |((x.2 : ℝ) / (p' : ℝ) - (x.1 : ℝ) / (p : ℝ)) + γ| < r)
  have hpR : (0 : ℝ) < (p : ℝ) := by positivity
  have hp'R : (0 : ℝ) < (p' : ℝ) := by exact_mod_cast (by omega : 0 < p')
  have hpp'R : 0 < (p : ℝ) * (p' : ℝ) := mul_pos hpR hp'R
  let B : ℝ := (p : ℝ) * (p' : ℝ) * r
  have hB : 0 < B := mul_pos hpp'R hr0
  let α : ℝ := (p : ℝ) * (p' : ℝ) * γ
  let z₀ : ℤ := ⌊-α - B⌋ + 1
  let M : ℕ := ⌊2 * B⌋₊
  let Target : Finset ℤ := Finset.Ico z₀ (z₀ + (M + 1 : ℤ))
  let f : ℤ × ℤ → ℤ := fun x ↦ (p : ℤ) * x.2 - (p' : ℤ) * x.1
  have hmaps : ∀ x ∈ S, f x ∈ Target := by
    intro x hx
    have hlt := (Finset.mem_filter.mp hx).2
    have hmul : |((f x : ℤ) : ℝ) + α| < B := by
      have heq : ((f x : ℤ) : ℝ) + α =
          (p : ℝ) * (p' : ℝ) * (((x.2 : ℝ) / (p' : ℝ) - (x.1 : ℝ) / (p : ℝ)) + γ) := by
        dsimp [f, α]; field_simp [hpR.ne', hp'R.ne']; push_cast; ring
      rw [heq, abs_mul, abs_of_pos hpp'R]
      exact mul_lt_mul_of_pos_left hlt hpp'R
    have habs := abs_lt.mp hmul
    rw [Finset.mem_Ico]
    constructor
    · by_contra hle; push Not at hle
      have hfl : ((f x : ℤ) : ℝ) ≤ (⌊-α - B⌋ : ℝ) := by exact_mod_cast Int.le_of_lt_add_one hle
      linarith [Int.floor_le (-α - B)]
    · have hz0_gt : -α - B < (z₀ : ℝ) := by dsimp [z₀]; push_cast; exact Int.lt_floor_add_one _
      have hdiff_lt : ((f x - z₀ : ℤ) : ℝ) < (M + 1 : ℝ) := by
        have hM_gt : 2 * B < (M : ℝ) + 1 := Nat.lt_floor_add_one (2 * B)
        push_cast; linarith
      have hdiff_z : f x - z₀ < (M + 1 : ℤ) := by exact_mod_cast hdiff_lt
      omega
  have hinj : Set.InjOn f (S : Set (ℤ × ℤ)) := by
    intro x₁ hx₁ x₂ hx₂ heq
    have hx₁_mem := (Finset.mem_product.mp (Finset.mem_filter.mp hx₁).1).1
    have hx₂_mem := (Finset.mem_product.mp (Finset.mem_filter.mp hx₂).1).1
    rw [Finset.mem_Icc] at hx₁_mem hx₂_mem
    have hrel : (p : ℤ) * (x₁.2 - x₂.2) = (p' : ℤ) * (x₁.1 - x₂.1) := by dsimp [f] at heq; linarith
    have hcopZ : IsCoprime (p : ℤ) (p' : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
    have hdvd : (p : ℤ) ∣ (x₁.1 - x₂.1) :=
      hcopZ.dvd_of_dvd_mul_right ⟨x₁.2 - x₂.2, by linarith⟩
    have hk_eq : x₁.1 = x₂.1 := by
      by_contra hne
      have hdvd_abs : (p : ℤ) ∣ |x₁.1 - x₂.1| := by
        rcases le_total 0 (x₁.1 - x₂.1) with hnn | hnp
        · rwa [abs_of_nonneg hnn]
        · rw [abs_of_nonpos hnp]; exact hdvd.neg_right
      have habs_ge : (p : ℤ) ≤ |x₁.1 - x₂.1| :=
        Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr hne)) hdvd_abs
      have habs_lt : |x₁.1 - x₂.1| < (p : ℤ) := abs_lt.mpr ⟨by omega, by omega⟩
      omega
    have hk'_eq : x₁.2 = x₂.2 := by
      rw [hk_eq, sub_self, mul_zero] at hrel
      exact sub_eq_zero.mp ((mul_eq_zero.mp hrel).resolve_left (by omega : (p : ℤ) ≠ 0))
    exact Prod.ext hk_eq hk'_eq
  have hcard_le : S.card ≤ Target.card := Finset.card_le_card_of_injOn f hmaps hinj
  have htarget_card : Target.card = M + 1 := by simp [Target]
  have hM_le : (M : ℝ) ≤ 2 * ((p : ℝ) * (p' : ℝ) * r) := Nat.floor_le (by positivity)
  calc (S.card : ℝ) ≤ (Target.card : ℝ) := by exact_mod_cast hcard_le
    _ = (M : ℝ) + 1 := by exact_mod_cast htarget_card
    _ ≤ 2 * (p : ℝ) * (p' : ℝ) * r + 1 := by linarith

private lemma volumeReal_shiftedPrimeUnion1D_inter_le {p p' : ℕ} (hp : 3 ≤ p) (hpp' : p < p')
    (hcop : Nat.Coprime p p') (δ δ' : ℝ) {r r' : ℝ} (hr0 : 0 < r) (hr'0 : 0 < r') :
    volume.real (shiftedPrimeUnion1D p δ r ∩ shiftedPrimeUnion1D p' δ' r') ≤
      (2 * r') * (2 * (p : ℝ) * (p' : ℝ) * r + 1) := by
  let S := Finset.Icc (1 : ℤ) ((p : ℤ) - 1) ×ˢ Finset.Icc (1 : ℤ) ((p' : ℤ) - 1)
  let A : ℤ × ℤ → Set ℝ := fun x ↦
    {t : ℝ | |((x.2 : ℝ) / (p' : ℝ) - (x.1 : ℝ) / (p : ℝ)) + (δ' - δ + t)| < r}
  have hA_meas : ∀ x, MeasurableSet (A x) := fun _ ↦
    (isOpen_Iio.preimage ((continuous_const.add (continuous_const.add
        continuous_id)).abs)).measurableSet
  have hinter : shiftedPrimeUnion1D p δ r ∩ shiftedPrimeUnion1D p' δ' r' =
      ⋃ x ∈ S, (Metric.ball ((x.1 : ℝ) / (p : ℝ) + δ) r ∩
        Metric.ball ((x.2 : ℝ) / (p' : ℝ) + δ') r') := by
    ext t
    simp only [shiftedPrimeUnion1D, mem_inter_iff, mem_iUnion, Finset.mem_product, S]
    exact ⟨fun ⟨⟨a, ha, h1⟩, ⟨b, hb, h2⟩⟩ ↦ ⟨(a, b), ⟨ha, hb⟩, h1, h2⟩,
      fun ⟨⟨a, b⟩, ⟨ha, hb⟩, h1, h2⟩ ↦ ⟨⟨a, ha, h1⟩, ⟨b, hb, h2⟩⟩⟩
  have htrans : ∀ x : ℤ × ℤ,
      volume (Metric.ball ((x.1 : ℝ) / (p : ℝ) + δ) r ∩
        Metric.ball ((x.2 : ℝ) / (p' : ℝ) + δ') r') =
      ∫⁻ t in Metric.ball (0 : ℝ) r', (A x).indicator (1 : ℝ → ℝ≥0∞) t := by
    intro x
    let c' : ℝ := (x.2 : ℝ) / (p' : ℝ) + δ'
    have hpre : (fun t : ℝ ↦ t + c') ⁻¹'
        (Metric.ball ((x.1 : ℝ) / (p : ℝ) + δ) r ∩ Metric.ball c' r') =
        A x ∩ Metric.ball (0 : ℝ) r' := by
      ext t
      simp only [Set.mem_preimage, Set.mem_inter_iff, Metric.mem_ball, Real.dist_eq, sub_zero,
        add_sub_cancel_right]
      refine and_congr_left fun _ ↦ ?_
      change |t + c' - ((x.1 : ℝ) / (p : ℝ) + δ)| < r ↔
        |((x.2 : ℝ) / (p' : ℝ) - (x.1 : ℝ) / (p : ℝ)) + (δ' - δ + t)| < r
      rw [show t + c' - ((x.1 : ℝ) / (p : ℝ) + δ) =
        ((x.2 : ℝ) / (p' : ℝ) - (x.1 : ℝ) / (p : ℝ)) + (δ' - δ + t) by dsimp [c']; ring]
    rw [lintegral_indicator_one (hA_meas x), Measure.restrict_apply (hA_meas x),
      ← hpre, measure_preimage_add_right]
  have hpt : ∀ t : ℝ, ∑ x ∈ S, (A x).indicator (1 : ℝ → ℝ≥0∞) t ≤
      ENNReal.ofReal (2 * (p : ℝ) * (p' : ℝ) * r + 1) := fun t ↦ by
    classical
    have hcard_eq : ∑ x ∈ S, (A x).indicator (1 : ℝ → ℝ≥0∞) t =
        ((S.filter (fun x ↦ |((x.2 : ℝ) / (p' : ℝ) - (x.1 : ℝ) / (p : ℝ)) + (δ' - δ + t)| <
          r)).card : ℝ≥0∞) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hxt : t ∈ A x
      · have hxt' : |((x.2 : ℝ) / (p' : ℝ) - (x.1 : ℝ) / (p : ℝ)) + (δ' - δ + t)| < r := hxt
        simp [Set.indicator_of_mem hxt, hxt']
      · have hxt' : ¬ |((x.2 : ℝ) / (p' : ℝ) - (x.1 : ℝ) / (p : ℝ)) + (δ' - δ + t)| < r := hxt
        simp [Set.indicator_of_notMem hxt, hxt']
    rw [hcard_eq, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (card_cross_numerator_pairs_le hp hpp' hcop hr0 (δ' - δ + t))
  have hsum_lint : ∑ x ∈ S, ∫⁻ t in Metric.ball (0 : ℝ) r', (A x).indicator (1 : ℝ → ℝ≥0∞) t =
      ∫⁻ t in Metric.ball (0 : ℝ) r', ∑ x ∈ S, (A x).indicator (1 : ℝ → ℝ≥0∞) t := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      have ha_meas : Measurable ((A a).indicator (1 : ℝ → ℝ≥0∞)) :=
        measurable_const.indicator (hA_meas a)
      symm
      rw [lintegral_add_left ha_meas, ← ih]
  have hvol_le : volume (shiftedPrimeUnion1D p δ r ∩ shiftedPrimeUnion1D p' δ' r') ≤
      ENNReal.ofReal ((2 * r') * (2 * (p : ℝ) * (p' : ℝ) * r + 1)) := by
    calc volume (shiftedPrimeUnion1D p δ r ∩ shiftedPrimeUnion1D p' δ' r')
        ≤ ∑ x ∈ S, volume (Metric.ball ((x.1 : ℝ) / (p : ℝ) + δ) r ∩
            Metric.ball ((x.2 : ℝ) / (p' : ℝ) + δ') r') := by
          rw [hinter]; exact measure_biUnion_finset_le S _
      _ = ∫⁻ t in Metric.ball (0 : ℝ) r', ∑ x ∈ S, (A x).indicator (1 : ℝ → ℝ≥0∞) t := by
          simp_rw [htrans]; exact hsum_lint
      _ ≤ ∫⁻ _t in Metric.ball (0 : ℝ) r', ENNReal.ofReal (2 * (p : ℝ) * (p' : ℝ) * r + 1) :=
          lintegral_mono hpt
      _ = ENNReal.ofReal ((2 * r') * (2 * (p : ℝ) * (p' : ℝ) * r + 1)) := by
          rw [setLIntegral_const, Real.volume_ball, mul_comm,
            ← ENNReal.ofReal_mul (by positivity)]
  rw [measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_le).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

private lemma sum_Ico_rpow_sub_one_le {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (p' : ℕ) :
    ∑ m ∈ Finset.Ico 1 p', (m : ℝ) ^ (β - 1) ≤ (p' : ℝ) ^ β / β := by
  have hstep : ∀ m : ℕ, 1 ≤ m →
      β * (m : ℝ) ^ (β - 1) ≤ (m : ℝ) ^ β - ((m - 1 : ℕ) : ℝ) ^ β := by
    intro m hm
    have hmR : (0 : ℝ) < (m : ℝ) := by positivity
    have hm1_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm, Nat.cast_one]
    have hamgm := Real.geom_mean_le_arith_mean2_weighted hβ0.le (by linarith : 0 ≤ 1 - β)
      (div_nonneg (by linarith) hmR.le : 0 ≤ ((m : ℝ) - 1) / (m : ℝ)) zero_le_one
      (by ring : β + (1 - β) = 1)
    rw [Real.one_rpow, mul_one, mul_one,
      show β * (((m : ℝ) - 1) / (m : ℝ)) + (1 - β) = 1 - β / (m : ℝ) by
        field_simp [hmR.ne']; ring,
      Real.div_rpow (by linarith) hmR.le] at hamgm
    have hmul := mul_le_mul_of_nonneg_right hamgm (Real.rpow_nonneg hmR.le β)
    rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hmR β).ne', sub_mul, one_mul,
      show (β / (m : ℝ)) * (m : ℝ) ^ β = β * (m : ℝ) ^ (β - 1) by
        rw [Real.rpow_sub hmR, Real.rpow_one]; field_simp [hmR.ne'], ← hm1_cast] at hmul
    linarith
  have htel : ∀ k : ℕ,
      ∑ m ∈ Finset.Ico 1 (k + 1), ((m : ℝ) ^ β - ((m - 1 : ℕ) : ℝ) ^ β) = (k : ℝ) ^ β := by
    intro k; induction k with
    | zero => simp [Real.zero_rpow hβ0.ne']
    | succ k ih => rw [Finset.sum_Ico_succ_top (by omega), ih]; simp
  rcases eq_or_ne p' 0 with rfl | hp'0
  · simp [Real.zero_rpow hβ0.ne']
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp'0
    rw [le_div_iff₀' hβ0, Finset.mul_sum]
    calc ∑ m ∈ Finset.Ico 1 (k + 1), β * (m : ℝ) ^ (β - 1)
        ≤ ∑ m ∈ Finset.Ico 1 (k + 1), ((m : ℝ) ^ β - ((m - 1 : ℕ) : ℝ) ^ β) :=
          Finset.sum_le_sum fun m hm ↦ hstep m (Finset.mem_Ico.mp hm).1
      _ = (k : ℝ) ^ β := htel k
      _ ≤ ((k + 1 : ℕ) : ℝ) ^ β :=
          Real.rpow_le_rpow (Nat.cast_nonneg k) (by exact_mod_cast Nat.le_succ k) hβ0.le

private lemma pair_inter_sub_main_le {n : ℕ} {b : Fin n → ℝ} (hb_sum : ∑ i : Fin n, b i = 1)
    {p p' : ℕ} (hp3 : 3 ≤ p) (hpp' : p < p') (hcop : Nat.Coprime p p')
    (γ : ℕ → Fin n → ℝ) :
    volume.real ((Set.univ.pi fun i : Fin n ↦
        shiftedPrimeUnion1D p (γ p i) ((p : ℝ) ^ (-(1 + b i)))) ∩
      (Set.univ.pi fun i : Fin n ↦
        shiftedPrimeUnion1D p' (γ p' i) ((p' : ℝ) ^ (-(1 + b i))))) -
      (4 : ℝ) ^ n / ((p : ℝ) * (p' : ℝ)) ≤
    ∑ s ∈ (Finset.univ : Finset (Fin n)).powerset.erase Finset.univ,
      (4 : ℝ) ^ s.card * (2 : ℝ) ^ (Finset.univ \ s).card *
        (p : ℝ) ^ ((∑ i ∈ Finset.univ \ s, b i) - 1) *
        (p' : ℝ) ^ (-(((Finset.univ \ s).card : ℝ) + 1)) := by
  classical
  have hpR : (0 : ℝ) < (p : ℝ) := by positivity
  have hp'R : (0 : ℝ) < (p' : ℝ) := by exact_mod_cast (by omega : 0 < p')
  rw [← Set.pi_inter_distrib, volumeReal_univ_pi]
  let u : Fin n → ℝ := fun i ↦ 4 * (p : ℝ) ^ (-b i) * (p' : ℝ) ^ (-b i)
  let v : Fin n → ℝ := fun i ↦ 2 * (p' : ℝ) ^ (-(1 + b i))
  have h1d : ∀ i : Fin n,
      volume.real (shiftedPrimeUnion1D p (γ p i) ((p : ℝ) ^ (-(1 + b i))) ∩
        shiftedPrimeUnion1D p' (γ p' i) ((p' : ℝ) ^ (-(1 + b i)))) ≤ u i + v i := fun i ↦ by
    refine (volumeReal_shiftedPrimeUnion1D_inter_le hp3 hpp' hcop (γ p i) (γ p' i)
      (Real.rpow_pos_of_pos hpR _) (Real.rpow_pos_of_pos hp'R _)).trans_eq ?_
    have hp_prod : (p : ℝ) * (p : ℝ) ^ (-(1 + b i)) = (p : ℝ) ^ (-b i) := by
      rw [show -(1 + b i) = -b i - 1 by ring, Real.rpow_sub hpR, Real.rpow_one,
        mul_div_cancel₀ _ hpR.ne']
    have hp'_prod : (p' : ℝ) * (p' : ℝ) ^ (-(1 + b i)) = (p' : ℝ) ^ (-b i) := by
      rw [show -(1 + b i) = -b i - 1 by ring, Real.rpow_sub hp'R, Real.rpow_one,
        mul_div_cancel₀ _ hp'R.ne']
    calc (2 * (p' : ℝ) ^ (-(1 + b i))) * (2 * (p : ℝ) * (p' : ℝ) * (p : ℝ) ^ (-(1 + b i)) + 1)
        = 4 * ((p : ℝ) * (p : ℝ) ^ (-(1 + b i))) * ((p' : ℝ) * (p' : ℝ) ^ (-(1 + b i))) +
            2 * (p' : ℝ) ^ (-(1 + b i)) := by ring
      _ = u i + v i := by rw [hp_prod, hp'_prod]
  have hprod_le : (∏ i : Fin n,
        volume.real (shiftedPrimeUnion1D p (γ p i) ((p : ℝ) ^ (-(1 + b i))) ∩
          shiftedPrimeUnion1D p' (γ p' i) ((p' : ℝ) ^ (-(1 + b i))))) ≤
      ∏ i ∈ (Finset.univ : Finset (Fin n)), (u i + v i) := by
    gcongr with i; exact h1d i
  rw [Finset.prod_add u v Finset.univ,
    ← Finset.add_sum_erase _ _ (Finset.mem_powerset.mpr (Finset.subset_univ Finset.univ))]
    at hprod_le
  have huniv_term : (∏ i ∈ (Finset.univ : Finset (Fin n)), u i) *
        (∏ i ∈ (Finset.univ : Finset (Fin n)) \ Finset.univ, v i) =
      (4 : ℝ) ^ n / ((p : ℝ) * (p' : ℝ)) := by
    have hempty : (Finset.univ : Finset (Fin n)) \ Finset.univ = ∅ := by simp
    rw [hempty, Finset.prod_empty, mul_one]
    dsimp only [u]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, rpow_sum_finset _ hpR, rpow_sum_finset _ hp'R,
      Finset.sum_neg_distrib, hb_sum, Real.rpow_neg_one, Real.rpow_neg_one]
    ring
  have hrem_eq : ∀ s ∈ (Finset.univ : Finset (Fin n)).powerset.erase Finset.univ,
      (∏ i ∈ s, u i) * (∏ i ∈ Finset.univ \ s, v i) =
        (4 : ℝ) ^ s.card * (2 : ℝ) ^ (Finset.univ \ s).card *
          (p : ℝ) ^ ((∑ i ∈ Finset.univ \ s, b i) - 1) *
          (p' : ℝ) ^ (-(((Finset.univ \ s).card : ℝ) + 1)) := by
    intro s _
    let βs := ∑ i ∈ Finset.univ \ s, b i
    let ks := (Finset.univ \ s).card
    have hpart : (∑ i ∈ s, b i) + βs = 1 := by
      dsimp [βs]; rw [add_comm, Finset.sum_sdiff (Finset.subset_univ s), hb_sum]
    have hu_prod : ∏ i ∈ s, u i = (4 : ℝ) ^ s.card * (p : ℝ) ^ (βs - 1) * (p' : ℝ) ^ (βs - 1) := by
      dsimp only [u]
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
        rpow_sum_finset _ hpR, rpow_sum_finset _ hp'R, Finset.sum_neg_distrib,
        show -(∑ i ∈ s, b i) = βs - 1 by linarith]
    have hv_prod : ∏ i ∈ Finset.univ \ s, v i = (2 : ℝ) ^ ks * (p' : ℝ) ^ (-(ks : ℝ) - βs) := by
      dsimp only [v, ks, βs]
      rw [Finset.prod_mul_distrib, Finset.prod_const, rpow_sum_finset _ hp'R]
      congr 2
      simp only [neg_add_rev, Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_const,
        nsmul_eq_mul]
      ring
    rw [hu_prod, hv_prod]
    calc (4 : ℝ) ^ s.card * (p : ℝ) ^ (βs - 1) * (p' : ℝ) ^ (βs - 1) *
          ((2 : ℝ) ^ ks * (p' : ℝ) ^ (-(ks : ℝ) - βs))
        = (4 : ℝ) ^ s.card * (2 : ℝ) ^ ks * (p : ℝ) ^ (βs - 1) *
            ((p' : ℝ) ^ (βs - 1) * (p' : ℝ) ^ (-(ks : ℝ) - βs)) := by ring
      _ = (4 : ℝ) ^ s.card * (2 : ℝ) ^ ks * (p : ℝ) ^ (βs - 1) *
            (p' : ℝ) ^ (-((ks : ℝ) + 1)) := by rw [← Real.rpow_add hp'R]; congr 2; ring
  rw [huniv_term, Finset.sum_congr rfl hrem_eq] at hprod_le
  linarith

private lemma exists_offDiag_error_bound_shiftedWeighted {n : ℕ} (hn : 2 ≤ n) {b : Fin n → ℝ}
    (hb_pos : ∀ i, 0 < b i) (hb_sum : ∑ i : Fin n, b i = 1) :
    ∃ K_b : ℝ, 0 ≤ K_b ∧
      ∀ (P : Finset ℕ), (∀ p ∈ P, 3 ≤ p ∧ p.Prime) → ∀ γ : ℕ → Fin n → ℝ,
        ∑ p ∈ P, ∑ p' ∈ P.filter (p < ·),
          (volume.real ((Set.univ.pi fun i : Fin n ↦
              shiftedPrimeUnion1D p (γ p i) ((p : ℝ) ^ (-(1 + b i)))) ∩
            (Set.univ.pi fun i : Fin n ↦
              shiftedPrimeUnion1D p' (γ p' i) ((p' : ℝ) ^ (-(1 + b i))))) -
            (4 : ℝ) ^ n / ((p : ℝ) * (p' : ℝ))) ≤ K_b := by
  classical
  let Rem : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powerset.erase Finset.univ
  let β_of : Finset (Fin n) → ℝ := fun s ↦ ∑ i ∈ Finset.univ \ s, b i
  let k_of : Finset (Fin n) → ℕ := fun s ↦ (Finset.univ \ s).card
  let exp_of : Finset (Fin n) → ℝ := fun s ↦ β_of s - ((k_of s : ℝ) + 1)
  have hs_props : ∀ s ∈ Rem, 0 < β_of s ∧ β_of s ≤ 1 ∧ 1 < -exp_of s := by
    intro s hs
    have hs_ne : s ≠ Finset.univ := (Finset.mem_erase.mp hs).1
    have hT_ne : (Finset.univ \ s).Nonempty := by
      rw [Finset.sdiff_nonempty]
      exact fun hsub ↦ hs_ne (Finset.Subset.antisymm (Finset.subset_univ s) hsub)
    have ⟨i₀, hi₀⟩ := hT_ne
    have hpart : (∑ i ∈ s, b i) + β_of s = 1 := by
      dsimp [β_of]; rw [add_comm, Finset.sum_sdiff (Finset.subset_univ s), hb_sum]
    refine ⟨lt_of_lt_of_le (hb_pos i₀) (Finset.single_le_sum (fun j _ ↦ (hb_pos j).le) hi₀),
      by linarith [Finset.sum_nonneg (s := s) fun j _ ↦ (hb_pos j).le], ?_⟩
    dsimp [exp_of]
    rcases s.eq_empty_or_nonempty with rfl | ⟨j₀, hj₀⟩
    · simp at hpart
      have hk_eq : k_of ∅ = n := by simp [k_of]
      have hnR : (2 : ℝ) ≤ (k_of ∅ : ℝ) := by rw [hk_eq]; exact_mod_cast hn
      linarith
    · have hk_ge1 : (1 : ℝ) ≤ (k_of s : ℝ) := by exact_mod_cast Finset.card_pos.mpr hT_ne
      linarith [hb_pos j₀, Finset.single_le_sum (fun j _ ↦ (hb_pos j).le) hj₀]
  have hsum_exp : ∀ s ∈ Rem, Summable (fun m : ℕ ↦ (m : ℝ) ^ exp_of s) := fun s hs ↦
    (Real.summable_nat_rpow_inv.mpr (hs_props s hs).2.2).congr fun m ↦ by
      rw [← Real.rpow_neg (Nat.cast_nonneg m), neg_neg]
  let termBound : Finset (Fin n) → ℝ := fun s ↦
    ((4 : ℝ) ^ s.card * (2 : ℝ) ^ k_of s / β_of s) * ∑' m : ℕ, (m : ℝ) ^ exp_of s
  refine ⟨∑ s ∈ Rem, termBound s, Finset.sum_nonneg fun s hs ↦ ?_, fun P hP γ ↦ ?_⟩
  · have hβ0 := (hs_props s hs).1
    exact mul_nonneg (by positivity) (tsum_nonneg fun m ↦ Real.rpow_nonneg (Nat.cast_nonneg m) _)
  · calc ∑ p ∈ P, ∑ p' ∈ P.filter (p < ·),
          (volume.real ((Set.univ.pi fun i : Fin n ↦
              shiftedPrimeUnion1D p (γ p i) ((p : ℝ) ^ (-(1 + b i)))) ∩
            (Set.univ.pi fun i : Fin n ↦
              shiftedPrimeUnion1D p' (γ p' i) ((p' : ℝ) ^ (-(1 + b i))))) -
            (4 : ℝ) ^ n / ((p : ℝ) * (p' : ℝ)))
        ≤ ∑ p ∈ P, ∑ p' ∈ P.filter (p < ·),
            ∑ s ∈ Rem, (4 : ℝ) ^ s.card * (2 : ℝ) ^ k_of s *
              (p : ℝ) ^ (β_of s - 1) * (p' : ℝ) ^ (-((k_of s : ℝ) + 1)) :=
          Finset.sum_le_sum fun p hp ↦ Finset.sum_le_sum fun p' hp' ↦ by
            have hpp' : p < p' := (Finset.mem_filter.mp hp').2
            exact pair_inter_sub_main_le hb_sum (hP p hp).1 hpp'
              ((Nat.coprime_primes (hP p hp).2 (hP p' (Finset.mem_filter.mp hp').1).2).mpr hpp'.ne)
              γ
      _ = ∑ s ∈ Rem, (4 : ℝ) ^ s.card * (2 : ℝ) ^ k_of s *
            ∑ p' ∈ P, (p' : ℝ) ^ (-((k_of s : ℝ) + 1)) *
              ∑ p ∈ P.filter (· < p'), (p : ℝ) ^ (β_of s - 1) := by
          trans ∑ p ∈ P, ∑ s ∈ Rem, ∑ p' ∈ P.filter (p < ·),
              (4 : ℝ) ^ s.card * (2 : ℝ) ^ k_of s *
                (p : ℝ) ^ (β_of s - 1) * (p' : ℝ) ^ (-((k_of s : ℝ) + 1))
          · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [sum_filter_lt_swap (P := P), Finset.mul_sum]
          refine Finset.sum_congr rfl fun p' _ ↦ ?_
          simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ∑ s ∈ Rem, termBound s := by
          refine Finset.sum_le_sum fun s hs ↦ ?_
          obtain ⟨hβ0, hβ1, _⟩ := hs_props s hs
          have hinner : ∀ p' ∈ P,
              (p' : ℝ) ^ (-((k_of s : ℝ) + 1)) *
                ∑ p ∈ P.filter (· < p'), (p : ℝ) ^ (β_of s - 1) ≤
              (1 / β_of s) * (p' : ℝ) ^ exp_of s := fun p' hp' ↦ by
            have hp'_pos : (0 : ℝ) < (p' : ℝ) := by
              exact_mod_cast (by linarith [(hP p' hp').1] : 0 < p')
            have hsub_ico : P.filter (· < p') ⊆ Finset.Ico 1 p' := fun p hp_mem ↦ by
              rw [Finset.mem_filter] at hp_mem
              exact Finset.mem_Ico.mpr ⟨by linarith [(hP p hp_mem.1).1], hp_mem.2⟩
            have hsum_p := (Finset.sum_le_sum_of_subset_of_nonneg hsub_ico fun m _ _ ↦
              Real.rpow_nonneg (Nat.cast_nonneg m) _).trans (sum_Ico_rpow_sub_one_le hβ0 hβ1 p')
            calc (p' : ℝ) ^ (-((k_of s : ℝ) + 1)) *
                  ∑ p ∈ P.filter (· < p'), (p : ℝ) ^ (β_of s - 1)
                ≤ (p' : ℝ) ^ (-((k_of s : ℝ) + 1)) * ((p' : ℝ) ^ β_of s / β_of s) :=
                  mul_le_mul_of_nonneg_left hsum_p (Real.rpow_nonneg hp'_pos.le _)
              _ = (1 / β_of s) * ((p' : ℝ) ^ β_of s * (p' : ℝ) ^ (-((k_of s : ℝ) + 1))) := by ring
              _ = (1 / β_of s) * (p' : ℝ) ^ exp_of s := by
                  rw [← Real.rpow_add hp'_pos]; dsimp [exp_of]; ring_nf
          have hsum_P := (Finset.sum_le_sum hinner).trans <| (Finset.mul_sum ..).symm.le.trans <|
            mul_le_mul_of_nonneg_left
              ((hsum_exp s hs).sum_le_tsum P fun m _ ↦ Real.rpow_nonneg (Nat.cast_nonneg m) _)
              (by positivity)
          exact (mul_le_mul_of_nonneg_left hsum_P (by positivity)).trans_eq
            (by dsimp [termBound]; ring)

/-- **Shifted weighted rational full-measure theorem (difference form, interior numerators)**: for
`2 ≤ n`, positive weights `b : Fin n → ℝ` with `∑ i, b i = 1`, and any deterministic shift sequence
`γ : ℕ → Fin n → ℝ` eventually bounded coordinatewise by `1 / (2 * q)`, the complement in `[0, 1]^n`
of `MeasureTheory.shiftedInteriorWeightedRectLimsup b γ` has Lebesgue measure `0`. -/
theorem volume_Icc_diff_shiftedInteriorWeightedRectLimsup_eq_zero {n : ℕ} (hn : 2 ≤ n)
    {b : Fin n → ℝ} (hb_pos : ∀ i, 0 < b i) (hb_sum : ∑ i : Fin n, b i = 1)
    {γ : ℕ → Fin n → ℝ} (hγ : ∀ᶠ q : ℕ in Filter.atTop, ∀ i, |γ q i| < 1 / (2 * (q : ℝ))) :
    volume (Set.Icc (0 : Fin n → ℝ) 1 \ shiftedInteriorWeightedRectLimsup b γ) = 0 := by
  have hrad_ev : ∀ᶠ q : ℕ in Filter.atTop, ∀ i : Fin n,
      (q : ℝ) ^ (-(1 + b i)) < 1 / (2 * (q : ℝ)) := by
    rw [Filter.eventually_all]; intro i
    have ht : Tendsto (fun q : ℕ ↦ (q : ℝ) ^ (-b i)) Filter.atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (hb_pos i)).comp tendsto_natCast_atTop_atTop
    filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      Filter.eventually_ge_atTop 1] with q hq hq1
    have hqR : (0 : ℝ) < (q : ℝ) := by positivity
    rw [show -(1 + b i) = -b i - 1 by ring, Real.rpow_sub hqR, Real.rpow_one]
    exact (div_lt_div_of_pos_right hq hqR).trans_eq (by ring)
  obtain ⟨Q₁, hQ₁⟩ := Filter.eventually_atTop.mp (hγ.and hrad_ev)
  let N₀ : ℕ := max 3 Q₁
  obtain ⟨K_b, hKb_nn, hKb⟩ := exists_offDiag_error_bound_shiftedWeighted hn hb_pos hb_sum
  let E : ℕ → Set (Fin n → ℝ) := fun p ↦
    if N₀ ≤ p ∧ p.Prime then
      Set.univ.pi fun i : Fin n ↦ shiftedPrimeUnion1D p (γ p i) ((p : ℝ) ^ (-(1 + b i)))
    else ∅
  have hE_meas : ∀ p : ℕ, MeasurableSet (E p) := fun p ↦ by
    dsimp only [E]; split_ifs
    · exact MeasurableSet.univ_pi fun _ ↦ measurableSet_shiftedPrimeUnion1D _ _ _
    · exact MeasurableSet.empty
  have hE_sub : ∀ p : ℕ, E p ⊆ Set.Icc (0 : Fin n → ℝ) 1 := fun p x hx ↦ by
    dsimp only [E] at hx; split_ifs at hx with hp
    · have hp3 : 3 ≤ p := (le_max_left 3 Q₁).trans hp.1
      have hpQ : Q₁ ≤ p := (le_max_right 3 Q₁).trans hp.1
      exact ⟨fun i ↦ (shiftedPrimeUnion1D_subset_Ioo hp3 ((hQ₁ p hpQ).1 i)
          ((hQ₁ p hpQ).2 i) (hx i trivial)).1.le,
        fun i ↦ (shiftedPrimeUnion1D_subset_Ioo hp3 ((hQ₁ p hpQ).1 i)
          ((hQ₁ p hpQ).2 i) (hx i trivial)).2.le⟩
    · cases hx
  let μ : Measure (Fin n → ℝ) := (volume : Measure (Fin n → ℝ)).restrict (Set.Icc 0 1)
  have hμ_prob : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ, volume_unitCube_eq_one]⟩
  have hμ_real_eq : ∀ s : Set (Fin n → ℝ), s ⊆ Set.Icc 0 1 → μ.real s = volume.real s :=
    fun s hs ↦ by
      rw [measureReal_def, Measure.restrict_apply' measurableSet_Icc,
        Set.inter_eq_self_of_subset_left hs, ← measureReal_def]
  let U : ℕ → Set (Fin n → ℝ) := fun N ↦ ⋃ p ≥ N, E p
  have hU_meas : ∀ N, MeasurableSet (U N) := fun N ↦
    MeasurableSet.iUnion fun p ↦ MeasurableSet.iUnion fun _ ↦ hE_meas p
  have hU_sub : ∀ N, U N ⊆ Set.Icc 0 1 := fun N ↦ iUnion₂_subset fun p _ ↦ hE_sub p
  have hU_ge : ∀ N ≥ N₀, (1 - 1 / (N : ℝ)) ^ (2 * n) ≤ volume.real (U N) := by
    intro N hN
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let cN : ℝ := (1 - 1 / (N : ℝ)) ^ (2 * n)
    have hN3 : 3 ≤ N := (le_max_left 3 Q₁).trans hN
    have hNR_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have h1_sub_pos : 0 < 1 - 1 / (N : ℝ) := by
      have : 1 / (N : ℝ) < 1 := by rw [div_lt_one hNR_pos]; exact_mod_cast (by omega : 1 < N)
      linarith
    have hcN_pos : 0 < cN := pow_pos h1_sub_pos _
    have hcN_le1 : cN ≤ 1 := pow_le_one₀ h1_sub_pos.le
      (by linarith [div_nonneg (zero_le_one (α := ℝ)) hNR_pos.le])
    let S_of : ℕ → ℝ := fun M ↦
      ∑ p ∈ (Nat.primesLE M).filter (· ∉ Finset.range N), (p : ℝ)⁻¹
    let thresh : ℝ := max 1 ((2 ^ n + 2 * K_b + 1) / ((4 : ℝ) ^ n * (ε / 2)))
    obtain ⟨M, hM⟩ :=
      ((Nat.tendsto_sum_primesLE_filter_notMem_inv_atTop (Finset.range N)).eventually_ge_atTop
        thresh).exists
    let P : Finset ℕ := (Nat.primesLE M).filter (· ∉ Finset.range N)
    have hS_ge1 : 1 ≤ S_of M := (le_max_left _ _).trans hM
    have hS_pos : 0 < S_of M := lt_of_lt_of_le zero_lt_one hS_ge1
    have hP_info : ∀ p ∈ P, N ≤ p ∧ 3 ≤ p ∧ p.Prime := fun p hp ↦ by
      rw [Finset.mem_filter, Finset.mem_range, not_lt] at hp
      exact ⟨hp.2, hN3.trans hp.2, Nat.prime_of_mem_primesLE hp.1⟩
    have hE_vol : ∀ p ∈ P, μ.real (E p) =
        (1 - 1 / (p : ℝ)) ^ n * ((2 : ℝ) ^ n / (p : ℝ)) := by
      intro p hp
      obtain ⟨hpN, hp3, hp_pr⟩ := hP_info p hp
      have hpN₀ : N₀ ≤ p := hN.trans hpN
      have hpQ₁ : Q₁ ≤ p := (le_max_right 3 Q₁).trans hpN₀
      have hpR : (0 : ℝ) < (p : ℝ) := by positivity
      rw [hμ_real_eq _ (hE_sub p)]
      dsimp only [E]; simp only [hpN₀, hp_pr, and_self, ↓reduceIte]; rw [volumeReal_univ_pi]
      have hcoord : ∀ i : Fin n,
          volume.real (shiftedPrimeUnion1D p (γ p i) ((p : ℝ) ^ (-(1 + b i)))) =
            (1 - 1 / (p : ℝ)) * 2 * (p : ℝ) ^ (-b i) := fun i ↦ by
        rw [volumeReal_shiftedPrimeUnion1D hp3 (Real.rpow_pos_of_pos hpR _) ((hQ₁ p hpQ₁).2 i)]
        have hp_prod : (p : ℝ) * (p : ℝ) ^ (-(1 + b i)) = (p : ℝ) ^ (-b i) := by
          rw [show -(1 + b i) = -b i - 1 by ring, Real.rpow_sub hpR, Real.rpow_one,
            mul_div_cancel₀ _ hpR.ne']
        calc ((p : ℝ) - 1) * (2 * (p : ℝ) ^ (-(1 + b i)))
            = ((p : ℝ) - 1) / (p : ℝ) * 2 * ((p : ℝ) * (p : ℝ) ^ (-(1 + b i))) := by
                field_simp [hpR.ne']
          _ = (1 - 1 / (p : ℝ)) * 2 * (p : ℝ) ^ (-b i) := by
                rw [hp_prod, sub_div, div_self hpR.ne']
      simp_rw [hcoord]
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, rpow_sum_finset _ hpR, Finset.sum_neg_distrib, hb_sum,
        Real.rpow_neg_one]
      ring
    have hsum1_lb : (1 - 1 / (N : ℝ)) ^ n * (2 : ℝ) ^ n * S_of M ≤ ∑ p ∈ P, μ.real (E p) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun p hp ↦ ?_
      rw [hE_vol p hp]; obtain ⟨hpN, _, _⟩ := hP_info p hp
      have hpR : (0 : ℝ) < (p : ℝ) := by positivity
      have h1_le : 1 - 1 / (N : ℝ) ≤ 1 - 1 / (p : ℝ) := by
        linarith [one_div_le_one_div_of_le hNR_pos (by exact_mod_cast hpN : (N : ℝ) ≤ (p : ℝ))]
      exact (by ring : (1 - 1 / (N : ℝ)) ^ n * (2 : ℝ) ^ n * (p : ℝ)⁻¹ =
        (1 - 1 / (N : ℝ)) ^ n * ((2 : ℝ) ^ n / (p : ℝ))).le.trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h1_sub_pos.le h1_le n) (by positivity))
    have hsum1_pos : 0 < ∑ p ∈ P, μ.real (E p) := lt_of_lt_of_le (by positivity) hsum1_lb
    have hsum1_ub : ∑ p ∈ P, μ.real (E p) ≤ (2 : ℝ) ^ n * S_of M := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun p hp ↦ ?_
      rw [hE_vol p hp]; obtain ⟨_, hp3, _⟩ := hP_info p hp
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
      have hpR : (0 : ℝ) < (p : ℝ) := by linarith
      have hp_inv_le1 : 1 / (p : ℝ) ≤ 1 := div_le_one_of_le₀ hp1 hpR.le
      have h1_le1 : (1 - 1 / (p : ℝ)) ^ n ≤ 1 :=
        pow_le_one₀ (by linarith) (by linarith [div_nonneg zero_le_one hpR.le])
      exact (mul_le_mul_of_nonneg_right h1_le1 (by positivity)).trans_eq (by ring)
    have hsum2_ub : ∑ p ∈ P, ∑ p' ∈ P, μ.real (E p ∩ E p') ≤
        (2 : ℝ) ^ n * S_of M + (4 : ℝ) ^ n * S_of M ^ 2 + 2 * K_b := by
      have hsplit := double_sum_split_lt (P := P) (g := fun p p' ↦ μ.real (E p ∩ E p'))
        fun a b ↦ by rw [Set.inter_comm]
      simp_rw [Set.inter_self] at hsplit
      have hE_inter : ∀ p ∈ P, ∀ p' ∈ P.filter (p < ·),
          μ.real (E p ∩ E p') =
            volume.real ((Set.univ.pi fun i : Fin n ↦
                shiftedPrimeUnion1D p (γ p i) ((p : ℝ) ^ (-(1 + b i)))) ∩
              (Set.univ.pi fun i : Fin n ↦
                shiftedPrimeUnion1D p' (γ p' i) ((p' : ℝ) ^ (-(1 + b i))))) := by
        intro p hp p' hp'
        have hpN₀ : N₀ ≤ p := hN.trans (hP_info p hp).1
        have hp'N₀ : N₀ ≤ p' := hN.trans (hP_info p' (Finset.mem_filter.mp hp').1).1
        rw [hμ_real_eq _ (Set.inter_subset_left.trans (hE_sub p))]
        dsimp only [E]
        simp only [hpN₀, (hP_info p hp).2.2, hp'N₀,
          (hP_info p' (Finset.mem_filter.mp hp').1).2.2, and_self, ↓reduceIte]
      have hrew : ∑ p ∈ P, ∑ p' ∈ P.filter (p < ·), μ.real (E p ∩ E p') -
          ∑ p ∈ P, ∑ p' ∈ P.filter (p < ·), (4 : ℝ) ^ n / ((p : ℝ) * (p' : ℝ)) ≤ K_b := by
        rw [← Finset.sum_sub_distrib]
        refine (Finset.sum_congr rfl fun p hp ↦ ?_).le.trans
          (hKb P (fun p hp ↦ ⟨(hP_info p hp).2.1, (hP_info p hp).2.2⟩) γ)
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun p' hp' ↦ by rw [hE_inter p hp p' hp']
      have hsq : (4 : ℝ) ^ n * S_of M ^ 2 =
          ∑ p ∈ P, ∑ p' ∈ P, (4 : ℝ) ^ n / ((p : ℝ) * (p' : ℝ)) := by
        dsimp [S_of]; rw [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hsp := double_sum_split_lt (P := P)
        (g := fun p p' : ℕ ↦ (4 : ℝ) ^ n / ((p : ℝ) * (p' : ℝ))) fun a b ↦ by rw [mul_comm (a : ℝ)]
      have hdiag_nn : 0 ≤ ∑ p ∈ P, (4 : ℝ) ^ n / ((p : ℝ) * (p : ℝ)) :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      linarith
    have hce := ProbabilityTheory.div_le_measureReal_biUnion_of_sum_pos μ P E
      (fun p _ ↦ hE_meas p) hsum1_pos
    have hmono_U : μ.real (⋃ p ∈ P, E p) ≤ volume.real (U N) := by
      rw [← hμ_real_eq _ (hU_sub N)]
      exact measureReal_mono
        (iUnion₂_subset fun p hp ↦ subset_iUnion₂_of_subset p (hP_info p hp).1 Subset.rfl)
        (measure_ne_top μ _)
    have hden_pos : 0 < (2 : ℝ) ^ n * S_of M + (4 : ℝ) ^ n * S_of M ^ 2 + 2 * K_b := by positivity
    have hnum_sq : cN * (4 : ℝ) ^ n * S_of M ^ 2 ≤ (∑ p ∈ P, μ.real (E p)) ^ 2 := by
      refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hsum1_lb 2)
      dsimp [cN]
      have h42 : (4 : ℝ) ^ n = ((2 : ℝ) ^ n) ^ 2 := by
        rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num
      rw [h42, mul_pow, mul_pow, ← pow_mul]; exact le_of_eq (by ring)
    have hratio : cN - ε ≤
        (cN * (4 : ℝ) ^ n * S_of M ^ 2) /
          ((2 : ℝ) ^ n * S_of M + (4 : ℝ) ^ n * S_of M ^ 2 + 2 * K_b) := by
      rw [le_div_iff₀ hden_pos]
      have hmul_th : 2 ^ n + 2 * K_b + 1 ≤ S_of M * ((4 : ℝ) ^ n * (ε / 2)) :=
        (div_le_iff₀ (by positivity)).mp ((le_max_right _ _).trans hM)
      have herr_lt : (2 : ℝ) ^ n * S_of M + 2 * K_b ≤ (ε / 2) * (4 : ℝ) ^ n * S_of M ^ 2 := by
        have hKb_S : 2 * K_b ≤ 2 * K_b * S_of M :=
          le_mul_of_one_le_right (by positivity) hS_ge1
        have h1 : (2 : ℝ) ^ n * S_of M + 2 * K_b ≤ (2 ^ n + 2 * K_b + 1) * S_of M := by
          have hexp : (2 ^ n + 2 * K_b + 1) * S_of M =
              (2 : ℝ) ^ n * S_of M + 2 * K_b * S_of M + S_of M := by ring
          linarith
        have h2 := mul_le_mul_of_nonneg_right hmul_th hS_pos.le
        linarith [show (S_of M * ((4 : ℝ) ^ n * (ε / 2))) * S_of M =
          (ε / 2) * (4 : ℝ) ^ n * S_of M ^ 2 by ring]
      have hcN_err : cN * ((2 : ℝ) ^ n * S_of M + 2 * K_b) ≤
          (ε / 2) * (4 : ℝ) ^ n * S_of M ^ 2 :=
        (mul_le_mul_of_nonneg_left herr_lt hcN_pos.le).trans
          (mul_le_of_le_one_left (by positivity) hcN_le1)
      have hexp_lhs : (cN - ε) * ((2 : ℝ) ^ n * S_of M + (4 : ℝ) ^ n * S_of M ^ 2 + 2 * K_b) =
          cN * (4 : ℝ) ^ n * S_of M ^ 2 + cN * ((2 : ℝ) ^ n * S_of M + 2 * K_b) -
            ε * ((4 : ℝ) ^ n * S_of M ^ 2) - ε * ((2 : ℝ) ^ n * S_of M + 2 * K_b) := by ring
      have hε_rest : 0 ≤ ε * ((2 : ℝ) ^ n * S_of M + 2 * K_b) := by positivity
      have hε_main : 0 ≤ (ε / 2) * ((4 : ℝ) ^ n * S_of M ^ 2) := by positivity
      linarith
    have hfrac_le : (cN * (4 : ℝ) ^ n * S_of M ^ 2) /
          ((2 : ℝ) ^ n * S_of M + (4 : ℝ) ^ n * S_of M ^ 2 + 2 * K_b) ≤
        (∑ p ∈ P, μ.real (E p)) ^ 2 / ∑ p ∈ P, ∑ p' ∈ P, μ.real (E p ∩ E p') := by
      have hsum2_pos : 0 < ∑ p ∈ P, ∑ p' ∈ P, μ.real (E p ∩ E p') := by
        refine hsum1_pos.trans_le (Finset.sum_le_sum fun p hp ↦ ?_)
        have hs := Finset.single_le_sum (f := fun p' ↦ μ.real (E p ∩ E p'))
          (fun _ _ ↦ measureReal_nonneg) hp
        rwa [Set.inter_self] at hs
      exact (div_le_div_of_nonneg_left (by positivity) hsum2_pos hsum2_ub).trans
        (div_le_div_of_nonneg_right hnum_sq hsum2_pos.le)
    linarith [hratio.trans (hfrac_le.trans (hce.trans hmono_U))]
  have hU_eq_one : ∀ N ≥ N₀, volume (U N) = 1 := by
    intro N hN
    have hle1 : volume (U N) ≤ 1 :=
      (measure_mono (hU_sub N)).trans_eq (volume_unitCube_eq_one n)
    have hfinU : volume (U N) ≠ ⊤ := (lt_of_le_of_lt hle1 ENNReal.one_lt_top).ne
    have htend1 : Tendsto (fun m : ℕ ↦ (1 - 1 / ((N + m : ℕ) : ℝ)) ^ (2 * n))
        Filter.atTop (𝓝 1) := by
      have ht_add : Tendsto (fun m : ℕ ↦ ((N + m : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
        simpa only [Nat.cast_add] using
          tendsto_atTop_add_const_left Filter.atTop (N : ℝ) tendsto_natCast_atTop_atTop
      have hinv : Tendsto (fun m : ℕ ↦ 1 / ((N + m : ℕ) : ℝ)) Filter.atTop (𝓝 0) := by
        simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp ht_add
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).pow (2 * n)
    have hreal_ge1 : 1 ≤ volume.real (U N) := by
      refine le_of_tendsto htend1 (Eventually.of_forall fun m ↦ ?_)
      exact (hU_ge (N + m) (hN.trans (Nat.le_add_right N m))).trans
        (measureReal_mono (iUnion₂_mono'
            fun p hp ↦ ⟨p, (Nat.le_add_right N m).trans hp, Subset.rfl⟩)
          hfinU)
    have hvol_ge1 : (1 : ℝ≥0∞) ≤ volume (U N) := by
      rw [← ofReal_measureReal (h := hfinU)]; simpa using ENNReal.ofReal_le_ofReal hreal_ge1
    exact le_antisymm hle1 hvol_ge1
  let L_inter : Set (Fin n → ℝ) := ⋂ m : ℕ, U (N₀ + m)
  have hL_vol : volume L_inter = 1 := by
    have hanti : Antitone (fun m : ℕ ↦ U (N₀ + m)) := fun _ _ hm ↦
      iUnion₂_mono' fun p hp ↦ ⟨p, (Nat.add_le_add_left hm N₀).trans hp, Subset.rfl⟩
    rw [Antitone.measure_iInter hanti (fun m ↦ (hU_meas (N₀ + m)).nullMeasurableSet)
      ⟨0, by rw [Nat.add_zero, hU_eq_one N₀ le_rfl]; exact ENNReal.one_ne_top⟩]
    simp [fun m ↦ hU_eq_one (N₀ + m) (Nat.le_add_right N₀ m)]
  have hL_sub : L_inter ⊆ Set.Icc (0 : Fin n → ℝ) 1 ∩
      shiftedInteriorWeightedRectLimsup b γ := by
    intro x hx; rw [mem_iInter] at hx
    refine ⟨hU_sub N₀ (by simpa using hx 0), ?_⟩
    rw [mem_shiftedInteriorWeightedRectLimsup_iff, Filter.frequently_atTop]
    intro M
    obtain ⟨p, hp_ge, hxp⟩ := mem_iUnion₂.mp (hx M)
    dsimp only [E] at hxp; split_ifs at hxp
    · have hchoice : ∀ i : Fin n, ∃ k : ℤ,
          (1 ≤ k ∧ k ≤ (p : ℤ) - 1) ∧
            |x i - ((k : ℝ) / (p : ℝ) + γ p i)| < (p : ℝ) ^ (-(1 + b i)) := fun i ↦ by
        have hxi := hxp i trivial
        simp only [shiftedPrimeUnion1D, mem_iUnion, Finset.mem_Icc, Metric.mem_ball,
          Real.dist_eq] at hxi
        obtain ⟨k, hk, hdist⟩ := hxi; exact ⟨k, hk, hdist⟩
      choose p_vec hp_vec using hchoice
      exact ⟨p, (Nat.le_add_left M N₀).trans hp_ge, p_vec, fun i ↦ (hp_vec i).1,
        fun i ↦ (hp_vec i).2⟩
    · cases hxp
  have hinter_eq1 : volume (Set.Icc (0 : Fin n → ℝ) 1 ∩
      shiftedInteriorWeightedRectLimsup b γ) = 1 :=
    le_antisymm ((measure_mono Set.inter_subset_left).trans_eq (volume_unitCube_eq_one n))
      (hL_vol.symm.le.trans (measure_mono hL_sub))
  have hadd := measure_inter_add_sdiff (μ := volume) (s := Set.Icc (0 : Fin n → ℝ) 1)
    (measurableSet_shiftedInteriorWeightedRectLimsup b γ)
  rw [hinter_eq1, volume_unitCube_eq_one] at hadd
  exact ENNReal.add_right_inj ENNReal.one_ne_top |>.mp (by simpa using hadd)

/-- **Shifted weighted rational full-measure theorem (intersection form, interior numerators)**:
for `2 ≤ n`, positive weights `b : Fin n → ℝ` with `∑ i, b i = 1`, and any shift sequence
`γ : ℕ → Fin n → ℝ` eventually bounded coordinatewise by `1 / (2 * q)`, the intersection of
`[0, 1]^n` with `MeasureTheory.shiftedInteriorWeightedRectLimsup b γ` has Lebesgue measure `1`. -/
theorem volume_Icc_inter_shiftedInteriorWeightedRectLimsup_eq_one {n : ℕ} (hn : 2 ≤ n)
    {b : Fin n → ℝ} (hb_pos : ∀ i, 0 < b i) (hb_sum : ∑ i : Fin n, b i = 1)
    {γ : ℕ → Fin n → ℝ} (hγ : ∀ᶠ q : ℕ in Filter.atTop, ∀ i, |γ q i| < 1 / (2 * (q : ℝ))) :
    volume (Set.Icc (0 : Fin n → ℝ) 1 ∩ shiftedInteriorWeightedRectLimsup b γ) = 1 :=
  volume_Icc_inter_eq_one_of_diff_eq_zero
    (measurableSet_shiftedInteriorWeightedRectLimsup b γ)
    (volume_Icc_diff_shiftedInteriorWeightedRectLimsup_eq_zero hn hb_pos hb_sum hγ)

/-- **Shifted weighted rational full-measure theorem (difference form)**: for `2 ≤ n`, positive
weights `b : Fin n → ℝ` with `∑ i, b i = 1`, and any deterministic shift sequence
`γ : ℕ → Fin n → ℝ` eventually bounded coordinatewise by `1 / (2 * q)`, the complement in `[0, 1]^n`
of `MeasureTheory.shiftedWeightedRectLimsup b γ` has Lebesgue measure `0`. -/
theorem volume_Icc_diff_shiftedWeightedRectLimsup_eq_zero {n : ℕ} (hn : 2 ≤ n)
    {b : Fin n → ℝ} (hb_pos : ∀ i, 0 < b i) (hb_sum : ∑ i : Fin n, b i = 1)
    {γ : ℕ → Fin n → ℝ} (hγ : ∀ᶠ q : ℕ in Filter.atTop, ∀ i, |γ q i| < 1 / (2 * (q : ℝ))) :
    volume (Set.Icc (0 : Fin n → ℝ) 1 \ shiftedWeightedRectLimsup b γ) = 0 :=
  measure_mono_null
    (Set.sdiff_subset_sdiff_right
      (shiftedInteriorWeightedRectLimsup_subset_shiftedWeightedRectLimsup b γ))
    (volume_Icc_diff_shiftedInteriorWeightedRectLimsup_eq_zero hn hb_pos hb_sum hγ)

/-- **Shifted weighted rational full-measure theorem (intersection form)**: for `2 ≤ n`, positive
weights `b : Fin n → ℝ` with `∑ i, b i = 1`, and any deterministic shift sequence
`γ : ℕ → Fin n → ℝ` eventually bounded coordinatewise by `1 / (2 * q)`, the intersection of
`[0, 1]^n` with `MeasureTheory.shiftedWeightedRectLimsup b γ` has Lebesgue measure `1`. -/
theorem volume_Icc_inter_shiftedWeightedRectLimsup_eq_one {n : ℕ} (hn : 2 ≤ n)
    {b : Fin n → ℝ} (hb_pos : ∀ i, 0 < b i) (hb_sum : ∑ i : Fin n, b i = 1)
    {γ : ℕ → Fin n → ℝ} (hγ : ∀ᶠ q : ℕ in Filter.atTop, ∀ i, |γ q i| < 1 / (2 * (q : ℝ))) :
    volume (Set.Icc (0 : Fin n → ℝ) 1 ∩ shiftedWeightedRectLimsup b γ) = 1 :=
  volume_Icc_inter_eq_one_of_diff_eq_zero
    (measurableSet_shiftedWeightedRectLimsup b γ)
    (volume_Icc_diff_shiftedWeightedRectLimsup_eq_zero hn hb_pos hb_sum hγ)

/-- Local ball full-measure identity on `[0, 1]^n` for `MeasureTheory.shiftedWeightedRectLimsup`
(`2 ≤ n`). -/
theorem volume_restrict_ball_inter_shiftedWeightedRectLimsup_eq {n : ℕ} (hn : 2 ≤ n)
    {b : Fin n → ℝ} (hb_pos : ∀ i, 0 < b i) (hb_sum : ∑ i : Fin n, b i = 1)
    {γ : ℕ → Fin n → ℝ} (hγ : ∀ᶠ q : ℕ in Filter.atTop, ∀ i, |γ q i| < 1 / (2 * (q : ℝ)))
    (z : Fin n → ℝ) (ρ : ℝ) :
    ((volume : Measure (Fin n → ℝ)).restrict (Set.Icc 0 1))
        (Metric.ball z ρ ∩ shiftedWeightedRectLimsup b γ) =
      ((volume : Measure (Fin n → ℝ)).restrict (Set.Icc 0 1)) (Metric.ball z ρ) :=
  volume_restrict_Icc_ball_inter_eq_of_diff_eq_zero
    (volume_Icc_diff_shiftedWeightedRectLimsup_eq_zero hn hb_pos hb_sum hγ) z ρ

end ShiftedWeightedRectangles

/-! ### 3. Weighted Minkowski Full-Measure Consequence on `[0, 1]^n` (`1 ≤ n`) -/

section WeightedMinkowski

private lemma mem_weightedRectLimsup_fin_one {b : Fin 1 → ℝ} (hb0 : b 0 = 1)
    {x : Fin 1 → ℝ} (hx : x ∈ Set.Icc 0 1) :
    x ∈ weightedRectLimsup b := by
  rw [mem_weightedRectLimsup_iff, Filter.frequently_atTop]
  intro N
  have hx0 : 0 ≤ x 0 := hx.1 0
  have hx1 : x 0 ≤ 1 := hx.2 0
  by_cases h_irr : Irrational (x 0)
  · obtain ⟨q, ⟨hq_pos, hq_approx⟩, hq_gt⟩ :=
      Set.Infinite.exists_gt (Real.infinite_setOf_mul_abs_mul_sub_round_le_one (x 0)) (max N 1)
    have hqN : N ≤ q := (le_max_left N 1).trans hq_gt.le
    have hq1 : 1 ≤ q := (le_max_right N 1).trans hq_gt.le
    have hqR : (0 : ℝ) < (q : ℝ) := by positivity
    let p₀ : ℤ := round ((q : ℝ) * x 0)
    have hstrict : (q : ℝ) * |(q : ℝ) * x 0 - (p₀ : ℝ)| < 1 := by
      refine lt_of_le_of_ne hq_approx fun heq ↦ h_irr ?_
      have habs1 : |(q : ℝ) ^ 2 * x 0 - (q : ℝ) * (p₀ : ℝ)| = 1 := by
        calc |(q : ℝ) ^ 2 * x 0 - (q : ℝ) * (p₀ : ℝ)|
            = (q : ℝ) * |(q : ℝ) * x 0 - (p₀ : ℝ)| := by
                rw [show (q : ℝ) ^ 2 * x 0 - (q : ℝ) * (p₀ : ℝ) =
                  (q : ℝ) * ((q : ℝ) * x 0 - (p₀ : ℝ)) by ring, abs_mul, abs_of_pos hqR]
          _ = 1 := heq
      have hq2_ne : (q : ℝ) ^ 2 ≠ 0 := by positivity
      rcases eq_or_eq_neg_of_abs_eq habs1 with hpos | hneg
      · refine ⟨((q : ℚ) * (p₀ : ℚ) + 1) / ((q : ℚ) ^ 2), ?_⟩
        push_cast; field_simp [hq2_ne]; linarith
      · refine ⟨((q : ℚ) * (p₀ : ℚ) - 1) / ((q : ℚ) ^ 2), ?_⟩
        push_cast; field_simp [hq2_ne]; linarith
    have hdiv_lt : |x 0 - (p₀ : ℝ) / (q : ℝ)| < (q : ℝ) ^ (-2 : ℝ) := by
      have h1 : |x 0 - (p₀ : ℝ) / (q : ℝ)| < 1 / (q : ℝ) ^ 2 := by
        rw [lt_div_iff₀ (by positivity : 0 < (q : ℝ) ^ 2)]
        have heq : |x 0 - (p₀ : ℝ) / (q : ℝ)| * (q : ℝ) ^ 2 =
            (q : ℝ) * |(q : ℝ) * x 0 - (p₀ : ℝ)| := by
          rw [show x 0 - (p₀ : ℝ) / (q : ℝ) = ((q : ℝ) * x 0 - (p₀ : ℝ)) / (q : ℝ) by
            field_simp [hqR.ne'], abs_div, abs_of_pos hqR]
          field_simp [hqR.ne']
        linarith
      refine h1.trans_eq ?_
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hqR.le, Real.rpow_natCast,
        one_div]
    have hp_bounds : 0 ≤ p₀ ∧ p₀ ≤ (q : ℤ) := by
      have hq1R : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
      have hlt_inv : |x 0 - (p₀ : ℝ) / (q : ℝ)| < 1 / (q : ℝ) := by
        refine hdiv_lt.trans_le ?_
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hqR.le, Real.rpow_natCast,
          one_div, sq]
        exact inv_anti₀ hqR (le_mul_of_one_le_left hqR.le hq1R)
      have habs := abs_lt.mp hlt_inv
      have hlo : -1 < (p₀ : ℝ) := by
        have h := mul_lt_mul_of_pos_right (by linarith : -(1 / (q : ℝ)) < (p₀ : ℝ) / (q : ℝ)) hqR
        field_simp [hqR.ne'] at h; linarith
      have hhi : (p₀ : ℝ) < (q : ℝ) + 1 := by
        have h := mul_lt_mul_of_pos_right (by linarith : (p₀ : ℝ) / (q : ℝ) < 1 + 1 / (q : ℝ)) hqR
        field_simp [hqR.ne'] at h; linarith
      have hloZ : (-1 : ℤ) < p₀ := by exact_mod_cast hlo
      have hhiZ : p₀ < (q : ℤ) + 1 := by exact_mod_cast hhi
      omega
    refine ⟨q, hqN, fun _ ↦ p₀, fun _ ↦ hp_bounds, fun i ↦ ?_⟩
    rw [Subsingleton.elim i 0, hb0, show -(1 + (1 : ℝ)) = (-2 : ℝ) by norm_num]
    exact hdiv_lt
  · rw [Irrational, not_not, Set.mem_range] at h_irr
    obtain ⟨r, hr⟩ := h_irr
    let q : ℕ := (N + 1) * r.den
    have hden_pos : 0 < r.den := r.den_pos
    have hqN : N ≤ q := (Nat.le_succ N).trans (Nat.le_mul_of_pos_right _ hden_pos)
    have hqR : (0 : ℝ) < (q : ℝ) := by positivity
    let p₀ : ℤ := (N + 1 : ℤ) * r.num
    have hr0 : (0 : ℚ) ≤ r := by exact_mod_cast (hr ▸ hx0)
    have hr1 : r ≤ 1 := by exact_mod_cast (hr ▸ hx1)
    have hnum0 : 0 ≤ r.num := Rat.num_nonneg.mpr hr0
    have hnum_le : r.num ≤ (r.den : ℤ) := by
      have hdiv_le : (r.num : ℚ) / (r.den : ℚ) ≤ 1 := by simpa [Rat.num_div_den] using hr1
      exact_mod_cast (div_le_one (by positivity : (0 : ℚ) < (r.den : ℚ))).mp hdiv_le
    have hp_bounds : 0 ≤ p₀ ∧ p₀ ≤ (q : ℤ) := by
      refine ⟨mul_nonneg (by positivity) hnum0, ?_⟩
      dsimp [p₀, q]
      exact mul_le_mul_of_nonneg_left hnum_le (by positivity)
    have hdiv_eq : (p₀ : ℝ) / (q : ℝ) = x 0 := by
      rw [← hr, ← Rat.num_div_den r]
      have hN1 : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hdenR : (r.den : ℝ) ≠ 0 := by positivity
      dsimp [p₀, q]; push_cast; field_simp [hN1, hdenR]
    refine ⟨q, hqN, fun _ ↦ p₀, fun _ ↦ hp_bounds, fun i ↦ ?_⟩
    rw [Subsingleton.elim i 0, hdiv_eq, sub_self, abs_zero]
    exact Real.rpow_pos_of_pos hqR _

/-- **Weighted Minkowski full-measure theorem (difference form)**: for `1 ≤ n` and positive weights
`b : Fin n → ℝ` with `∑ i, b i = 1`, the complement in `[0, 1]^n` of
`Papers.arxiv_2502_09807.weightedRectLimsup b` has Lebesgue measure `0`. -/
theorem volume_Icc_diff_weightedRectLimsup_eq_zero {n : ℕ} (hn : 1 ≤ n)
    {b : Fin n → ℝ} (hb_pos : ∀ i, 0 < b i) (hb_sum : ∑ i : Fin n, b i = 1) :
    volume (Set.Icc (0 : Fin n → ℝ) 1 \ weightedRectLimsup b) = 0 := by
  rcases Nat.eq_or_lt_of_le hn with rfl | hn2
  · have hb0 : b 0 = 1 := by simpa using hb_sum
    have hempty : Set.Icc (0 : Fin 1 → ℝ) 1 \ weightedRectLimsup b = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨hx_icc, hx_not⟩ ↦
        hx_not (mem_weightedRectLimsup_fin_one hb0 hx_icc)
    rw [hempty, measure_empty]
  · rw [← shiftedWeightedRectLimsup_zero]
    refine volume_Icc_diff_shiftedWeightedRectLimsup_eq_zero hn2 hb_pos hb_sum ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with q hq1 _
    have hqR : (0 : ℝ) < (q : ℝ) := by positivity
    simp [hqR]

/-- **Weighted Minkowski full-measure theorem (intersection form)**: for `1 ≤ n` and positive
weights `b : Fin n → ℝ` with `∑ i, b i = 1`, the intersection of `[0, 1]^n` with
`Papers.arxiv_2502_09807.weightedRectLimsup b` has Lebesgue measure `1`. -/
theorem volume_Icc_inter_weightedRectLimsup_eq_one {n : ℕ} (hn : 1 ≤ n)
    {b : Fin n → ℝ} (hb_pos : ∀ i, 0 < b i) (hb_sum : ∑ i : Fin n, b i = 1) :
    volume (Set.Icc (0 : Fin n → ℝ) 1 ∩ weightedRectLimsup b) = 1 :=
  volume_Icc_inter_eq_one_of_diff_eq_zero
    (measurableSet_weightedRectLimsup b)
    (volume_Icc_diff_weightedRectLimsup_eq_zero hn hb_pos hb_sum)

/-- Full-measure identity `volume ([0, 1]^n ∩ weightedRectLimsup b) = volume ([0, 1]^n)` for
`1 ≤ n` and positive weights `b : Fin n → ℝ` summing to `1`. -/
theorem volume_weightedRectLimsup_inter_Icc_eq_volume_Icc {n : ℕ} (hn : 1 ≤ n)
    {b : Fin n → ℝ} (hb_pos : ∀ i, 0 < b i) (hb_sum : ∑ i : Fin n, b i = 1) :
    volume (Set.Icc (0 : Fin n → ℝ) 1 ∩ weightedRectLimsup b) =
      volume (Set.Icc (0 : Fin n → ℝ) 1) := by
  rw [volume_Icc_inter_weightedRectLimsup_eq_one hn hb_pos hb_sum, volume_unitCube_eq_one]

/-- Local ball full-measure identity on `[0, 1]^n` for
`Papers.arxiv_2502_09807.weightedRectLimsup` (`1 ≤ n`). -/
theorem volume_restrict_ball_inter_weightedRectLimsup_eq {n : ℕ} (hn : 1 ≤ n)
    {b : Fin n → ℝ} (hb_pos : ∀ i, 0 < b i) (hb_sum : ∑ i : Fin n, b i = 1)
    (z : Fin n → ℝ) (ρ : ℝ) :
    ((volume : Measure (Fin n → ℝ)).restrict (Set.Icc 0 1))
        (Metric.ball z ρ ∩ weightedRectLimsup b) =
      ((volume : Measure (Fin n → ℝ)).restrict (Set.Icc 0 1)) (Metric.ball z ρ) :=
  volume_restrict_Icc_ball_inter_eq_of_diff_eq_zero
    (volume_Icc_diff_weightedRectLimsup_eq_zero hn hb_pos hb_sum) z ρ

end WeightedMinkowski


end Papers.arxiv_2502_09807
