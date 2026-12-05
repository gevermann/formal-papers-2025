module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James C. Hateley, "Segmentation-Based
   Regression for Quantum Neural Networks", arXiv:2507.00065 (v1),
   https://arxiv.org/abs/2507.00065. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.ProbabilityMassFunction.Monad

/-!
# Preliminaries: Digit Representation, Segmented Spaces, QNN Output Distributions, and Forward Loss

This module formalizes the foundational definitions and preliminary results of
*Segmentation-Based Regression for Quantum Neural Networks* (James C. Hateley,
`arXiv:2507.00065v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2507.00065».digitIndices`, `Papers.«arxiv-2507.00065».digitDepth`:
  The finite integer index set `{-m, ..., n}` and the digit depth `d = n + m + 1`.
* `Papers.«arxiv-2507.00065».scalarDigitEval`, `Papers.«arxiv-2507.00065».IsValidScalarDigits`,
  `Papers.«arxiv-2507.00065».scalarDigitEval_injective`:
  Base-`b` evaluation of a scalar digit table `y : ℤ → ℕ`, validity predicate, and uniqueness
  (injectivity) of valid base-`b` expansions for `b ≥ 2`.
* `Papers.«arxiv-2507.00065».scalarDigitLattice`, `Papers.«arxiv-2507.00065».thetaMin`,
  `Papers.«arxiv-2507.00065».thetaMax`, `Papers.«arxiv-2507.00065».thetaMax_eq_zpow_sub`:
  The finite scalar digit lattice `𝒴_{b,n,m} ⊂ ℝ` of cardinality `b^{n+m+1}`, its exact endpoints
  `θ_min = 0` and `θ_max = b^{n+1} - b^{-m}`, and the discrepancy witness
  `thetaMax_ne_paper_factor`.
* `Papers.«arxiv-2507.00065».vecDigitEval`, `Papers.«arxiv-2507.00065».segmentedSpace`,
  `Papers.«arxiv-2507.00065».card_segmentedSpace`:
  The `M`-dimensional segmented output space `𝒴_{b,n,m}^M ⊂ EuclideanSpace ℝ (Fin M)` of
  cardinality `b^{M(n+m+1)}`.
* `Papers.«arxiv-2507.00065».signedDigitRange`, `Papers.«arxiv-2507.00065».signedScalarEval`,
  `Papers.«arxiv-2507.00065».thetaMinSigned`, `Papers.«arxiv-2507.00065».thetaMaxSigned`:
  Signed base-`b` digit expansions and their range bounds.
* `Papers.«arxiv-2507.00065».IsValidMixedDigits`, `Papers.«arxiv-2507.00065».mixedVecDigitEval`,
  `Papers.«arxiv-2507.00065».mixedSegmentedSpace`,
  `Papers.«arxiv-2507.00065».card_mixedSegmentedSpace_lt_prod_counterexample`:
  Heterogeneous mixed-base digit lattices, configuration counts, and evaluation-collision witness.
* `Papers.«arxiv-2507.00065».IsQNNOutputDistribution`,
  `Papers.«arxiv-2507.00065».empiricalFreq`, `Papers.«arxiv-2507.00065».thresholdCandidates`:
  QNN output probability distributions supported on `𝒴_{b,n,m}^M`, empirical quantum measurement
  frequencies, and candidate digit thresholding.
* `Papers.«arxiv-2507.00065».weightedError`, `Papers.«arxiv-2507.00065».forwardError`,
  `Papers.«arxiv-2507.00065».regularizedLoss`, `Papers.«arxiv-2507.00065».digitL1Regularizer`:
  Forward prediction error, positive semi-definite weighted error, continuity inheritance,
  regularized loss, and digitwise `ℓ₁` regularization.
* `Papers.«arxiv-2507.00065».perturbDigitTable`,
  `Papers.«arxiv-2507.00065».IsDigitwiseLocallyInjective`,
  `Papers.«arxiv-2507.00065».exists_segmentedSpace_minimizer`:
  Single-digit perturbation operators, digitwise-local injectivity, and existence of global
  minimizers for the discrete segmentation regression problem.

## Source correspondence

* `2.tex:8-13` (Base-`b` Digit Expansion) ↔ `digitIndices`, `digitDepth`, `scalarDigitEval`,
  `IsValidScalarDigits`, `AdmitsBaseExpansion`, `scalarDigitEval_injective`
* `2.tex:17-32` (Segmented Output Space) ↔ `validScalarDigitFinset`, `scalarDigitLattice`,
  `IsValidVecDigits`, `vecDigitEval`, `validVecDigitFinset`, `segmentedSpace`
* `4.tex:112-115` (Representable range endpoints) ↔ `thetaMin`, `thetaMax`,
  `thetaMax_eq_zpow_sub`, `thetaMax_ne_paper_factor`, `bounds_of_mem_scalarDigitLattice`
* `2.tex:36-41` (Signed Digit Expansion) ↔ `signedDigitRange`, `IsValidSignedDigits`,
  `signedScalarEval`, `thetaMinSigned`, `thetaMaxSigned`
* `2.tex:44-54` (Mixed-Base Digit Lattice) ↔ `IsValidMixedDigits`, `mixedVecDigitEval`,
  `validMixedDigitFinset`, `mixedSegmentedSpace`, `card_validMixedDigitFinset`,
  `card_mixedSegmentedSpace_le`, `card_mixedSegmentedSpace_of_componentBase`,
  `card_mixedSegmentedSpace_lt_prod_counterexample`
* `2.tex:61-67` (QNN Output Distribution) ↔ `IsQNNOutputDistribution`,
  `IsQNNOutputDistribution.apply_eq_zero_of_notMem`, `isQNNOutputDistribution_pure`
* `2.tex:73-88` (Empirical Digit Distribution) ↔ `empiricalFreq`, `sum_empiricalFreq_eq_one`,
  `thresholdCandidates`
* `2.tex:90-148`, `3.tex:13-19` (Forward Model, Loss, Perturbation, and Problem Formulation) ↔
  `weightedError`, `forwardError`, `continuous_weightedError`, `continuous_forwardError`,
  `regularizedLoss`, `digitL1Regularizer`, `perturbDigitTable`, `IsDigitwiseLocallyInjective`,
  `exists_segmentedSpace_minimizer`

## Mathematical notes

* In `2.tex:50-53` (Definition 4), the product `∏_{k=1}^M ∏_{i=-m}^n b_{k,i}` counts the
  number of valid mixed-base digit-table configurations (`card_validMixedDigitFinset`) and equals
  the cardinality of the evaluated set `𝒴^{mix} ⊂ ℝ^M` when each component uses a uniform base
  across layers (`card_mixedSegmentedSpace_of_componentBase`). When bases vary across digit layers
  (for example `b_{1,0} = 4` and `b_{1,1} = 2`), distinct digit tuples can evaluate to the same
  real number, so `|𝒴^{mix}| < ∏_{k,i} b_{k,i}` (`card_mixedSegmentedSpace_lt_prod_counterexample`).
* In `4.tex:114` (`prop:clipping`), the geometric sum `θ_max = ∑_{i=-m}^n (b - 1) b^i` evaluates to
  `b^{n+1} - b^{-m}` (`thetaMax_eq_zpow_sub`, matching `4.tex:207`) rather than
  `(b^{n+1} - b^{-m})(1 - b^{-1})` (`thetaMax_ne_paper_factor`).
-/

public section

namespace Papers.arxiv_2507_00065

attribute [local instance] Classical.propDecidable

/-! ### 1. Digit Indices and Base-`b` Scalar Expansion -/

/-- The finite set of digit position indices `{-m, ..., n}` for a resolution `(n, m) ∈ ℕ²`,
with `n` digits to the left of the radix point and `m` to the right. -/
def digitIndices (n m : ℕ) : Finset ℤ := Finset.Icc (-(m : ℤ)) (n : ℤ)

theorem digitIndices_def (n m : ℕ) :
    digitIndices n m = Finset.Icc (-(m : ℤ)) (n : ℤ) := by rfl

/-- The total number of digits per component (digit depth), `d = n + m + 1`. -/
def digitDepth (n m : ℕ) : ℕ := n + m + 1

theorem digitDepth_def (n m : ℕ) : digitDepth n m = n + m + 1 := by rfl

@[simp]
theorem digitDepth_pos (n m : ℕ) : 0 < digitDepth n m := by
  unfold digitDepth; omega

@[simp, grind =]
theorem mem_digitIndices {n m : ℕ} {i : ℤ} :
    i ∈ digitIndices n m ↔ -(m : ℤ) ≤ i ∧ i ≤ (n : ℤ) := Finset.mem_Icc

theorem zero_mem_digitIndices (n m : ℕ) : (0 : ℤ) ∈ digitIndices n m := by
  rw [mem_digitIndices]; omega

theorem neg_mem_digitIndices (n m : ℕ) : -(m : ℤ) ∈ digitIndices n m := by
  rw [mem_digitIndices]; omega

theorem top_mem_digitIndices (n m : ℕ) : (n : ℤ) ∈ digitIndices n m := by
  rw [mem_digitIndices]; omega

theorem digitIndices_nonempty (n m : ℕ) : (digitIndices n m).Nonempty :=
  ⟨0, zero_mem_digitIndices n m⟩

@[simp, grind =]
theorem card_digitIndices (n m : ℕ) :
    (digitIndices n m).card = digitDepth n m := by
  rw [digitIndices, Int.card_Icc, digitDepth]; omega

/-- Evaluation of an unsigned scalar digit sequence `y : ℤ → ℕ` in base `b` over resolution
`(n, m)`, computing `∑_{i=-m}^n y_i b^i`. -/
noncomputable def scalarDigitEval (b n m : ℕ) (y : ℤ → ℕ) : ℝ :=
  ∑ i ∈ digitIndices n m, (y i : ℝ) * (b : ℝ) ^ i

theorem scalarDigitEval_def (b n m : ℕ) (y : ℤ → ℕ) :
    scalarDigitEval b n m y = ∑ i ∈ digitIndices n m, (y i : ℝ) * (b : ℝ) ^ i := by rfl

@[simp, grind =]
theorem scalarDigitEval_zero (b n m : ℕ) :
    scalarDigitEval b n m (fun _ ↦ 0) = 0 := by simp [scalarDigitEval]

theorem scalarDigitEval_nonneg (b n m : ℕ) (y : ℤ → ℕ) :
    0 ≤ scalarDigitEval b n m y :=
  Finset.sum_nonneg (fun _ _ ↦ by positivity)

theorem scalarDigitEval_congr {b n m : ℕ} {y₁ y₂ : ℤ → ℕ}
    (h : ∀ i ∈ digitIndices n m, y₁ i = y₂ i) :
    scalarDigitEval b n m y₁ = scalarDigitEval b n m y₂ :=
  Finset.sum_congr rfl (fun i hi ↦ by rw [h i hi])

/-- A scalar digit sequence `y : ℤ → ℕ` is a canonical valid base-`b` digit sequence for
resolution `(n, m)` if `y i < b` for all `i ∈ digitIndices n m` and `y i = 0` outside
`digitIndices n m`. -/
def IsValidScalarDigits (b n m : ℕ) (y : ℤ → ℕ) : Prop :=
  (∀ i ∈ digitIndices n m, y i < b) ∧ (∀ i ∉ digitIndices n m, y i = 0)

theorem isValidScalarDigits_iff {b n m : ℕ} {y : ℤ → ℕ} :
    IsValidScalarDigits b n m y ↔
      (∀ i ∈ digitIndices n m, y i < b) ∧ (∀ i ∉ digitIndices n m, y i = 0) := Iff.rfl

theorem isValidScalarDigits_zero {b : ℕ} (hb : 1 ≤ b) (n m : ℕ) :
    IsValidScalarDigits b n m (fun _ ↦ 0) :=
  ⟨fun _ _ ↦ hb, fun _ _ ↦ rfl⟩

/-- Natural-number base-`b` polynomial evaluation of the shifted digits `k ↦ f k * b ^ k` for
`k < d` is strictly bounded by `b ^ d`. -/
private theorem nat_base_sum_lt_pow {b : ℕ} (hb : 1 ≤ b) {f : ℕ → ℕ} :
    ∀ {d : ℕ}, (∀ k < d, f k < b) → ∑ k ∈ Finset.range d, f k * b ^ k < b ^ d
  | 0, _ => by simp
  | d + 1, hf => by
    rw [Finset.sum_range_succ]
    have ih := nat_base_sum_lt_pow hb (d := d) (fun k hk ↦ hf k (Nat.lt_succ_of_lt hk))
    have hfd : f d + 1 ≤ b := hf d (Nat.lt_succ_self d)
    calc
      (∑ k ∈ Finset.range d, f k * b ^ k) + f d * b ^ d
        < b ^ d + f d * b ^ d := Nat.add_lt_add_right ih (f d * b ^ d)
      _ = (f d + 1) * b ^ d := by ring
      _ ≤ b * b ^ d := Nat.mul_le_mul_right (b ^ d) hfd
      _ = b ^ (d + 1) := by rw [pow_succ']

/-- Uniqueness of finite base-`b` natural-number expansions. -/
private theorem nat_base_sum_injective {b : ℕ} (hb : 1 ≤ b) {f g : ℕ → ℕ} :
    ∀ {d : ℕ}, (∀ k < d, f k < b) → (∀ k < d, g k < b) →
      ∑ k ∈ Finset.range d, f k * b ^ k = ∑ k ∈ Finset.range d, g k * b ^ k →
      ∀ k < d, f k = g k
  | 0, _, _, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | d + 1, hf, hg, hsum, k, hk => by
    rw [Finset.sum_range_succ, Finset.sum_range_succ] at hsum
    have hf_sub : ∀ j < d, f j < b := fun j hj ↦ hf j (Nat.lt_succ_of_lt hj)
    have hg_sub : ∀ j < d, g j < b := fun j hj ↦ hg j (Nat.lt_succ_of_lt hj)
    have hSf := nat_base_sum_lt_pow hb hf_sub
    have hSg := nat_base_sum_lt_pow hb hg_sub
    have h_top : f d = g d := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : (f d + 1) * b ^ d ≤ g d * b ^ d := Nat.mul_le_mul_right (b ^ d) hlt
        have hlt_sum : (∑ j ∈ Finset.range d, f j * b ^ j) + f d * b ^ d <
            (∑ j ∈ Finset.range d, g j * b ^ j) + g d * b ^ d :=
          calc
            (∑ j ∈ Finset.range d, f j * b ^ j) + f d * b ^ d
              < b ^ d + f d * b ^ d := Nat.add_lt_add_right hSf _
            _ = (f d + 1) * b ^ d := by ring
            _ ≤ g d * b ^ d := hle
            _ ≤ (∑ j ∈ Finset.range d, g j * b ^ j) + g d * b ^ d := Nat.le_add_left _ _
        exact ne_of_lt hlt_sum hsum
      · have hle : (g d + 1) * b ^ d ≤ f d * b ^ d := Nat.mul_le_mul_right (b ^ d) hgt
        have hgt_sum : (∑ j ∈ Finset.range d, g j * b ^ j) + g d * b ^ d <
            (∑ j ∈ Finset.range d, f j * b ^ j) + f d * b ^ d :=
          calc
            (∑ j ∈ Finset.range d, g j * b ^ j) + g d * b ^ d
              < b ^ d + g d * b ^ d := Nat.add_lt_add_right hSg _
            _ = (g d + 1) * b ^ d := by ring
            _ ≤ f d * b ^ d := hle
            _ ≤ (∑ j ∈ Finset.range d, f j * b ^ j) + f d * b ^ d := Nat.le_add_left _ _
        exact ne_of_gt hgt_sum hsum
    have hsum' : ∑ j ∈ Finset.range d, f j * b ^ j = ∑ j ∈ Finset.range d, g j * b ^ j := by
      rw [h_top] at hsum; exact Nat.add_right_cancel hsum
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact nat_base_sum_injective hb hf_sub hg_sub hsum' k hlt
    · exact h_top

/-- Clearing the negative exponent `b^{-m}` transforms `scalarDigitEval b n m y` into the
natural-number base-`b` sum over `Finset.range (digitDepth n m)`. -/
private theorem scalarDigitEval_mul_zpow {b : ℕ} (hb : 1 ≤ b) (n m : ℕ) (y : ℤ → ℕ) :
    scalarDigitEval b n m y * (b : ℝ) ^ (m : ℤ) =
      ((∑ k ∈ Finset.range (digitDepth n m), y ((k : ℤ) - (m : ℤ)) * b ^ k : ℕ) : ℝ) := by
  have hb0 : (b : ℝ) ≠ 0 := by positivity
  rw [scalarDigitEval, Finset.sum_mul, Nat.cast_sum]
  symm
  refine Finset.sum_bij (fun (k : ℕ) _ ↦ (k : ℤ) - (m : ℤ)) ?_ ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_range, digitDepth] at hk; rw [mem_digitIndices]; omega
  · intro k₁ _ k₂ _ h_eq; omega
  · intro i hi
    rw [mem_digitIndices] at hi
    refine ⟨(i + (m : ℤ)).toNat, ?_, by omega⟩
    rw [Finset.mem_range, digitDepth]; omega
  · intro k _
    push_cast
    rw [mul_assoc, ← zpow_add₀ hb0, sub_add_cancel, zpow_natCast]

/-- For base `b ≥ 2`, base-`b` evaluation `scalarDigitEval b n m` is injective on valid scalar
digit sequences. -/
theorem scalarDigitEval_injective {b n m : ℕ} (hb : 2 ≤ b) {y₁ y₂ : ℤ → ℕ}
    (hy₁ : IsValidScalarDigits b n m y₁) (hy₂ : IsValidScalarDigits b n m y₂)
    (h_eq : scalarDigitEval b n m y₁ = scalarDigitEval b n m y₂) :
    y₁ = y₂ := by
  have hb1 : 1 ≤ b := by omega
  have h_mul : scalarDigitEval b n m y₁ * (b : ℝ) ^ (m : ℤ) =
      scalarDigitEval b n m y₂ * (b : ℝ) ^ (m : ℤ) := by rw [h_eq]
  rw [scalarDigitEval_mul_zpow hb1, scalarDigitEval_mul_zpow hb1] at h_mul
  have h_nat : ∑ k ∈ Finset.range (digitDepth n m), y₁ ((k : ℤ) - (m : ℤ)) * b ^ k =
      ∑ k ∈ Finset.range (digitDepth n m), y₂ ((k : ℤ) - (m : ℤ)) * b ^ k :=
    Nat.cast_inj.mp h_mul
  have h_shifted :
      ∀ k < digitDepth n m, y₁ ((k : ℤ) - (m : ℤ)) = y₂ ((k : ℤ) - (m : ℤ)) := by
    refine nat_base_sum_injective hb1 ?_ ?_ h_nat
    · intro k hk; apply hy₁.1; rw [mem_digitIndices]; rw [digitDepth] at hk; omega
    · intro k hk; apply hy₂.1; rw [mem_digitIndices]; rw [digitDepth] at hk; omega
  funext i
  by_cases hi : i ∈ digitIndices n m
  · rw [mem_digitIndices] at hi
    have hk_lt : (i + (m : ℤ)).toNat < digitDepth n m := by rw [digitDepth]; omega
    have hk_eq : (((i + (m : ℤ)).toNat : ℤ) - (m : ℤ)) = i := by omega
    have := h_shifted (i + (m : ℤ)).toNat hk_lt
    rwa [hk_eq] at this
  · rw [hy₁.2 i hi, hy₂.2 i hi]

/-- A real number `val ∈ ℝ` admits an unsigned base-`b` expansion of resolution `(n, m)` if it is
the base-`b` evaluation of a valid scalar digit sequence. -/
def AdmitsBaseExpansion (b n m : ℕ) (val : ℝ) : Prop :=
  ∃ y : ℤ → ℕ, IsValidScalarDigits b n m y ∧ scalarDigitEval b n m y = val

theorem admitsBaseExpansion_iff {b n m : ℕ} {val : ℝ} :
    AdmitsBaseExpansion b n m val ↔
      ∃ y : ℤ → ℕ, IsValidScalarDigits b n m y ∧ scalarDigitEval b n m y = val := Iff.rfl

/-! ### 2. Segmented Output Space and Range Endpoints -/

/-- Canonical extension of a digit assignment on `↥(digitIndices n m)` to `ℤ → ℕ` by zero
outside `digitIndices n m`. -/
private def extendScalarDigits (n m : ℕ) (f : ↥(digitIndices n m) → ℕ) (i : ℤ) : ℕ :=
  if h : i ∈ digitIndices n m then f ⟨i, h⟩ else 0

private theorem extendScalarDigits_injective (n m : ℕ) :
    Function.Injective (extendScalarDigits n m) := by
  intro f g hfg; funext ⟨i, hi⟩
  simpa [extendScalarDigits, hi] using congr_fun hfg i

/-- The finite set of all valid scalar base-`b` digit sequences `y : ℤ → ℕ` for resolution
`(n, m)`. -/
def validScalarDigitFinset (b n m : ℕ) : Finset (ℤ → ℕ) :=
  (Fintype.piFinset (fun _ : ↥(digitIndices n m) ↦ Finset.range b)).map
    ⟨extendScalarDigits n m, extendScalarDigits_injective n m⟩

@[simp, grind =]
theorem mem_validScalarDigitFinset {b n m : ℕ} {y : ℤ → ℕ} :
    y ∈ validScalarDigitFinset b n m ↔ IsValidScalarDigits b n m y := by
  rw [validScalarDigitFinset, Finset.mem_map, isValidScalarDigits_iff]
  constructor
  · rintro ⟨f, hf, rfl⟩
    rw [Fintype.mem_piFinset] at hf
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ by simp [extendScalarDigits, hi]⟩
    simpa [extendScalarDigits, hi] using Finset.mem_range.mp (hf ⟨i, hi⟩)
  · rintro ⟨h_lt, h_zero⟩
    refine ⟨fun i ↦ y i.1,
      Fintype.mem_piFinset.mpr (fun ⟨i, hi⟩ ↦ Finset.mem_range.mpr (h_lt i hi)), ?_⟩
    funext i
    by_cases hi : i ∈ digitIndices n m
    · simp [extendScalarDigits, hi]
    · simp [extendScalarDigits, hi, h_zero i hi]

@[simp, grind =]
theorem card_validScalarDigitFinset (b n m : ℕ) :
    (validScalarDigitFinset b n m).card = b ^ digitDepth n m := by
  rw [validScalarDigitFinset, Finset.card_map, Fintype.card_piFinset]
  simp [card_digitIndices]

/-- The scalar digit lattice `𝒴_{b,n,m} ⊂ ℝ` consisting of all real values representable by a
valid base-`b` digit expansion of resolution `(n, m)`. -/
noncomputable def scalarDigitLattice (b n m : ℕ) : Finset ℝ :=
  (validScalarDigitFinset b n m).image (scalarDigitEval b n m)

theorem scalarDigitLattice_def (b n m : ℕ) :
    scalarDigitLattice b n m =
      (validScalarDigitFinset b n m).image (scalarDigitEval b n m) := by rfl

@[simp, grind =]
theorem mem_scalarDigitLattice_iff {b n m : ℕ} {val : ℝ} :
    val ∈ scalarDigitLattice b n m ↔ AdmitsBaseExpansion b n m val := by
  simp [scalarDigitLattice, AdmitsBaseExpansion]

theorem card_scalarDigitLattice {b : ℕ} (hb : 2 ≤ b) (n m : ℕ) :
    (scalarDigitLattice b n m).card = b ^ digitDepth n m := by
  rw [scalarDigitLattice, Finset.card_image_of_injOn, card_validScalarDigitFinset]
  intro y₁ hy₁ y₂ hy₂ h_eq
  rw [Finset.mem_coe, mem_validScalarDigitFinset] at hy₁ hy₂
  exact scalarDigitEval_injective hb hy₁ hy₂ h_eq

theorem zero_mem_scalarDigitLattice {b : ℕ} (hb : 1 ≤ b) (n m : ℕ) :
    (0 : ℝ) ∈ scalarDigitLattice b n m := by
  rw [mem_scalarDigitLattice_iff]
  exact ⟨fun _ ↦ 0, isValidScalarDigits_zero hb n m, scalarDigitEval_zero b n m⟩

theorem scalarDigitLattice_nonempty {b : ℕ} (hb : 1 ≤ b) (n m : ℕ) :
    (scalarDigitLattice b n m).Nonempty :=
  ⟨0, zero_mem_scalarDigitLattice hb n m⟩

/-- The minimum value representable by an unsigned base-`b` digit expansion, `θ_min = 0`. -/
def thetaMin : ℝ := 0

theorem thetaMin_def : thetaMin = 0 := by rfl

/-- The maximum value representable by an unsigned base-`b` digit expansion of resolution
`(n, m)`, `θ_max = ∑_{i=-m}^n (b - 1) b^i`. -/
noncomputable def thetaMax (b n m : ℕ) : ℝ :=
  ∑ i ∈ digitIndices n m, ((b : ℝ) - 1) * (b : ℝ) ^ i

theorem thetaMax_def (b n m : ℕ) :
    thetaMax b n m = ∑ i ∈ digitIndices n m, ((b : ℝ) - 1) * (b : ℝ) ^ i := by rfl

/-- Telescoping sum over an integer interval `Finset.Icc a (a + d)`. -/
private theorem sum_Icc_add_nat_sub (f : ℤ → ℝ) (a : ℤ) :
    ∀ d : ℕ, ∑ i ∈ Finset.Icc a (a + (d : ℤ)), (f (i + 1) - f i) =
      f (a + (d : ℤ) + 1) - f a
  | 0 => by simp
  | d + 1 => by
    have hk : a + ((d + 1 : ℕ) : ℤ) ∉ Finset.Icc a (a + (d : ℤ)) := by
      rw [Finset.mem_Icc]; omega
    have h_ins : Finset.Icc a (a + ((d + 1 : ℕ) : ℤ)) =
        insert (a + ((d + 1 : ℕ) : ℤ)) (Finset.Icc a (a + (d : ℤ))) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h_arg : a + ((d + 1 : ℕ) : ℤ) = a + (d : ℤ) + 1 := by omega
    rw [h_ins, Finset.sum_insert hk, sum_Icc_add_nat_sub f a d, h_arg]
    ring

/-- The unsigned upper endpoint `thetaMax b n m` telescopes to `b^{n+1} - b^{-m}`. -/
theorem thetaMax_eq_zpow_sub {b : ℕ} (hb : 2 ≤ b) (n m : ℕ) :
    thetaMax b n m = (b : ℝ) ^ ((n : ℤ) + 1) - (b : ℝ) ^ (-(m : ℤ)) := by
  have hb0 : (b : ℝ) ≠ 0 := by positivity
  have h_term : ∀ i ∈ digitIndices n m,
      ((b : ℝ) - 1) * (b : ℝ) ^ i = (b : ℝ) ^ (i + 1) - (b : ℝ) ^ i := by
    intro i _; rw [zpow_add_one₀ hb0]; ring
  have h_top : -(m : ℤ) + ((n + m : ℕ) : ℤ) = (n : ℤ) := by omega
  rw [thetaMax, Finset.sum_congr rfl h_term, digitIndices, ← h_top,
    sum_Icc_add_nat_sub (fun i : ℤ ↦ (b : ℝ) ^ i) (-(m : ℤ)) (n + m), h_top]

theorem thetaMax_pos {b : ℕ} (hb : 2 ≤ b) (n m : ℕ) :
    0 < thetaMax b n m := by
  rw [thetaMax]
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  refine Finset.sum_pos (fun i _ ↦ ?_) (digitIndices_nonempty n m)
  have hbi : (0 : ℝ) < (b : ℝ) ^ i := by positivity
  nlinarith

/-- For every base `b ≥ 2` and resolution `(n, m)`, `thetaMax b n m = b^{n+1} - b^{-m}` differs
strictly from `(b^{n+1} - b^{-m})(1 - b^{-1})`, because the factor `b - 1` inside
`∑_{i=-m}^n (b - 1) b^i` already cancels the denominator `b - 1` of the geometric series
`∑_{i=-m}^n b^i = (b^{n+1} - b^{-m}) / (b - 1)`. -/
theorem thetaMax_ne_paper_factor {b : ℕ} (hb : 2 ≤ b) (n m : ℕ) :
    thetaMax b n m ≠ ((b : ℝ) ^ ((n : ℤ) + 1) - (b : ℝ) ^ (-(m : ℤ))) * (1 - (b : ℝ)⁻¹) := by
  have h_pos : 0 < thetaMax b n m := thetaMax_pos hb n m
  rw [← thetaMax_eq_zpow_sub hb n m]
  intro h_eq
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  have h_inv_pos : (0 : ℝ) < (b : ℝ)⁻¹ := inv_pos.mpr hb_pos
  have h_zero : thetaMax b n m * (b : ℝ)⁻¹ = 0 := by linarith
  have h_mul_pos : (0 : ℝ) < thetaMax b n m * (b : ℝ)⁻¹ := mul_pos h_pos h_inv_pos
  linarith

/-- The maximal valid scalar digit sequence for base `b` and resolution `(n, m)`, assigning
`b - 1` to every `i ∈ digitIndices n m` and `0` elsewhere. -/
def maxScalarDigits (b n m : ℕ) (i : ℤ) : ℕ :=
  if i ∈ digitIndices n m then b - 1 else 0

theorem isValidScalarDigits_maxScalarDigits {b : ℕ} (hb : 1 ≤ b) (n m : ℕ) :
    IsValidScalarDigits b n m (maxScalarDigits b n m) := by
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ by simp [maxScalarDigits, hi]⟩
  simp only [maxScalarDigits, hi, ↓reduceIte]; omega

@[simp, grind =]
theorem scalarDigitEval_maxScalarDigits {b : ℕ} (hb : 1 ≤ b) (n m : ℕ) :
    scalarDigitEval b n m (maxScalarDigits b n m) = thetaMax b n m :=
  Finset.sum_congr rfl (fun i hi ↦ by simp [maxScalarDigits, hi, Nat.cast_sub hb])

theorem thetaMin_mem_scalarDigitLattice {b : ℕ} (hb : 1 ≤ b) (n m : ℕ) :
    thetaMin ∈ scalarDigitLattice b n m :=
  zero_mem_scalarDigitLattice hb n m

theorem thetaMax_mem_scalarDigitLattice {b : ℕ} (hb : 1 ≤ b) (n m : ℕ) :
    thetaMax b n m ∈ scalarDigitLattice b n m := by
  rw [mem_scalarDigitLattice_iff]
  exact ⟨maxScalarDigits b n m, isValidScalarDigits_maxScalarDigits hb n m,
    scalarDigitEval_maxScalarDigits hb n m⟩

/-- Every representable scalar value in `scalarDigitLattice b n m` lies in the closed interval
`[thetaMin, thetaMax b n m]`. -/
theorem bounds_of_mem_scalarDigitLattice {b : ℕ} (hb : 1 ≤ b) {n m : ℕ} {val : ℝ}
    (h : val ∈ scalarDigitLattice b n m) :
    thetaMin ≤ val ∧ val ≤ thetaMax b n m := by
  rw [mem_scalarDigitLattice_iff] at h
  rcases h with ⟨y, hy, rfl⟩
  refine ⟨scalarDigitEval_nonneg b n m y, ?_⟩
  rw [scalarDigitEval, thetaMax]
  apply Finset.sum_le_sum
  intro i hi
  have hyi : y i ≤ b - 1 := Nat.le_sub_one_of_lt (hy.1 i hi)
  have hyi_real : (y i : ℝ) ≤ ((b - 1 : ℕ) : ℝ) := by exact_mod_cast hyi
  rw [Nat.cast_sub hb, Nat.cast_one] at hyi_real
  have hbi : (0 : ℝ) ≤ (b : ℝ) ^ i := by positivity
  exact mul_le_mul_of_nonneg_right hyi_real hbi

/-- An `M`-component digit table `y : Fin M → ℤ → ℕ` is valid for base `b` and resolution `(n, m)`
if each component `y k` is a valid scalar digit sequence. -/
def IsValidVecDigits (M b n m : ℕ) (y : Fin M → ℤ → ℕ) : Prop :=
  ∀ k : Fin M, IsValidScalarDigits b n m (y k)

theorem isValidVecDigits_iff {M b n m : ℕ} {y : Fin M → ℤ → ℕ} :
    IsValidVecDigits M b n m y ↔ ∀ k : Fin M, IsValidScalarDigits b n m (y k) :=
  Iff.rfl

theorem isValidVecDigits_zero {M b : ℕ} (hb : 1 ≤ b) (n m : ℕ) :
    IsValidVecDigits M b n m (fun _ _ ↦ 0) :=
  fun _ ↦ isValidScalarDigits_zero hb n m

/-- Componentwise base-`b` evaluation of an `M`-dimensional digit table `y : Fin M → ℤ → ℕ`
into `EuclideanSpace ℝ (Fin M)`. -/
noncomputable def vecDigitEval (M b n m : ℕ) (y : Fin M → ℤ → ℕ) :
    EuclideanSpace ℝ (Fin M) :=
  (WithLp.equiv 2 (Fin M → ℝ)).symm (fun k ↦ scalarDigitEval b n m (y k))

@[simp, grind =]
theorem vecDigitEval_apply (M b n m : ℕ) (y : Fin M → ℤ → ℕ) (k : Fin M) :
    (vecDigitEval M b n m y) k = scalarDigitEval b n m (y k) := by rfl

@[simp, grind =]
theorem vecDigitEval_zero (M b n m : ℕ) :
    vecDigitEval M b n m (fun _ _ ↦ 0) = 0 := by
  ext k; simp

/-- For base `b ≥ 2`, `vecDigitEval M b n m` is injective on valid `M`-dimensional digit tables. -/
theorem vecDigitEval_injective {M b n m : ℕ} (hb : 2 ≤ b) {y₁ y₂ : Fin M → ℤ → ℕ}
    (hy₁ : IsValidVecDigits M b n m y₁) (hy₂ : IsValidVecDigits M b n m y₂)
    (h : vecDigitEval M b n m y₁ = vecDigitEval M b n m y₂) :
    y₁ = y₂ := by
  funext k
  apply scalarDigitEval_injective hb (hy₁ k) (hy₂ k)
  simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin M) ↦ v k) h

/-- The finite set of all valid `M`-dimensional digit tables `y : Fin M → ℤ → ℕ` for base `b`
and resolution `(n, m)`. -/
def validVecDigitFinset (M b n m : ℕ) : Finset (Fin M → ℤ → ℕ) :=
  Fintype.piFinset (fun _ : Fin M ↦ validScalarDigitFinset b n m)

@[simp, grind =]
theorem mem_validVecDigitFinset {M b n m : ℕ} {y : Fin M → ℤ → ℕ} :
    y ∈ validVecDigitFinset M b n m ↔ IsValidVecDigits M b n m y := by
  simp [validVecDigitFinset, Fintype.mem_piFinset, IsValidVecDigits]

@[simp, grind =]
theorem card_validVecDigitFinset (M b n m : ℕ) :
    (validVecDigitFinset M b n m).card = b ^ (M * digitDepth n m) := by
  rw [validVecDigitFinset, Fintype.card_piFinset]
  simp [card_validScalarDigitFinset, ← pow_mul, mul_comm]

/-- The `M`-dimensional segmented output space `𝒴_{b,n,m}^M ⊂ EuclideanSpace ℝ (Fin M)`. -/
noncomputable def segmentedSpace (M b n m : ℕ) : Finset (EuclideanSpace ℝ (Fin M)) :=
  (validVecDigitFinset M b n m).image (vecDigitEval M b n m)

theorem segmentedSpace_def (M b n m : ℕ) :
    segmentedSpace M b n m =
      (validVecDigitFinset M b n m).image (vecDigitEval M b n m) := by rfl

@[simp, grind =]
theorem mem_segmentedSpace_iff {M b n m : ℕ} {v : EuclideanSpace ℝ (Fin M)} :
    v ∈ segmentedSpace M b n m ↔ ∀ k : Fin M, v k ∈ scalarDigitLattice b n m := by
  rw [segmentedSpace, Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩ k
    rw [vecDigitEval_apply, mem_scalarDigitLattice_iff]
    exact ⟨y k, (mem_validVecDigitFinset.mp hy) k, rfl⟩
  · intro hv
    choose y hy h_eval using fun k ↦ mem_scalarDigitLattice_iff.mp (hv k)
    refine ⟨y, mem_validVecDigitFinset.mpr hy, ?_⟩
    ext k; simpa using h_eval k

theorem card_segmentedSpace {M b n m : ℕ} (hb : 2 ≤ b) :
    (segmentedSpace M b n m).card = b ^ (M * digitDepth n m) := by
  rw [segmentedSpace, Finset.card_image_of_injOn, card_validVecDigitFinset]
  intro y₁ hy₁ y₂ hy₂ h_eq
  rw [Finset.mem_coe, mem_validVecDigitFinset] at hy₁ hy₂
  exact vecDigitEval_injective hb hy₁ hy₂ h_eq

theorem zero_mem_segmentedSpace {M b n m : ℕ} (hb : 1 ≤ b) :
    (0 : EuclideanSpace ℝ (Fin M)) ∈ segmentedSpace M b n m := by
  rw [mem_segmentedSpace_iff]
  intro k; simpa using zero_mem_scalarDigitLattice hb n m

theorem segmentedSpace_nonempty {M b n m : ℕ} (hb : 1 ≤ b) :
    (segmentedSpace M b n m).Nonempty :=
  ⟨0, zero_mem_segmentedSpace hb⟩

/-! ### 3. Signed Digit Expansion and Mixed-Base Digit Lattice -/

/-- The signed digit range `{-⌊b/2⌋, ..., ⌊(b-1)/2⌋}` for base `b`. -/
def signedDigitRange (b : ℕ) : Finset ℤ :=
  Finset.Icc (-((b : ℤ) / 2)) (((b : ℤ) - 1) / 2)

@[simp, grind =]
theorem mem_signedDigitRange {b : ℕ} {d : ℤ} :
    d ∈ signedDigitRange b ↔ -((b : ℤ) / 2) ≤ d ∧ d ≤ ((b : ℤ) - 1) / 2 :=
  Finset.mem_Icc

theorem zero_mem_signedDigitRange {b : ℕ} (hb : 1 ≤ b) :
    (0 : ℤ) ∈ signedDigitRange b := by
  rw [mem_signedDigitRange]; omega

/-- A signed scalar digit sequence `y : ℤ → ℤ` is valid for base `b` and resolution `(n, m)`
if `y i ∈ signedDigitRange b` for all `i ∈ digitIndices n m` and `y i = 0` outside
`digitIndices n m`. -/
def IsValidSignedDigits (b n m : ℕ) (y : ℤ → ℤ) : Prop :=
  (∀ i ∈ digitIndices n m, y i ∈ signedDigitRange b) ∧ (∀ i ∉ digitIndices n m, y i = 0)

theorem isValidSignedDigits_iff {b n m : ℕ} {y : ℤ → ℤ} :
    IsValidSignedDigits b n m y ↔
      (∀ i ∈ digitIndices n m, y i ∈ signedDigitRange b) ∧ (∀ i ∉ digitIndices n m, y i = 0) :=
  Iff.rfl

/-- Base-`b` evaluation of a signed digit sequence `y : ℤ → ℤ` over resolution `(n, m)`. -/
noncomputable def signedScalarEval (b n m : ℕ) (y : ℤ → ℤ) : ℝ :=
  ∑ i ∈ digitIndices n m, (y i : ℝ) * (b : ℝ) ^ i

theorem signedScalarEval_def (b n m : ℕ) (y : ℤ → ℤ) :
    signedScalarEval b n m y = ∑ i ∈ digitIndices n m, (y i : ℝ) * (b : ℝ) ^ i := by rfl

/-- The minimum value representable by a signed base-`b` digit expansion of resolution `(n, m)`,
`θ_min^{signed} = - ∑_{i=-m}^n ⌊b/2⌋ b^i`. -/
noncomputable def thetaMinSigned (b n m : ℕ) : ℝ :=
  - ∑ i ∈ digitIndices n m, (((b : ℤ) / 2 : ℤ) : ℝ) * (b : ℝ) ^ i

/-- The maximum value representable by a signed base-`b` digit expansion of resolution `(n, m)`,
`θ_max^{signed} = ∑_{i=-m}^n ⌊(b-1)/2⌋ b^i`. -/
noncomputable def thetaMaxSigned (b n m : ℕ) : ℝ :=
  ∑ i ∈ digitIndices n m, ((((b : ℤ) - 1) / 2 : ℤ) : ℝ) * (b : ℝ) ^ i

/-- Every valid signed base-`b` digit expansion evaluates inside
`[thetaMinSigned b n m, thetaMaxSigned b n m]`. -/
theorem bounds_of_isValidSignedDigits {b n m : ℕ} {y : ℤ → ℤ}
    (hy : IsValidSignedDigits b n m y) :
    thetaMinSigned b n m ≤ signedScalarEval b n m y ∧
      signedScalarEval b n m y ≤ thetaMaxSigned b n m := by
  rw [thetaMinSigned, thetaMaxSigned, signedScalarEval, ← Finset.sum_neg_distrib]
  have hbi : ∀ i : ℤ, (0 : ℝ) ≤ (b : ℝ) ^ i := fun i ↦ by positivity
  refine ⟨Finset.sum_le_sum (fun i hi ↦ ?_), Finset.sum_le_sum (fun i hi ↦ ?_)⟩
  · have h_mem := (mem_signedDigitRange.mp (hy.1 i hi)).1
    have h_real : -(((b : ℤ) / 2 : ℤ) : ℝ) ≤ (y i : ℝ) := by exact_mod_cast h_mem
    simpa [neg_mul] using mul_le_mul_of_nonneg_right h_real (hbi i)
  · have h_mem := (mem_signedDigitRange.mp (hy.1 i hi)).2
    have h_real : (y i : ℝ) ≤ ((((b : ℤ) - 1) / 2 : ℤ) : ℝ) := by exact_mod_cast h_mem
    exact mul_le_mul_of_nonneg_right h_real (hbi i)

/-- The lower signed endpoint `thetaMinSigned b n m` is attained by a valid signed digit sequence
whenever `1 ≤ b`. -/
theorem exists_isValidSignedDigits_thetaMinSigned {b : ℕ} (hb : 1 ≤ b) (n m : ℕ) :
    ∃ y : ℤ → ℤ, IsValidSignedDigits b n m y ∧ signedScalarEval b n m y = thetaMinSigned b n m := by
  refine ⟨fun i ↦ if i ∈ digitIndices n m then -((b : ℤ) / 2) else 0, ⟨?_, ?_⟩, ?_⟩
  · intro i hi; simp only [hi, ↓reduceIte, mem_signedDigitRange]; omega
  · intro i hi; simp [hi]
  · rw [signedScalarEval, thetaMinSigned, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun i hi ↦ by simp [hi])

/-- The upper signed endpoint `thetaMaxSigned b n m` is attained by a valid signed digit sequence
whenever `1 ≤ b`. -/
theorem exists_isValidSignedDigits_thetaMaxSigned {b : ℕ} (hb : 1 ≤ b) (n m : ℕ) :
    ∃ y : ℤ → ℤ, IsValidSignedDigits b n m y ∧ signedScalarEval b n m y = thetaMaxSigned b n m := by
  refine ⟨fun i ↦ if i ∈ digitIndices n m then ((b : ℤ) - 1) / 2 else 0, ⟨?_, ?_⟩, ?_⟩
  · intro i hi; simp only [hi, ↓reduceIte, mem_signedDigitRange]; omega
  · intro i hi; simp [hi]
  · rw [signedScalarEval, thetaMaxSigned]
    exact Finset.sum_congr rfl (fun i hi ↦ by simp [hi])

/-- When the digit base `b` is odd, the signed representable interval is exactly symmetric about
zero: `thetaMinSigned b n m = - thetaMaxSigned b n m`. -/
theorem thetaMinSigned_eq_neg_thetaMaxSigned_of_odd {b : ℕ} (hb : Odd b) (n m : ℕ) :
    thetaMinSigned b n m = - thetaMaxSigned b n m := by
  rcases hb with ⟨k, rfl⟩
  have h_div : ((2 * k + 1 : ℕ) : ℤ) / 2 = (((2 * k + 1 : ℕ) : ℤ) - 1) / 2 := by omega
  rw [thetaMinSigned, thetaMaxSigned, neg_inj]
  apply Finset.sum_congr rfl
  intro i _
  rw [h_div]

/-- An `M`-component digit table `y : Fin M → ℤ → ℕ` is valid for a heterogeneous mixed-base
assignment `b : Fin M → ℤ → ℕ` and resolution `(n, m)` if `y k i < b k i` for all
`i ∈ digitIndices n m` and `y k i = 0` outside `digitIndices n m`. -/
def IsValidMixedDigits (M n m : ℕ) (b : Fin M → ℤ → ℕ) (y : Fin M → ℤ → ℕ) : Prop :=
  ∀ k : Fin M, (∀ i ∈ digitIndices n m, y k i < b k i) ∧ (∀ i ∉ digitIndices n m, y k i = 0)

theorem isValidMixedDigits_iff {M n m : ℕ} {b : Fin M → ℤ → ℕ} {y : Fin M → ℤ → ℕ} :
    IsValidMixedDigits M n m b y ↔
      ∀ k : Fin M, (∀ i ∈ digitIndices n m, y k i < b k i) ∧ (∀ i ∉ digitIndices n m, y k i = 0) :=
  Iff.rfl

/-- Evaluation of a mixed-base digit table `y : Fin M → ℤ → ℕ` with base matrix
`b : Fin M → ℤ → ℕ` into `EuclideanSpace ℝ (Fin M)`. -/
noncomputable def mixedVecDigitEval (M n m : ℕ) (b : Fin M → ℤ → ℕ) (y : Fin M → ℤ → ℕ) :
    EuclideanSpace ℝ (Fin M) :=
  (WithLp.equiv 2 (Fin M → ℝ)).symm
    (fun k ↦ ∑ i ∈ digitIndices n m, (y k i : ℝ) * (b k i : ℝ) ^ i)

@[simp, grind =]
theorem mixedVecDigitEval_apply (M n m : ℕ) (b : Fin M → ℤ → ℕ) (y : Fin M → ℤ → ℕ) (k : Fin M) :
    (mixedVecDigitEval M n m b y) k =
      ∑ i ∈ digitIndices n m, (y k i : ℝ) * (b k i : ℝ) ^ i := by rfl

/-- The finite set of valid mixed-base scalar digit sequences for a single component base schedule
`bk : ℤ → ℕ`. -/
private def validMixedComponentFinset (n m : ℕ) (bk : ℤ → ℕ) : Finset (ℤ → ℕ) :=
  (Fintype.piFinset (fun i : ↥(digitIndices n m) ↦ Finset.range (bk i.1))).map
    ⟨extendScalarDigits n m, extendScalarDigits_injective n m⟩

/-- The finite set of all valid mixed-base digit tables `y : Fin M → ℤ → ℕ` for resolution `(n, m)`
and base assignment `b : Fin M → ℤ → ℕ`. -/
def validMixedDigitFinset (M n m : ℕ) (b : Fin M → ℤ → ℕ) : Finset (Fin M → ℤ → ℕ) :=
  Fintype.piFinset (fun k : Fin M ↦ validMixedComponentFinset n m (b k))

@[simp, grind =]
theorem mem_validMixedDigitFinset {M n m : ℕ} {b : Fin M → ℤ → ℕ} {y : Fin M → ℤ → ℕ} :
    y ∈ validMixedDigitFinset M n m b ↔ IsValidMixedDigits M n m b y := by
  rw [validMixedDigitFinset, Fintype.mem_piFinset, isValidMixedDigits_iff]
  refine forall_congr' (fun k ↦ ?_)
  rw [validMixedComponentFinset, Finset.mem_map]
  constructor
  · rintro ⟨f, hf, hfk⟩
    rw [← hfk]
    rw [Fintype.mem_piFinset] at hf
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ by simp [extendScalarDigits, hi]⟩
    simpa [extendScalarDigits, hi] using Finset.mem_range.mp (hf ⟨i, hi⟩)
  · rintro ⟨h_lt, h_zero⟩
    refine ⟨fun i ↦ y k i.1,
      Fintype.mem_piFinset.mpr (fun ⟨i, hi⟩ ↦ Finset.mem_range.mpr (h_lt i hi)), ?_⟩
    funext i
    by_cases hi : i ∈ digitIndices n m
    · simp [extendScalarDigits, hi]
    · simp [extendScalarDigits, hi, h_zero i hi]

/-- The total number of valid mixed-base digit configurations is
`∏_{k=1}^M ∏_{i=-m}^n b_{k,i}`. -/
@[simp, grind =]
theorem card_validMixedDigitFinset (M n m : ℕ) (b : Fin M → ℤ → ℕ) :
    (validMixedDigitFinset M n m b).card =
      ∏ k : Fin M, ∏ i ∈ digitIndices n m, b k i := by
  rw [validMixedDigitFinset, Fintype.card_piFinset]
  apply Finset.prod_congr rfl
  intro k _
  rw [validMixedComponentFinset, Finset.card_map, Fintype.card_piFinset]
  simp only [Finset.card_range, Finset.univ_eq_attach]
  exact Finset.prod_attach (digitIndices n m) (fun i ↦ b k i)

/-- The mixed-base segmented output space `𝒴^{mix} ⊂ EuclideanSpace ℝ (Fin M)`. -/
noncomputable def mixedSegmentedSpace (M n m : ℕ) (b : Fin M → ℤ → ℕ) :
    Finset (EuclideanSpace ℝ (Fin M)) :=
  (validMixedDigitFinset M n m b).image (mixedVecDigitEval M n m b)

/-- The cardinality of the mixed-base segmented output space is at most
`∏_{k=1}^M ∏_{i=-m}^n b_{k,i}`. -/
theorem card_mixedSegmentedSpace_le (M n m : ℕ) (b : Fin M → ℤ → ℕ) :
    (mixedSegmentedSpace M n m b).card ≤
      ∏ k : Fin M, ∏ i ∈ digitIndices n m, b k i := by
  rw [← card_validMixedDigitFinset M n m b]; exact Finset.card_image_le

/-- When each component `k : Fin M` uses a uniform base `b k ≥ 2` across all digit layers,
the mixed-base evaluation is injective and `mixedSegmentedSpace` has exact cardinality
`∏_{k=1}^M ∏_{i=-m}^n b_k`. -/
theorem card_mixedSegmentedSpace_of_componentBase {M n m : ℕ} (b : Fin M → ℕ)
    (hb : ∀ k : Fin M, 2 ≤ b k) :
    (mixedSegmentedSpace M n m (fun k _ ↦ b k)).card =
      ∏ k : Fin M, ∏ _i ∈ digitIndices n m, b k := by
  rw [mixedSegmentedSpace, Finset.card_image_of_injOn, card_validMixedDigitFinset]
  intro y₁ hy₁ y₂ hy₂ h_eq
  rw [Finset.mem_coe, mem_validMixedDigitFinset] at hy₁ hy₂
  funext k
  apply scalarDigitEval_injective (hb k) (hy₁ k) (hy₂ k)
  simpa [scalarDigitEval] using congr_arg (fun v : EuclideanSpace ℝ (Fin M) ↦ v k) h_eq

/-- When heterogeneous bases vary across digit layers within the same component, distinct valid
digit configurations can evaluate to the same real vector: for `M = 1, n = 1, m = 0` with
`b 0 0 = 4` and `b 0 1 = 2`, `(mixedSegmentedSpace 1 1 0 b).card = 6 < 8 = ∏ k, ∏ i, b k i`
because `(2, 0)` and `(0, 1)` both evaluate to `2` while `(3, 0)` and `(1, 1)` both evaluate to
`3`. -/
theorem card_mixedSegmentedSpace_lt_prod_counterexample :
    let b : Fin 1 → ℤ → ℕ := fun _ i ↦ if i = 0 then 4 else 2
    (∀ k : Fin 1, ∀ i ∈ digitIndices 1 0, 2 ≤ b k i) ∧
    (∏ k : Fin 1, ∏ i ∈ digitIndices 1 0, b k i) = 8 ∧
    (mixedSegmentedSpace 1 1 0 b).card = 6 ∧
    (mixedSegmentedSpace 1 1 0 b).card < ∏ k : Fin 1, ∏ i ∈ digitIndices 1 0, b k i := by
  intro b
  have hI : digitIndices 1 0 = ({0, 1} : Finset ℤ) := by
    ext i; simp only [mem_digitIndices, Finset.mem_insert, Finset.mem_singleton]; omega
  have hb_ge : ∀ k : Fin 1, ∀ i ∈ digitIndices 1 0, 2 ≤ b k i := by
    intro k i _; dsimp [b]; split_ifs <;> omega
  have h_prod : (∏ k : Fin 1, ∏ i ∈ digitIndices 1 0, b k i) = 8 := by
    rw [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton, hI,
      Finset.prod_pair (by decide)]
    decide
  let embed : Fin 6 → EuclideanSpace ℝ (Fin 1) :=
    fun r ↦ (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ ↦ (r.1 : ℝ))
  have h_embed_inj : Function.Injective embed := by
    intro r₁ r₂ h_eq
    have h0 : (r₁.1 : ℝ) = (r₂.1 : ℝ) :=
      congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h_eq
    exact Fin.ext (Nat.cast_inj.mp h0)
  have h_set_eq : mixedSegmentedSpace 1 1 0 b = Finset.univ.map ⟨embed, h_embed_inj⟩ := by
    ext v
    simp only [mixedSegmentedSpace, Finset.mem_image, mem_validMixedDigitFinset,
      isValidMixedDigits_iff, Finset.mem_map, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hy0 : y 0 0 < 4 := by
        simpa [b] using (hy 0).1 0 (by rw [mem_digitIndices]; omega)
      have hy1 : y 0 1 < 2 := by
        simpa [b] using (hy 0).1 1 (by rw [mem_digitIndices]; omega)
      have h_eval : mixedVecDigitEval 1 1 0 b y 0 = ((y 0 0 + 2 * y 0 1 : ℕ) : ℝ) := by
        rw [mixedVecDigitEval_apply, hI, Finset.sum_pair (by decide)]
        dsimp [b]; push_cast; norm_num; ring
      refine ⟨⟨y 0 0 + 2 * y 0 1, by omega⟩, ?_⟩
      ext k; fin_cases k
      simpa [embed] using h_eval.symm
    · rintro ⟨r, rfl⟩
      let y : Fin 1 → ℤ → ℕ :=
        fun _ i ↦
          if i = 0 then (if r.1 ≤ 3 then r.1 else r.1 - 2)
          else if i = 1 then (if r.1 ≤ 3 then 0 else 1)
          else 0
      refine ⟨y, ?_, ?_⟩
      · intro k; fin_cases k
        refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
        · rw [hI, Finset.mem_insert, Finset.mem_singleton] at hi
          have hr : r.1 < 6 := r.2
          rcases hi with rfl | rfl <;> dsimp [y, b] <;> split_ifs <;> omega
        · rw [hI, Finset.mem_insert, Finset.mem_singleton] at hi
          push Not at hi
          simp [y, hi.1, hi.2]
      · ext k; fin_cases k
        rw [mixedVecDigitEval_apply, hI, Finset.sum_pair (by decide)]
        fin_cases r <;> simp [y, b, embed] <;> norm_num
  have h_card : (mixedSegmentedSpace 1 1 0 b).card = 6 := by
    rw [h_set_eq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  exact ⟨hb_ge, h_prod, h_card, by omega⟩

/-! ### 4. Quantum Neural Network Output Model and Empirical Digit Distribution -/

/-- A discrete probability distribution family `P : ℝ^L → PMF (ℝ^M)` is a valid QNN output
distribution over the segmented space `𝒴_{b,n,m}^M` if for every input observation `x ∈ ℝ^L`,
the support `(P x).support` is contained in `segmentedSpace M b n m`. -/
def IsQNNOutputDistribution {L M : ℕ} (b n m : ℕ)
    (P : EuclideanSpace ℝ (Fin L) → PMF (EuclideanSpace ℝ (Fin M))) : Prop :=
  ∀ x : EuclideanSpace ℝ (Fin L),
    (P x).support ⊆ (segmentedSpace M b n m : Set (EuclideanSpace ℝ (Fin M)))

theorem isQNNOutputDistribution_iff {L M b n m : ℕ}
    {P : EuclideanSpace ℝ (Fin L) → PMF (EuclideanSpace ℝ (Fin M))} :
    IsQNNOutputDistribution b n m P ↔
      ∀ x : EuclideanSpace ℝ (Fin L),
        (P x).support ⊆ (segmentedSpace M b n m : Set (EuclideanSpace ℝ (Fin M))) :=
  Iff.rfl

/-- Every QNN output distribution assigns probability `0` to points outside
`segmentedSpace M b n m`. -/
theorem IsQNNOutputDistribution.apply_eq_zero_of_notMem {L M b n m : ℕ}
    {P : EuclideanSpace ℝ (Fin L) → PMF (EuclideanSpace ℝ (Fin M))}
    (hP : IsQNNOutputDistribution b n m P) (x : EuclideanSpace ℝ (Fin L))
    {y : EuclideanSpace ℝ (Fin M)} (hy : y ∉ segmentedSpace M b n m) :
    P x y = 0 := by
  rw [PMF.apply_eq_zero_iff]
  intro h_mem
  exact hy (Finset.mem_coe.mp (hP x h_mem))

/-- Any lattice-valued QNN predictor `N : ℝ^L → ℝ^M` with `N x ∈ segmentedSpace M b n m` induces a
valid point-mass QNN output distribution `x ↦ PMF.pure (N x)`. -/
theorem isQNNOutputDistribution_pure {L M b n m : ℕ}
    {N : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin M)}
    (hN : ∀ x, N x ∈ segmentedSpace M b n m) :
    IsQNNOutputDistribution b n m (fun x ↦ PMF.pure (N x)) := by
  intro x y hy
  rw [(PMF.mem_support_pure_iff (N x) y).mp hy]
  exact Finset.mem_coe.mpr (hN x)

/-- The empirical frequency `f^{(j)}_{k,i} = (1 / R) ∑_{r=1}^R 𝕀[samples r = j]` of digit outcome
`j` across `R` repeated quantum register measurements. -/
noncomputable def empiricalFreq (R : ℕ) (samples : Fin R → ℕ) (j : ℕ) : ℝ :=
  ((Finset.univ.filter (fun r : Fin R ↦ samples r = j)).card : ℝ) / (R : ℝ)

theorem empiricalFreq_def (R : ℕ) (samples : Fin R → ℕ) (j : ℕ) :
    empiricalFreq R samples j =
      ((Finset.univ.filter (fun r : Fin R ↦ samples r = j)).card : ℝ) / (R : ℝ) := by rfl

theorem empiricalFreq_nonneg (R : ℕ) (samples : Fin R → ℕ) (j : ℕ) :
    0 ≤ empiricalFreq R samples j := by
  unfold empiricalFreq; positivity

theorem empiricalFreq_le_one (R : ℕ) (samples : Fin R → ℕ) (j : ℕ) :
    empiricalFreq R samples j ≤ 1 := by
  unfold empiricalFreq
  rcases eq_or_ne R 0 with rfl | hR
  · simp
  · have h_card : (Finset.univ.filter (fun r : Fin R ↦ samples r = j)).card ≤ R := by
      simpa using Finset.card_filter_le (Finset.univ : Finset (Fin R))
        (fun r : Fin R ↦ samples r = j)
    have hR_pos : (0 : ℝ) < (R : ℝ) := by positivity
    rw [div_le_one hR_pos]; exact_mod_cast h_card

/-- Across all outcomes `j ∈ {0, ..., b - 1}`, the empirical measurement frequencies sum to `1`
whenever `R > 0` and every sample outcome lies in `{0, ..., b - 1}`. -/
theorem sum_empiricalFreq_eq_one {R b : ℕ} (hR : 0 < R) (samples : Fin R → ℕ)
    (h_bound : ∀ r : Fin R, samples r < b) :
    ∑ j ∈ Finset.range b, empiricalFreq R samples j = 1 := by
  unfold empiricalFreq
  rw [← Finset.sum_div, ← Nat.cast_sum]
  have h_sum : ∑ j ∈ Finset.range b,
      (Finset.univ.filter (fun r : Fin R ↦ samples r = j)).card = R := by
    have h_maps : ∀ r ∈ (Finset.univ : Finset (Fin R)), samples r ∈ Finset.range b :=
      fun r _ ↦ Finset.mem_range.mpr (h_bound r)
    simpa using (Finset.card_eq_sum_card_fiberwise h_maps).symm
  have hR_ne : (R : ℝ) ≠ 0 := by positivity
  rw [h_sum, div_self hR_ne]

/-- Candidate digit subset `C_{k,i} = {j ∈ {0, ..., b - 1} | freq j ≥ τ}` extracted from a
digit distribution `freq : ℕ → ℝ` by probability thresholding at `τ`. -/
noncomputable def thresholdCandidates (b : ℕ) (freq : ℕ → ℝ) (τ : ℝ) : Finset ℕ :=
  (Finset.range b).filter (fun j ↦ τ ≤ freq j)

@[simp, grind =]
theorem mem_thresholdCandidates {b : ℕ} {freq : ℕ → ℝ} {τ : ℝ} {j : ℕ} :
    j ∈ thresholdCandidates b freq τ ↔ j < b ∧ τ ≤ freq j := by
  simp [thresholdCandidates]

theorem thresholdCandidates_subset_range (b : ℕ) (freq : ℕ → ℝ) (τ : ℝ) :
    thresholdCandidates b freq τ ⊆ Finset.range b :=
  Finset.filter_subset _ _

/-! ### 5. Forward Model, Weighted Error, Regularization, Perturbation, and Local Injectivity -/

/-- Weighted forward prediction error `E(y) = (F(y) - x)ᵀ W (F(y) - x)` for forward model
`F : ℝ^M → ℝ^L`, observed target `x ∈ ℝ^L`, and weighting matrix `W ∈ ℝ^{L × L}`. -/
noncomputable def weightedError {M L : ℕ}
    (F : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin L))
    (x : EuclideanSpace ℝ (Fin L)) (W : Matrix (Fin L) (Fin L) ℝ)
    (y : EuclideanSpace ℝ (Fin M)) : ℝ :=
  dotProduct (F y - x).ofLp (W.mulVec (F y - x).ofLp)

theorem weightedError_def {M L : ℕ}
    (F : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin L))
    (x : EuclideanSpace ℝ (Fin L)) (W : Matrix (Fin L) (Fin L) ℝ)
    (y : EuclideanSpace ℝ (Fin M)) :
    weightedError F x W y = dotProduct (F y - x).ofLp (W.mulVec (F y - x).ofLp) := by rfl

/-- Standard squared Euclidean prediction error `E(y) = ‖F(y) - x‖²`. -/
noncomputable def forwardError {M L : ℕ}
    (F : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin L))
    (x : EuclideanSpace ℝ (Fin L)) (y : EuclideanSpace ℝ (Fin M)) : ℝ :=
  ‖F y - x‖ ^ 2

theorem forwardError_def {M L : ℕ}
    (F : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin L))
    (x : EuclideanSpace ℝ (Fin L)) (y : EuclideanSpace ℝ (Fin M)) :
    forwardError F x y = ‖F y - x‖ ^ 2 := by rfl

theorem forwardError_nonneg {M L : ℕ}
    (F : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin L))
    (x : EuclideanSpace ℝ (Fin L)) (y : EuclideanSpace ℝ (Fin M)) :
    0 ≤ forwardError F x y := sq_nonneg _

@[simp, grind =]
theorem forwardError_eq_zero_iff {M L : ℕ}
    (F : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin L))
    (x : EuclideanSpace ℝ (Fin L)) (y : EuclideanSpace ℝ (Fin M)) :
    forwardError F x y = 0 ↔ F y = x := by
  rw [forwardError, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]

/-- When `W = I`, the weighted error functional reduces to the squared Euclidean error
`‖F(y) - x‖²`. -/
@[simp, grind =]
theorem weightedError_one_eq_forwardError {M L : ℕ}
    (F : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin L))
    (x : EuclideanSpace ℝ (Fin L)) (y : EuclideanSpace ℝ (Fin M)) :
    weightedError F x 1 y = forwardError F x y := by
  rw [weightedError, Matrix.one_mulVec, forwardError, EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl (fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq])

/-- For a positive semi-definite matrix `W`, the weighted forward error is non-negative. -/
theorem weightedError_nonneg {M L : ℕ}
    (F : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin L))
    (x : EuclideanSpace ℝ (Fin L)) {W : Matrix (Fin L) (Fin L) ℝ}
    (hW : W.PosSemidef) (y : EuclideanSpace ℝ (Fin M)) :
    0 ≤ weightedError F x W y :=
  hW.dotProduct_mulVec_nonneg (F y - x).ofLp

/-- Under forward model continuity (`Continuous F`), the squared Euclidean prediction error
`forwardError F x` is continuous on `EuclideanSpace ℝ (Fin M)`. -/
theorem continuous_forwardError {M L : ℕ}
    {F : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin L)}
    (hF : Continuous F) (x : EuclideanSpace ℝ (Fin L)) :
    Continuous (forwardError F x) := by
  unfold forwardError
  exact (hF.sub continuous_const).norm.pow 2

/-- Under forward model continuity (`Continuous F`), the weighted prediction error
`weightedError F x W` is continuous on `EuclideanSpace ℝ (Fin M)`. -/
theorem continuous_weightedError {M L : ℕ}
    {F : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin L)}
    (hF : Continuous F) (x : EuclideanSpace ℝ (Fin L)) (W : Matrix (Fin L) (Fin L) ℝ) :
    Continuous (weightedError F x W) := by
  have h_sum_cont : ∀ (s : Finset (Fin L)) (g : Fin L → EuclideanSpace ℝ (Fin M) → ℝ),
      (∀ i ∈ s, Continuous (g i)) → Continuous (fun y ↦ ∑ i ∈ s, g i y) := by
    intro s g
    refine Finset.induction_on s (fun _ ↦ by simpa using continuous_const) ?_
    intro a s ha ih hg
    have ha_cont := hg a (Finset.mem_insert_self a s)
    have hs_cont := ih (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
    have h_add : Continuous (fun y ↦ g a y + ∑ i ∈ s, g i y) := Continuous.add ha_cont hs_cont
    simpa only [Finset.sum_insert ha] using h_add
  unfold weightedError dotProduct Matrix.mulVec
  have h_diff : Continuous (fun y ↦ (F y - x).ofLp) :=
    (PiLp.continuous_ofLp 2 (fun _ : Fin L ↦ ℝ)).comp (hF.sub continuous_const)
  refine h_sum_cont Finset.univ _ (fun i _ ↦ ?_)
  have hi : Continuous (fun y ↦ (F y - x).ofLp i) := (continuous_apply i).comp h_diff
  have hWi : Continuous (fun y ↦ ∑ j : Fin L, W i j * (F y - x).ofLp j) :=
    h_sum_cont Finset.univ _
      (fun j _ ↦ continuous_const.mul ((continuous_apply j).comp h_diff))
  exact hi.mul hWi

/-- Regularized loss functional `L(y) = E(y) + λ R(y)`. -/
def regularizedLoss {M : ℕ} (E R : EuclideanSpace ℝ (Fin M) → ℝ) (lam : ℝ)
    (y : EuclideanSpace ℝ (Fin M)) : ℝ :=
  E y + lam * R y

theorem regularizedLoss_def {M : ℕ} (E R : EuclideanSpace ℝ (Fin M) → ℝ) (lam : ℝ)
    (y : EuclideanSpace ℝ (Fin M)) :
    regularizedLoss E R lam y = E y + lam * R y := by rfl

@[simp, grind =]
theorem regularizedLoss_zero_lam {M : ℕ} (E R : EuclideanSpace ℝ (Fin M) → ℝ)
    (y : EuclideanSpace ℝ (Fin M)) :
    regularizedLoss E R 0 y = E y := by simp [regularizedLoss]

/-- Digitwise weighted `ℓ₁` regularization penalty
`R(y) = ∑_{k=1}^M ∑_{i=-m}^n ω_{k,i} |y_{k,i}|`. -/
noncomputable def digitL1Regularizer {M : ℕ} (n m : ℕ) (ω : Fin M → ℤ → ℝ)
    (y : Fin M → ℤ → ℕ) : ℝ :=
  ∑ k : Fin M, ∑ i ∈ digitIndices n m, ω k i * |(y k i : ℝ)|

theorem digitL1Regularizer_def {M : ℕ} (n m : ℕ) (ω : Fin M → ℤ → ℝ)
    (y : Fin M → ℤ → ℕ) :
    digitL1Regularizer n m ω y =
      ∑ k : Fin M, ∑ i ∈ digitIndices n m, ω k i * |(y k i : ℝ)| := by rfl

theorem digitL1Regularizer_nonneg {M : ℕ} (n m : ℕ) {ω : Fin M → ℤ → ℝ}
    (hω : ∀ k : Fin M, ∀ i : ℤ, 0 ≤ ω k i) (y : Fin M → ℤ → ℕ) :
    0 ≤ digitL1Regularizer n m ω y :=
  Finset.sum_nonneg (fun k _ ↦ Finset.sum_nonneg (fun i _ ↦ mul_nonneg (hω k i) (abs_nonneg _)))

/-- Single-digit perturbation `δ_{k,i}^{(j)}(y)` on an `M`-dimensional digit table
`y : Fin M → ℤ → ℕ`, replacing the digit at component `k` and position `i` with `j` while keeping
all other digits fixed. -/
def perturbDigitTable {M : ℕ} (k : Fin M) (i : ℤ) (j : ℕ) (y : Fin M → ℤ → ℕ) :
    Fin M → ℤ → ℕ :=
  Function.update y k (Function.update (y k) i j)

theorem perturbDigitTable_def {M : ℕ} (k : Fin M) (i : ℤ) (j : ℕ) (y : Fin M → ℤ → ℕ) :
    perturbDigitTable k i j y = Function.update y k (Function.update (y k) i j) := by rfl

@[simp, grind =]
theorem perturbDigitTable_same {M : ℕ} (k : Fin M) (i : ℤ) (j : ℕ) (y : Fin M → ℤ → ℕ) :
    perturbDigitTable k i j y k i = j := by simp [perturbDigitTable]

@[simp, grind =]
theorem perturbDigitTable_of_ne_comp {M : ℕ} {k k' : Fin M} (hk : k' ≠ k)
    (i i' : ℤ) (j : ℕ) (y : Fin M → ℤ → ℕ) :
    perturbDigitTable k i j y k' i' = y k' i' := by simp [perturbDigitTable, hk]

@[simp, grind =]
theorem perturbDigitTable_of_ne_idx {M : ℕ} (k : Fin M) {i i' : ℤ} (hi : i' ≠ i)
    (j : ℕ) (y : Fin M → ℤ → ℕ) :
    perturbDigitTable k i j y k i' = y k i' := by simp [perturbDigitTable, hi]

@[simp, grind =]
theorem perturbDigitTable_idem {M : ℕ} (k : Fin M) (i : ℤ) (j₁ j₂ : ℕ)
    (y : Fin M → ℤ → ℕ) :
    perturbDigitTable k i j₂ (perturbDigitTable k i j₁ y) = perturbDigitTable k i j₂ y := by
  simp [perturbDigitTable]

@[simp, grind =]
theorem perturbDigitTable_self {M : ℕ} (k : Fin M) (i : ℤ) (y : Fin M → ℤ → ℕ) :
    perturbDigitTable k i (y k i) y = y := by simp [perturbDigitTable]

/-- Replacing a single digit at `i ∈ digitIndices n m` by a valid candidate `j < b` preserves
`IsValidVecDigits M b n m`. -/
theorem IsValidVecDigits.perturbDigitTable {M b n m : ℕ} {y : Fin M → ℤ → ℕ}
    (hy : IsValidVecDigits M b n m y) (k : Fin M) {i : ℤ} (hi : i ∈ digitIndices n m)
    {j : ℕ} (hj : j < b) :
    IsValidVecDigits M b n m (Papers.arxiv_2507_00065.perturbDigitTable k i j y) := by
  intro k'
  by_cases hk : k' = k
  · subst hk
    refine ⟨fun i' hi' ↦ ?_, fun i' hi' ↦ ?_⟩
    · by_cases hii : i' = i
      · subst hii; simpa using hj
      · simpa [Papers.arxiv_2507_00065.perturbDigitTable, hii] using (hy k').1 i' hi'
    · have hii : i' ≠ i := fun h ↦ hi' (h ▸ hi)
      simpa [Papers.arxiv_2507_00065.perturbDigitTable, hii] using (hy k').2 i' hi'
  · simpa [Papers.arxiv_2507_00065.perturbDigitTable, hk] using hy k'

/-- Updating digit `(k, i)` to `j` shifts `vecDigitEval` by `(j - y_{k,i}) b^i e_k`. -/
theorem vecDigitEval_perturbDigitTable_sub {M b n m : ℕ} (y : Fin M → ℤ → ℕ)
    (k : Fin M) {i : ℤ} (hi : i ∈ digitIndices n m) (j : ℕ) :
    vecDigitEval M b n m (perturbDigitTable k i j y) - vecDigitEval M b n m y =
      ((j : ℝ) - (y k i : ℝ)) • EuclideanSpace.single k ((b : ℝ) ^ i) := by
  ext k'
  simp only [PiLp.sub_apply, vecDigitEval_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
  by_cases hk : k' = k
  · subst hk
    simp only [↓reduceIte, perturbDigitTable, Function.update_self, scalarDigitEval,
      ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single i]
    · simp [sub_mul]
    · intro i' _ hii; simp [hii]
    · intro hi_not; exact absurd hi hi_not
  · simp [perturbDigitTable, hk]

/-- The Euclidean norm of a single-digit perturbation at layer `i ∈ digitIndices n m` is
`|j - y_{k,i}| b^i`. -/
theorem norm_vecDigitEval_perturbDigitTable_sub {M b n m : ℕ} (hb : 0 < b)
    (y : Fin M → ℤ → ℕ) (k : Fin M) {i : ℤ} (hi : i ∈ digitIndices n m) (j : ℕ) :
    ‖vecDigitEval M b n m (perturbDigitTable k i j y) - vecDigitEval M b n m y‖ =
      |(j : ℝ) - (y k i : ℝ)| * (b : ℝ) ^ i := by
  have hbi : (0 : ℝ) ≤ (b : ℝ) ^ i := by positivity
  rw [vecDigitEval_perturbDigitTable_sub y k hi j, norm_smul, PiLp.norm_single,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hbi]

/-- A forward model `F : ℝ^M → ℝ^L` is digitwise-locally injective on the segmented space
`𝒴_{b,n,m}^M` if every non-trivial single-digit perturbation of a valid digit table alters the
forward prediction `F`. -/
def IsDigitwiseLocallyInjective {M L : ℕ} (b n m : ℕ)
    (F : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin L)) : Prop :=
  ∀ ⦃y : Fin M → ℤ → ℕ⦄, IsValidVecDigits M b n m y →
    ∀ (k : Fin M) ⦃i : ℤ⦄, i ∈ digitIndices n m →
      ∀ ⦃j : ℕ⦄, j < b → j ≠ y k i →
        F (vecDigitEval M b n m (perturbDigitTable k i j y)) ≠ F (vecDigitEval M b n m y)

theorem isDigitwiseLocallyInjective_iff {M L : ℕ} {b n m : ℕ}
    {F : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin L)} :
    IsDigitwiseLocallyInjective b n m F ↔
      ∀ ⦃y : Fin M → ℤ → ℕ⦄, IsValidVecDigits M b n m y →
        ∀ (k : Fin M) ⦃i : ℤ⦄, i ∈ digitIndices n m →
          ∀ ⦃j : ℕ⦄, j < b → j ≠ y k i →
            F (vecDigitEval M b n m (perturbDigitTable k i j y)) ≠ F (vecDigitEval M b n m y) :=
  Iff.rfl

/-- Any globally injective forward model `F` on `EuclideanSpace ℝ (Fin M)` is digitwise-locally
injective on `𝒴_{b,n,m}^M` for `b ≥ 2`. -/
theorem IsDigitwiseLocallyInjective.of_injective {M L b n m : ℕ} (hb : 2 ≤ b)
    {F : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin L)} (hF : Function.Injective F) :
    IsDigitwiseLocallyInjective b n m F := by
  intro y hy k i hi j hj hj_ne h_eq
  have h_table := vecDigitEval_injective hb (hy.perturbDigitTable k hi hj) hy (hF h_eq)
  have h_digit := congr_fun (congr_fun h_table k) i
  rw [perturbDigitTable_same] at h_digit
  exact hj_ne h_digit

/-- Every real-valued error or regularized loss functional `E : EuclideanSpace ℝ (Fin M) → ℝ`
attains a global minimum over the finite segmented output space `segmentedSpace M b n m`
whenever `1 ≤ b`. -/
theorem exists_segmentedSpace_minimizer {M b n m : ℕ} (hb : 1 ≤ b)
    (E : EuclideanSpace ℝ (Fin M) → ℝ) :
    ∃ y_star ∈ segmentedSpace M b n m, ∀ y ∈ segmentedSpace M b n m, E y_star ≤ E y :=
  Finset.exists_min_image (segmentedSpace M b n m) E (segmentedSpace_nonempty hb)

end Papers.arxiv_2507_00065
