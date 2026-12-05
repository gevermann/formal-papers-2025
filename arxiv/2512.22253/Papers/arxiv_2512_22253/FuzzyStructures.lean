module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bayaz Daraby, Asghar Rahimi, Hasan
   Haddadzadeh, "A New Class of Fuzzy Inner Products and Fuzzy Norms over Ordered Intervals",
   arXiv:2512.22253 (v1), https://arxiv.org/abs/2512.22253. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_2512_22253.Defs
public import «Papers».arxiv_2512_22253.OrderedInterval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fuzzy Inner Products and Fuzzy Norms over Ordered Intervals

Building on `FuzzyInnerProduct`, `FuzzyNorm`, `SimpleFuzzyInnerProduct`, `SimpleFuzzyNorm`,
`inducedFuzzyNorm`, and `inducedFuzzyNumber` from `Defs`, this module establishes basic properties
of fuzzy inner product and fuzzy norm triples over ordered intervals, derives the simplified
two-sided boundedness regimes under universal `α`-level membership, constructs the induced fuzzy
norm triple `(√(⟪·, ·⟫_α), ‖·‖', ‖·‖'')` of a fuzzy inner product, proves general
zero-preservation under level membership together with a normal-fuzzy-number counterexample showing
that level membership cannot be omitted, and proves the preservation of classical orthogonality.

## Main declarations

- `Papers.«arxiv-2512.22253».FuzzyInnerProduct.min_bound_pos`, `FuzzyInnerProduct.second_zero_eq`,
  `FuzzyNorm.min_bound_pos`, `FuzzyNorm.second_zero_eq`: basic bound and zero compatibility lemmas
  for fuzzy inner product and fuzzy norm triples.
- `Papers.«arxiv-2512.22253».SimpleFuzzyInnerProduct.ofLevelMembership`,
  `SimpleFuzzyNorm.ofLevelMembership`: derivation of the simplified two-sided regimes from general
  triples under universal `α`-level membership.
- `Papers.«arxiv-2512.22253».inducedFuzzyNorm_sq`, `norm_inducedFuzzyNorm`,
  `mem_levelSet_inducedFuzzyNumber`, `FuzzyInnerProduct.inducedFuzzyNormTriple`,
  `FuzzyInnerProduct.toInducedFuzzyNorm`: induced fuzzy norm triple `(√(⟪·, ·⟫_α), ‖·‖', ‖·‖'')`.
- `Papers.«arxiv-2512.22253».FuzzyInnerProduct.self_eq_zero_iff`, `FuzzyInnerProduct.zero_left`,
  `fuzzy_inner_def_4_1_not_zero_preserving`: general zero-preservation under level membership and
  counterexample with a normal fuzzy number when level membership is omitted.
- `Papers.«arxiv-2512.22253».SimpleFuzzyInnerProduct.toSimpleFuzzyNorm`,
  `SimpleFuzzyInnerProduct.inner_eq_zero_iff`: induced simplified fuzzy norm and preservation of
  classical orthogonality.

## Source correspondence

- Section 4 (`ASLY.tex`, lines 342--520): `\label{def:Definitionfuzzyinnerproduct}`,
  `\label{def:Definition of fuzzy norm}`, Lemma 4.1 (`\label{eq:norm_alpha,inner product_alpha}`),
  simplified bounds `\label{eq:fuzzyinerproduct-simple1}`--`\label{eq:fuzzynorm-simple2}`, and
  Proposition 4.1.
- Section 5 (`ASLY.tex`, lines 671--676): Proposition 5.2(1)--(2)
  (`\label{prop:fuzzy-inner-properties}`).

## Formalization notes

- Proposition 5.2(1)--(2) (`ASLY.tex`, lines 671--676) asserts `⟪x, x⟫_α = 0 ↔ x = 0` and
  `⟪0, y⟫_α = 0` under Definition 4.1 alone without requiring `α`-level membership
  `𝒦(|⟪x, y⟫_α|) ≥ α`. Without level membership, both clauses fail even for a normal fuzzy number
  (see `fuzzy_inner_def_4_1_not_zero_preserving`); adding level membership restores both results
  for arbitrary `FuzzyInnerProduct` triples (see `FuzzyInnerProduct.self_eq_zero_iff` and
  `FuzzyInnerProduct.zero_left`).
-/

public section

noncomputable section

namespace Papers.arxiv_2512_22253

open scoped InnerProductSpace

private lemma norm_inner_self_eq_norm_sq {𝕜 : Type*} [RCLike 𝕜] {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] (x : X) :
    ‖⟪x, x⟫_𝕜‖ = ‖x‖ ^ 2 := by
  rw [← inner_self_re_eq_norm, inner_self_eq_norm_sq]

lemma FuzzyInnerProduct.min_bound_pos {𝕜 : Type*} [RCLike 𝕜] {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
    (F : FuzzyInnerProduct 𝕜 X) (α : Set.Ioc (0 : ℝ) 1) :
    0 < min (F.lowerBound α) (F.upperBound α) :=
  lt_min (F.lowerBound_pos α) (F.upperBound_pos α)

/-- The zero element of the secondary normed group coincides with the primary zero of `X`. -/
lemma FuzzyInnerProduct.second_zero_eq {𝕜 : Type*} [RCLike 𝕜] {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] (F : FuzzyInnerProduct 𝕜 X) :
    @Zero.zero X F.secondNormed.toAddCommGroup.toZero = 0 := by
  set z : X := @Zero.zero X F.secondNormed.toAddCommGroup.toZero
  have h1 : @Add.add X F.secondNormed.toAddCommGroup.toAddSemigroup.toAdd z z = z :=
    @add_zero X F.secondNormed.toAddCommGroup.toAddZeroClass z
  have h2 : z + z = z := (F.second_add_eq z z).symm.trans h1
  exact add_right_cancel (h2.trans (zero_add z).symm)

lemma FuzzyNorm.min_bound_pos {𝕜 : Type*} [RCLike 𝕜] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (N : FuzzyNorm 𝕜 X) (α : Set.Ioc (0 : ℝ) 1) :
    0 < min (N.lowerBound α) (N.upperBound α) :=
  lt_min (N.lowerBound_pos α) (N.upperBound_pos α)

/-- The zero element of the secondary normed group coincides with the primary zero of `X`. -/
lemma FuzzyNorm.second_zero_eq {𝕜 : Type*} [RCLike 𝕜] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (N : FuzzyNorm 𝕜 X) :
    @Zero.zero X N.secondNormed.toAddCommGroup.toZero = 0 := by
  set z : X := @Zero.zero X N.secondNormed.toAddCommGroup.toZero
  have h1 : @Add.add X N.secondNormed.toAddCommGroup.toAddSemigroup.toAdd z z = z :=
    @add_zero X N.secondNormed.toAddCommGroup.toAddZeroClass z
  have h2 : z + z = z := (N.second_add_eq z z).symm.trans h1
  exact add_right_cancel (h2.trans (zero_add z).symm)

lemma SimpleFuzzyInnerProduct.upperBound_pos {𝕜 : Type*} [RCLike 𝕜] {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
    (F : SimpleFuzzyInnerProduct 𝕜 X) (α : Set.Ioc (0 : ℝ) 1) :
    0 < F.upperBound α :=
  lt_of_lt_of_le (F.lowerBound_pos α) (F.lower_le_upper α)

/-- Derive `SimpleFuzzyInnerProduct` from a `FuzzyInnerProduct` with coinciding classical inner
products, ordered bounds `A_α ≤ B_α`, and universal `α`-level membership. -/
def SimpleFuzzyInnerProduct.ofLevelMembership {𝕜 : Type*} [RCLike 𝕜] {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
    (F : FuzzyInnerProduct 𝕜 X)
    (hInner : ∀ x y : X, ‖@inner 𝕜 X F.secondInner.toInner x y‖ = ‖⟪x, y⟫_𝕜‖)
    (hle : ∀ α : Set.Ioc (0 : ℝ) 1, F.lowerBound α ≤ F.upperBound α)
    (hmem : ∀ (α : Set.Ioc (0 : ℝ) 1) (x y : X),
      ‖F.fip α x y‖ ∈ levelSet F.membership α) :
    SimpleFuzzyInnerProduct 𝕜 X where
  fip := F.fip
  lowerBound := F.lowerBound
  upperBound := F.upperBound
  lowerBound_pos := F.lowerBound_pos
  lower_le_upper := hle
  lower_le α x y := by
    have h := (F.membership_iff α x y).mp (hmem α x y)
    rw [hInner x y, mem_orderedInterval_iff,
      min_eq_left (mul_le_mul_of_nonneg_right (hle α) (norm_nonneg _))] at h
    exact h.1
  upper_le α x y := by
    have h := (F.membership_iff α x y).mp (hmem α x y)
    rw [hInner x y, mem_orderedInterval_iff,
      max_eq_right (mul_le_mul_of_nonneg_right (hle α) (norm_nonneg _))] at h
    exact h.2

lemma SimpleFuzzyNorm.upperBound_pos {𝕜 : Type*} [RCLike 𝕜] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (N : SimpleFuzzyNorm 𝕜 X) (α : Set.Ioc (0 : ℝ) 1) :
    0 < N.upperBound α :=
  lt_of_lt_of_le (N.lowerBound_pos α) (N.lower_le_upper α)

/-- Derive `SimpleFuzzyNorm` from a `FuzzyNorm` with coinciding classical norms, ordered bounds
`C_α ≤ D_α`, and universal `α`-level membership. -/
def SimpleFuzzyNorm.ofLevelMembership {𝕜 : Type*} [RCLike 𝕜] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (N : FuzzyNorm 𝕜 X)
    (hNorm : ∀ x : X, @norm X N.secondNormed.toNorm x = ‖x‖)
    (hle : ∀ α : Set.Ioc (0 : ℝ) 1, N.lowerBound α ≤ N.upperBound α)
    (hmem : ∀ (α : Set.Ioc (0 : ℝ) 1) (x : X), ‖N.fnorm α x‖ ∈ levelSet N.membership α) :
    SimpleFuzzyNorm 𝕜 X where
  fnorm := N.fnorm
  lowerBound := N.lowerBound
  upperBound := N.upperBound
  lowerBound_pos := N.lowerBound_pos
  lower_le_upper := hle
  lower_le α x := by
    have h := (N.membership_iff α x).mp (hmem α x)
    rw [hNorm x, mem_orderedInterval_iff,
      min_eq_left (mul_le_mul_of_nonneg_right (hle α) (norm_nonneg _))] at h
    exact h.1
  upper_le α x := by
    have h := (N.membership_iff α x).mp (hmem α x)
    rw [hNorm x, mem_orderedInterval_iff,
      max_eq_right (mul_le_mul_of_nonneg_right (hle α) (norm_nonneg _))] at h
    exact h.2

@[simp]
lemma inducedFuzzyNorm_sq {X : Type*} (fip : Set.Ioc (0 : ℝ) 1 → X → X → ℂ)
    (α : Set.Ioc (0 : ℝ) 1) (x : X) :
    (inducedFuzzyNorm fip α x) ^ 2 = fip α x x :=
  Complex.cpow_nat_inv_pow (fip α x x) (by decide : 2 ≠ 0)

@[simp]
lemma norm_inducedFuzzyNorm {X : Type*} (fip : Set.Ioc (0 : ℝ) 1 → X → X → ℂ)
    (α : Set.Ioc (0 : ℝ) 1) (x : X) :
    ‖inducedFuzzyNorm fip α x‖ = Real.sqrt ‖fip α x x‖ := by
  have hsq : ‖inducedFuzzyNorm fip α x‖ ^ 2 = ‖fip α x x‖ := by
    rw [← norm_pow, inducedFuzzyNorm_sq]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

lemma mem_levelSet_inducedFuzzyNumber {u : FuzzyNumber} {α : Set.Ioc (0 : ℝ) 1}
    {t : ℝ} (ht : 0 ≤ t) :
    t ∈ levelSet (inducedFuzzyNumber u) α ↔ t ^ 2 ∈ levelSet u α := by
  simp [levelSet, inducedFuzzyNumber_def, ht]

/-- Construct the induced fuzzy norm triple `(√(⟪·, ·⟫_α), ‖·‖', ‖·‖'')` with bounds
`√A_α, √B_α` from a fuzzy inner product triple `(⟪·, ·⟫_α, ⟪·, ·⟫', ⟪·, ·⟫'')`. -/
def FuzzyInnerProduct.inducedFuzzyNormTriple {𝕜 : Type*} [RCLike 𝕜] {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
    (F : FuzzyInnerProduct 𝕜 X) : FuzzyNorm 𝕜 X where
  fnorm := inducedFuzzyNorm F.fip
  membership := inducedFuzzyNumber F.membership
  lowerBound := fun α ↦ Real.sqrt (F.lowerBound α)
  upperBound := fun α ↦ Real.sqrt (F.upperBound α)
  lowerBound_pos := fun α ↦ Real.sqrt_pos.mpr (F.lowerBound_pos α)
  upperBound_pos := fun α ↦ Real.sqrt_pos.mpr (F.upperBound_pos α)
  secondNormed := F.secondNormed
  secondNormedSpace := F.secondInner.toNormedSpace
  second_add_eq := F.second_add_eq
  second_smul_eq := F.second_smul_eq
  membership_iff := fun α x ↦ by
    rw [norm_inducedFuzzyNorm, mem_levelSet_inducedFuzzyNumber (Real.sqrt_nonneg _),
      Real.sq_sqrt (norm_nonneg _)]
    refine (F.membership_iff α x x).trans ?_
    have hord : orderedInterval
        (F.lowerBound α *
          @Norm.norm 𝕜 ‹RCLike 𝕜›.toNorm (@inner 𝕜 X ‹InnerProductSpace 𝕜 X›.toInner x x))
        (F.upperBound α *
          @Norm.norm 𝕜 ‹RCLike 𝕜›.toNorm (@inner 𝕜 X F.secondInner.toInner x x)) =
        orderedInterval ((Real.sqrt (F.lowerBound α) * ‖x‖) ^ 2)
          ((Real.sqrt (F.upperBound α) * @norm X F.secondNormed.toNorm x) ^ 2) := by
      congr 1
      · rw [mul_pow, Real.sq_sqrt (le_of_lt (F.lowerBound_pos α))]
        congr 1
        convert norm_inner_self_eq_norm_sq x
      · rw [mul_pow, Real.sq_sqrt (le_of_lt (F.upperBound_pos α))]
        congr 1
        convert @norm_inner_self_eq_norm_sq 𝕜 _ X F.secondNormed F.secondInner x
    refine (congrArg (fun S : Set ℝ ↦ ‖F.fip α x x‖ ∈ S) hord).to_iff.trans ?_
    rw [mem_orderedInterval_iff, mem_orderedInterval_iff]
    have ha : 0 ≤ Real.sqrt (F.lowerBound α) * ‖x‖ := by positivity
    have hb : 0 ≤ Real.sqrt (F.upperBound α) * @norm X F.secondNormed.toNorm x := by
      have hnb : 0 ≤ @norm X F.secondNormed.toNorm x :=
        @norm_nonneg X F.secondNormed.toSeminormedAddCommGroup.toSeminormedAddGroup x
      exact mul_nonneg (Real.sqrt_nonneg _) hnb
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · rw [← Real.sqrt_sq (le_min ha hb)]
        exact Real.sqrt_le_sqrt (by
          rcases le_total (Real.sqrt (F.lowerBound α) * ‖x‖)
            (Real.sqrt (F.upperBound α) * @norm X F.secondNormed.toNorm x) with hle | hge
          · rw [min_eq_left hle] at *
            rw [min_eq_left (sq_le_sq.mpr (by rwa [abs_of_nonneg ha, abs_of_nonneg hb]))] at h
            exact h.1
          · rw [min_eq_right hge] at *
            rw [min_eq_right (sq_le_sq.mpr (by rwa [abs_of_nonneg ha, abs_of_nonneg hb]))] at h
            exact h.1)
      · rw [← Real.sqrt_sq (le_sup_of_le_left ha)]
        exact Real.sqrt_le_sqrt (by
          rcases le_total (Real.sqrt (F.lowerBound α) * ‖x‖)
            (Real.sqrt (F.upperBound α) * @norm X F.secondNormed.toNorm x) with hle | hge
          · rw [max_eq_right hle] at *
            rw [max_eq_right (sq_le_sq.mpr (by rwa [abs_of_nonneg ha, abs_of_nonneg hb]))] at h
            exact h.2
          · rw [max_eq_left hge] at *
            rw [max_eq_left (sq_le_sq.mpr (by rwa [abs_of_nonneg ha, abs_of_nonneg hb]))] at h
            exact h.2)
    · intro h
      have hsq : Real.sqrt ‖F.fip α x x‖ ^ 2 = ‖F.fip α x x‖ := Real.sq_sqrt (norm_nonneg _)
      refine ⟨?_, ?_⟩
      · rw [← hsq]
        rcases le_total (Real.sqrt (F.lowerBound α) * ‖x‖)
          (Real.sqrt (F.upperBound α) * @norm X F.secondNormed.toNorm x) with hle | hge
        · rw [min_eq_left hle] at h
          rw [min_eq_left (sq_le_sq.mpr (by rwa [abs_of_nonneg ha, abs_of_nonneg hb]))]
          exact sq_le_sq.mpr (by
            rw [abs_of_nonneg ha, abs_of_nonneg (Real.sqrt_nonneg _)]
            exact h.1)
        · rw [min_eq_right hge] at h
          rw [min_eq_right (sq_le_sq.mpr (by rwa [abs_of_nonneg ha, abs_of_nonneg hb]))]
          exact sq_le_sq.mpr (by
            rw [abs_of_nonneg hb, abs_of_nonneg (Real.sqrt_nonneg _)]
            exact h.1)
      · rw [← hsq]
        rcases le_total (Real.sqrt (F.lowerBound α) * ‖x‖)
          (Real.sqrt (F.upperBound α) * @norm X F.secondNormed.toNorm x) with hle | hge
        · rw [max_eq_right hle] at h
          rw [max_eq_right (sq_le_sq.mpr (by rwa [abs_of_nonneg ha, abs_of_nonneg hb]))]
          exact sq_le_sq.mpr (by
            rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg hb]
            exact h.2)
        · rw [max_eq_left hge] at h
          rw [max_eq_left (sq_le_sq.mpr (by rwa [abs_of_nonneg ha, abs_of_nonneg hb]))]
          exact sq_le_sq.mpr (by
            rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg ha]
            exact h.2)

@[simp]
lemma FuzzyInnerProduct.inducedFuzzyNormTriple_fnorm {𝕜 : Type*} [RCLike 𝕜] {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
    (F : FuzzyInnerProduct 𝕜 X) (α : Set.Ioc (0 : ℝ) 1) (x : X) :
    F.inducedFuzzyNormTriple.fnorm α x = inducedFuzzyNorm F.fip α x := by
  rfl

@[simp]
lemma FuzzyInnerProduct.inducedFuzzyNormTriple_membership {𝕜 : Type*} [RCLike 𝕜] {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] (F : FuzzyInnerProduct 𝕜 X) :
    F.inducedFuzzyNormTriple.membership = inducedFuzzyNumber F.membership := by
  rfl

@[simp]
lemma FuzzyInnerProduct.inducedFuzzyNormTriple_lowerBound {𝕜 : Type*} [RCLike 𝕜] {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
    (F : FuzzyInnerProduct 𝕜 X) (α : Set.Ioc (0 : ℝ) 1) :
    F.inducedFuzzyNormTriple.lowerBound α = Real.sqrt (F.lowerBound α) := by
  rfl

@[simp]
lemma FuzzyInnerProduct.inducedFuzzyNormTriple_upperBound {𝕜 : Type*} [RCLike 𝕜] {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
    (F : FuzzyInnerProduct 𝕜 X) (α : Set.Ioc (0 : ℝ) 1) :
    F.inducedFuzzyNormTriple.upperBound α = Real.sqrt (F.upperBound α) := by
  rfl

/-- If `(⟪·, ·⟫_α, ⟪·, ·⟫', ⟪·, ·⟫'')` is a fuzzy inner product triple with bounds `A_α, B_α`, then
`(√(⟪·, ·⟫_α), ‖·‖', ‖·‖'')` is a fuzzy norm triple with bounds `√A_α, √B_α`. -/
theorem FuzzyInnerProduct.toInducedFuzzyNorm {𝕜 : Type*} [RCLike 𝕜] {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
    (F : FuzzyInnerProduct 𝕜 X) :
    ∃ N : FuzzyNorm 𝕜 X,
      N.fnorm = inducedFuzzyNorm F.fip ∧
      N.membership = inducedFuzzyNumber F.membership ∧
      N.lowerBound = (fun α ↦ Real.sqrt (F.lowerBound α)) ∧
      N.upperBound = (fun α ↦ Real.sqrt (F.upperBound α)) ∧
      N.secondNormed = F.secondNormed := by
  exact ⟨F.inducedFuzzyNormTriple, rfl, rfl, rfl, rfl, rfl⟩

/-- Proposition 5.2(1) for general fuzzy inner product triples: assuming `α`-level membership
`‖⟪x, x⟫_α‖ ∈ levelSet 𝒦 α`, `⟪x, x⟫_α = 0 ↔ x = 0`. -/
theorem FuzzyInnerProduct.self_eq_zero_iff {𝕜 : Type*} [RCLike 𝕜] {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
    (F : FuzzyInnerProduct 𝕜 X) (α : Set.Ioc (0 : ℝ) 1) (x : X)
    (hmem : ‖F.fip α x x‖ ∈ levelSet F.membership α) :
    F.fip α x x = 0 ↔ x = 0 := by
  have hint := (F.membership_iff α x x).mp hmem
  rw [mem_orderedInterval_iff] at hint
  set a : ℝ := F.lowerBound α *
    @Norm.norm 𝕜 ‹RCLike 𝕜›.toNorm (@inner 𝕜 X ‹InnerProductSpace 𝕜 X›.toInner x x)
  set b : ℝ := F.upperBound α *
    @Norm.norm 𝕜 ‹RCLike 𝕜›.toNorm (@inner 𝕜 X F.secondInner.toInner x x)
  have ha : a = F.lowerBound α * ‖x‖ ^ 2 := by
    simp only [a]
    congr 1
    convert norm_inner_self_eq_norm_sq x
  have hb : b = F.upperBound α * (@norm X F.secondNormed.toNorm x) ^ 2 := by
    simp only [b]
    congr 1
    convert @norm_inner_self_eq_norm_sq 𝕜 _ X F.secondNormed F.secondInner x
  constructor
  · intro h
    have h0 : ‖F.fip α x x‖ = 0 := by rw [h, norm_zero]
    rw [h0] at hint
    have ha_nonneg : 0 ≤ a := by
      rw [ha]
      exact mul_nonneg (le_of_lt (F.lowerBound_pos α)) (sq_nonneg _)
    have hb_nonneg : 0 ≤ b := by
      rw [hb]
      exact mul_nonneg (le_of_lt (F.upperBound_pos α)) (sq_nonneg _)
    have hmin : min a b = 0 := le_antisymm hint.1 (le_min ha_nonneg hb_nonneg)
    rcases min_eq_iff.mp hmin with ⟨ha0, _⟩ | ⟨hb0, _⟩
    · rw [ha] at ha0
      have hsq : ‖x‖ ^ 2 = 0 :=
        (mul_eq_zero.mp ha0).resolve_left (ne_of_gt (F.lowerBound_pos α))
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    · rw [hb] at hb0
      have hsq : (@norm X F.secondNormed.toNorm x) ^ 2 = 0 :=
        (mul_eq_zero.mp hb0).resolve_left (ne_of_gt (F.upperBound_pos α))
      have hn : @norm X F.secondNormed.toNorm x = 0 := sq_eq_zero_iff.mp hsq
      have hz : x = @Zero.zero X F.secondNormed.toAddCommGroup.toZero :=
        (@norm_eq_zero X F.secondNormed.toNormedAddGroup x).mp hn
      exact hz.trans F.second_zero_eq
  · intro hx
    subst hx
    have ha0 : a = 0 := by
      rw [ha, norm_zero]
      ring
    have hb0 : b = 0 := by
      rw [hb, ← F.second_zero_eq]
      have hn0 : @norm X F.secondNormed.toNorm
          (@Zero.zero X F.secondNormed.toAddCommGroup.toZero) = 0 :=
        @norm_zero X F.secondNormed.toSeminormedAddCommGroup.toSeminormedAddGroup
      rw [hn0]
      ring
    have hmax : max a b = 0 := by rw [ha0, hb0, max_self]
    rw [hmax] at hint
    exact norm_eq_zero.mp (le_antisymm hint.2 (norm_nonneg _))

/-- Proposition 5.2(2) for general fuzzy inner product triples: assuming `α`-level membership
`‖⟪0, y⟫_α‖ ∈ levelSet 𝒦 α`, `⟪0, y⟫_α = 0`. -/
theorem FuzzyInnerProduct.zero_left {𝕜 : Type*} [RCLike 𝕜] {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
    (F : FuzzyInnerProduct 𝕜 X) (α : Set.Ioc (0 : ℝ) 1) (y : X)
    (hmem : ‖F.fip α 0 y‖ ∈ levelSet F.membership α) :
    F.fip α 0 y = 0 := by
  have hint := (F.membership_iff α 0 y).mp hmem
  rw [mem_orderedInterval_iff] at hint
  have ha0 : F.lowerBound α *
      @Norm.norm 𝕜 ‹RCLike 𝕜›.toNorm (@inner 𝕜 X ‹InnerProductSpace 𝕜 X›.toInner 0 y) = 0 := by
    have hi : @inner 𝕜 X ‹InnerProductSpace 𝕜 X›.toInner 0 y = 0 := inner_zero_left y
    rw [hi, norm_zero, mul_zero]
  have hb0 : F.upperBound α *
      @Norm.norm 𝕜 ‹RCLike 𝕜›.toNorm (@inner 𝕜 X F.secondInner.toInner 0 y) = 0 := by
    rw [← F.second_zero_eq]
    have hi : @inner 𝕜 X F.secondInner.toInner
        (@Zero.zero X F.secondNormed.toAddCommGroup.toZero) y = 0 :=
      @inner_zero_left 𝕜 X _ F.secondNormed.toSeminormedAddCommGroup F.secondInner y
    rw [hi, norm_zero, mul_zero]
  rw [ha0, hb0, max_self] at hint
  exact norm_eq_zero.mp (le_antisymm hint.2 (norm_nonneg _))

/-- Counterexample showing that without `α`-level membership, Definition 4.1 (`FuzzyInnerProduct`)
with a normal fuzzy number does not imply `F.fip α 0 0 = 0` or `F.fip α 0 y = 0`. -/
theorem fuzzy_inner_def_4_1_not_zero_preserving :
    ∃ (F : FuzzyInnerProduct ℂ (EuclideanSpace ℂ (Fin 2)))
      (α : Set.Ioc (0 : ℝ) 1) (y : EuclideanSpace ℂ (Fin 2)),
      (F.membership 0).1 = 1 ∧ F.fip α 0 0 ≠ 0 ∧ F.fip α 0 y ≠ 0 := by
  let F : FuzzyInnerProduct ℂ (EuclideanSpace ℂ (Fin 2)) :=
    { fip := fun _ x y ↦ ((1 + ‖⟪x, y⟫_ℂ‖ : ℝ) : ℂ)
      membership := fun t : ℝ ↦
        ⟨max 0 (min 1 (1 - |t|)), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
      lowerBound := fun _ ↦ 1
      upperBound := fun _ ↦ 1
      lowerBound_pos := fun _ ↦ zero_lt_one
      upperBound_pos := fun _ ↦ zero_lt_one
      secondNormed := inferInstance
      secondInner := inferInstance
      second_add_eq := fun _ _ ↦ rfl
      second_smul_eq := fun _ _ ↦ rfl
      membership_iff := fun α x y ↦ by
        simp only [mem_levelSet_iff, orderedInterval_self, Set.mem_singleton_iff,
          Complex.norm_real, Real.norm_eq_abs, one_mul]
        have hpos : 0 ≤ 1 + ‖⟪x, y⟫_ℂ‖ := by positivity
        rw [abs_of_nonneg hpos, abs_of_nonneg hpos]
        have hle0 : 1 - (1 + ‖⟪x, y⟫_ℂ‖) ≤ 0 := by linarith [norm_nonneg (⟪x, y⟫_ℂ)]
        have hmin : min 1 (1 - (1 + ‖⟪x, y⟫_ℂ‖)) ≤ 0 := min_le_of_right_le hle0
        rw [max_eq_left hmin]
        constructor
        · intro h
          linarith [α.2.1]
        · intro h
          linarith }
  refine ⟨F, ⟨1, zero_lt_one, le_rfl⟩, EuclideanSpace.single 0 1, ?_, ?_, ?_⟩
  · simp [F]
  · simp [F]
  · simp [F]

/-- Induced `SimpleFuzzyNorm` from a `SimpleFuzzyInnerProduct`, with bounds `√A_α` and `√B_α`. -/
def SimpleFuzzyInnerProduct.toSimpleFuzzyNorm {𝕜 : Type*} [RCLike 𝕜] {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
    (F : SimpleFuzzyInnerProduct 𝕜 X) : SimpleFuzzyNorm 𝕜 X where
  fnorm := inducedFuzzyNorm F.fip
  lowerBound := fun α ↦ Real.sqrt (F.lowerBound α)
  upperBound := fun α ↦ Real.sqrt (F.upperBound α)
  lowerBound_pos := fun α ↦ Real.sqrt_pos.mpr (F.lowerBound_pos α)
  lower_le_upper := fun α ↦ Real.sqrt_le_sqrt (F.lower_le_upper α)
  lower_le := fun α x ↦ by
    rw [norm_inducedFuzzyNorm]
    have hnonneg : 0 ≤ Real.sqrt (F.lowerBound α) * ‖x‖ := by positivity
    have h1 : (Real.sqrt (F.lowerBound α) * ‖x‖) ^ 2 = F.lowerBound α * ‖⟪x, x⟫_𝕜‖ := by
      rw [mul_pow, Real.sq_sqrt (le_of_lt (F.lowerBound_pos α)), norm_inner_self_eq_norm_sq]
    have h2 : Real.sqrt (F.lowerBound α) * ‖x‖ ≤ Real.sqrt (F.lowerBound α * ‖⟪x, x⟫_𝕜‖) := by
      rw [← Real.sqrt_sq hnonneg, h1]
    exact le_trans h2 (Real.sqrt_le_sqrt (F.lower_le α x x))
  upper_le := fun α x ↦ by
    rw [norm_inducedFuzzyNorm]
    have hnonneg : 0 ≤ Real.sqrt (F.upperBound α) * ‖x‖ := by positivity
    have h1 : (Real.sqrt (F.upperBound α) * ‖x‖) ^ 2 = F.upperBound α * ‖⟪x, x⟫_𝕜‖ := by
      rw [mul_pow, Real.sq_sqrt (le_of_lt (F.upperBound_pos α)), norm_inner_self_eq_norm_sq]
    have h2 : Real.sqrt (F.upperBound α * ‖⟪x, x⟫_𝕜‖) ≤ Real.sqrt (F.upperBound α) * ‖x‖ := by
      rw [← Real.sqrt_sq hnonneg, h1]
    exact le_trans (Real.sqrt_le_sqrt (F.upper_le α x x)) h2

@[simp]
lemma SimpleFuzzyInnerProduct.toSimpleFuzzyNorm_fnorm {𝕜 : Type*} [RCLike 𝕜] {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
    (F : SimpleFuzzyInnerProduct 𝕜 X) (α : Set.Ioc (0 : ℝ) 1) (x : X) :
    F.toSimpleFuzzyNorm.fnorm α x = inducedFuzzyNorm F.fip α x := by
  rfl

@[simp]
lemma SimpleFuzzyInnerProduct.toSimpleFuzzyNorm_lowerBound {𝕜 : Type*} [RCLike 𝕜] {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
    (F : SimpleFuzzyInnerProduct 𝕜 X) (α : Set.Ioc (0 : ℝ) 1) :
    F.toSimpleFuzzyNorm.lowerBound α = Real.sqrt (F.lowerBound α) := by
  rfl

@[simp]
lemma SimpleFuzzyInnerProduct.toSimpleFuzzyNorm_upperBound {𝕜 : Type*} [RCLike 𝕜] {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
    (F : SimpleFuzzyInnerProduct 𝕜 X) (α : Set.Ioc (0 : ℝ) 1) :
    F.toSimpleFuzzyNorm.upperBound α = Real.sqrt (F.upperBound α) := by
  rfl

/-- Orthogonality preservation: under the simplified two-sided fuzzy inner product bounds,
`⟪x, y⟫_α = 0 ↔ ⟪x, y⟫' = 0`. -/
theorem SimpleFuzzyInnerProduct.inner_eq_zero_iff {𝕜 : Type*} [RCLike 𝕜] {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
    (F : SimpleFuzzyInnerProduct 𝕜 X) (α : Set.Ioc (0 : ℝ) 1) (x y : X) :
    F.fip α x y = 0 ↔ ⟪x, y⟫_𝕜 = 0 := by
  constructor
  · intro h
    have hle := F.lower_le α x y
    rw [h, norm_zero] at hle
    have hnonneg : 0 ≤ ‖⟪x, y⟫_𝕜‖ := norm_nonneg _
    have hzero : ‖⟪x, y⟫_𝕜‖ = 0 := by
      nlinarith [F.lowerBound_pos α]
    exact norm_eq_zero.mp hzero
  · intro h
    have hle := F.upper_le α x y
    rw [h, norm_zero, mul_zero] at hle
    exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))

end Papers.arxiv_2512_22253
