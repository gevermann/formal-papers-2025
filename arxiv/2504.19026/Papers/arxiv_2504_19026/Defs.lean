module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Semenov, "Smooth Approximations
   of the Rounding Function", arXiv:2504.19026 (v1), https://arxiv.org/abs/2504.19026v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Smooth Approximations of the Rounding Function: Definitions and Core Properties

This module formalizes Section 2 of Stanislav Semenov, *Smooth Approximations of the Rounding
Function* (`arXiv:2504.19026v1`), defining the classical rounding function on `ℝ`, the smooth
rounding approximation via localized sigmoid differences `roundSigma`, and the normalized smooth
rounding approximation via local sigmoid-derivative densities `roundNorm`.

## Main declarations

- `Papers.arxiv_2504_19026.classicalRound`: the classical integer-valued rounding function
  `x ↦ (round x : ℝ)` mapping each real number to its nearest integer (with half-integers rounded
  up via `round x = ⌊x + 1 / 2⌋`).
- `Papers.arxiv_2504_19026.IsHalfInt`: predicate characterizing half-integers `x = m + 1 / 2`
  (`m : ℤ`), the jump-discontinuity points of classical rounding.
- `Papers.arxiv_2504_19026.midpointRound`: the symmetric rounding function equal to
  `classicalRound x` away from half-integers and `m + 1 / 2` at each half-integer `x = m + 1 / 2`.
- `Papers.arxiv_2504_19026.sigmoidWindow`: the localized sigmoid window
  `σ(k(x - (n - 1 / 2))) - σ(k(x - (n + 1 / 2)))` centered at `n : ℤ`.
- `Papers.arxiv_2504_19026.roundSigma`: smooth rounding via sigmoid differences
  `∑' n : ℤ, n * (σ(k(x - (n - 1 / 2))) - σ(k(x - (n + 1 / 2))))`.
- `Papers.arxiv_2504_19026.sigmoidDeriv`: the logistic derivative kernel `σ(z)(1 - σ(z))`.
- `Papers.arxiv_2504_19026.rho`: local density `k * σ(k(x - n))(1 - σ(k(x - n)))` at `n : ℤ`.
- `Papers.arxiv_2504_19026.roundNorm`: normalized smooth rounding via sigmoid derivatives
  `(∑' n : ℤ, n * ρ_n(x, k)) / (∑' n : ℤ, ρ_n(x, k))`.

## Source correspondence

- Section 2.1 (`rounding_function.tex`, lines 93–110):
  `classicalRound`, `IsHalfInt`, `midpointRound`, nearest-integer inequalities, jump discontinuity
  and non-differentiability at half-integers `m + 1 / 2`, continuity/differentiability
  characterizations `continuousAt_classicalRound_iff` and `differentiableAt_classicalRound_iff`,
  and local constancy on `(m - 1 / 2, m + 1 / 2)`.
- Section 2.2 (`rounding_function.tex`, lines 111–130):
  `sigmoidWindow`, `roundSigmaTerm`, `roundSigma`, summability, telescoping partition of unity
  `tsum_sigmoidWindow`, odd symmetry, integer shift equivariance, and exact values at integers
  and half-integers.
- Section 2.3 (`rounding_function.tex`, lines 131–155):
  `sigmoidDeriv`, `rho`, `roundNormNum`, `roundNormDen`, `roundNorm`, two-sided exponential bounds,
  summability, strict positivity of `roundNormDen`, unit-sum weights
  `tsum_rho_div_roundNormDen`, odd symmetry, integer shift equivariance, and exact values at
  integers and half-integers.

## Formalization Notes

- Section 2.1 (`rounding_function.tex`, line 106) describes classical rounding as
  "Non-differentiable everywhere." While `classicalRound` is indeed not globally differentiable
  (`not_differentiable_classicalRound`), it is locally constant—hence differentiable with
  derivative `0`—away from half-integers (`differentiableAt_classicalRound_iff`,
  `hasDerivAt_nearestInt_of_not_isHalfInt`).
- At half-integers `x = m + 1 / 2` (`m : ℤ`), both `roundSigma x k` and `roundNorm x k` are
  identically equal to the midpoint `m + 1 / 2` for every `k > 0` (`roundSigma_add_half` and
  `roundNorm_add_half`), so their limits as `k → ∞` at half-integers equal `m + 1 / 2 ∉ ℤ` rather
  than an integer-valued rounding convention. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2504_19026

open Filter Real Set
open scoped Topology

/-! ### Section 2.1: Classical Rounding -/

/-- The classical rounding function mapping `x : ℝ` to its nearest integer `(round x : ℝ)` in `ℝ`,
where `round x = ⌊x + 1 / 2⌋` rounds half-integers towards `+∞`. -/
@[expose] noncomputable def classicalRound (x : ℝ) : ℝ :=
  (round x : ℝ)

lemma classicalRound_def (x : ℝ) : classicalRound x = (round x : ℝ) :=
  rfl

/-- Predicate stating that `x : ℝ` is a half-integer `m + 1 / 2` for some `m : ℤ`. -/
@[expose] def IsHalfInt (x : ℝ) : Prop :=
  ∃ m : ℤ, x = (m : ℝ) + 1 / 2

@[simp]
lemma isHalfInt_iff (x : ℝ) : IsHalfInt x ↔ ∃ m : ℤ, x = (m : ℝ) + 1 / 2 :=
  Iff.rfl

/-- The symmetric midpoint-regularized rounding function on `ℝ`, which agrees with
`classicalRound x` at all continuity points `¬IsHalfInt x` and takes the midpoint value
`x = m + 1 / 2` at each half-integer `x = m + 1 / 2`. -/
@[expose] noncomputable def midpointRound (x : ℝ) : ℝ :=
  let _ := Classical.propDecidable (IsHalfInt x)
  if IsHalfInt x then x else classicalRound x

lemma midpointRound_def (x : ℝ) :
    midpointRound x =
      let _ := Classical.propDecidable (IsHalfInt x)
      if IsHalfInt x then x else classicalRound x :=
  rfl

lemma midpointRound_of_isHalfInt {x : ℝ} (hx : IsHalfInt x) :
    midpointRound x = x := by
  simp only [midpointRound, hx, ↓reduceIte]

lemma midpointRound_of_not_isHalfInt {x : ℝ} (hx : ¬IsHalfInt x) :
    midpointRound x = classicalRound x := by
  simp only [midpointRound, hx, ↓reduceIte]

lemma midpointRound_add_half (m : ℤ) :
    midpointRound ((m : ℝ) + 1 / 2) = (m : ℝ) + 1 / 2 :=
  midpointRound_of_isHalfInt ⟨m, rfl⟩

@[simp]
lemma classicalRound_zero : classicalRound 0 = 0 := by
  simp [classicalRound]

@[simp]
lemma classicalRound_one : classicalRound 1 = 1 := by
  simp [classicalRound]

@[simp]
lemma classicalRound_intCast (m : ℤ) : classicalRound (m : ℝ) = m := by
  simp [classicalRound]

@[simp]
lemma classicalRound_add_intCast (x : ℝ) (m : ℤ) :
    classicalRound (x + (m : ℝ)) = classicalRound x + (m : ℝ) := by
  simp [classicalRound, round_add_intCast]

@[simp]
lemma classicalRound_sub_intCast (x : ℝ) (m : ℤ) :
    classicalRound (x - (m : ℝ)) = classicalRound x - (m : ℝ) := by
  simp [classicalRound, round_sub_intCast]

/-- `classicalRound x` minimizes the distance `|x - z|` over all integers `z : ℤ`. -/
theorem abs_sub_classicalRound_le (x : ℝ) (z : ℤ) :
    |x - classicalRound x| ≤ |x - (z : ℝ)| :=
  round_le x z

/-- The distance from `x` to `classicalRound x` is at most `1 / 2`. -/
theorem abs_sub_classicalRound_le_half (x : ℝ) :
    |x - classicalRound x| ≤ 1 / 2 :=
  abs_sub_round x

/-- At every half-integer `m + 1 / 2`, `classicalRound` evaluates to `m + 1`. -/
theorem classicalRound_add_half (m : ℤ) :
    classicalRound ((m : ℝ) + 1 / 2) = (m : ℝ) + 1 := by
  rw [classicalRound, round_eq]
  have h : (m : ℝ) + 1 / 2 + 1 / 2 = ((m + 1 : ℤ) : ℝ) := by push_cast; ring
  rw [h, Int.floor_intCast]
  push_cast
  ring

/-- Away from half-integers, the distance from `x` to `classicalRound x` is strictly less than
`1 / 2`. -/
theorem abs_sub_classicalRound_lt_half {x : ℝ} (hx : ¬IsHalfInt x) :
    |x - classicalRound x| < 1 / 2 := by
  have hle : |x - classicalRound x| ≤ 1 / 2 := abs_sub_classicalRound_le_half x
  refine lt_of_le_of_ne hle ?_
  intro heq
  apply hx
  have h1 : (round x : ℝ) ≤ x + 1 / 2 := round_le_add_half x
  have h2 : x - 1 / 2 < (round x : ℝ) := sub_half_lt_round x
  rw [classicalRound] at heq
  rcases abs_cases (x - (round x : ℝ)) with ⟨hnonneg, hval⟩ | ⟨hneg, hval⟩
  · linarith
  · refine ⟨round x - 1, ?_⟩
    push_cast
    linarith

/-- On the open interval `(m - 1 / 2, m + 1 / 2)`, `classicalRound` is constantly equal to `m`. -/
theorem classicalRound_eq_on_Ioo (m : ℤ) {x : ℝ}
    (hx : x ∈ Ioo ((m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2)) :
    classicalRound x = (m : ℝ) := by
  rw [classicalRound]
  congr 1
  rw [round_eq_iff]
  exact ⟨hx.1.le, hx.2⟩

/-- Any integer `n : ℤ` within distance `< 1 / 2` of `x` equals `round x`. -/
theorem round_eq_of_abs_sub_lt_half {x : ℝ} {n : ℤ} (h : |x - (n : ℝ)| < 1 / 2) :
    round x = n := by
  rw [abs_sub_lt_iff] at h
  rw [round_eq_iff]
  exact ⟨by linarith, by linarith⟩

/-- Away from half-integers, `round x` is the unique nearest integer to `x`. -/
theorem unique_nearest_int_of_not_isHalfInt {x : ℝ} (hx : ¬IsHalfInt x) {z : ℤ}
    (hz : ∀ m : ℤ, |x - (z : ℝ)| ≤ |x - (m : ℝ)|) :
    z = round x := by
  have hlt : |x - (z : ℝ)| < 1 / 2 :=
    (hz (round x)).trans_lt (abs_sub_classicalRound_lt_half hx)
  exact (round_eq_of_abs_sub_lt_half hlt).symm

/-- Left limit of `classicalRound` at a half-integer `m + 1 / 2` is `m`. -/
theorem tendsto_classicalRound_nhdsLT_add_half (m : ℤ) :
    Tendsto classicalRound (𝓝[<] ((m : ℝ) + 1 / 2)) (𝓝 (m : ℝ)) := by
  have h_eq : classicalRound =ᶠ[𝓝[<] ((m : ℝ) + 1 / 2)] fun _ ↦ (m : ℝ) := by
    rw [EventuallyEq, eventually_nhdsWithin_iff]
    filter_upwards [eventually_gt_nhds (show (m : ℝ) - 1 / 2 < (m : ℝ) + 1 / 2 by linarith)]
      with x hx1 hx2
    exact classicalRound_eq_on_Ioo m ⟨hx1, hx2⟩
  exact tendsto_const_nhds.congr' h_eq.symm

/-- Right limit of `classicalRound` at a half-integer `m + 1 / 2` is `m + 1`. -/
theorem tendsto_classicalRound_nhdsGT_add_half (m : ℤ) :
    Tendsto classicalRound (𝓝[>] ((m : ℝ) + 1 / 2)) (𝓝 ((m : ℝ) + 1)) := by
  have h_eq : classicalRound =ᶠ[𝓝[>] ((m : ℝ) + 1 / 2)] fun _ ↦ (m : ℝ) + 1 := by
    rw [EventuallyEq, eventually_nhdsWithin_iff]
    filter_upwards [eventually_lt_nhds (show (m : ℝ) + 1 / 2 < (m : ℝ) + 3 / 2 by linarith)]
      with x hx1 hx2
    have hmem : x ∈ Ioo (((m + 1 : ℤ) : ℝ) - 1 / 2) (((m + 1 : ℤ) : ℝ) + 1 / 2) := by
      push_cast
      exact ⟨by linarith [mem_Ioi.mp hx2], by linarith⟩
    simpa [Int.cast_add, Int.cast_one] using classicalRound_eq_on_Ioo (m + 1) hmem
  exact tendsto_const_nhds.congr' h_eq.symm

/-- `classicalRound` has a jump discontinuity at every half-integer `m + 1 / 2`. -/
theorem not_continuousAt_classicalRound_add_half (m : ℤ) :
    ¬ContinuousAt classicalRound ((m : ℝ) + 1 / 2) := by
  intro hcont
  have hleft : Tendsto classicalRound (𝓝[<] ((m : ℝ) + 1 / 2))
      (𝓝 (classicalRound ((m : ℝ) + 1 / 2))) :=
    hcont.tendsto.mono_left nhdsWithin_le_nhds
  have heq : (m : ℝ) = classicalRound ((m : ℝ) + 1 / 2) :=
    tendsto_nhds_unique (tendsto_classicalRound_nhdsLT_add_half m) hleft
  rw [classicalRound_add_half] at heq
  linarith

/-- `classicalRound` is not differentiable at any half-integer `m + 1 / 2`. -/
theorem not_differentiableAt_classicalRound_add_half (m : ℤ) :
    ¬DifferentiableAt ℝ classicalRound ((m : ℝ) + 1 / 2) :=
  fun hdiff ↦ not_continuousAt_classicalRound_add_half m hdiff.continuousAt

/-- Away from half-integers, `classicalRound` is locally constant with derivative `0`. -/
theorem hasDerivAt_classicalRound_of_not_isHalfInt {x : ℝ} (hx : ¬IsHalfInt x) :
    HasDerivAt classicalRound 0 x := by
  have hlt : |x - classicalRound x| < 1 / 2 := abs_sub_classicalRound_lt_half hx
  rw [classicalRound, abs_sub_lt_iff] at hlt
  have hopen : IsOpen (Ioo ((round x : ℝ) - 1 / 2) ((round x : ℝ) + 1 / 2)) := isOpen_Ioo
  have hmem : x ∈ Ioo ((round x : ℝ) - 1 / 2) ((round x : ℝ) + 1 / 2) :=
    ⟨by linarith, by linarith⟩
  have h_eq : classicalRound =ᶠ[𝓝 x] fun _ ↦ (round x : ℝ) := by
    filter_upwards [hopen.mem_nhds hmem] with y hy
    exact classicalRound_eq_on_Ioo (round x) hy
  exact (hasDerivAt_const x (round x : ℝ)).congr_of_eventuallyEq h_eq

/-- No integer `m : ℤ` is a half-integer. -/
theorem not_isHalfInt_intCast (m : ℤ) : ¬IsHalfInt (m : ℝ) := by
  rintro ⟨k, hk⟩
  have h : ((2 * m : ℤ) : ℝ) = ((2 * k + 1 : ℤ) : ℝ) := by push_cast; linarith
  have h' : 2 * m = 2 * k + 1 := Int.cast_inj.mp h
  omega

/-- Away from half-integers, `classicalRound` is continuous. -/
theorem continuousAt_classicalRound_of_not_isHalfInt {x : ℝ} (hx : ¬IsHalfInt x) :
    ContinuousAt classicalRound x :=
  (hasDerivAt_classicalRound_of_not_isHalfInt hx).continuousAt

/-- `classicalRound` is continuous at `x` if and only if `x` is not a half-integer. -/
theorem continuousAt_classicalRound_iff {x : ℝ} : ContinuousAt classicalRound x ↔ ¬IsHalfInt x :=
  ⟨fun h ⟨m, hm⟩ ↦ not_continuousAt_classicalRound_add_half m (hm ▸ h),
   continuousAt_classicalRound_of_not_isHalfInt⟩

/-- `classicalRound` is differentiable at `x` if and only if `x` is not a half-integer. -/
theorem differentiableAt_classicalRound_iff {x : ℝ} :
    DifferentiableAt ℝ classicalRound x ↔ ¬IsHalfInt x :=
  ⟨fun h ⟨m, hm⟩ ↦ not_differentiableAt_classicalRound_add_half m (hm ▸ h),
   fun hx ↦ (hasDerivAt_classicalRound_of_not_isHalfInt hx).differentiableAt⟩

/-- `classicalRound` is not differentiable everywhere on `ℝ`. -/
theorem not_differentiable_classicalRound : ¬Differentiable ℝ classicalRound :=
  fun h ↦ not_differentiableAt_classicalRound_add_half 0 (h ((0 : ℤ) + 1 / 2))

/-- Any nearest-integer rounding rule `r : ℝ → ℤ` is locally constant with derivative `0` away from
half-integers, refuting a literal everywhere-non-differentiable reading of classical rounding. -/
theorem hasDerivAt_nearestInt_of_not_isHalfInt (r : ℝ → ℤ)
    (hr : ∀ (y : ℝ) (z : ℤ), |y - (r y : ℝ)| ≤ |y - (z : ℝ)|)
    {x : ℝ} (hx : ¬IsHalfInt x) :
    HasDerivAt (fun y ↦ (r y : ℝ)) 0 x := by
  have hlt : |x - classicalRound x| < 1 / 2 := abs_sub_classicalRound_lt_half hx
  rw [classicalRound_def, abs_sub_lt_iff] at hlt
  have hopen : IsOpen (Ioo ((round x : ℝ) - 1 / 2) ((round x : ℝ) + 1 / 2)) := isOpen_Ioo
  have hmem : x ∈ Ioo ((round x : ℝ) - 1 / 2) ((round x : ℝ) + 1 / 2) :=
    ⟨by linarith, by linarith⟩
  have h_eq : (fun y ↦ (r y : ℝ)) =ᶠ[𝓝 x] fun _ ↦ (round x : ℝ) := by
    filter_upwards [hopen.mem_nhds hmem] with y hy
    have hnot : ¬IsHalfInt y := by
      rintro ⟨m, rfl⟩
      have h1 : (round x : ℝ) - 1 / 2 < (m : ℝ) + 1 / 2 := hy.1
      have h2 : (m : ℝ) + 1 / 2 < (round x : ℝ) + 1 / 2 := hy.2
      have h1' : ((round x - 1 : ℤ) : ℝ) < (m : ℝ) := by push_cast; linarith
      have h2' : (m : ℝ) < (round x : ℝ) := by linarith
      have hlt1 : round x - 1 < m := Int.cast_lt.mp h1'
      have hlt2 : m < round x := Int.cast_lt.mp h2'
      omega
    have hz : r y = round y := unique_nearest_int_of_not_isHalfInt hnot (hr y)
    rw [hz, ← classicalRound_def, classicalRound_eq_on_Ioo (round x) hy]
  exact (hasDerivAt_const x (round x : ℝ)).congr_of_eventuallyEq h_eq

/-- Counterexample showing `classicalRound` is not nowhere differentiable (at `x = 0`, it has
derivative `0`). -/
theorem not_forall_not_differentiableAt_classicalRound :
    ¬∀ x : ℝ, ¬DifferentiableAt ℝ classicalRound x := by
  intro h
  exact h 0 (differentiableAt_classicalRound_iff.mpr (by simpa using not_isHalfInt_intCast 0))

/-- No nearest-integer rounding rule `r : ℝ → ℤ` is nowhere differentiable (at `x = 0`, it has
derivative `0`). -/
theorem not_forall_not_differentiableAt_nearestInt (r : ℝ → ℤ)
    (hr : ∀ (y : ℝ) (z : ℤ), |y - (r y : ℝ)| ≤ |y - (z : ℝ)|) :
    ¬∀ x : ℝ, ¬DifferentiableAt ℝ (fun y ↦ (r y : ℝ)) x := by
  intro h
  have hx0 : ¬IsHalfInt (0 : ℝ) := by simpa using not_isHalfInt_intCast 0
  exact h 0 (hasDerivAt_nearestInt_of_not_isHalfInt r hr hx0).differentiableAt

/-! ### Section 2.2: Smooth Rounding via Sigmoid Differences -/

private lemma sigmoid_le_exp (z : ℝ) : Real.sigmoid z ≤ Real.exp z := by
  rw [Real.sigmoid_def]
  have hpos : 0 < Real.exp (-z) := Real.exp_pos (-z)
  have hle : Real.exp (-z) ≤ 1 + Real.exp (-z) := by linarith
  calc (1 + Real.exp (-z))⁻¹
      ≤ (Real.exp (-z))⁻¹ := inv_anti₀ hpos hle
    _ = Real.exp z := by rw [← Real.exp_neg, neg_neg]

private lemma one_sub_sigmoid_le_exp_neg (z : ℝ) : 1 - Real.sigmoid z ≤ Real.exp (-z) := by
  rw [← Real.sigmoid_neg]
  exact sigmoid_le_exp (-z)

/-- The localized soft window function around integer `n : ℤ` defined as the difference of two
shifted sigmoids `σ(k(x - (n - 1 / 2))) - σ(k(x - (n + 1 / 2)))`. -/
@[expose] noncomputable def sigmoidWindow (n : ℤ) (x k : ℝ) : ℝ :=
  Real.sigmoid (k * (x - ((n : ℝ) - 1 / 2))) - Real.sigmoid (k * (x - ((n : ℝ) + 1 / 2)))

lemma sigmoidWindow_def (n : ℤ) (x k : ℝ) :
    sigmoidWindow n x k =
      Real.sigmoid (k * (x - ((n : ℝ) - 1 / 2))) - Real.sigmoid (k * (x - ((n : ℝ) + 1 / 2))) :=
  rfl

/-- The `n`-th summand `n * sigmoidWindow n x k` of the sigmoid-difference smooth rounding
series. -/
@[expose] noncomputable def roundSigmaTerm (n : ℤ) (x k : ℝ) : ℝ :=
  (n : ℝ) * sigmoidWindow n x k

lemma roundSigmaTerm_def (n : ℤ) (x k : ℝ) :
    roundSigmaTerm n x k = (n : ℝ) * sigmoidWindow n x k :=
  rfl

/-- Smooth rounding via sigmoid differences:
`round_σ(x, k) = ∑' n : ℤ, n * [σ(k(x - (n - 1 / 2))) - σ(k(x - (n + 1 / 2)))]`. -/
@[expose] noncomputable def roundSigma (x k : ℝ) : ℝ :=
  ∑' n : ℤ, roundSigmaTerm n x k

lemma roundSigma_def (x k : ℝ) :
    roundSigma x k = ∑' n : ℤ, roundSigmaTerm n x k :=
  rfl

/-- For `k > 0`, every window weight `sigmoidWindow n x k` is strictly positive. -/
theorem sigmoidWindow_pos (n : ℤ) (x : ℝ) {k : ℝ} (hk : 0 < k) :
    0 < sigmoidWindow n x k := by
  rw [sigmoidWindow_def, sub_pos]
  apply Real.sigmoid_lt
  have hlt : x - ((n : ℝ) + 1 / 2) < x - ((n : ℝ) - 1 / 2) := by linarith
  exact mul_lt_mul_of_pos_left hlt hk

theorem sigmoidWindow_nonneg (n : ℤ) (x : ℝ) {k : ℝ} (hk : 0 ≤ k) :
    0 ≤ sigmoidWindow n x k := by
  rw [sigmoidWindow_def, sub_nonneg]
  apply Real.sigmoid_le
  have hle : x - ((n : ℝ) + 1 / 2) ≤ x - ((n : ℝ) - 1 / 2) := by linarith
  exact mul_le_mul_of_nonneg_left hle hk

/-- Every window weight `sigmoidWindow n x k` is strictly less than `1`. -/
theorem sigmoidWindow_lt_one (n : ℤ) (x k : ℝ) :
    sigmoidWindow n x k < 1 := by
  rw [sigmoidWindow_def]
  have h1 : Real.sigmoid (k * (x - ((n : ℝ) - 1 / 2))) < 1 := Real.sigmoid_lt_one _
  have h2 : 0 < Real.sigmoid (k * (x - ((n : ℝ) + 1 / 2))) := Real.sigmoid_pos _
  linarith

/-- Reflection symmetry of the sigmoid window: `w_{-n}(-x, k) = w_n(x, k)`. -/
@[simp]
theorem sigmoidWindow_neg (n : ℤ) (x k : ℝ) :
    sigmoidWindow (-n) (-x) k = sigmoidWindow n x k := by
  simp only [sigmoidWindow_def, Int.cast_neg]
  have h1 : k * (-x - (-(n : ℝ) - 1 / 2)) = -(k * (x - ((n : ℝ) + 1 / 2))) := by ring
  have h2 : k * (-x - (-(n : ℝ) + 1 / 2)) = -(k * (x - ((n : ℝ) - 1 / 2))) := by ring
  rw [h1, h2, Real.sigmoid_neg, Real.sigmoid_neg]
  ring

/-- Integer translation invariance of the sigmoid window: `w_{n+m}(x+m, k) = w_n(x, k)`. -/
@[simp]
theorem sigmoidWindow_add_intCast (n m : ℤ) (x k : ℝ) :
    sigmoidWindow (n + m) (x + (m : ℝ)) k = sigmoidWindow n x k := by
  simp only [sigmoidWindow_def, Int.cast_add]
  congr 2 <;> ring

/-- Exponential upper bound on `sigmoidWindow n x k` for large positive `n`. -/
theorem sigmoidWindow_le_exp_pos (n : ℤ) (x k : ℝ) :
    sigmoidWindow n x k ≤ Real.exp (k * (x - (n : ℝ) + 1 / 2)) := by
  rw [sigmoidWindow_def]
  calc Real.sigmoid (k * (x - ((n : ℝ) - 1 / 2))) - Real.sigmoid (k * (x - ((n : ℝ) + 1 / 2)))
      ≤ Real.sigmoid (k * (x - ((n : ℝ) - 1 / 2))) :=
        sub_le_self _ (Real.sigmoid_nonneg _)
    _ ≤ Real.exp (k * (x - ((n : ℝ) - 1 / 2))) := sigmoid_le_exp _
    _ = Real.exp (k * (x - (n : ℝ) + 1 / 2)) := by congr 1; ring

/-- Exponential upper bound on `sigmoidWindow n x k` for large negative `n`. -/
theorem sigmoidWindow_le_exp_neg (n : ℤ) (x k : ℝ) :
    sigmoidWindow n x k ≤ Real.exp (k * ((n : ℝ) - x + 1 / 2)) := by
  rw [← sigmoidWindow_neg]
  have h := sigmoidWindow_le_exp_pos (-n) (-x) k
  have heq : k * (-x - ((-n : ℤ) : ℝ) + 1 / 2) = k * ((n : ℝ) - x + 1 / 2) := by
    push_cast; ring
  rwa [heq] at h

/-- Two-sided exponential decay of `sigmoidWindow n x k` in `|x - n|`. -/
theorem sigmoidWindow_le_exp_abs (n : ℤ) (x k : ℝ) :
    sigmoidWindow n x k ≤ Real.exp (k / 2) * Real.exp (-k * |x - (n : ℝ)|) := by
  rw [← Real.exp_add]
  rcases le_total x (n : ℝ) with hxn | hnx
  · have habs : |x - (n : ℝ)| = (n : ℝ) - x := by
      rw [abs_of_nonpos (sub_nonpos.mpr hxn)]
      ring
    rw [habs]
    have heq : k / 2 + -k * ((n : ℝ) - x) = k * (x - (n : ℝ) + 1 / 2) := by ring
    rw [heq]
    exact sigmoidWindow_le_exp_pos n x k
  · have habs : |x - (n : ℝ)| = x - (n : ℝ) := abs_of_nonneg (sub_nonneg.mpr hnx)
    rw [habs]
    have heq : k / 2 + -k * (x - (n : ℝ)) = k * ((n : ℝ) - x + 1 / 2) := by ring
    rw [heq]
    exact sigmoidWindow_le_exp_neg n x k

/-- For `k > 0`, the series `∑' n : ℕ, n * exp (-k * n)` is summable. -/
theorem summable_nat_mul_exp_neg {k : ℝ} (hk : 0 < k) :
    Summable (fun n : ℕ ↦ (n : ℝ) * Real.exp (-k * (n : ℝ))) := by
  have hr : ‖Real.exp (-k)‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]; linarith
  refine (summable_norm_pow_mul_geometric_of_norm_lt_one 1 hr).congr fun n ↦ ?_
  have hnn : 0 ≤ (n : ℝ) * Real.exp (-k) ^ n :=
    mul_nonneg (Nat.cast_nonneg n) (pow_nonneg (Real.exp_pos _).le n)
  rw [pow_one, Real.norm_of_nonneg hnn, ← Real.exp_nat_mul]; ring_nf

/-- For `k > 0`, the geometric series `∑' n : ℕ, exp (-k * n)` is summable. -/
theorem summable_exp_neg_nat {k : ℝ} (hk : 0 < k) :
    Summable (fun n : ℕ ↦ Real.exp (-k * (n : ℝ))) := by
  have hr : |Real.exp (-k)| < 1 := by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]; linarith
  refine (summable_geometric_of_abs_lt_one hr).congr fun n ↦ ?_
  rw [← Real.exp_nat_mul]; ring_nf

private lemma summable_nat_exp_neg_abs (C a : ℝ) {k : ℝ} (hk : 0 < k) :
    Summable (fun n : ℕ ↦ C * Real.exp (-k * |a - (n : ℝ)|)) := by
  refine .of_norm_bounded ((summable_exp_neg_nat hk).mul_left (|C| * Real.exp (k * |a|))) fun n ↦ ?_
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le, mul_assoc,
    ← Real.exp_add]
  gcongr
  have h1 := abs_sub_abs_le_abs_sub (n : ℝ) a
  rw [abs_of_nonneg (Nat.cast_nonneg n), abs_sub_comm] at h1
  nlinarith

/-- Helper lemma: for any `C : ℝ`, `a : ℝ`, and `k > 0`, the bilateral sequence
`n ↦ C * exp (-k * |a - n|)` is summable over `ℤ`. -/
theorem summable_int_exp_neg_abs (C a : ℝ) {k : ℝ} (hk : 0 < k) :
    Summable (fun n : ℤ ↦ C * Real.exp (-k * |a - (n : ℝ)|)) := by
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨summable_nat_exp_neg_abs C a hk, (summable_nat_exp_neg_abs C (-a) hk).congr fun n ↦ ?_⟩
  have habs : |-a - (n : ℝ)| = |a - ((-n : ℤ) : ℝ)| := by
    rw [Int.cast_neg, Int.cast_natCast, ← abs_neg]
    congr 1; ring
  rw [habs]

private lemma summable_nat_mul_exp_neg_abs (C a : ℝ) {k : ℝ} (hk : 0 < k) :
    Summable (fun n : ℕ ↦ C * (n : ℝ) * Real.exp (-k * |a - (n : ℝ)|)) := by
  refine .of_norm_bounded
    ((summable_nat_mul_exp_neg hk).mul_left (|C| * Real.exp (k * |a|))) fun n ↦ ?_
  have hle : Real.exp (-k * |a - (n : ℝ)|) ≤ Real.exp (k * |a|) * Real.exp (-k * (n : ℝ)) := by
    rw [← Real.exp_add]
    gcongr
    have h1 := abs_sub_abs_le_abs_sub (n : ℝ) a
    rw [abs_of_nonneg (Nat.cast_nonneg n), abs_sub_comm] at h1
    nlinarith
  calc ‖C * (n : ℝ) * Real.exp (-k * |a - (n : ℝ)|)‖
      = |C| * (n : ℝ) * Real.exp (-k * |a - (n : ℝ)|) := by
        rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Nat.cast_nonneg n),
          Real.norm_of_nonneg (Real.exp_pos _).le]
    _ ≤ |C| * (n : ℝ) * (Real.exp (k * |a|) * Real.exp (-k * (n : ℝ))) := by gcongr
    _ = (|C| * Real.exp (k * |a|)) * ((n : ℝ) * Real.exp (-k * (n : ℝ))) := by ring

/-- Helper lemma: for any `C : ℝ`, `a : ℝ`, and `k > 0`, the bilateral sequence
`n ↦ C * |n| * exp (-k * |a - n|)` is summable over `ℤ`. -/
theorem summable_int_mul_exp_neg_abs (C a : ℝ) {k : ℝ} (hk : 0 < k) :
    Summable (fun n : ℤ ↦ C * |(n : ℝ)| * Real.exp (-k * |a - (n : ℝ)|)) := by
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨(summable_nat_mul_exp_neg_abs C a hk).congr fun n ↦ ?_,
    (summable_nat_mul_exp_neg_abs C (-a) hk).congr fun n ↦ ?_⟩
  · have hn : |((n : ℤ) : ℝ)| = (n : ℝ) := by
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n)]
    rw [hn, Int.cast_natCast]
  · have habs : |-a - (n : ℝ)| = |a - ((-n : ℤ) : ℝ)| := by
      rw [Int.cast_neg, Int.cast_natCast, ← abs_neg]
      congr 1; ring
    have hn : |((-n : ℤ) : ℝ)| = (n : ℝ) := by
      rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg n)]
    rw [hn, habs]

/-- The window series `∑' n : ℤ, sigmoidWindow n x k` is summable for any `k > 0`. -/
theorem summable_sigmoidWindow (x : ℝ) {k : ℝ} (hk : 0 < k) :
    Summable (fun n : ℤ ↦ sigmoidWindow n x k) := by
  refine .of_norm_bounded (summable_int_exp_neg_abs (Real.exp (k / 2)) x hk) fun n ↦ ?_
  rw [Real.norm_of_nonneg (sigmoidWindow_nonneg n x hk.le)]
  exact sigmoidWindow_le_exp_abs n x k

/-- The sigmoid-difference series `∑' n : ℤ, roundSigmaTerm n x k` is summable for any `k > 0`. -/
theorem summable_roundSigmaTerm (x : ℝ) {k : ℝ} (hk : 0 < k) :
    Summable (fun n : ℤ ↦ roundSigmaTerm n x k) := by
  refine .of_norm_bounded (summable_int_mul_exp_neg_abs (Real.exp (k / 2)) x hk) fun n ↦ ?_
  rw [roundSigmaTerm_def, norm_mul, Real.norm_eq_abs,
    Real.norm_of_nonneg (sigmoidWindow_nonneg n x hk.le)]
  calc |(n : ℝ)| * sigmoidWindow n x k
      ≤ |(n : ℝ)| * (Real.exp (k / 2) * Real.exp (-k * |x - (n : ℝ)|)) := by
        gcongr
        exact sigmoidWindow_le_exp_abs n x k
    _ = Real.exp (k / 2) * |(n : ℝ)| * Real.exp (-k * |x - (n : ℝ)|) := by ring

private lemma hasSum_tele_nat (f g : ℕ → ℝ) {L : ℝ}
    (heq : ∀ n, g n = f n - f (n + 1)) (hnn : ∀ n, 0 ≤ g n)
    (hf0 : f 0 = L) (hf : Tendsto f atTop (𝓝 0)) :
    HasSum g L := by
  rw [hasSum_iff_tendsto_nat_of_nonneg hnn]
  have h_sum : (fun N : ℕ ↦ ∑ i ∈ Finset.range N, g i) = fun N : ℕ ↦ L - f N := by
    ext N
    rw [Finset.sum_congr rfl (fun i _ ↦ heq i), Finset.sum_range_sub' f N, hf0]
  have h_lim : Tendsto (fun N : ℕ ↦ L - f N) atTop (𝓝 (L - 0)) :=
    tendsto_const_nhds.sub hf
  rw [sub_zero] at h_lim
  rwa [h_sum]

/-- The sigmoid windows form a partition of unity on `ℤ`:
`∑' n : ℤ, sigmoidWindow n x k = 1` for every `x : ℝ` and `k > 0`. -/
theorem tsum_sigmoidWindow (x : ℝ) {k : ℝ} (hk : 0 < k) :
    (∑' n : ℤ, sigmoidWindow n x k) = 1 := by
  have h_exp_zero : Tendsto (fun N : ℕ ↦ Real.exp (-k * (N : ℝ))) atTop (𝓝 0) :=
    (summable_exp_neg_nat hk).tendsto_atTop_zero
  have h_pos_bound :
      Tendsto (fun N : ℕ ↦ Real.exp (k * (x + 1 / 2)) * Real.exp (-k * (N : ℝ))) atTop (𝓝 0) := by
    rw [← mul_zero (Real.exp (k * (x + 1 / 2)))]
    exact h_exp_zero.const_mul _
  have h_pos_tendsto :
      Tendsto (fun N : ℕ ↦ Real.sigmoid (k * (x - ((N : ℝ) - 1 / 2)))) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ Real.sigmoid_nonneg _) (fun N ↦ ?_) h_pos_bound
    calc Real.sigmoid (k * (x - ((N : ℝ) - 1 / 2)))
        ≤ Real.exp (k * (x - ((N : ℝ) - 1 / 2))) := sigmoid_le_exp _
      _ = Real.exp (k * (x + 1 / 2)) * Real.exp (-k * (N : ℝ)) := by
          rw [← Real.exp_add]
          congr 1
          ring
  have h_pos :
      HasSum (fun n : ℕ ↦ sigmoidWindow (n : ℤ) x k) (Real.sigmoid (k * (x + 1 / 2))) := by
    refine hasSum_tele_nat (fun N ↦ Real.sigmoid (k * (x - ((N : ℝ) - 1 / 2))))
      (fun n ↦ sigmoidWindow (n : ℤ) x k) (fun n ↦ ?_)
      (fun n ↦ sigmoidWindow_nonneg (n : ℤ) x hk.le) ?_ h_pos_tendsto
    · simp only [sigmoidWindow_def, Int.cast_natCast, Nat.cast_add, Nat.cast_one]
      congr 2; ring
    · simp only [Nat.cast_zero, zero_sub, sub_neg_eq_add]
  have h_neg_bound :
      Tendsto (fun N : ℕ ↦ Real.exp (-k * (x + 1 / 2)) * Real.exp (-k * (N : ℝ))) atTop (𝓝 0) := by
    rw [← mul_zero (Real.exp (-k * (x + 1 / 2)))]
    exact h_exp_zero.const_mul _
  have h_neg_tendsto :
      Tendsto (fun N : ℕ ↦ 1 - Real.sigmoid (k * (x + (N : ℝ) + 1 / 2))) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ sub_nonneg.mpr (Real.sigmoid_le_one _)) (fun N ↦ ?_) h_neg_bound
    calc 1 - Real.sigmoid (k * (x + (N : ℝ) + 1 / 2))
        ≤ Real.exp (-(k * (x + (N : ℝ) + 1 / 2))) := one_sub_sigmoid_le_exp_neg _
      _ = Real.exp (-k * (x + 1 / 2)) * Real.exp (-k * (N : ℝ)) := by
          rw [← Real.exp_add]
          congr 1
          ring
  have h_neg :
      HasSum (fun n : ℕ ↦ sigmoidWindow (-((n : ℤ) + 1)) x k)
        (1 - Real.sigmoid (k * (x + 1 / 2))) := by
    refine hasSum_tele_nat (fun N ↦ 1 - Real.sigmoid (k * (x + (N : ℝ) + 1 / 2)))
      (fun n ↦ sigmoidWindow (-((n : ℤ) + 1)) x k) (fun n ↦ ?_)
      (fun n ↦ sigmoidWindow_nonneg (-((n : ℤ) + 1)) x hk.le) ?_ h_neg_tendsto
    · simp only [sigmoidWindow_def, Int.cast_neg, Int.cast_add, Int.cast_natCast,
        Int.cast_one, Nat.cast_add, Nat.cast_one]
      have h1 : k * (x - (-((n : ℝ) + 1) - 1 / 2)) = k * (x + ((n : ℝ) + 1) + 1 / 2) := by ring
      have h2 : k * (x - (-((n : ℝ) + 1) + 1 / 2)) = k * (x + (n : ℝ) + 1 / 2) := by ring
      rw [h1, h2]
      ring
    · simp only [Nat.cast_zero, add_zero]
  have h_all :=
    HasSum.of_nat_of_neg_add_one (f := fun n : ℤ ↦ sigmoidWindow n x k) h_pos h_neg
  rw [h_all.tsum_eq]
  ring

/-- Odd symmetry of `roundSigma`: `roundSigma (-x) k = -roundSigma x k`. -/
theorem roundSigma_neg (x k : ℝ) : roundSigma (-x) k = -roundSigma x k := by
  simp only [roundSigma_def]; rw [← (Equiv.neg ℤ).tsum_eq]
  simp only [Equiv.neg_apply, roundSigmaTerm_def, Int.cast_neg, sigmoidWindow_neg, neg_mul,
    tsum_neg]

@[simp]
theorem roundSigma_zero (k : ℝ) : roundSigma 0 k = 0 := by
  have h := roundSigma_neg 0 k; rw [neg_zero] at h; linarith

/-- Integer shift equivariance of `roundSigma`:
`roundSigma (x + m) k = roundSigma x k + m` for every `m : ℤ` and `k > 0`. -/
theorem roundSigma_add_intCast (x : ℝ) (m : ℤ) {k : ℝ} (hk : 0 < k) :
    roundSigma (x + (m : ℝ)) k = roundSigma x k + (m : ℝ) := by
  simp only [roundSigma_def]
  rw [← (Equiv.addRight m).tsum_eq]
  have h_eq : (fun n : ℤ ↦ roundSigmaTerm (Equiv.addRight m n) (x + (m : ℝ)) k) =
      fun n : ℤ ↦ roundSigmaTerm n x k + (m : ℝ) * sigmoidWindow n x k := by
    ext n
    change roundSigmaTerm (n + m) (x + (m : ℝ)) k =
      roundSigmaTerm n x k + (m : ℝ) * sigmoidWindow n x k
    rw [roundSigmaTerm_def, roundSigmaTerm_def, sigmoidWindow_add_intCast, Int.cast_add]; ring
  rw [h_eq, (summable_roundSigmaTerm x hk).tsum_add ((summable_sigmoidWindow x hk).mul_left _),
    tsum_mul_left, tsum_sigmoidWindow x hk, mul_one]

/-- Every integer `m : ℤ` is an exact fixed point of `roundSigma · k` for all `k > 0`. -/
@[simp]
theorem roundSigma_intCast (m : ℤ) {k : ℝ} (hk : 0 < k) : roundSigma (m : ℝ) k = (m : ℝ) := by
  simpa using roundSigma_add_intCast 0 m hk

/-- At `x = 1 / 2`, `roundSigma (1 / 2) k = 1 / 2` for every `k > 0`. -/
theorem roundSigma_half {k : ℝ} (hk : 0 < k) : roundSigma (1 / 2) k = 1 / 2 := by
  have h1 := roundSigma_add_intCast (-1 / 2) 1 hk
  have h2 : (-1 / 2 : ℝ) + (1 : ℤ) = 1 / 2 := by norm_num
  have h3 : roundSigma (-1 / 2) k = -roundSigma (1 / 2) k := by
    simpa [neg_div] using roundSigma_neg (1 / 2) k
  rw [h2, h3, Int.cast_one] at h1; linarith

/-- At every half-integer `x = m + 1 / 2`, `roundSigma (m + 1 / 2) k = m + 1 / 2` for all
`k > 0`. -/
theorem roundSigma_add_half (m : ℤ) {k : ℝ} (hk : 0 < k) :
    roundSigma ((m : ℝ) + 1 / 2) k = (m : ℝ) + 1 / 2 := by
  rw [add_comm (m : ℝ) (1 / 2), roundSigma_add_intCast (1 / 2) m hk, roundSigma_half hk, add_comm]

/-! ### Section 2.3: Normalized Smooth Rounding via Sigmoid Derivatives -/

/-- The derivative kernel `σ'(z) = σ(z)(1 - σ(z))` of the standard sigmoid function. -/
@[expose] noncomputable def sigmoidDeriv (z : ℝ) : ℝ := Real.sigmoid z * (1 - Real.sigmoid z)

lemma sigmoidDeriv_def (z : ℝ) : sigmoidDeriv z = Real.sigmoid z * (1 - Real.sigmoid z) := rfl

/-- `sigmoidDeriv z` is strictly positive for all `z : ℝ`. -/
theorem sigmoidDeriv_pos (z : ℝ) : 0 < sigmoidDeriv z :=
  mul_pos (Real.sigmoid_pos z) (sub_pos.mpr (Real.sigmoid_lt_one z))

theorem sigmoidDeriv_nonneg (z : ℝ) : 0 ≤ sigmoidDeriv z := (sigmoidDeriv_pos z).le

/-- Even symmetry of the sigmoid derivative kernel: `sigmoidDeriv (-z) = sigmoidDeriv z`. -/
@[simp]
theorem sigmoidDeriv_neg (z : ℝ) : sigmoidDeriv (-z) = sigmoidDeriv z := by
  simp only [sigmoidDeriv_def, Real.sigmoid_neg]; ring

/-- Global upper bound `sigmoidDeriv z ≤ 1 / 4`. -/
theorem sigmoidDeriv_le_quarter (z : ℝ) : sigmoidDeriv z ≤ 1 / 4 := by
  rw [sigmoidDeriv_def]; nlinarith [sq_nonneg (Real.sigmoid z - 1 / 2)]

/-- Two-sided exponential lower bound `(1 / 4) * exp (-|z|) ≤ sigmoidDeriv z`. -/
theorem quarter_mul_exp_neg_abs_le_sigmoidDeriv (z : ℝ) :
    (1 / 4) * Real.exp (-|z|) ≤ sigmoidDeriv z := by
  have haux : ∀ u : ℝ, 0 ≤ u → (1 / 4) * Real.exp (-u) ≤ sigmoidDeriv u := by
    intro u hu
    rw [sigmoidDeriv_def, ← Real.sigmoid_neg, Real.sigmoid_def, Real.sigmoid_def, neg_neg]
    have hexp_le : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hexp_pos : 0 < Real.exp (-u) := Real.exp_pos (-u)
    have hden_pos : 0 < 1 + Real.exp (-u) := by linarith
    have hprod : (1 + Real.exp (-u))⁻¹ * (1 + Real.exp u)⁻¹ =
        Real.exp (-u) / (1 + Real.exp (-u)) ^ 2 := by
      rw [Real.exp_neg]; field_simp; ring
    rw [hprod, le_div_iff₀ (sq_pos_of_pos hden_pos)]
    nlinarith [show (1 + Real.exp (-u)) ^ 2 ≤ 4 by nlinarith]
  rcases le_total 0 z with hz | hz
  · rw [abs_of_nonneg hz]; exact haux z hz
  · rw [abs_of_nonpos hz, neg_neg]
    have h := haux (-z) (by linarith)
    rwa [neg_neg, sigmoidDeriv_neg] at h

/-- Exponential upper bound `sigmoidDeriv z ≤ exp (-|z|)`. -/
theorem sigmoidDeriv_le_exp_neg_abs (z : ℝ) : sigmoidDeriv z ≤ Real.exp (-|z|) := by
  rw [sigmoidDeriv_def, ← Real.sigmoid_neg]
  rcases le_total 0 z with hz | hz
  · rw [abs_of_nonneg hz]
    exact (mul_le_of_le_one_left (Real.sigmoid_nonneg (-z)) (Real.sigmoid_le_one z)).trans
      (sigmoid_le_exp (-z))
  · rw [abs_of_nonpos hz, neg_neg]
    exact (mul_le_of_le_one_right (Real.sigmoid_nonneg z) (Real.sigmoid_le_one (-z))).trans
      (sigmoid_le_exp z)

/-- The local bell-shaped density contribution of integer `n : ℤ`:
`ρ_n(x, k) = k * σ(k(x - n))(1 - σ(k(x - n)))`. -/
@[expose] noncomputable def rho (n : ℤ) (x k : ℝ) : ℝ := k * sigmoidDeriv (k * (x - (n : ℝ)))

lemma rho_def (n : ℤ) (x k : ℝ) :
    rho n x k = k * (Real.sigmoid (k * (x - (n : ℝ))) * (1 - Real.sigmoid (k * (x - (n : ℝ))))) :=
  rfl

/-- Numerator `∑' n : ℤ, n * ρ_n(x, k)` of the normalized smooth rounding function. -/
@[expose] noncomputable def roundNormNum (x k : ℝ) : ℝ := ∑' n : ℤ, (n : ℝ) * rho n x k

lemma roundNormNum_def (x k : ℝ) : roundNormNum x k = ∑' n : ℤ, (n : ℝ) * rho n x k := rfl

/-- Denominator `∑' n : ℤ, ρ_n(x, k)` of the normalized smooth rounding function. -/
@[expose] noncomputable def roundNormDen (x k : ℝ) : ℝ := ∑' n : ℤ, rho n x k

lemma roundNormDen_def (x k : ℝ) : roundNormDen x k = ∑' n : ℤ, rho n x k := rfl

/-- Normalized smooth rounding via sigmoid derivatives:
`round_norm(x, k) = (∑' n : ℤ, n * ρ_n(x, k)) / (∑' n : ℤ, ρ_n(x, k))`. -/
@[expose] noncomputable def roundNorm (x k : ℝ) : ℝ := roundNormNum x k / roundNormDen x k

lemma roundNorm_def (x k : ℝ) : roundNorm x k = roundNormNum x k / roundNormDen x k := rfl

/-- For `k > 0`, every local density `rho n x k` is strictly positive. -/
theorem rho_pos (n : ℤ) (x : ℝ) {k : ℝ} (hk : 0 < k) : 0 < rho n x k :=
  mul_pos hk (sigmoidDeriv_pos _)

theorem rho_nonneg (n : ℤ) (x : ℝ) {k : ℝ} (hk : 0 ≤ k) : 0 ≤ rho n x k :=
  mul_nonneg hk (sigmoidDeriv_nonneg _)

/-- Reflection symmetry of the local densities: `ρ_{-n}(-x, k) = ρ_n(x, k)`. -/
@[simp]
theorem rho_neg (n : ℤ) (x k : ℝ) : rho (-n) (-x) k = rho n x k := by
  simp only [rho, Int.cast_neg]
  rw [show k * (-x - -(n : ℝ)) = -(k * (x - (n : ℝ))) by ring, sigmoidDeriv_neg]

/-- Integer translation invariance of the local densities: `ρ_{n+m}(x+m, k) = ρ_n(x, k)`. -/
@[simp]
theorem rho_add_intCast (n m : ℤ) (x k : ℝ) : rho (n + m) (x + (m : ℝ)) k = rho n x k := by
  simp only [rho, Int.cast_add]; congr 2; ring

/-- Lower exponential bound `(k / 4) * exp (-k * |x - n|) ≤ rho n x k` for `k ≥ 0`. -/
theorem quarter_mul_exp_le_rho (n : ℤ) (x : ℝ) {k : ℝ} (hk : 0 ≤ k) :
    (k / 4) * Real.exp (-k * |x - (n : ℝ)|) ≤ rho n x k := by
  rw [rho]
  have h := quarter_mul_exp_neg_abs_le_sigmoidDeriv (k * (x - (n : ℝ)))
  rw [abs_mul, abs_of_nonneg hk, ← neg_mul] at h
  calc (k / 4) * Real.exp (-k * |x - (n : ℝ)|)
      = k * ((1 / 4) * Real.exp (-k * |x - (n : ℝ)|)) := by ring
    _ ≤ k * sigmoidDeriv (k * (x - (n : ℝ))) := mul_le_mul_of_nonneg_left h hk

/-- Upper exponential bound `rho n x k ≤ k * exp (-k * |x - n|)` for `k ≥ 0`. -/
theorem rho_le_exp (n : ℤ) (x : ℝ) {k : ℝ} (hk : 0 ≤ k) :
    rho n x k ≤ k * Real.exp (-k * |x - (n : ℝ)|) := by
  rw [rho]
  have h := sigmoidDeriv_le_exp_neg_abs (k * (x - (n : ℝ)))
  rw [abs_mul, abs_of_nonneg hk, ← neg_mul] at h
  exact mul_le_mul_of_nonneg_left h hk

/-- The denominator series `∑' n : ℤ, rho n x k` is summable for any `k > 0`. -/
theorem summable_rho (x : ℝ) {k : ℝ} (hk : 0 < k) : Summable (fun n : ℤ ↦ rho n x k) := by
  refine .of_norm_bounded (summable_int_exp_neg_abs k x hk) fun n ↦ ?_
  rw [Real.norm_of_nonneg (rho_nonneg n x hk.le)]
  exact rho_le_exp n x hk.le

/-- The numerator series `∑' n : ℤ, n * rho n x k` is summable for any `k > 0`. -/
theorem summable_int_mul_rho (x : ℝ) {k : ℝ} (hk : 0 < k) :
    Summable (fun n : ℤ ↦ (n : ℝ) * rho n x k) := by
  refine .of_norm_bounded (summable_int_mul_exp_neg_abs k x hk) fun n ↦ ?_
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (rho_nonneg n x hk.le)]
  calc |(n : ℝ)| * rho n x k
      ≤ |(n : ℝ)| * (k * Real.exp (-k * |x - (n : ℝ)|)) := by gcongr; exact rho_le_exp n x hk.le
    _ = k * |(n : ℝ)| * Real.exp (-k * |x - (n : ℝ)|) := by ring

/-- Every single term `rho n₀ x k` bounds the total density `roundNormDen x k` from below. -/
theorem rho_le_roundNormDen (n₀ : ℤ) (x : ℝ) {k : ℝ} (hk : 0 < k) :
    rho n₀ x k ≤ roundNormDen x k :=
  (summable_rho x hk).le_tsum n₀ (fun n _ ↦ rho_nonneg n x hk.le)

/-- For `k > 0`, the denominator `roundNormDen x k = ∑' n : ℤ, rho n x k` is strictly positive. -/
theorem roundNormDen_pos (x : ℝ) {k : ℝ} (hk : 0 < k) : 0 < roundNormDen x k :=
  (rho_pos 0 x hk).trans_le (rho_le_roundNormDen 0 x hk)

theorem roundNormDen_ne_zero (x : ℝ) {k : ℝ} (hk : 0 < k) : roundNormDen x k ≠ 0 :=
  (roundNormDen_pos x hk).ne'

/-- The normalized density weights `rho n x k / roundNormDen x k` sum to `1` for every
`k > 0`. -/
theorem tsum_rho_div_roundNormDen (x : ℝ) {k : ℝ} (hk : 0 < k) :
    (∑' n : ℤ, rho n x k / roundNormDen x k) = 1 := by
  rw [tsum_div_const, ← roundNormDen_def, div_self (roundNormDen_ne_zero x hk)]

/-- Even symmetry of the denominator `roundNormDen`: `roundNormDen (-x) k = roundNormDen x k`. -/
@[simp]
theorem roundNormDen_neg (x k : ℝ) : roundNormDen (-x) k = roundNormDen x k := by
  simp only [roundNormDen_def]; rw [← (Equiv.neg ℤ).tsum_eq]
  simp only [Equiv.neg_apply, rho_neg]

/-- Odd symmetry of the numerator `roundNormNum`: `roundNormNum (-x) k = -roundNormNum x k`. -/
@[simp]
theorem roundNormNum_neg (x k : ℝ) : roundNormNum (-x) k = -roundNormNum x k := by
  simp only [roundNormNum_def]; rw [← (Equiv.neg ℤ).tsum_eq]
  simp only [Equiv.neg_apply, Int.cast_neg, rho_neg, neg_mul, tsum_neg]

/-- Odd symmetry of `roundNorm`: `roundNorm (-x) k = -roundNorm x k`. -/
theorem roundNorm_neg (x k : ℝ) : roundNorm (-x) k = -roundNorm x k := by
  simp only [roundNorm_def, roundNormNum_neg, roundNormDen_neg, neg_div]

@[simp]
theorem roundNorm_zero (k : ℝ) : roundNorm 0 k = 0 := by
  have h := roundNorm_neg 0 k; rw [neg_zero] at h; linarith

/-- Integer periodicity of `roundNormDen`: `roundNormDen (x + m) k = roundNormDen x k`. -/
@[simp]
theorem roundNormDen_add_intCast (x : ℝ) (m : ℤ) (k : ℝ) :
    roundNormDen (x + (m : ℝ)) k = roundNormDen x k := by
  simp only [roundNormDen_def]; rw [← (Equiv.addRight m).tsum_eq]
  congr 1; ext n; exact rho_add_intCast n m x k

/-- Integer shift equivariance of `roundNorm`:
`roundNorm (x + m) k = roundNorm x k + m` for every `m : ℤ` and `k > 0`. -/
theorem roundNorm_add_intCast (x : ℝ) (m : ℤ) {k : ℝ} (hk : 0 < k) :
    roundNorm (x + (m : ℝ)) k = roundNorm x k + (m : ℝ) := by
  have hden : roundNormDen x k ≠ 0 := roundNormDen_ne_zero x hk
  simp only [roundNorm_def, roundNormDen_add_intCast]
  have hnum : roundNormNum (x + (m : ℝ)) k = roundNormNum x k + (m : ℝ) * roundNormDen x k := by
    simp only [roundNormNum_def, roundNormDen_def]; rw [← (Equiv.addRight m).tsum_eq]
    have h_eq : (fun n : ℤ ↦ ((Equiv.addRight m n : ℤ) : ℝ) * rho (Equiv.addRight m n) (x + m) k) =
        fun n : ℤ ↦ (n : ℝ) * rho n x k + (m : ℝ) * rho n x k := by
      ext n
      change ((n + m : ℤ) : ℝ) * rho (n + m) (x + (m : ℝ)) k =
        (n : ℝ) * rho n x k + (m : ℝ) * rho n x k
      rw [rho_add_intCast, Int.cast_add]; ring
    rw [h_eq, (summable_int_mul_rho x hk).tsum_add ((summable_rho x hk).mul_left _), tsum_mul_left]
  rw [hnum, add_div, mul_div_cancel_right₀ _ hden]

/-- Every integer `m : ℤ` is an exact fixed point of `roundNorm · k` for all `k > 0`. -/
@[simp]
theorem roundNorm_intCast (m : ℤ) {k : ℝ} (hk : 0 < k) : roundNorm (m : ℝ) k = (m : ℝ) := by
  simpa using roundNorm_add_intCast 0 m hk

/-- At `x = 1 / 2`, `roundNorm (1 / 2) k = 1 / 2` for every `k > 0`. -/
theorem roundNorm_half {k : ℝ} (hk : 0 < k) : roundNorm (1 / 2) k = 1 / 2 := by
  have h1 := roundNorm_add_intCast (-1 / 2) 1 hk
  have h2 : (-1 / 2 : ℝ) + (1 : ℤ) = 1 / 2 := by norm_num
  have h3 : roundNorm (-1 / 2) k = -roundNorm (1 / 2) k := by
    simpa [neg_div] using roundNorm_neg (1 / 2) k
  rw [h2, h3, Int.cast_one] at h1; linarith

/-- At every half-integer `x = m + 1 / 2`, `roundNorm (m + 1 / 2) k = m + 1 / 2` for all
`k > 0`. -/
theorem roundNorm_add_half (m : ℤ) {k : ℝ} (hk : 0 < k) :
    roundNorm ((m : ℝ) + 1 / 2) k = (m : ℝ) + 1 / 2 := by
  rw [add_comm (m : ℝ) (1 / 2), roundNorm_add_intCast (1 / 2) m hk, roundNorm_half hk, add_comm]

end Papers.arxiv_2504_19026
