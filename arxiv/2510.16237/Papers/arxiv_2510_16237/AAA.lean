/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuji Nakatsukasa and Lloyd N. Trefethen,
   "Applications of AAA rational approximation", arXiv:2510.16237 (v1),
   https://arxiv.org/abs/2510.16237 (DOI: https://doi.org/10.1017/S0962492925100263). Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.BarycentricRational
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Order.Compact

/-!
# The AAA Rational Approximation Algorithm

Formalization of Sections 2, 4, 5, and 32 of `p.tex`
(*Applications of AAA rational approximation*, Yuji Nakatsukasa and Lloyd N. Trefethen):

1. **Exact-arithmetic AAA algorithm and convergence (Section 2, Theorem 2.1)**:
   discrete `ℓ∞` error `maxSampleError` and norm `maxSampleNorm`, support/remainder indexing,
   exact AAA states `IsAAAState` and greedy sequences `IsAAAGreedySeq`, existence of greedy
   sequences `exists_aaa_greedy_seq`, exact-arithmetic convergence `aaa_exact_convergence`, and
   the half-way `n = ⌊m/2⌋` Loewner nullvector interpolation theorem
   `aaa_halfway_exact_interpolation`.
2. **Generalized arrowhead eigenvalue pencil (Section 4, Eq. (8))**:
   spectral characterizations `poles_iff_arrowhead_det_zero` and `zeros_iff_arrowhead_det_zero` of
   zeros of the barycentric denominator and numerator, together with the explicit eigenvector
   verification `arrowhead_eigenvector_mulVec_eq`.
3. **Schneider--Werner barycentric derivative formulas (Section 5)**:
   complex differentiability and exact derivative formulas away from support points
   (`barycentric_deriv_off_support`, Eq. (14)) and at support points
   (`barycentric_deriv_at_support`, Eq. (15)).
4. **Ill-posedness of best type `(1, 1)` approximation with `r(∞) = 0` (Section 32)**:
   the test function `mnTestFun x = 2 * x * Real.exp (1 - x)`, its range and `ℓ∞` error `1`
   against the constant `1` (`mnTestFun_range_bounds`, `const_one_error_eq_one`), strict lower
   bound `> 1` for every pole-free type `(0, 1)` approximant (`type01_approx_error_gt_one`), and
   arbitrarily close approximation by `1 / (1 + ε * x)` (`exists_type01_approx_error_lt`).

## Main declarations

* `Papers.arxiv_2510_16237.AAA.maxSampleError`, `Papers.arxiv_2510_16237.AAA.maxSampleNorm`,
  `Papers.arxiv_2510_16237.AAA.sampleMean`, `Papers.arxiv_2510_16237.AAA.remFinset`,
  `Papers.arxiv_2510_16237.AAA.remIndex`, `Papers.arxiv_2510_16237.AAA.suppNodes`,
  `Papers.arxiv_2510_16237.AAA.suppVals`, `Papers.arxiv_2510_16237.AAA.remNodes`,
  `Papers.arxiv_2510_16237.AAA.remVals`, `Papers.arxiv_2510_16237.AAA.aaaLoewnerMatrix`,
  `Papers.arxiv_2510_16237.AAA.aaaApprox`, `Papers.arxiv_2510_16237.AAA.IsUnitWeight`,
  `Papers.arxiv_2510_16237.AAA.IsLoewnerMinWeight`, `Papers.arxiv_2510_16237.AAA.IsAAAState`,
  `Papers.arxiv_2510_16237.AAA.IsAAAGreedySeq`.
* `Papers.arxiv_2510_16237.AAA.uniformWeights_isLoewnerMinWeight`,
  `Papers.arxiv_2510_16237.AAA.exists_aaa_greedy_seq`,
  `Papers.arxiv_2510_16237.AAA.loewnerMinWeight_mulVec_eq_zero_of_halfway`,
  `Papers.arxiv_2510_16237.AAA.aaa_exact_convergence`,
  `Papers.arxiv_2510_16237.AAA.aaa_halfway_exact_interpolation`.
* `Papers.arxiv_2510_16237.AAA.poles_iff_arrowhead_det_zero`,
  `Papers.arxiv_2510_16237.AAA.zeros_iff_arrowhead_det_zero`,
  `Papers.arxiv_2510_16237.AAA.arrowhead_eigenvector_mulVec_eq`.
* `Papers.arxiv_2510_16237.AAA.barycentric_deriv_off_support`,
  `Papers.arxiv_2510_16237.AAA.barycentric_deriv_at_support`.
* `Papers.arxiv_2510_16237.AAA.mnTestFun`,
  `Papers.arxiv_2510_16237.AAA.mnTestFun_range_bounds`,
  `Papers.arxiv_2510_16237.AAA.const_one_error_eq_one`,
  `Papers.arxiv_2510_16237.AAA.type01_approx_error_gt_one`,
  `Papers.arxiv_2510_16237.AAA.exists_type01_approx_error_lt`.

## Source correspondence

In `p.tex`:

* Section 2 (`p.tex:220–455`, Theorem 2.1 at `p.tex:433–444`):
  `maxSampleError`, `maxSampleNorm`, `IsAAAState`, `IsAAAGreedySeq`,
  `exists_aaa_greedy_seq`, `aaa_exact_convergence`, `aaa_halfway_exact_interpolation`. (At the
  half-way degree `n = ⌊m/2⌋`, `p.tex:439–440` mentions zero barycentric weights as the
  obstruction to exact interpolation; unattainable points where `barycentricDen t β (Z i) = 0`
  can also prevent interpolation even with nonzero weights, as witnessed by
  `Complex.unattainable_loewner_nullvector_witness`, so `aaa_halfway_exact_interpolation` assumes
  both nonzero weights and nonzero denominator at non-support sample points.)
* Section 4 (`p.tex:834–857`):
  `poles_iff_arrowhead_det_zero`, `zeros_iff_arrowhead_det_zero`,
  `arrowhead_eigenvector_mulVec_eq`.
* Section 5 (`p.tex:1265–1310`):
  `barycentric_deriv_off_support`, `barycentric_deriv_at_support`.
* Section 32, Type `(m, n)` rational approximation (`p.tex:6932–6949`):
  `mnTestFun`, `mnTestFun_range_bounds`, `const_one_error_eq_one`,
  `type01_approx_error_gt_one`, `exists_type01_approx_error_lt`.
-/

public section

open Filter Topology

namespace Papers.arxiv_2510_16237.AAA

/-! ### Section 1: Discrete Error Norms and Exact-Arithmetic AAA Iteration (Section 2) -/

section AAAAlgorithm

/-- Discrete `ℓ∞` approximation error `max_i ‖r(Z i) - F i‖` on a nonempty sample set (`0 < m`). -/
@[nolint defsWithUnderscore]
noncomputable def maxSampleError {m : ℕ} (hm : 0 < m) (Z F : Fin m → ℂ) (r : ℂ → ℂ) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm)) fun i ↦
    ‖r (Z i) - F i‖

/-- Definitional formula for `maxSampleError`. -/
theorem maxSampleError_def {m : ℕ} (hm : 0 < m) (Z F : Fin m → ℂ) (r : ℂ → ℂ) :
    maxSampleError hm Z F r =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm)) fun i ↦
        ‖r (Z i) - F i‖ := by
  unfold maxSampleError; rfl

/-- Discrete `ℓ∞` norm `max_i ‖F i‖` of a nonempty sample value vector (`0 < m`). -/
@[nolint defsWithUnderscore]
noncomputable def maxSampleNorm {m : ℕ} (hm : 0 < m) (F : Fin m → ℂ) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm)) fun i ↦ ‖F i‖

/-- Definitional formula for `maxSampleNorm`. -/
theorem maxSampleNorm_def {m : ℕ} (hm : 0 < m) (F : Fin m → ℂ) :
    maxSampleNorm hm F =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm)) fun i ↦
        ‖F i‖ := by
  unfold maxSampleNorm; rfl

/-- Pointwise sample error is bounded above by `maxSampleError`. -/
theorem le_maxSampleError {m : ℕ} (hm : 0 < m) (Z F : Fin m → ℂ) (r : ℂ → ℂ) (i : Fin m) :
    ‖r (Z i) - F i‖ ≤ maxSampleError hm Z F r :=
  Finset.le_sup' (fun j : Fin m ↦ ‖r (Z j) - F j‖) (Finset.mem_univ i)

/-- `maxSampleError` is nonnegative. -/
theorem maxSampleError_nonneg {m : ℕ} (hm : 0 < m) (Z F : Fin m → ℂ) (r : ℂ → ℂ) :
    0 ≤ maxSampleError hm Z F r := by
  let i₀ : Fin m := ⟨0, hm⟩
  exact (norm_nonneg _).trans (le_maxSampleError hm Z F r i₀)

/-- `maxSampleError hm Z F r ≤ c` iff every pointwise sample error is at most `c`. -/
theorem maxSampleError_le_iff {m : ℕ} (hm : 0 < m) (Z F : Fin m → ℂ) (r : ℂ → ℂ) {c : ℝ} :
    maxSampleError hm Z F r ≤ c ↔ ∀ i : Fin m, ‖r (Z i) - F i‖ ≤ c := by
  rw [maxSampleError_def, Finset.sup'_le_iff]
  exact ⟨fun h i ↦ h i (Finset.mem_univ i), fun h i _ ↦ h i⟩

/-- Pointwise sample norm is bounded above by `maxSampleNorm`. -/
theorem le_maxSampleNorm {m : ℕ} (hm : 0 < m) (F : Fin m → ℂ) (i : Fin m) :
    ‖F i‖ ≤ maxSampleNorm hm F :=
  Finset.le_sup' (fun j : Fin m ↦ ‖F j‖) (Finset.mem_univ i)

/-- `maxSampleNorm` is nonnegative. -/
theorem maxSampleNorm_nonneg {m : ℕ} (hm : 0 < m) (F : Fin m → ℂ) :
    0 ≤ maxSampleNorm hm F := by
  let i₀ : Fin m := ⟨0, hm⟩
  exact (norm_nonneg _).trans (le_maxSampleNorm hm F i₀)

/-- `maxSampleNorm hm F` is strictly positive whenever `F ≠ 0`. -/
theorem maxSampleNorm_pos_of_ne_zero {m : ℕ} (hm : 0 < m) {F : Fin m → ℂ} (hF : F ≠ 0) :
    0 < maxSampleNorm hm F := by
  obtain ⟨i, hi⟩ : ∃ i : Fin m, F i ≠ 0 := by
    by_contra h
    push Not at h
    exact hF (funext h)
  exact (norm_pos_iff.mpr hi).trans_le (le_maxSampleNorm hm F i)

/-- Arithmetic mean `(∑ i, F i) / m` of the sample values `F`. -/
@[nolint defsWithUnderscore]
noncomputable def sampleMean {m : ℕ} (F : Fin m → ℂ) : ℂ :=
  (∑ i, F i) / m

/-- Finset of sample indices outside the range of `supp : Fin (k + 1) → Fin m`. -/
@[nolint defsWithUnderscore]
def remFinset {m k : ℕ} (supp : Fin (k + 1) → Fin m) : Finset (Fin m) :=
  Finset.univ \ Finset.image supp Finset.univ

private lemma mem_remFinset_iff {m k : ℕ} {supp : Fin (k + 1) → Fin m} {i : Fin m} :
    i ∈ remFinset supp ↔ i ∉ Set.range supp := by
  simp [remFinset]

private lemma remFinset_card {m k : ℕ} {supp : Fin (k + 1) → Fin m}
    (hsupp : Function.Injective supp) :
    (remFinset supp).card = m - (k + 1) := by
  rw [remFinset, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
    Finset.card_image_of_injective _ hsupp, Finset.card_univ, Fintype.card_fin]

/-- Canonical order-preserving enumeration of the non-support indices `remFinset supp`. -/
@[nolint defsWithUnderscore]
noncomputable def remIndex {m k : ℕ} (supp : Fin (k + 1) → Fin m) :
    Fin (remFinset supp).card ↪o Fin m :=
  (remFinset supp).orderEmbOfFin rfl

private lemma exists_remIndex_eq {m k : ℕ} {supp : Fin (k + 1) → Fin m} {i : Fin m}
    (hi : i ∈ remFinset supp) :
    ∃ i' : Fin (remFinset supp).card, remIndex supp i' = i := by
  have hmem : i ∈ Set.range (remIndex supp) := by
    rw [remIndex, Finset.range_orderEmbOfFin]
    exact hi
  exact hmem

/-- Chosen support nodes `t j = Z (supp j)`. -/
@[nolint defsWithUnderscore]
def suppNodes {m k : ℕ} (Z : Fin m → ℂ) (supp : Fin (k + 1) → Fin m) : Fin (k + 1) → ℂ :=
  fun j ↦ Z (supp j)

/-- Chosen support values `ft j = F (supp j)`. -/
@[nolint defsWithUnderscore]
def suppVals {m k : ℕ} (F : Fin m → ℂ) (supp : Fin (k + 1) → Fin m) : Fin (k + 1) → ℂ :=
  fun j ↦ F (supp j)

/-- Remaining non-support sample nodes `Z (remIndex supp i)`. -/
@[nolint defsWithUnderscore]
noncomputable def remNodes {m k : ℕ} (Z : Fin m → ℂ) (supp : Fin (k + 1) → Fin m) :
    Fin (remFinset supp).card → ℂ :=
  fun i ↦ Z (remIndex supp i)

/-- Remaining non-support sample values `F (remIndex supp i)`. -/
@[nolint defsWithUnderscore]
noncomputable def remVals {m k : ℕ} (F : Fin m → ℂ) (supp : Fin (k + 1) → Fin m) :
    Fin (remFinset supp).card → ℂ :=
  fun i ↦ F (remIndex supp i)

/-- The `(m - k - 1) × (k + 1)` Loewner matrix on the remaining non-support sample points. -/
@[nolint defsWithUnderscore]
noncomputable def aaaLoewnerMatrix {m k : ℕ} (Z F : Fin m → ℂ) (supp : Fin (k + 1) → Fin m) :
    Matrix (Fin (remFinset supp).card) (Fin (k + 1)) ℂ :=
  Complex.loewnerMatrix (remNodes Z supp) (remVals F supp) (suppNodes Z supp) (suppVals F supp)

/-- Barycentric rational approximant associated with support indices `supp` and weights `β`. -/
@[nolint defsWithUnderscore]
noncomputable def aaaApprox {m k : ℕ} (Z F : Fin m → ℂ) (supp : Fin (k + 1) → Fin m)
    (β : Fin (k + 1) → ℂ) : ℂ → ℂ :=
  Complex.barycentricEval (suppNodes Z supp) (suppVals F supp) β

/-- Unit `ℓ²` normalization `∑ j, ‖β j‖² = 1` for barycentric weights. -/
@[nolint defsWithUnderscore]
def IsUnitWeight {k : ℕ} (β : Fin (k + 1) → ℂ) : Prop :=
  ∑ j, ‖β j‖ ^ 2 = 1

/-- `β` minimizes `‖A *ᵥ v‖₂²` over all unit-norm weight vectors `v` for the Loewner matrix `A`. -/
@[nolint defsWithUnderscore]
def IsLoewnerMinWeight {m k : ℕ} (Z F : Fin m → ℂ) (supp : Fin (k + 1) → Fin m)
    (β : Fin (k + 1) → ℂ) : Prop :=
  IsUnitWeight β ∧
    ∀ v : Fin (k + 1) → ℂ, IsUnitWeight v →
      ∑ i, ‖(aaaLoewnerMatrix Z F supp).mulVec β i‖ ^ 2 ≤
        ∑ i, ‖(aaaLoewnerMatrix Z F supp).mulVec v i‖ ^ 2

/-- An exact-arithmetic AAA state at step `k` consists of `k + 1` distinct support indices `supp`
and a unit-norm Loewner-minimizing weight vector `β`. -/
@[nolint defsWithUnderscore]
def IsAAAState {m k : ℕ} (Z F : Fin m → ℂ) (supp : Fin (k + 1) → Fin m)
    (β : Fin (k + 1) → ℂ) : Prop :=
  Function.Injective supp ∧ IsLoewnerMinWeight Z F supp β

/-- An exact-arithmetic AAA greedy sequence: starting from a sample index maximizing `‖F i‖`
(corresponding to the zero initial approximant `r = 0`), extending at each step by a remaining
non-support index maximizing `‖F i - r_k(Z i)‖`, solving the unit-norm Loewner minimization
problem at every step, and using nonzero weights at the final full-interpolation step
`k = m - 1`. -/
@[nolint defsWithUnderscore]
def IsAAAGreedySeq {m : ℕ} (hm : 0 < m) (Z F : Fin m → ℂ)
    (supp : ∀ k : Fin m, Fin (k.1 + 1) → Fin m)
    (β : ∀ k : Fin m, Fin (k.1 + 1) → ℂ) : Prop :=
  (∀ k : Fin m, IsAAAState Z F (supp k) (β k)) ∧
    (∀ i : Fin m, ‖F i‖ ≤ ‖F (supp ⟨0, hm⟩ 0)‖) ∧
    (∀ (k : ℕ) (hk1 : k + 1 < m),
      (∀ j : Fin (k + 1), supp ⟨k + 1, hk1⟩ j.castSucc = supp ⟨k, Nat.lt_of_succ_lt hk1⟩ j) ∧
      supp ⟨k + 1, hk1⟩ (Fin.last (k + 1)) ∈ remFinset (supp ⟨k, Nat.lt_of_succ_lt hk1⟩) ∧
      ∀ i ∈ remFinset (supp ⟨k, Nat.lt_of_succ_lt hk1⟩),
        ‖F i - aaaApprox Z F (supp ⟨k, Nat.lt_of_succ_lt hk1⟩)
          (β ⟨k, Nat.lt_of_succ_lt hk1⟩) (Z i)‖ ≤
          ‖F (supp ⟨k + 1, hk1⟩ (Fin.last (k + 1))) -
            aaaApprox Z F (supp ⟨k, Nat.lt_of_succ_lt hk1⟩)
              (β ⟨k, Nat.lt_of_succ_lt hk1⟩) (Z (supp ⟨k + 1, hk1⟩ (Fin.last (k + 1))))‖) ∧
    (∀ j : Fin (m - 1 + 1), β ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ j ≠ 0)

/-- At the full-support step `k = m - 1`, the uniform weight vector `β j = (√m)⁻¹` has unit norm,
all entries nonzero, and minimizes the empty Loewner problem. -/
theorem uniformWeights_isLoewnerMinWeight {m : ℕ} (hm : 0 < m) (Z F : Fin m → ℂ)
    {supp : Fin (m - 1 + 1) → Fin m} (hsupp : Function.Injective supp) :
    let β : Fin (m - 1 + 1) → ℂ := fun _ ↦ ((Real.sqrt m)⁻¹ : ℂ)
    IsLoewnerMinWeight Z F supp β ∧ ∀ j, β j ≠ 0 := by
  intro β
  have hcard : (remFinset supp).card = 0 := by
    rw [remFinset_card hsupp]
    omega
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsqrt_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
  have hβ_norm : IsUnitWeight β := by
    rw [IsUnitWeight]
    have hterm : ∀ j : Fin (m - 1 + 1), ‖β j‖ ^ 2 = (m : ℝ)⁻¹ := fun _ ↦ by
      dsimp only [β]
      rw [← Complex.ofReal_inv, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hsqrt_pos.le), inv_pow, Real.sq_sqrt hm_pos.le]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hlen : ((m - 1 + 1 : ℕ) : ℝ) = m := by exact_mod_cast Nat.sub_add_cancel hm
    rw [hlen, mul_inv_cancel₀ hm_pos.ne']
  refine ⟨⟨hβ_norm, fun v _ ↦ ?_⟩, fun _ ↦ by
    dsimp only [β]
    exact inv_ne_zero (Complex.ofReal_ne_zero.mpr hsqrt_pos.ne')⟩
  have hempty : IsEmpty (Fin (remFinset supp).card) := by
    rw [hcard]
    exact Fin.isEmpty
  simp

private lemma exists_loewnerMinWeight {m k : ℕ} (Z F : Fin m → ℂ)
    (supp : Fin (k + 1) → Fin m) :
    ∃ β : Fin (k + 1) → ℂ, IsLoewnerMinWeight Z F supp β := by
  let S : Set (Fin (k + 1) → ℂ) := {v | IsUnitWeight v}
  let obj : (Fin (k + 1) → ℂ) → ℝ := fun v ↦ ∑ i, ‖(aaaLoewnerMatrix Z F supp).mulVec v i‖ ^ 2
  have hS_closed : IsClosed S := by
    have hcont : Continuous (fun v : Fin (k + 1) → ℂ ↦ ∑ j, ‖v j‖ ^ 2) := by fun_prop
    exact isClosed_singleton.preimage hcont
  have hS_sub : S ⊆ Metric.closedBall (0 : Fin (k + 1) → ℂ) 1 := by
    intro v hv
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    have hsq : ‖v j‖ ^ 2 ≤ 1 := by
      have hle := Finset.single_le_sum (fun r _ ↦ sq_nonneg ‖v r‖) (Finset.mem_univ j)
      exact hle.trans_eq hv
    nlinarith [norm_nonneg (v j)]
  have hS_compact : IsCompact S := (isCompact_closedBall (0 : Fin (k + 1) → ℂ) 1).of_isClosed_subset
    hS_closed hS_sub
  have hS_ne : S.Nonempty := by
    refine ⟨fun j ↦ if j = 0 then 1 else 0, ?_⟩
    change ∑ j : Fin (k + 1), ‖(if j = 0 then (1 : ℂ) else 0)‖ ^ 2 = 1
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj; simp [hj]
    · intro h0; exact (h0 (Finset.mem_univ 0)).elim
  have hobj_cont : Continuous obj := by
    have hmul_cont : ∀ i, Continuous
        (fun v : Fin (k + 1) → ℂ ↦ (aaaLoewnerMatrix Z F supp).mulVec v i) := by
      intro i
      simp_rw [Matrix.mulVec, dotProduct]
      fun_prop
    dsimp only [obj]
    fun_prop
  obtain ⟨β, hβ_mem, hβ_min⟩ := hS_compact.exists_isMinOn hS_ne hobj_cont.continuousOn
  exact ⟨β, hβ_mem, fun v hv ↦ hβ_min hv⟩

private noncomputable def pickAAAWeight {m : ℕ} (Z F : Fin m → ℂ)
    (k : ℕ) (s : Fin (k + 1) → Fin m) : Fin (k + 1) → ℂ := by
  classical
  exact if k = m - 1 then
    fun _ ↦ ((Real.sqrt m)⁻¹ : ℂ)
  else
    Classical.choose (exists_loewnerMinWeight Z F s)

private lemma pickAAAWeight_spec {m : ℕ} (hm : 0 < m) (Z F : Fin m → ℂ)
    (k : ℕ) (s : Fin (k + 1) → Fin m) (hs : Function.Injective s) :
    IsLoewnerMinWeight Z F s (pickAAAWeight Z F k s) ∧
      (k = m - 1 → ∀ j, pickAAAWeight Z F k s j ≠ 0) := by
  classical
  by_cases hlast : k = m - 1
  · subst hlast
    have huni := uniformWeights_isLoewnerMinWeight hm Z F hs
    refine ⟨?_, fun _ j ↦ ?_⟩
    · simpa [pickAAAWeight] using huni.1
    · simpa [pickAAAWeight] using huni.2 j
  · refine ⟨?_, fun h ↦ absurd h hlast⟩
    simp only [pickAAAWeight, hlast, ite_false]
    exact Classical.choose_spec (exists_loewnerMinWeight Z F s)

private noncomputable def greedyStep {m : ℕ} (hm : 0 < m) (Z F : Fin m → ℂ) (i₀ : Fin m) :
    ∀ k : ℕ, { p : (k < m → Fin (k + 1) → Fin m) × (k < m → Fin (k + 1) → ℂ) //
      (∀ hk : k < m, IsAAAState Z F (p.1 hk) (p.2 hk)) ∧
      (∀ hk : k < m, k = m - 1 → ∀ j, p.2 hk j ≠ 0) }
  | 0 =>
    let s0 : 0 < m → Fin 1 → Fin m := fun _ _ ↦ i₀
    have hs0 : ∀ hk : 0 < m, Function.Injective (s0 hk) := fun _ a b _ ↦ Subsingleton.elim a b
    let b0 : 0 < m → Fin 1 → ℂ := fun hk ↦ pickAAAWeight Z F 0 (s0 hk)
    ⟨(s0, b0),
      fun hk ↦ ⟨hs0 hk, (pickAAAWeight_spec hm Z F 0 (s0 hk) (hs0 hk)).1⟩,
      fun hk hlast ↦ (pickAAAWeight_spec hm Z F 0 (s0 hk) (hs0 hk)).2 hlast⟩
  | k + 1 => by
    classical
    let ih := greedyStep hm Z F i₀ k
    by_cases hk1 : k + 1 < m
    · have hk : k < m := Nat.lt_of_succ_lt hk1
      let sk := ih.1.1 hk
      let bk := ih.1.2 hk
      have hsk_inj : Function.Injective sk := (ih.2.1 hk).1
      have hrem_ne : (remFinset sk).Nonempty := by
        rw [← Finset.card_pos, remFinset_card hsk_inj]
        omega
      let iNew : Fin m := Classical.choose (Finset.exists_max_image (remFinset sk)
        (fun i ↦ ‖F i - aaaApprox Z F sk bk (Z i)‖) hrem_ne)
      let sNext : Fin (k + 2) → Fin m := Fin.snoc sk iNew
      have hiNew_mem : iNew ∈ remFinset sk :=
        (Classical.choose_spec (Finset.exists_max_image (remFinset sk)
          (fun i ↦ ‖F i - aaaApprox Z F sk bk (Z i)‖) hrem_ne)).1
      have hsNext_inj : Function.Injective sNext := by
        intro a b hab
        rcases Fin.eq_castSucc_or_eq_last a with ⟨a', rfl⟩ | rfl
        · rcases Fin.eq_castSucc_or_eq_last b with ⟨b', rfl⟩ | rfl
          · have h' : sk a' = sk b' := by simpa [sNext] using hab
            rw [hsk_inj h']
          · have hmem : iNew ∈ Set.range sk := ⟨a', by simpa [sNext] using hab⟩
            exact absurd hmem ((mem_remFinset_iff).mp hiNew_mem)
        · rcases Fin.eq_castSucc_or_eq_last b with ⟨b', rfl⟩ | rfl
          · have hmem : iNew ∈ Set.range sk := ⟨b', by simpa [sNext] using hab.symm⟩
            exact absurd hmem ((mem_remFinset_iff).mp hiNew_mem)
          · rfl
      let s' : k + 1 < m → Fin (k + 2) → Fin m := fun _ ↦ sNext
      let b' : k + 1 < m → Fin (k + 2) → ℂ := fun _ ↦ pickAAAWeight Z F (k + 1) sNext
      exact ⟨(s', b'),
        fun _ ↦ ⟨hsNext_inj, (pickAAAWeight_spec hm Z F (k + 1) sNext hsNext_inj).1⟩,
        fun _ hlast ↦ (pickAAAWeight_spec hm Z F (k + 1) sNext hsNext_inj).2 hlast⟩
    · exact ⟨(fun h ↦ absurd h hk1, fun h ↦ absurd h hk1),
        fun h ↦ absurd h hk1, fun h ↦ absurd h hk1⟩

/-- Existence of an exact-arithmetic AAA greedy sequence for any nonempty sample set `Z` and
values `F` (establishing non-vacuity of `IsAAAGreedySeq`). -/
theorem exists_aaa_greedy_seq {m : ℕ} (hm : 0 < m) (Z F : Fin m → ℂ) :
    ∃ (supp : ∀ k : Fin m, Fin (k.1 + 1) → Fin m)
      (β : ∀ k : Fin m, Fin (k.1 + 1) → ℂ),
      IsAAAGreedySeq hm Z F supp β := by
  classical
  obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ
    (fun i : Fin m ↦ ‖F i‖)
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm))
  let supp : ∀ k : Fin m, Fin (k.1 + 1) → Fin m := fun k ↦ (greedyStep hm Z F i₀ k.1).1.1 k.2
  let β : ∀ k : Fin m, Fin (k.1 + 1) → ℂ := fun k ↦ (greedyStep hm Z F i₀ k.1).1.2 k.2
  refine ⟨supp, β, fun k ↦ (greedyStep hm Z F i₀ k.1).2.1 k.2, fun i ↦ ?_, fun k hk1 ↦ ?_, ?_⟩
  · exact hi₀_max i (Finset.mem_univ i)
  · have hk : k < m := Nat.lt_of_succ_lt hk1
    let sk := (greedyStep hm Z F i₀ k).1.1 hk
    let bk := (greedyStep hm Z F i₀ k).1.2 hk
    have hsk_inj : Function.Injective sk := ((greedyStep hm Z F i₀ k).2.1 hk).1
    have hrem_ne : (remFinset sk).Nonempty := by
      rw [← Finset.card_pos, remFinset_card hsk_inj]
      omega
    have hspec := Classical.choose_spec (Finset.exists_max_image (remFinset sk)
      (fun i ↦ ‖F i - aaaApprox Z F sk bk (Z i)‖) hrem_ne)
    have hsupp_succ : supp ⟨k + 1, hk1⟩ = Fin.snoc sk (Classical.choose
        (Finset.exists_max_image (remFinset sk)
          (fun i ↦ ‖F i - aaaApprox Z F sk bk (Z i)‖) hrem_ne)) := by
      simp [supp, greedyStep, hk1, sk, bk]
    refine ⟨fun j ↦ ?_, ?_, fun i hi ↦ ?_⟩
    · rw [hsupp_succ, Fin.snoc_castSucc]
    · rw [hsupp_succ, Fin.snoc_last]; exact hspec.1
    · rw [hsupp_succ, Fin.snoc_last]; exact hspec.2 i hi
  · exact (greedyStep hm Z F i₀ (m - 1)).2.2 (Nat.sub_lt hm Nat.one_pos) rfl

private lemma full_support_error_eq_zero {m : ℕ} (hm : 0 < m) {Z F : Fin m → ℂ}
    (hZ : Function.Injective Z) {supp : Fin (m - 1 + 1) → Fin m}
    (hsupp : Function.Injective supp) {w : Fin (m - 1 + 1) → ℂ} (hw : ∀ j, w j ≠ 0) :
    (∀ i : Fin m, aaaApprox Z F supp w (Z i) = F i) ∧
      maxSampleError hm Z F (aaaApprox Z F supp w) = 0 := by
  have hsurj : Function.Surjective supp := by
    have hcard : Fintype.card (Fin (m - 1 + 1)) = Fintype.card (Fin m) := by
      simp only [Fintype.card_fin]
      omega
    exact (Fintype.bijective_iff_injective_and_card supp).mpr ⟨hsupp, hcard⟩ |>.2
  have ht_inj : Function.Injective (suppNodes Z supp) := hZ.comp hsupp
  have hpoint : ∀ i : Fin m, aaaApprox Z F supp w (Z i) = F i := by
    intro i
    obtain ⟨j, hj⟩ := hsurj i
    rw [← hj]
    exact Complex.barycentricEval_support ht_inj (hw j)
  refine ⟨hpoint, ?_⟩
  refine le_antisymm ?_ (maxSampleError_nonneg hm Z F _)
  rw [maxSampleError_le_iff]
  intro i
  rw [hpoint i, sub_self, norm_zero]

/-- **Theorem 2.1 (Exact-Arithmetic Convergence of AAA, Section 2)**:
For any nonempty distinct sample set `Z : Fin m → ℂ`, sample values `F : Fin m → ℂ`,
tolerance `tol ≥ 0`, and any exact-arithmetic AAA greedy sequence `(supp, β)`, the iteration
terminates at some step `n ≤ m - 1` with a barycentric rational approximant
`r = aaaApprox Z F (supp ⟨n, hn⟩) (β ⟨n, hn⟩)` of degree `≤ n` satisfying
`maxSampleError hm Z F r ≤ tol * maxSampleNorm hm F` (hence relative error `≤ tol` when `F ≠ 0`,
and exact interpolation `maxSampleError hm Z F r = 0` when `n = m - 1`). -/
theorem aaa_exact_convergence {m : ℕ} (hm : 0 < m) {Z F : Fin m → ℂ}
    (hZ : Function.Injective Z) {tol : ℝ} (htol : 0 ≤ tol)
    {supp : ∀ k : Fin m, Fin (k.1 + 1) → Fin m}
    {β : ∀ k : Fin m, Fin (k.1 + 1) → ℂ}
    (hseq : IsAAAGreedySeq hm Z F supp β) :
    ∃ (n : ℕ) (hn : n < m),
      let t := suppNodes Z (supp ⟨n, hn⟩)
      let ft := suppVals F (supp ⟨n, hn⟩)
      let w := β ⟨n, hn⟩
      let r := aaaApprox Z F (supp ⟨n, hn⟩) w
      n ≤ m - 1 ∧
      Function.Injective t ∧
      (Complex.barycentricNumPoly t ft w).natDegree ≤ n ∧
      (Complex.barycentricDenPoly t w).natDegree ≤ n ∧
      (∀ z : ℂ, (Complex.barycentricDenPoly t w).eval z ≠ 0 →
        r z = (Complex.barycentricNumPoly t ft w).eval z /
          (Complex.barycentricDenPoly t w).eval z) ∧
      maxSampleError hm Z F r ≤ tol * maxSampleNorm hm F ∧
      (F ≠ 0 → maxSampleError hm Z F r / maxSampleNorm hm F ≤ tol) ∧
      (n = m - 1 → maxSampleError hm Z F r = 0) := by
  classical
  let P : ℕ → Prop := fun n ↦
    ∃ hn : n < m, maxSampleError hm Z F (aaaApprox Z F (supp ⟨n, hn⟩) (β ⟨n, hn⟩)) ≤
      tol * maxSampleNorm hm F
  have hlast_lt : m - 1 < m := Nat.sub_lt hm Nat.one_pos
  have hlast_err : maxSampleError hm Z F (aaaApprox Z F (supp ⟨m - 1, hlast_lt⟩)
      (β ⟨m - 1, hlast_lt⟩)) = 0 :=
    (full_support_error_eq_zero hm hZ (hseq.1 ⟨m - 1, hlast_lt⟩).1 hseq.2.2.2).2
  have hP_last : P (m - 1) :=
    ⟨hlast_lt, by rw [hlast_err]; exact mul_nonneg htol (maxSampleNorm_nonneg hm F)⟩
  have hex : ∃ n, P n := ⟨m - 1, hP_last⟩
  let n : ℕ := Nat.find hex
  obtain ⟨hn, herr⟩ := Nat.find_spec hex
  have hn_le : n ≤ m - 1 := Nat.find_le hP_last
  have ht_inj : Function.Injective (suppNodes Z (supp ⟨n, hn⟩)) :=
    hZ.comp (hseq.1 ⟨n, hn⟩).1
  refine ⟨n, hn, hn_le, ht_inj,
    Complex.natDegree_barycentricNumPoly_le _ _ _,
    Complex.natDegree_barycentricDenPoly_le _ _,
    fun z hz ↦ Complex.barycentricEval_eq_poly_div_of_denPoly_ne_zero ht_inj hz,
    herr, ?_, ?_⟩
  · intro hF
    exact (div_le_iff₀ (maxSampleNorm_pos_of_ne_zero hm hF)).2 herr
  · intro hnm
    have hcongr : ∀ {k₁ k₂ : Fin m}, k₁ = k₂ →
        aaaApprox Z F (supp k₁) (β k₁) = aaaApprox Z F (supp k₂) (β k₂) := by
      rintro k₁ _ rfl; rfl
    rw [hcongr (Fin.ext hnm : (⟨n, hn⟩ : Fin m) = ⟨m - 1, hlast_lt⟩), hlast_err]

/-- At the half-way step `k = m / 2`, any unit-norm Loewner-minimizing weight vector `β`
lies in the nullspace of the Loewner matrix `aaaLoewnerMatrix Z F supp`. -/
theorem loewnerMinWeight_mulVec_eq_zero_of_halfway {m : ℕ} (hm : 0 < m) {Z F : Fin m → ℂ}
    {supp : Fin (m / 2 + 1) → Fin m} (hsupp : Function.Injective supp)
    {β : Fin (m / 2 + 1) → ℂ} (hmin : IsLoewnerMinWeight Z F supp β) :
    (aaaLoewnerMatrix Z F supp).mulVec β = 0 := by
  have hlt : (remFinset supp).card < m / 2 + 1 := by
    rw [remFinset_card hsupp]
    omega
  obtain ⟨v, hv_norm, hv_ker⟩ := Complex.exists_unit_loewnerMatrix_mulVec_zero hlt
    (remNodes Z supp) (remVals F supp) (suppNodes Z supp) (suppVals F supp)
  have hle := hmin.2 v hv_norm
  have hsum_zero : ∑ i, ‖(aaaLoewnerMatrix Z F supp).mulVec β i‖ ^ 2 ≤ 0 := by
    refine hle.trans_eq ?_
    simp [aaaLoewnerMatrix, hv_ker]
  have hnonneg : ∀ i, 0 ≤ ‖(aaaLoewnerMatrix Z F supp).mulVec β i‖ ^ 2 :=
    fun _ ↦ sq_nonneg _
  have hzero : ∀ i, ‖(aaaLoewnerMatrix Z F supp).mulVec β i‖ ^ 2 = 0 := by
    intro i
    exact le_antisymm
      ((Finset.single_le_sum (fun r _ ↦ hnonneg r) (Finset.mem_univ i)).trans hsum_zero)
      (hnonneg i)
  ext i
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hzero i))

/-- **Half-Way Exact Interpolation (Section 2, `p.tex:439–440`)**:
At step `k = ⌊m / 2⌋`, the Loewner matrix has strictly fewer rows than columns, so a unit-norm
Loewner nullvector `β` always exists; moreover, if all weights `β j` are nonzero and
`Complex.barycentricDen (suppNodes Z supp) β (Z i) ≠ 0` at every non-support sample point, then
`aaaApprox Z F supp β` interpolates all `m` sample values exactly (`maxSampleError = 0`). -/
theorem aaa_halfway_exact_interpolation {m : ℕ} (hm : 0 < m) {Z F : Fin m → ℂ}
    (hZ : Function.Injective Z) {supp : Fin (m / 2 + 1) → Fin m}
    (hsupp : Function.Injective supp) :
    (remFinset supp).card < m / 2 + 1 ∧
    (∃ β : Fin (m / 2 + 1) → ℂ,
      IsUnitWeight β ∧ (aaaLoewnerMatrix Z F supp).mulVec β = 0) ∧
    (∀ β : Fin (m / 2 + 1) → ℂ,
      (aaaLoewnerMatrix Z F supp).mulVec β = 0 →
      (∀ j, β j ≠ 0) →
      (∀ i ∈ remFinset supp, Complex.barycentricDen (suppNodes Z supp) β (Z i) ≠ 0) →
      (∀ i : Fin m, aaaApprox Z F supp β (Z i) = F i) ∧
      maxSampleError hm Z F (aaaApprox Z F supp β) = 0) := by
  have hlt : (remFinset supp).card < m / 2 + 1 := by
    rw [remFinset_card hsupp]
    omega
  refine ⟨hlt, ?_, ?_⟩
  · obtain ⟨β, hβ_norm, hβ_ker⟩ := Complex.exists_unit_loewnerMatrix_mulVec_zero hlt
      (remNodes Z supp) (remVals F supp) (suppNodes Z supp) (suppVals F supp)
    exact ⟨β, hβ_norm, hβ_ker⟩
  · intro β hker hβ_ne hden_ne
    have ht_inj : Function.Injective (suppNodes Z supp) := hZ.comp hsupp
    have hpoint : ∀ i : Fin m, aaaApprox Z F supp β (Z i) = F i := by
      intro i
      by_cases hi : i ∈ Set.range supp
      · obtain ⟨j, rfl⟩ := hi
        exact Complex.barycentricEval_support ht_inj (hβ_ne j)
      · have hi_rem : i ∈ remFinset supp := (mem_remFinset_iff).mpr hi
        obtain ⟨i', hi'⟩ := exists_remIndex_eq hi_rem
        have hz_not_mem : Z i ∉ Set.range (suppNodes Z supp) := by
          rintro ⟨j, hj⟩
          exact hi ⟨j, hZ hj⟩
        have hres := Complex.barycentricEval_eq_of_loewnerMatrix_mulVec_zero hker
          (i := i') (by simpa [remNodes, hi'] using hz_not_mem)
          (by simpa [remNodes, hi'] using hden_ne i hi_rem)
        simpa [aaaApprox, remNodes, remVals, hi'] using hres
    refine ⟨hpoint, le_antisymm ?_ (maxSampleError_nonneg hm Z F _)⟩
    rw [maxSampleError_le_iff]
    intro i
    rw [hpoint i, sub_self, norm_zero]

end AAAAlgorithm

/-! ### Section 2: Generalized Arrowhead Pencil (Section 4, Eq. (8)) -/

section ArrowheadPencil

/-- **Poles via the Generalized Arrowhead Eigenvalue Problem (Eq. (8))**:
For `μ ∉ Set.range t`, `Complex.barycentricDen t β μ = 0` if and only if
`det (Complex.arrowheadMatrix t β - μ • Complex.arrowheadMassMatrix n) = 0`. -/
theorem poles_iff_arrowhead_det_zero {n : ℕ} {t β : Fin (n + 1) → ℂ} {μ : ℂ}
    (hμ : μ ∉ Set.range t) :
    (Complex.arrowheadMatrix t β - μ • Complex.arrowheadMassMatrix n).det = 0 ↔
      Complex.barycentricDen t β μ = 0 :=
  Complex.det_arrowheadMatrix_sub_smul_eq_zero_iff hμ

/-- **Zeros via the Generalized Arrowhead Eigenvalue Problem (Eq. (8))**:
For `μ ∉ Set.range t`, `Complex.barycentricNum t f β μ = 0` if and only if
`det (Complex.arrowheadMatrix t (fun k ↦ f k * β k) -
  μ • Complex.arrowheadMassMatrix n) = 0`. -/
theorem zeros_iff_arrowhead_det_zero {n : ℕ} {t f β : Fin (n + 1) → ℂ} {μ : ℂ}
    (hμ : μ ∉ Set.range t) :
    (Complex.arrowheadMatrix t (fun k ↦ f k * β k) -
        μ • Complex.arrowheadMassMatrix n).det = 0 ↔
      Complex.barycentricNum t f β μ = 0 :=
  Complex.det_arrowheadMatrix_mul_sub_smul_eq_zero_iff hμ

/-- Explicit generalized eigenvector verification (`p.tex:846–851`): when `μ ∉ Set.range t` and
`Complex.barycentricDen t β μ = 0`, the vector `(1, 1/(μ - t₀), ..., 1/(μ - tₙ))ᵀ` solves
`(A - μ B) x = 0`. -/
theorem arrowhead_eigenvector_mulVec_eq {n : ℕ} {t β : Fin (n + 1) → ℂ} {μ : ℂ}
    (hμ : μ ∉ Set.range t) (hden : Complex.barycentricDen t β μ = 0) :
    let x : Option (Fin (n + 1)) → ℂ := fun a ↦
      match a with
      | none => 1
      | some k => (μ - t k)⁻¹
    (Complex.arrowheadMatrix t β - μ • Complex.arrowheadMassMatrix n).mulVec x = 0 := by
  intro x
  ext a
  cases a with
  | none =>
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_option, Matrix.sub_apply, Matrix.smul_apply,
      Complex.arrowheadMatrix_none_none, Complex.arrowheadMassMatrix_none_none,
      Complex.arrowheadMatrix_none_some, Complex.arrowheadMassMatrix_none_some,
      smul_eq_mul, mul_zero, sub_zero, zero_mul, zero_add, Pi.zero_apply, x]
    have hsum : (∑ k : Fin (n + 1), β k * (μ - t k)⁻¹) = Complex.barycentricDen t β μ := by
      simp [Complex.barycentricDen_def, div_eq_mul_inv]
    rw [hsum, hden]
  | some i =>
    have hne : μ - t i ≠ 0 := sub_ne_zero.mpr fun h ↦ hμ ⟨i, h.symm⟩
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_option, Matrix.sub_apply, Matrix.smul_apply,
      Complex.arrowheadMatrix_some_none, Complex.arrowheadMassMatrix_some_none,
      Complex.arrowheadMatrix_some_some, Complex.arrowheadMassMatrix_some_some,
      smul_eq_mul, mul_zero, sub_zero, one_mul, Pi.zero_apply, x]
    have hsum : ∑ k : Fin (n + 1), ((if i = k then t i else 0) - μ * if i = k then 1 else 0) *
        (μ - t k)⁻¹ = (t i - μ) * (μ - t i)⁻¹ := by
      rw [Fintype.sum_eq_single i fun k hki ↦ by simp [hki.symm]]
      simp
    rw [hsum, show t i - μ = -(μ - t i) by ring, neg_mul, mul_inv_cancel₀ hne, add_neg_cancel]

end ArrowheadPencil

/-! ### Section 3: Schneider--Werner Barycentric Derivative Formulas (Section 5) -/

section SchneiderWernerDeriv

/-- **Schneider--Werner Derivative Formula Off Support Points (Eq. (14))**:
At any `z ∉ Set.range t` where `Complex.barycentricDen t β z ≠ 0`, `Complex.barycentricEval t f β`
is complex-differentiable with derivative
`(∑ k, β k * (r z - f k) / (z - t k) ^ 2) / Complex.barycentricDen t β z`. -/
theorem barycentric_deriv_off_support {n : ℕ} {t f β : Fin (n + 1) → ℂ} {z : ℂ}
    (hz : z ∉ Set.range t) (hden : Complex.barycentricDen t β z ≠ 0) :
    HasDerivAt (Complex.barycentricEval t f β)
      ((∑ k, β k * (Complex.barycentricEval t f β z - f k) / (z - t k) ^ 2) /
        Complex.barycentricDen t β z) z :=
  Complex.hasDerivAt_barycentricEval_of_ne hz hden

/-- **Schneider--Werner Derivative Formula At Support Points (Eq. (15))**:
If `t` is injective and `β j ≠ 0`, then `Complex.barycentricEval t f β` is complex-differentiable
at `t j` with derivative
`-(∑ k ∈ Finset.univ.erase j, β k * (f j - f k) / (t j - t k)) / β j`. -/
theorem barycentric_deriv_at_support {n : ℕ} {t f β : Fin (n + 1) → ℂ}
    (ht : Function.Injective t) {j : Fin (n + 1)} (hβ : β j ≠ 0) :
    HasDerivAt (Complex.barycentricEval t f β)
      (-(∑ k ∈ Finset.univ.erase j, β k * (f j - f k) / (t j - t k)) / β j) (t j) :=
  Complex.hasDerivAt_barycentricEval_support ht hβ

end SchneiderWernerDeriv

/-! ### Section 4: Ill-Posedness of Best Type `(1, 1)` Approximation (Section 32) -/

section IllPosedTypeOneOne

/-- Test function `f(x) = 2 x e^{1 - x}` on `[0, ∞)` (Section 32, `p.tex:6936`). -/
@[nolint defsWithUnderscore]
noncomputable def mnTestFun (x : ℝ) : ℝ := 2 * x * Real.exp (1 - x)

/-- Range bounds and boundary values for `mnTestFun`: `0 ≤ mnTestFun x ≤ 2` for all `x ≥ 0`,
with `mnTestFun 0 = 0`, `mnTestFun 1 = 2`, and `mnTestFun x → 0` as `x → ∞`. -/
theorem mnTestFun_range_bounds :
    (∀ x : ℝ, 0 ≤ x → 0 ≤ mnTestFun x ∧ mnTestFun x ≤ 2) ∧
    mnTestFun 0 = 0 ∧ mnTestFun 1 = 2 ∧ Tendsto mnTestFun atTop (𝓝 0) := by
  refine ⟨fun x hx ↦ ⟨by unfold mnTestFun; positivity, ?_⟩,
    by simp [mnTestFun], by simp [mnTestFun], ?_⟩
  · have h_exp : x ≤ Real.exp (x - 1) := by simpa using Real.add_one_le_exp (x - 1)
    have hmul : x * Real.exp (1 - x) ≤ Real.exp (x - 1) * Real.exp (1 - x) :=
      mul_le_mul_of_nonneg_right h_exp (Real.exp_pos _).le
    rw [← Real.exp_add, sub_add_sub_cancel, sub_self, Real.exp_zero] at hmul
    unfold mnTestFun; linarith
  · have hpow : Tendsto (fun x : ℝ ↦ x * Real.exp (-x)) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have hmul : Tendsto (fun x : ℝ ↦ (2 * Real.exp 1) * (x * Real.exp (-x))) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul hpow
    refine hmul.congr fun x ↦ ?_
    rw [mnTestFun, show 1 - x = 1 + -x by ring, Real.exp_add]; ring

/-- The constant approximant `r(x) = 1` achieves `ℓ∞` error `1` on `[0, ∞)` against `mnTestFun`,
attaining equality at `x = 0` and `x = 1`. -/
theorem const_one_error_eq_one :
    (∀ x : ℝ, 0 ≤ x → |mnTestFun x - 1| ≤ 1) ∧
    |mnTestFun 0 - 1| = 1 ∧ |mnTestFun 1 - 1| = 1 := by
  have hbounds := mnTestFun_range_bounds
  refine ⟨fun x hx ↦ abs_le.mpr ⟨by linarith [hbounds.1 x hx], by linarith [hbounds.1 x hx]⟩,
    by rw [hbounds.2.1]; norm_num, by rw [hbounds.2.2.1]; norm_num⟩

/-- Every pole-free type `(0, 1)` rational function `r(x) = a / (b x + c)` on `[0, ∞)` with
`r(∞) = 0` (`a = 0 ∨ b ≠ 0`) has `ℓ∞` error strictly greater than `1` against `mnTestFun`. -/
theorem type01_approx_error_gt_one {a b c : ℝ}
    (hpole : ∀ x : ℝ, 0 ≤ x → b * x + c ≠ 0) (hinf : a = 0 ∨ b ≠ 0) :
    ∃ x : ℝ, 0 ≤ x ∧ 1 < |mnTestFun x - a / (b * x + c)| := by
  have hbounds := mnTestFun_range_bounds
  by_contra hle
  push Not at hle
  have h0 : |a / c| ≤ 1 := by
    have := hle 0 le_rfl
    simpa [hbounds.2.1] using this
  have h1 : |2 - a / (b + c)| ≤ 1 := by
    have := hle 1 zero_le_one
    simpa [hbounds.2.2.1] using this
  have h1_ge : 1 ≤ a / (b + c) := by linarith [(abs_le.mp h1).2]
  have ha_ne : a ≠ 0 := by
    intro ha
    rw [ha, zero_div] at h1_ge
    linarith
  have hb_ne : b ≠ 0 := hinf.resolve_left ha_ne
  have hc_ne : c ≠ 0 := by simpa using hpole 0 le_rfl
  have hbc_ne : b + c ≠ 0 := by simpa using hpole 1 zero_le_one
  have hbc_pos : 0 < b * c := by
    by_contra hle_bc
    push Not at hle_bc
    have hx_nonneg : 0 ≤ -c / b := by
      rw [show -c / b = -(b * c) / b ^ 2 by field_simp]
      exact div_nonneg (neg_nonneg.mpr hle_bc) (sq_nonneg b)
    exact hpole (-c / b) hx_nonneg (by field_simp; ring)
  have hsq_lt : c ^ 2 < (b + c) ^ 2 := by nlinarith [sq_pos_of_ne_zero hb_ne]
  have ha_ge_sq : (b + c) ^ 2 ≤ a ^ 2 := by
    have hsq : 1 ^ 2 ≤ (a / (b + c)) ^ 2 := by nlinarith
    rw [one_pow, div_pow, one_le_div (sq_pos_of_ne_zero hbc_ne)] at hsq
    exact hsq
  have ha_le_sq : a ^ 2 ≤ c ^ 2 := by
    have hsq : (a / c) ^ 2 ≤ 1 ^ 2 := by
      rw [one_pow, sq_le_one_iff_abs_le_one]
      exact h0
    rw [one_pow, div_pow, div_le_one (sq_pos_of_ne_zero hc_ne)] at hsq
    exact hsq
  linarith

/-- For every `η > 0`, there exists `ε > 0` such that `r_ε(x) = 1 / (1 + ε x)` satisfies
`|mnTestFun x - 1 / (1 + ε x)| ≤ 1 + η` for all `x ≥ 0`. -/
theorem exists_type01_approx_error_lt {η : ℝ} (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : ℝ, 0 ≤ x → |mnTestFun x - 1 / (1 + ε * x)| ≤ 1 + η := by
  refine ⟨η / 10, by positivity, fun x hx ↦ ?_⟩
  have hden_ge : 1 ≤ 1 + (η / 10) * x := by
    have hmul : 0 ≤ (η / 10) * x := by positivity
    linarith
  have hden_pos : 0 < 1 + (η / 10) * x := by linarith
  have hr_pos : 0 < 1 / (1 + (η / 10) * x) := div_pos one_pos hden_pos
  have hr_le : 1 / (1 + (η / 10) * x) ≤ 1 := (div_le_one hden_pos).mpr hden_ge
  have hbounds := mnTestFun_range_bounds.1 x hx
  refine abs_le.mpr ⟨by linarith, ?_⟩
  by_cases hx10 : x ≤ 10
  · have hdiff : 1 - 1 / (1 + (η / 10) * x) ≤ η := by
      have h_eq : 1 - 1 / (1 + (η / 10) * x) = ((η / 10) * x) / (1 + (η / 10) * x) := by
        field_simp
        ring
      rw [h_eq]
      calc
        ((η / 10) * x) / (1 + (η / 10) * x) ≤ (η / 10) * x :=
          div_le_self (by positivity) hden_ge
        _ ≤ (η / 10) * 10 := mul_le_mul_of_nonneg_left hx10 (by positivity)
        _ = η := by ring
    linarith
  · push Not at hx10
    have ht : 0 ≤ (x - 1) / 2 := by linarith
    have hexp_half : 1 + (x - 1) / 2 ≤ Real.exp ((x - 1) / 2) := by
      simpa [add_comm] using Real.add_one_le_exp ((x - 1) / 2)
    have hquad : (x - 1) ^ 2 / 4 ≤ Real.exp (x - 1) := by
      have hmul : Real.exp ((x - 1) / 2) * Real.exp ((x - 1) / 2) = Real.exp (x - 1) := by
        rw [← Real.exp_add]
        ring_nf
      nlinarith [Real.exp_pos ((x - 1) / 2)]
    have hmn_le : mnTestFun x ≤ 1 := by
      have hquad_pos : 0 < (x - 1) ^ 2 / 4 := by nlinarith
      have hrecip : (Real.exp (x - 1))⁻¹ ≤ ((x - 1) ^ 2 / 4)⁻¹ :=
        inv_anti₀ hquad_pos hquad
      have h_eq : mnTestFun x = 2 * x * (Real.exp (x - 1))⁻¹ := by
        rw [mnTestFun, ← Real.exp_neg, neg_sub]
      rw [h_eq]
      calc
        2 * x * (Real.exp (x - 1))⁻¹ ≤ 2 * x * ((x - 1) ^ 2 / 4)⁻¹ :=
          mul_le_mul_of_nonneg_left hrecip (by positivity)
        _ = (8 * x) / (x - 1) ^ 2 := by field_simp; ring
        _ ≤ 1 := by
          rw [div_le_one (by nlinarith)]
          nlinarith
    linarith

end IllPosedTypeOneOne

end Papers.arxiv_2510_16237.AAA
