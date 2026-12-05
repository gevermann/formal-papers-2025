module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Una Radojicic, Klaus Nordhausen, Joni
   Virta, "Unsupervised linear discrimination using skewness", arXiv:2508.02412,
   https://arxiv.org/abs/2508.02412, DOI: https://doi.org/10.1016/j.jmva.2025.105524. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_02412.AsymptoticLinearization
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Measurable Leading Eigenvector Selection and Perturbed Rank-One Linearization

This module develops the measurable unit-sphere maximizer / leading unit eigenvector selector
and proves Lemma A.8 for `arxiv-2508.02412` (*Unsupervised
linear discrimination using skewness*, Una Radojičić, Klaus Nordhausen, Joni Virta,
`arXiv:2508.02412v1`).

## Main declarations

* `IsUnitSphereMaximizer`, `isUnitSphereMaximizer_def`, `isUnitSphereMaximizer_iff`: unit-sphere
  maximization predicate.
* `IsLeadingUnitEigenvector`, `isLeadingUnitEigenvector_def`, `isLeadingUnitEigenvector_iff`:
  leading unit eigenvector of a real matrix via Rayleigh-quotient maximization.
* `isLeadingUnitEigenvector_iff_eigenvector_of_isSymm`,
  `isLeadingUnitEigenvector_smul_vecMulVec_iff`: symmetric eigenvector equation and rank-one
  characterization (`{h, -h}`).
* `measurableUnitSphereMaximizer`, `measurable_measurableUnitSphereMaximizer`,
  `isUnitSphereMaximizer_measurableUnitSphereMaximizer`: Borel-measurable lexicographic unit-sphere
  maximizer selector.
* `measurableLeadingEigenvector`, `measurable_measurableLeadingEigenvector`,
  `isLeadingUnitEigenvector_measurableLeadingEigenvector`: Borel-measurable leading unit eigenvector
  selector on `Matrix (Fin p) (Fin p) ℝ`.
* `hemisphereSign`, `hemisphereSign_eq_one_or_neg_one`, `measurable_hemisphereSign`: measurable `±1`
  hemisphere sign alignment.
* `leadingEigenvector_linearization`, `exists_sign_leadingEigenvector_linearization`: perturbed
  rank-one leading eigenvector linearization.

## Source correspondence

Formalizes `\label{lem:eigenvector_limdist}` (`main.tex`, lines
1564–1570): `leadingEigenvector_linearization` and `exists_sign_leadingEigenvector_linearization`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_02412

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### 1. Borel-Measurable Compact Unit-Sphere Maximizer & Leading Eigenvector Selection -/

section MeasurableSphereOptimization

/-- A vector `u : EuclideanSpace ℝ (Fin p)` is a unit-sphere maximizer of `f` if `‖u‖ = 1` and
`f v ≤ f u` for all unit vectors `v`. -/
def IsUnitSphereMaximizer {p : ℕ} (f : EuclideanSpace ℝ (Fin p) → ℝ)
    (u : EuclideanSpace ℝ (Fin p)) : Prop :=
  ‖u‖ = 1 ∧ ∀ v : EuclideanSpace ℝ (Fin p), ‖v‖ = 1 → f v ≤ f u

/-- Definitional unfolding of `IsUnitSphereMaximizer`. -/
theorem isUnitSphereMaximizer_def {p : ℕ} (f : EuclideanSpace ℝ (Fin p) → ℝ)
    (u : EuclideanSpace ℝ (Fin p)) :
    IsUnitSphereMaximizer f u ↔
      ‖u‖ = 1 ∧ ∀ v : EuclideanSpace ℝ (Fin p), ‖v‖ = 1 → f v ≤ f u :=
  Iff.rfl

@[simp, grind =]
theorem isUnitSphereMaximizer_iff {p : ℕ} (f : EuclideanSpace ℝ (Fin p) → ℝ)
    (u : EuclideanSpace ℝ (Fin p)) :
    IsUnitSphereMaximizer f u ↔
      ‖u‖ = 1 ∧ ∀ v : EuclideanSpace ℝ (Fin p), ‖v‖ = 1 → f v ≤ f u :=
  Iff.rfl

/-- A vector `u : EuclideanSpace ℝ (Fin p)` is a leading unit eigenvector of a real matrix `M`
if it maximizes the quadratic form `v ↦ vᵀ M v` over the unit sphere. -/
def IsLeadingUnitEigenvector {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ)
    (u : EuclideanSpace ℝ (Fin p)) : Prop :=
  IsUnitSphereMaximizer (fun v ↦ v.ofLp ⬝ᵥ (M.mulVec v.ofLp)) u

/-- Definitional unfolding of `IsLeadingUnitEigenvector`. -/
theorem isLeadingUnitEigenvector_def {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ)
    (u : EuclideanSpace ℝ (Fin p)) :
    IsLeadingUnitEigenvector M u ↔
      IsUnitSphereMaximizer (fun v ↦ v.ofLp ⬝ᵥ (M.mulVec v.ofLp)) u :=
  Iff.rfl

@[simp, grind =]
theorem isLeadingUnitEigenvector_iff {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ)
    (u : EuclideanSpace ℝ (Fin p)) :
    IsLeadingUnitEigenvector M u ↔
      ‖u‖ = 1 ∧ ∀ v : EuclideanSpace ℝ (Fin p), ‖v‖ = 1 →
        v.ofLp ⬝ᵥ (M.mulVec v.ofLp) ≤ u.ofLp ⬝ᵥ (M.mulVec u.ofLp) :=
  Iff.rfl

/-- For a symmetric matrix `M : Matrix (Fin p) (Fin p) ℝ`, `u` is a leading unit eigenvector if and
only if `‖u‖ = 1`, `M *ᵥ u = (uᵀ M u) • u`, and `uᵀ M u` maximizes the Rayleigh quadratic form on
the unit sphere. -/
theorem isLeadingUnitEigenvector_iff_eigenvector_of_isSymm {p : ℕ}
    {M : Matrix (Fin p) (Fin p) ℝ} (hM : M.IsSymm) (u : EuclideanSpace ℝ (Fin p)) :
    IsLeadingUnitEigenvector M u ↔
      ‖u‖ = 1 ∧ M.mulVec u.ofLp = (u.ofLp ⬝ᵥ (M.mulVec u.ofLp)) • u.ofLp ∧
        ∀ v : EuclideanSpace ℝ (Fin p), ‖v‖ = 1 →
          v.ofLp ⬝ᵥ (M.mulVec v.ofLp) ≤ u.ofLp ⬝ᵥ (M.mulVec u.ofLp) := by
  refine ⟨fun ⟨hu, hmax⟩ ↦ ⟨hu, ?_, hmax⟩, fun ⟨hu, _, hmax⟩ ↦ ⟨hu, hmax⟩⟩
  let T : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) M
  have hT_herm : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hM
  have hT_sa : IsSelfAdjoint T := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    simpa [T, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin] using
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hT_herm)
  have hquad (v : EuclideanSpace ℝ (Fin p)) :
      T.reApplyInnerSelf v = v.ofLp ⬝ᵥ (M.mulVec v.ofLp) := by
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real, real_inner_comm]
    exact Matrix.inner_toEuclideanCLM M v v
  have hextr : IsMaxOn T.reApplyInnerSelf (Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) ‖u‖) u := by
    intro v hv
    simp only [Metric.mem_sphere, dist_zero_right, hu] at hv
    change T.reApplyInnerSelf v ≤ T.reApplyInnerSelf u
    rw [hquad v, hquad u]
    exact hmax v hv
  have heq := hT_sa.eq_smul_self_of_isLocalExtrOn_real (x₀ := u) (Or.inr hextr.isLocalMaxOn)
  have hray : T.rayleighQuotient u = u.ofLp ⬝ᵥ (M.mulVec u.ofLp) := by
    simp only [ContinuousLinearMap.rayleighQuotient, hquad, hu, one_pow, div_one]
  rw [hray] at heq
  exact congrArg WithLp.ofLp heq

private lemma rankOne_quad_eq {p : ℕ} (ψ : ℝ) (h v : EuclideanSpace ℝ (Fin p)) :
    v.ofLp ⬝ᵥ ((ψ • Matrix.vecMulVec h.ofLp h.ofLp).mulVec v.ofLp) = ψ * ⟪v, h⟫ ^ 2 := by
  have h1 : (ψ • Matrix.vecMulVec h.ofLp h.ofLp).mulVec v.ofLp =
      fun i ↦ ψ * h.ofLp i * ∑ j : Fin p, h.ofLp j * v.ofLp j := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : ∑ j : Fin p, v.ofLp j * h.ofLp j = ⟪v, h⟫ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]
  have h3 : ∑ j : Fin p, h.ofLp j * v.ofLp j = ⟪v, h⟫ := by
    rw [← h2]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [h1]
  simp only [dotProduct]
  calc
    ∑ i : Fin p, v.ofLp i * (ψ * h.ofLp i * ∑ j : Fin p, h.ofLp j * v.ofLp j)
        = (∑ i : Fin p, v.ofLp i * h.ofLp i) * (ψ * ∑ j : Fin p, h.ofLp j * v.ofLp j) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = ψ * ⟪v, h⟫ ^ 2 := by rw [h2, h3, sq]; ring

/-- Leading unit eigenvectors of the rank-one symmetric matrix `ψ • h hᵀ` (`0 < ψ`, `‖h‖ = 1`) are
precisely `h` and `-h`. -/
theorem isLeadingUnitEigenvector_smul_vecMulVec_iff {p : ℕ} {ψ : ℝ} (hψ : 0 < ψ)
    {h u : EuclideanSpace ℝ (Fin p)} (hh : ‖h‖ = 1) :
    IsLeadingUnitEigenvector (ψ • Matrix.vecMulVec h.ofLp h.ofLp) u ↔ u = h ∨ u = -h := by
  have hh_val : h.ofLp ⬝ᵥ ((ψ • Matrix.vecMulVec h.ofLp h.ofLp).mulVec h.ofLp) = ψ := by
    rw [rankOne_quad_eq, real_inner_self_eq_norm_sq, hh, one_pow, one_pow, mul_one]
  refine ⟨fun ⟨hu, hmax⟩ ↦ ?_, fun h_or ↦ ?_⟩
  · have hge : ψ ≤ u.ofLp ⬝ᵥ ((ψ • Matrix.vecMulVec h.ofLp h.ofLp).mulVec u.ofLp) := by
      simpa only [hh_val] using hmax h hh
    rw [rankOne_quad_eq] at hge
    have hsq_ge : 1 ≤ ⟪u, h⟫ ^ 2 := by nlinarith
    have hsq_le : ⟪u, h⟫ ^ 2 ≤ 1 := by
      have hcs := abs_real_inner_le_norm u h
      rw [hu, hh, mul_one] at hcs
      have hpow := pow_le_pow_left₀ (abs_nonneg _) hcs 2
      rwa [sq_abs, one_pow] at hpow
    have hsq_eq : ⟪u, h⟫ ^ 2 = 1 := le_antisymm hsq_le hsq_ge
    rcases sq_eq_one_iff.mp hsq_eq with h1 | h1
    · left
      have hnorm_sq : ‖u - h‖ ^ 2 = 0 := by rw [norm_sub_sq_real, hu, hh, h1]; norm_num
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq))
    · right
      have hnorm_sq : ‖u + h‖ ^ 2 = 0 := by rw [norm_add_sq_real, hu, hh, h1]; norm_num
      exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq))
  · rcases h_or with rfl | rfl
    · refine ⟨hh, fun v hv ↦ ?_⟩
      change v.ofLp ⬝ᵥ ((ψ • Matrix.vecMulVec u.ofLp u.ofLp).mulVec v.ofLp) ≤
        u.ofLp ⬝ᵥ ((ψ • Matrix.vecMulVec u.ofLp u.ofLp).mulVec u.ofLp)
      rw [hh_val, rankOne_quad_eq]
      have hcs := abs_real_inner_le_norm v u
      rw [hv, hh, mul_one] at hcs
      have hpow := pow_le_pow_left₀ (abs_nonneg _) hcs 2
      rw [sq_abs, one_pow] at hpow
      exact mul_le_of_le_one_right hψ.le hpow
    · refine ⟨by simpa only [norm_neg] using hh, fun v hv ↦ ?_⟩
      change v.ofLp ⬝ᵥ ((ψ • Matrix.vecMulVec h.ofLp h.ofLp).mulVec v.ofLp) ≤
        (-h).ofLp ⬝ᵥ ((ψ • Matrix.vecMulVec h.ofLp h.ofLp).mulVec (-h).ofLp)
      rw [rankOne_quad_eq, rankOne_quad_eq, inner_neg_left, neg_sq, real_inner_self_eq_norm_sq,
        hh, one_pow, one_pow, mul_one]
      have hcs := abs_real_inner_le_norm v h
      rw [hv, hh, mul_one] at hcs
      have hpow := pow_le_pow_left₀ (abs_nonneg _) hcs 2
      rw [sq_abs, one_pow] at hpow
      exact mul_le_of_le_one_right hψ.le hpow

section LexicographicSelector

private noncomputable def maxSphereValue {p : ℕ}
    (f : EuclideanSpace ℝ (Fin p) → ℝ) : ℝ :=
  sSup (f '' Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1)

private lemma sphere_nonempty {p : ℕ} [NeZero p] :
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1).Nonempty := by
  let e0 : EuclideanSpace ℝ (Fin p) := EuclideanSpace.single (0 : Fin p) 1
  exact ⟨e0, by simp [e0, PiLp.norm_single]⟩

private lemma exists_isMaxOn_sphere {p : ℕ} [NeZero p]
    {f : EuclideanSpace ℝ (Fin p) → ℝ} (hf : Continuous f) :
    ∃ v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1,
      f v = maxSphereValue f ∧ ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1, f w ≤ f v := by
  obtain ⟨v, hv, hmax⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin p)) 1).exists_isMaxOn
    sphere_nonempty hf.continuousOn
  have himg : IsCompact (f '' Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1) :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin p)) 1).image hf
  have hsup : maxSphereValue f = f v := by
    refine le_antisymm ?_ (le_csSup himg.bddAbove ⟨v, hv, rfl⟩)
    exact csSup_le (sphere_nonempty.image f) (by rintro _ ⟨w, hw, rfl⟩; exact hmax hw)
  exact ⟨v, hv, hsup.symm, fun w hw ↦ hmax hw⟩

private noncomputable def lexCoordAux {p : ℕ} (f : EuclideanSpace ℝ (Fin p) → ℝ) (M₀ : ℝ) :
    ℕ → ℝ
  | 0 => if h : 0 < p then
      sSup {x : ℝ | ∃ v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1,
        f v = M₀ ∧ v.ofLp ⟨0, h⟩ = x}
    else 0
  | j + 1 => if hj : j + 1 < p then
      sSup {x : ℝ | ∃ v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1,
        f v = M₀ ∧ (∀ i : Fin p, (i : ℕ) < j + 1 → v.ofLp i = lexCoordAux f M₀ i) ∧
          v.ofLp ⟨j + 1, hj⟩ = x}
    else 0
  termination_by j => j
  decreasing_by
    exact Nat.lt_succ_of_le (Nat.le_of_lt_succ (by omega))

private lemma lexCoordAux_eq {p : ℕ} (f : EuclideanSpace ℝ (Fin p) → ℝ) (M₀ : ℝ)
    {j : ℕ} (hj : j < p) :
    lexCoordAux f M₀ j =
      sSup {x : ℝ | ∃ v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1,
        f v = M₀ ∧ (∀ i : Fin p, (i : ℕ) < j → v.ofLp i = lexCoordAux f M₀ i) ∧
          v.ofLp ⟨j, hj⟩ = x} := by
  cases j with
  | zero =>
    rw [lexCoordAux, dite_eq_left hj]
    congr 1
    ext x
    constructor
    · rintro ⟨v, hv, hfv, rfl⟩
      exact ⟨v, hv, hfv, fun i hi ↦ absurd hi (Nat.not_lt_zero _), rfl⟩
    · rintro ⟨v, hv, hfv, _, rfl⟩
      exact ⟨v, hv, hfv, rfl⟩
  | succ k =>
    rw [lexCoordAux, dite_eq_left hj]

private lemma lexCoordAux_exists_mem {p : ℕ} [NeZero p]
    {f : EuclideanSpace ℝ (Fin p) → ℝ} (hf : Continuous f) :
    ∀ k : ℕ, k ≤ p → ∃ v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1,
      f v = maxSphereValue f ∧
        ∀ i : Fin p, (i : ℕ) < k → v.ofLp i = lexCoordAux f (maxSphereValue f) i
  | 0, _ => by
    obtain ⟨v, hv, hfv, _⟩ := exists_isMaxOn_sphere hf
    exact ⟨v, hv, hfv, fun i hi ↦ absurd hi (Nat.not_lt_zero _)⟩
  | k + 1, hk => by
    obtain ⟨v₀, hv₀, hfv₀, hprev₀⟩ := lexCoordAux_exists_mem hf k (Nat.le_of_succ_le hk)
    let M₀ : ℝ := maxSphereValue f
    let j0 : Fin p := ⟨k, hk⟩
    let S : Set (EuclideanSpace ℝ (Fin p)) :=
      {v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1 |
        f v = M₀ ∧ ∀ i : Fin p, (i : ℕ) < k → v.ofLp i = lexCoordAux f M₀ i}
    have hS_closed : IsClosed S := by
      have h1 : IsClosed (Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1) := Metric.isClosed_sphere
      have h2 : IsClosed {v | f v = M₀} := isClosed_singleton.preimage hf
      have h3 : IsClosed {v : EuclideanSpace ℝ (Fin p) |
          ∀ i : Fin p, (i : ℕ) < k → v.ofLp i = lexCoordAux f M₀ i} := by
        rw [show {v : EuclideanSpace ℝ (Fin p) |
            ∀ i : Fin p, (i : ℕ) < k → v.ofLp i = lexCoordAux f M₀ i} =
            ⋂ i : Fin p, ⋂ (_ : (i : ℕ) < k),
              (fun v : EuclideanSpace ℝ (Fin p) ↦ v.ofLp i) ⁻¹' {lexCoordAux f M₀ i} by
          ext v; simp]
        exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
          isClosed_singleton.preimage (EuclideanSpace.proj i).continuous
      exact h1.inter (h2.inter h3)
    have hS_compact : IsCompact S :=
      (isCompact_sphere (0 : EuclideanSpace ℝ (Fin p)) 1).of_isClosed_subset hS_closed
        (fun _ hv ↦ hv.1)
    have hS_ne : S.Nonempty := ⟨v₀, hv₀, hfv₀, hprev₀⟩
    let coord : EuclideanSpace ℝ (Fin p) → ℝ := EuclideanSpace.proj j0
    have hcoord_cont : Continuous coord := (EuclideanSpace.proj j0).continuous
    have himg_compact : IsCompact (coord '' S) := hS_compact.image hcoord_cont
    have himg_ne : (coord '' S).Nonempty := hS_ne.image coord
    have himg_eq : coord '' S =
        {x : ℝ | ∃ v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1,
          f v = M₀ ∧ (∀ i : Fin p, (i : ℕ) < k → v.ofLp i = lexCoordAux f M₀ i) ∧
            v.ofLp j0 = x} := by
      ext x
      simp only [Set.mem_image, Set.mem_ofPred_eq, S, coord]
      constructor
      · rintro ⟨v, ⟨hv, hfv, hprev⟩, rfl⟩
        exact ⟨v, hv, hfv, hprev, rfl⟩
      · rintro ⟨v, hv, hfv, hprev, rfl⟩
        exact ⟨v, ⟨hv, hfv, hprev⟩, rfl⟩
    have hmem_img : sSup (coord '' S) ∈ coord '' S := himg_compact.sSup_mem himg_ne
    rw [himg_eq] at hmem_img
    obtain ⟨v, hv, hfv, hprev, hvk⟩ := hmem_img
    have hsup_eq : sSup {x : ℝ | ∃ v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1,
        f v = M₀ ∧ (∀ i : Fin p, (i : ℕ) < k → v.ofLp i = lexCoordAux f M₀ i) ∧
          v.ofLp j0 = x} = lexCoordAux f M₀ k := (lexCoordAux_eq f M₀ hk).symm
    rw [hsup_eq] at hvk
    refine ⟨v, hv, hfv, fun i hi ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hik | hik
    · exact hprev i hik
    · have hi_fin : i = j0 := Fin.ext hik
      rw [hi_fin]
      exact hvk

private lemma lexCoordAux_isUnitSphereMaximizer {p : ℕ} [NeZero p]
    {f : EuclideanSpace ℝ (Fin p) → ℝ} (hf : Continuous f) :
    IsUnitSphereMaximizer f
      (WithLp.toLp 2 (fun i : Fin p ↦ lexCoordAux f (maxSphereValue f) i)) := by
  obtain ⟨v, hv, hfv, heq⟩ := lexCoordAux_exists_mem hf p le_rfl
  have hveq : (WithLp.toLp 2 (fun i : Fin p ↦ lexCoordAux f (maxSphereValue f) i) :
      EuclideanSpace ℝ (Fin p)) = v := by
    ext i
    exact (heq i i.isLt).symm
  rw [hveq]
  refine ⟨by simpa [Metric.mem_sphere, dist_zero_right] using hv, fun w hw ↦ ?_⟩
  have hle : f w ≤ maxSphereValue f :=
    le_csSup ((isCompact_sphere (0 : EuclideanSpace ℝ (Fin p)) 1).image hf).bddAbove
      ⟨w, by simpa [Metric.mem_sphere, dist_zero_right] using hw, rfl⟩
  exact hle.trans_eq hfv.symm

private lemma measurable_maxSphereValue {p : ℕ} [NeZero p] {α : Type*} [MeasurableSpace α]
    (F : α → EuclideanSpace ℝ (Fin p) → ℝ) (hcont : ∀ a, Continuous (F a))
    (hmeas : ∀ v, Measurable (fun a ↦ F a v)) :
    Measurable (fun a ↦ maxSphereValue (F a)) := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1
  have : Nonempty S := ⟨⟨EuclideanSpace.single (0 : Fin p) 1, by
    simp [S, PiLp.norm_single]⟩⟩
  let d : ℕ → S := TopologicalSpace.denseSeq S
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq S
  have hsup_eq (a : α) : maxSphereValue (F a) = ⨆ n : ℕ, F a (d n).1 := by
    have hbdd : BddAbove (Set.range fun n : ℕ ↦ F a (d n).1) := by
      obtain ⟨u, _, _, humax⟩ := exists_isMaxOn_sphere (hcont a)
      exact ⟨F a u, by rintro _ ⟨m, rfl⟩; exact humax _ (d m).2⟩
    refine le_antisymm ?_ ?_
    · refine csSup_le (sphere_nonempty.image (F a)) ?_
      rintro _ ⟨v, hv, rfl⟩
      have hc : Continuous (fun s : S ↦ F a s.1) := (hcont a).comp continuous_subtype_val
      have hle_sup (n : ℕ) : F a (d n).1 ≤ ⨆ k : ℕ, F a (d k).1 := le_ciSup hbdd n
      have hmem_clos : (⟨v, hv⟩ : S) ∈ closure (Set.range d) := hd ⟨v, hv⟩
      by_contra! hlt
      have hopen : IsOpen {s : S | (⨆ k : ℕ, F a (d k).1) < F a s.1} :=
        isOpen_lt continuous_const hc
      obtain ⟨_, h_s, n, rfl⟩ := mem_closure_iff.mp hmem_clos _ hopen hlt
      exact not_le_of_gt h_s (hle_sup n)
    · refine ciSup_le fun n ↦ le_csSup ?_ ⟨(d n).1, (d n).2, rfl⟩
      exact ((isCompact_sphere (0 : EuclideanSpace ℝ (Fin p)) 1).image (hcont a)).bddAbove
  simp_rw [hsup_eq]
  exact Measurable.iSup fun n ↦ hmeas (d n).1

private lemma lexCoordAux_gt_iff {p : ℕ} [NeZero p]
    (d : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1)
    (hd : DenseRange d)
    {f : EuclideanSpace ℝ (Fin p) → ℝ} (hf : Continuous f)
    {j : ℕ} (hj : j < p) (c : ℝ) :
    c < lexCoordAux f (maxSphereValue f) j ↔
      ∃ m : ℕ, ∀ k : ℕ, ∃ n : ℕ,
        (c + 1 / ((m : ℝ) + 1) ≤ (d n).1.ofLp ⟨j, hj⟩ ∧
          |f (d n).1 - maxSphereValue f| < 1 / ((k : ℝ) + 1)) ∧
        ∀ i : Fin p, (i : ℕ) < j →
          |(d n).1.ofLp i - lexCoordAux f (maxSphereValue f) i| < 1 / ((k : ℝ) + 1) := by
  let M₀ : ℝ := maxSphereValue f
  let prev := lexCoordAux f M₀
  let j0 : Fin p := ⟨j, hj⟩
  constructor
  · intro hc
    have hlt : c < sSup {x : ℝ | ∃ v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1,
        f v = M₀ ∧ (∀ i : Fin p, (i : ℕ) < j → v.ofLp i = prev i) ∧ v.ofLp j0 = x} := by
      rwa [← lexCoordAux_eq f M₀ hj]
    have hne : {x : ℝ | ∃ v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1,
        f v = M₀ ∧ (∀ i : Fin p, (i : ℕ) < j → v.ofLp i = prev i) ∧ v.ofLp j0 = x}.Nonempty := by
      obtain ⟨v₀, hv₀, hfv₀, hprev₀⟩ := lexCoordAux_exists_mem hf j hj.le
      exact ⟨v₀.ofLp j0, v₀, hv₀, hfv₀, hprev₀, rfl⟩
    obtain ⟨x, hx, hcx⟩ := exists_lt_of_lt_csSup hne hlt
    obtain ⟨v, hv, hfv, hprev_v, rfl⟩ := hx
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hcx)
    refine ⟨m + 1, fun k ↦ ?_⟩
    let δ : ℝ := 1 / (((m + 1 : ℕ) : ℝ) + 1)
    let ε : ℝ := 1 / ((k : ℝ) + 1)
    have hε : 0 < ε := by dsimp only [ε]; positivity
    have hδ_lt : c + δ < v.ofLp j0 := by
      have h1 : 1 / (((m + 1 : ℕ) : ℝ) + 1) < 1 / ((m : ℝ) + 1) := by
        rw [one_div, one_div, inv_lt_inv₀ (by positivity) (by positivity)]
        push_cast; linarith
      linarith
    have hball_f : ∀ᶠ w in 𝓝 v, |f w - M₀| < ε := by
      have hcont_at : ContinuousAt (fun w ↦ |f w - M₀|) v :=
        ((hf.continuousAt).sub continuousAt_const).abs
      exact hcont_at.eventually (gt_mem_nhds (by simpa [hfv] using hε))
    have hball_j : ∀ᶠ w : EuclideanSpace ℝ (Fin p) in 𝓝 v, c + δ ≤ w.ofLp j0 :=
      (EuclideanSpace.proj j0).continuous.continuousAt.eventually (le_mem_nhds hδ_lt)
    have hball_prev : ∀ᶠ w : EuclideanSpace ℝ (Fin p) in 𝓝 v,
        ∀ i : Fin p, (i : ℕ) < j → |w.ofLp i - prev i| < ε := by
      rw [eventually_all]
      intro i
      by_cases hij : (i : ℕ) < j
      · have hcont_i : ContinuousAt (fun w : EuclideanSpace ℝ (Fin p) ↦ |w.ofLp i - prev i|) v :=
          ((EuclideanSpace.proj i).continuous.sub continuous_const).abs.continuousAt
        exact (hcont_i.eventually (gt_mem_nhds (by simpa [hprev_v i hij] using hε))).mono
          fun w hw _ ↦ hw
      · exact Eventually.of_forall fun _ h ↦ absurd h hij
    have hnhds : ∀ᶠ (w : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1) in 𝓝 ⟨v, hv⟩,
        (c + δ ≤ w.1.ofLp j0 ∧ |f w.1 - M₀| < ε) ∧
          ∀ i : Fin p, (i : ℕ) < j → |w.1.ofLp i - prev i| < ε :=
      (continuous_subtype_val.continuousAt.eventually
        ((hball_j.and hball_f).and hball_prev)).mono fun _ hw ↦ hw
    obtain ⟨U, hU_nhds, hU_sub⟩ := eventually_iff_exists_mem.mp hnhds
    obtain ⟨w, ⟨n, rfl⟩, hnU⟩ := hd.inter_nhds_nonempty hU_nhds
    exact ⟨n, hU_sub (d n) hnU⟩
  · rintro ⟨m, hm⟩
    let δ : ℝ := 1 / ((m : ℝ) + 1)
    have hδ : 0 < δ := by dsimp only [δ]; positivity
    choose φ hφ using hm
    have hφ_j (k : ℕ) : c + δ ≤ (d (φ k)).1.ofLp j0 := (hφ k).1.1
    have hφ_f (k : ℕ) : |f (d (φ k)).1 - M₀| < 1 / ((k : ℝ) + 1) := (hφ k).1.2
    have hφ_prev (k : ℕ) (i : Fin p) (hij : (i : ℕ) < j) :
        |(d (φ k)).1.ofLp i - prev i| < 1 / ((k : ℝ) + 1) := (hφ k).2 i hij
    have hφ_in (k : ℕ) : (d (φ k)).1 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1 :=
      (d (φ k)).2
    obtain ⟨v, hv, η, hη_strict, hv_lim⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℝ (Fin p)) 1).isSeqCompact hφ_in
    have hη_top : Tendsto η atTop atTop := hη_strict.tendsto_atTop
    have hfv : f v = M₀ := by
      have hlim_f : Tendsto (fun k ↦ |f (d (φ (η k))).1 - M₀|) atTop (𝓝 |f v - M₀|) :=
        (((hf.continuousAt).sub continuousAt_const).abs).tendsto.comp hv_lim
      have hzero : Tendsto (fun k ↦ (1 : ℝ) / ((η k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp hη_top
      have hle0 : |f v - M₀| ≤ 0 := le_of_tendsto_of_tendsto hlim_f hzero
        (Eventually.of_forall fun k ↦ (hφ_f (η k)).le)
      exact sub_eq_zero.mp (abs_nonpos_iff.mp hle0)
    have hprev_v : ∀ i : Fin p, (i : ℕ) < j → v.ofLp i = prev i := fun i hij ↦ by
      have hcont_i : Continuous (fun w : EuclideanSpace ℝ (Fin p) ↦ |w.ofLp i - prev i|) :=
        ((EuclideanSpace.proj i).continuous.sub continuous_const).abs
      have hlim_i : Tendsto (fun k ↦ |(d (φ (η k))).1.ofLp i - prev i|) atTop
          (𝓝 |v.ofLp i - prev i|) :=
        hcont_i.continuousAt.tendsto.comp hv_lim
      have hzero : Tendsto (fun k ↦ (1 : ℝ) / ((η k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp hη_top
      have hle0 : |v.ofLp i - prev i| ≤ 0 := le_of_tendsto_of_tendsto hlim_i hzero
        (Eventually.of_forall fun k ↦ (hφ_prev (η k) i hij).le)
      exact sub_eq_zero.mp (abs_nonpos_iff.mp hle0)
    have hvj : c + δ ≤ v.ofLp j0 := by
      have hcont_j : Continuous (fun w : EuclideanSpace ℝ (Fin p) ↦ w.ofLp j0) :=
        (EuclideanSpace.proj j0).continuous
      have hlim_j : Tendsto (fun k ↦ (d (φ (η k))).1.ofLp j0) atTop (𝓝 (v.ofLp j0)) :=
        hcont_j.continuousAt.tendsto.comp hv_lim
      exact ge_of_tendsto hlim_j (Eventually.of_forall fun k ↦ hφ_j (η k))
    have hmem : v.ofLp j0 ∈ {x : ℝ | ∃ v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1,
        f v = M₀ ∧ (∀ i : Fin p, (i : ℕ) < j → v.ofLp i = prev i) ∧ v.ofLp j0 = x} :=
      ⟨v, hv, hfv, hprev_v, rfl⟩
    have hbdd : BddAbove {x : ℝ | ∃ v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1,
        f v = M₀ ∧ (∀ i : Fin p, (i : ℕ) < j → v.ofLp i = prev i) ∧ v.ofLp j0 = x} := by
      refine ⟨1, ?_⟩
      rintro x ⟨w, hw, _, _, rfl⟩
      have hwn : ‖w‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hw
      have hle := PiLp.norm_apply_le w j0
      rw [hwn, Real.norm_eq_abs] at hle
      exact (le_abs_self _).trans hle
    have hle_sup : v.ofLp j0 ≤ lexCoordAux f M₀ j := by
      rw [lexCoordAux_eq f M₀ hj]
      exact le_csSup hbdd hmem
    linarith

private lemma measurable_lexCoordAux {p : ℕ} [NeZero p] {α : Type*} [MeasurableSpace α]
    (F : α → EuclideanSpace ℝ (Fin p) → ℝ) (hcont : ∀ a, Continuous (F a))
    (hmeas : ∀ v, Measurable (fun a ↦ F a v)) :
    ∀ j : ℕ, Measurable (fun a ↦ lexCoordAux (F a) (maxSphereValue (F a)) j) := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases hj : j < p
    · let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1
      have : Nonempty S := ⟨⟨EuclideanSpace.single (0 : Fin p) 1, by
        simp [S, PiLp.norm_single]⟩⟩
      let d : ℕ → S := TopologicalSpace.denseSeq S
      have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq S
      have hmax_meas : Measurable (fun a ↦ maxSphereValue (F a)) :=
        measurable_maxSphereValue F hcont hmeas
      refine measurable_of_Ioi fun c ↦ ?_
      have hset : (fun a ↦ lexCoordAux (F a) (maxSphereValue (F a)) j) ⁻¹' Set.Ioi c =
          ⋃ m : ℕ, ⋂ k : ℕ, ⋃ n : ℕ,
            ({a | c + 1 / ((m : ℝ) + 1) ≤ (d n).1.ofLp ⟨j, hj⟩} ∩
             {a | |F a (d n).1 - maxSphereValue (F a)| < 1 / ((k : ℝ) + 1)}) ∩
            ⋂ i : Fin p, ⋂ (_ : (i : ℕ) < j),
              {a | |(d n).1.ofLp i - lexCoordAux (F a) (maxSphereValue (F a)) i| <
                1 / ((k : ℝ) + 1)} := by
        ext a
        simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_iUnion, Set.mem_iInter,
          Set.mem_inter_iff, Set.mem_ofPred_eq]
        exact lexCoordAux_gt_iff d hd (hcont a) hj c
      rw [hset]
      refine MeasurableSet.iUnion fun m ↦ MeasurableSet.iInter fun k ↦
        MeasurableSet.iUnion fun n ↦ ?_
      refine ((MeasurableSet.const _).inter ?_).inter ?_
      · exact measurableSet_lt
          ((continuous_abs.measurable.comp ((hmeas (d n).1).sub hmax_meas)))
          measurable_const
      · refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun hij ↦ ?_
        exact measurableSet_lt
          (continuous_abs.measurable.comp (measurable_const.sub (ih i hij)))
          measurable_const
    · have hzero : (fun a ↦ lexCoordAux (F a) (maxSphereValue (F a)) j) = fun _ ↦ 0 := by
        ext a
        cases j with
        | zero => exact absurd (NeZero.pos p) hj
        | succ k => simp [lexCoordAux, hj]
      rw [hzero]
      exact measurable_const

end LexicographicSelector

/-- **Borel-measurable compact unit-sphere maximizer selector**: for any measurable family
`F : α → EuclideanSpace ℝ (Fin p) → ℝ` (`p ≥ 1`) of continuous functions `F a`, returns a
measurable map `a ↦ u a` selecting a unit-sphere maximizer of `F a`. -/
noncomputable def measurableUnitSphereMaximizer {p : ℕ} {α : Type*}
    (F : α → EuclideanSpace ℝ (Fin p) → ℝ) :
    α → EuclideanSpace ℝ (Fin p) :=
  fun a ↦ WithLp.toLp 2 (fun i : Fin p ↦ lexCoordAux (F a) (maxSphereValue (F a)) i)

/-- Measurability of `measurableUnitSphereMaximizer`. -/
theorem measurable_measurableUnitSphereMaximizer {p : ℕ} [NeZero p] {α : Type*}
    [MeasurableSpace α] {F : α → EuclideanSpace ℝ (Fin p) → ℝ}
    (hcont : ∀ a, Continuous (F a)) (hmeas : ∀ v, Measurable (fun a ↦ F a v)) :
    Measurable (measurableUnitSphereMaximizer F) := by
  have hpi : Measurable (fun a (i : Fin p) ↦ lexCoordAux (F a) (maxSphereValue (F a)) i) :=
    Measurable.of_eval fun i ↦ measurable_lexCoordAux F hcont hmeas i
  exact (WithLp.measurable_toLp 2 (Fin p → ℝ)).comp hpi

/-- Correctness of `measurableUnitSphereMaximizer`: for every `a`,
`measurableUnitSphereMaximizer F a` is a unit-sphere maximizer of `F a`. -/
theorem isUnitSphereMaximizer_measurableUnitSphereMaximizer {p : ℕ} [NeZero p] {α : Type*}
    {F : α → EuclideanSpace ℝ (Fin p) → ℝ}
    (hcont : ∀ a, Continuous (F a)) (a : α) :
    IsUnitSphereMaximizer (F a) (measurableUnitSphereMaximizer F a) :=
  lexCoordAux_isUnitSphereMaximizer (hcont a)

/-- **Borel-measurable leading unit eigenvector selector** on `Matrix (Fin p) (Fin p) ℝ`
(`p ≥ 1`). -/
noncomputable def measurableLeadingEigenvector {p : ℕ} :
    Matrix (Fin p) (Fin p) ℝ → EuclideanSpace ℝ (Fin p) :=
  measurableUnitSphereMaximizer
    (fun (M : Matrix (Fin p) (Fin p) ℝ) v ↦ v.ofLp ⬝ᵥ (M.mulVec v.ofLp))

/-- `measurableLeadingEigenvector` is Borel measurable. -/
theorem measurable_measurableLeadingEigenvector {p : ℕ} [NeZero p] :
    Measurable (measurableLeadingEigenvector (p := p)) := by
  refine measurable_measurableUnitSphereMaximizer (fun M ↦ ?_) (fun v ↦ ?_)
  · have hpi : Continuous (fun v : EuclideanSpace ℝ (Fin p) ↦
        ∑ i : Fin p, v.ofLp i * ∑ j : Fin p, M i j * v.ofLp j) :=
      continuous_finsetSum Finset.univ fun i _ ↦
        (EuclideanSpace.proj i).continuous.mul
          (continuous_finsetSum Finset.univ fun j _ ↦
            continuous_const.mul (EuclideanSpace.proj j).continuous)
    simpa only [dotProduct, Matrix.mulVec] using hpi
  · have hpi : Measurable (fun M : Matrix (Fin p) (Fin p) ℝ ↦
        ∑ i : Fin p, v.ofLp i * ∑ j : Fin p, M i j * v.ofLp j) :=
      Finset.measurable_sum Finset.univ fun i _ ↦
        measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦
          Matrix.measurable_apply.mul measurable_const)
    simpa only [dotProduct, Matrix.mulVec] using hpi

/-- For every matrix `M : Matrix (Fin p) (Fin p) ℝ` (`p ≥ 1`), `measurableLeadingEigenvector M`
is a leading unit eigenvector of `M`. -/
theorem isLeadingUnitEigenvector_measurableLeadingEigenvector {p : ℕ} [NeZero p]
    (M : Matrix (Fin p) (Fin p) ℝ) :
    IsLeadingUnitEigenvector M (measurableLeadingEigenvector M) := by
  refine isUnitSphereMaximizer_measurableUnitSphereMaximizer (fun M ↦ ?_) M
  have hpi : Continuous (fun v : EuclideanSpace ℝ (Fin p) ↦
      ∑ i : Fin p, v.ofLp i * ∑ j : Fin p, M i j * v.ofLp j) :=
    continuous_finsetSum Finset.univ fun i _ ↦
      (EuclideanSpace.proj i).continuous.mul
        (continuous_finsetSum Finset.univ fun j _ ↦
          continuous_const.mul (EuclideanSpace.proj j).continuous)
  simpa only [dotProduct, Matrix.mulVec] using hpi

end MeasurableSphereOptimization

/-! ### 2. Perturbed Rank-One Leading Eigenvector Linearization (`lem:eigenvector_limdist`) -/

section EigenvectorLimdist

open scoped Matrix.Norms.L2Operator

/-- Sign alignment factor `±1` aligning `u` into the closed hemisphere `{v | 0 ≤ ⟪v, h⟫}` of `h`. -/
noncomputable def hemisphereSign {p : ℕ} (h u : EuclideanSpace ℝ (Fin p)) : ℝ :=
  if 0 ≤ @inner ℝ _ _ u h then 1 else -1

/-- `hemisphereSign h u` always equals `1` or `-1`. -/
theorem hemisphereSign_eq_one_or_neg_one {p : ℕ} (h u : EuclideanSpace ℝ (Fin p)) :
    hemisphereSign h u = 1 ∨ hemisphereSign h u = -1 := by
  dsimp only [hemisphereSign]
  split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]

/-- For fixed `h`, `u ↦ hemisphereSign h u` is Borel measurable. -/
theorem measurable_hemisphereSign {p : ℕ} (h : EuclideanSpace ℝ (Fin p)) :
    Measurable (hemisphereSign h) := by
  refine Measurable.ite ?_ measurable_const measurable_const
  exact measurableSet_le measurable_const (continuous_id.inner continuous_const).measurable

private lemma quad_gap_bound {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) (ψ : ℝ)
    {h u : EuclideanSpace ℝ (Fin p)} (hh : ‖h‖ = 1) (hu : ‖u‖ = 1)
    (hmax : ∀ v : EuclideanSpace ℝ (Fin p), ‖v‖ = 1 →
      v.ofLp ⬝ᵥ (M.mulVec v.ofLp) ≤ u.ofLp ⬝ᵥ (M.mulVec u.ofLp)) :
    ψ * (1 - ⟪u, h⟫ ^ 2) ≤
      ‖Matrix.toEuclideanLin (M - ψ • Matrix.vecMulVec h.ofLp h.ofLp) u‖ +
        ‖Matrix.toEuclideanLin (M - ψ • Matrix.vecMulVec h.ofLp h.ofLp) h‖ := by
  let P₀ : Matrix (Fin p) (Fin p) ℝ := ψ • Matrix.vecMulVec h.ofLp h.ofLp
  let E : Matrix (Fin p) (Fin p) ℝ := M - P₀
  have hquad_split (v : EuclideanSpace ℝ (Fin p)) :
      v.ofLp ⬝ᵥ (M.mulVec v.ofLp) =
        v.ofLp ⬝ᵥ (P₀.mulVec v.ofLp) + v.ofLp ⬝ᵥ (E.mulVec v.ofLp) := by
    have hM : M = P₀ + E := by simp [E]
    rw [hM, Matrix.add_mulVec, dotProduct_add]
  have hP_h : h.ofLp ⬝ᵥ (P₀.mulVec h.ofLp) = ψ := by
    rw [rankOne_quad_eq, real_inner_self_eq_norm_sq, hh, one_pow, one_pow, mul_one]
  have hE_le (v : EuclideanSpace ℝ (Fin p)) (hv : ‖v‖ = 1) :
      |v.ofLp ⬝ᵥ (E.mulVec v.ofLp)| ≤ ‖Matrix.toEuclideanLin E v‖ := by
    have heq : v.ofLp ⬝ᵥ (E.mulVec v.ofLp) = ⟪v, Matrix.toEuclideanLin E v⟫ := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
        dotProduct, mul_comm]
    rw [heq]
    exact (abs_real_inner_le_norm v (Matrix.toEuclideanLin E v)).trans_eq (by rw [hv, one_mul])
  have hle : h.ofLp ⬝ᵥ (M.mulVec h.ofLp) ≤ u.ofLp ⬝ᵥ (M.mulVec u.ofLp) := hmax h hh
  rw [hquad_split h, hquad_split u, hP_h, rankOne_quad_eq ψ h u] at hle
  have h1 := (abs_le.mp (hE_le u hu)).2
  have h2 := (abs_le.mp (hE_le h hh)).1
  linarith

private lemma leadingEigenvector_perturbation_bound {p : ℕ} {M : Matrix (Fin p) (Fin p) ℝ}
    {ψ : ℝ} {h v : EuclideanSpace ℝ (Fin p)} (hM : M.IsSymm) (hψ : 0 < ψ)
    (hh : ‖h‖ = 1) (hv_nn : 0 ≤ ⟪v, h⟫) (hv_eig : IsLeadingUnitEigenvector M v) :
    ‖v - h‖ ≤ (12 / ψ) * ‖M - ψ • Matrix.vecMulVec h.ofLp h.ofLp‖ ∧
      ‖(v - h) - ψ⁻¹ • Matrix.toEuclideanLin
          ((1 : Matrix (Fin p) (Fin p) ℝ) - Matrix.vecMulVec h.ofLp h.ofLp)
          (Matrix.toEuclideanLin (M - ψ • Matrix.vecMulVec h.ofLp h.ofLp) h)‖ ≤
        (78 / ψ ^ 2) * ‖M - ψ • Matrix.vecMulVec h.ofLp h.ofLp‖ ^ 2 := by
  let P₀ : Matrix (Fin p) (Fin p) ℝ := ψ • Matrix.vecMulVec h.ofLp h.ofLp
  let Q : Matrix (Fin p) (Fin p) ℝ :=
    (1 : Matrix (Fin p) (Fin p) ℝ) - Matrix.vecMulVec h.ofLp h.ofLp
  let E : Matrix (Fin p) (Fin p) ℝ := M - P₀
  let lam : ℝ := v.ofLp ⬝ᵥ (M.mulVec v.ofLp)
  have hv_norm : ‖v‖ = 1 := hv_eig.1
  have hop (w : EuclideanSpace ℝ (Fin p)) : ‖Matrix.toEuclideanLin E w‖ ≤ ‖E‖ * ‖w‖ := by
    rw [← Matrix.toEuclideanCLM_apply, ← Matrix.l2_opNorm_toEuclideanCLM (𝕜 := ℝ) E]
    exact (Matrix.toEuclideanCLM (𝕜 := ℝ) E).le_opNorm w
  have hE_v : ‖Matrix.toEuclideanLin E v‖ ≤ ‖E‖ := by simpa [hv_norm] using hop v
  have hE_h : ‖Matrix.toEuclideanLin E h‖ ≤ ‖E‖ := by simpa [hh] using hop h
  have hgap := quad_gap_bound M ψ hh hv_norm hv_eig.2
  have hgap_E : ψ * (1 - ⟪v, h⟫ ^ 2) ≤ 2 * ‖E‖ := by linarith
  have hcs : |⟪v, h⟫| ≤ 1 := by simpa [hv_norm, hh] using abs_real_inner_le_norm v h
  have hvh_le_one : ⟪v, h⟫ ≤ 1 := (le_abs_self _).trans hcs
  have h1_sub_vh : 1 - ⟪v, h⟫ ≤ 1 - ⟪v, h⟫ ^ 2 := by nlinarith [hv_nn, hvh_le_one]
  have hlam_diff : |lam - ψ| ≤ 3 * ‖E‖ := by
    have hquad_v : lam - ψ = -(ψ * (1 - ⟪v, h⟫ ^ 2)) + v.ofLp ⬝ᵥ (E.mulVec v.ofLp) := by
      have hM_eq : M = P₀ + E := by simp [E]
      dsimp only [lam]
      rw [hM_eq, Matrix.add_mulVec, dotProduct_add, rankOne_quad_eq]
      ring
    have hEv_abs : |v.ofLp ⬝ᵥ (E.mulVec v.ofLp)| ≤ ‖E‖ := by
      have heq : v.ofLp ⬝ᵥ (E.mulVec v.ofLp) = ⟪v, Matrix.toEuclideanLin E v⟫ := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
          dotProduct, mul_comm]
      rw [heq]
      exact (abs_real_inner_le_norm v _).trans (by simpa [hv_norm] using hE_v)
    have hnn_gap : 0 ≤ ψ * (1 - ⟪v, h⟫ ^ 2) := mul_nonneg hψ.le (by nlinarith)
    rw [hquad_v]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_of_nonneg hnn_gap]
    linarith
  have heig_eq : Matrix.toEuclideanLin M v = lam • v := by
    have hmul := ((isLeadingUnitEigenvector_iff_eigenvector_of_isSymm hM v).mp hv_eig).2.1
    ext i
    simpa [Matrix.toLpLin_apply, lam] using congrFun hmul i
  have hP0_apply (w : EuclideanSpace ℝ (Fin p)) :
      Matrix.toEuclideanLin P₀ w = (ψ * ⟪w, h⟫) • h := by
    ext i
    have hsum : ∑ j : Fin p, h.ofLp j * w.ofLp j = ⟪w, h⟫ := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    simp only [P₀, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.smul_apply,
      Matrix.vecMulVec_apply, PiLp.smul_apply, smul_eq_mul]
    calc
      ∑ j : Fin p, ψ * (h.ofLp i * h.ofLp j) * w.ofLp j
          = ψ * (∑ j : Fin p, h.ofLp j * w.ofLp j) * h.ofLp i := by
            rw [Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ψ * ⟪w, h⟫ * h.ofLp i := by rw [hsum]
  have hQ_apply (w : EuclideanSpace ℝ (Fin p)) : Matrix.toEuclideanLin Q w = w - ⟪w, h⟫ • h := by
    ext i
    have hsum : ∑ j : Fin p, h.ofLp j * w.ofLp j = ⟪w, h⟫ := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    simp only [Q, Matrix.toLpLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul, Pi.sub_apply]
    congr 1
    rw [← hsum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hQ_h : Matrix.toEuclideanLin Q h = 0 := by
    rw [hQ_apply, real_inner_self_eq_norm_sq, hh, one_pow, one_smul, sub_self]
  have hQ_norm_le (w : EuclideanSpace ℝ (Fin p)) : ‖Matrix.toEuclideanLin Q w‖ ≤ ‖w‖ := by
    rw [hQ_apply]
    have h1 : ‖w - ⟪w, h⟫ • h‖ ^ 2 = ‖w‖ ^ 2 - ⟪w, h⟫ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hh, one_pow, mul_one,
        real_inner_smul_right]
      ring
    nlinarith [sq_nonneg ⟪w, h⟫, norm_nonneg (w - ⟪w, h⟫ • h), norm_nonneg w]
  have hQv_eq : lam • Matrix.toEuclideanLin Q v =
      Matrix.toEuclideanLin Q (Matrix.toEuclideanLin E v) := by
    have hsplit : Matrix.toEuclideanLin M v =
        Matrix.toEuclideanLin P₀ v + Matrix.toEuclideanLin E v := by
      have hM_eq : M = P₀ + E := by simp [E]
      rw [hM_eq, map_add, LinearMap.add_apply]
    have h1 : Matrix.toEuclideanLin Q (Matrix.toEuclideanLin M v) =
        lam • Matrix.toEuclideanLin Q v := by
      rw [heig_eq, map_smul]
    rw [hsplit, map_add, hP0_apply, map_smul, hQ_h, smul_zero, zero_add] at h1
    exact h1.symm
  have hv_decomp : v - h = Matrix.toEuclideanLin Q v - (1 - ⟪v, h⟫) • h := by
    rw [hQ_apply]
    ext i
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hvh_bound : ‖v - h‖ ≤ (12 / ψ) * ‖E‖ := by
    by_cases hsmall : ‖E‖ ≤ ψ / 6
    · have hlam_lb : ψ / 2 ≤ lam := by linarith [(abs_le.mp hlam_diff).1]
      have hlam_pos : 0 < lam := by linarith
      have hQv_norm : ‖Matrix.toEuclideanLin Q v‖ ≤ (2 / ψ) * ‖E‖ := by
        have h1 : lam * ‖Matrix.toEuclideanLin Q v‖ =
            ‖Matrix.toEuclideanLin Q (Matrix.toEuclideanLin E v)‖ := by
          rw [← hQv_eq, norm_smul, Real.norm_of_nonneg hlam_pos.le]
        have h2 : ‖Matrix.toEuclideanLin Q (Matrix.toEuclideanLin E v)‖ ≤ ‖E‖ :=
          (hQ_norm_le _).trans hE_v
        have h3 : (ψ / 2) * ‖Matrix.toEuclideanLin Q v‖ ≤ ‖E‖ := by
          nlinarith [norm_nonneg (Matrix.toEuclideanLin Q v)]
        rw [div_mul_eq_mul_div, le_div_iff₀' hψ]
        linarith
      have h1_sub_bound : 1 - ⟪v, h⟫ ≤ (2 / ψ) * ‖E‖ := by
        have h1 : ψ * (1 - ⟪v, h⟫) ≤ 2 * ‖E‖ :=
          (mul_le_mul_of_nonneg_left h1_sub_vh hψ.le).trans hgap_E
        rw [div_mul_eq_mul_div, le_div_iff₀' hψ]
        linarith
      calc
        ‖v - h‖ = ‖Matrix.toEuclideanLin Q v - (1 - ⟪v, h⟫) • h‖ := by rw [hv_decomp]
        _ ≤ ‖Matrix.toEuclideanLin Q v‖ + ‖(1 - ⟪v, h⟫) • h‖ := norm_sub_le _ _
        _ = ‖Matrix.toEuclideanLin Q v‖ + (1 - ⟪v, h⟫) := by
          rw [norm_smul, Real.norm_of_nonneg (by linarith), hh, mul_one]
        _ ≤ (2 / ψ) * ‖E‖ + (2 / ψ) * ‖E‖ := add_le_add hQv_norm h1_sub_bound
        _ ≤ (12 / ψ) * ‖E‖ := by
          have : (0 : ℝ) ≤ ‖E‖ / ψ := div_nonneg (norm_nonneg E) hψ.le
          linarith [show (2 / ψ) * ‖E‖ = 2 * (‖E‖ / ψ) by ring,
            show (12 / ψ) * ‖E‖ = 12 * (‖E‖ / ψ) by ring]
    · push Not at hsmall
      have htri : ‖v - h‖ ≤ 2 := (norm_sub_le v h).trans (by rw [hv_norm, hh]; norm_num)
      have hge2 : 2 ≤ (12 / ψ) * ‖E‖ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hψ]
        linarith
      exact htri.trans hge2
  refine ⟨hvh_bound, ?_⟩
  by_cases hsmall : ‖E‖ ≤ ψ / 6
  · have hlam_lb : ψ / 2 ≤ lam := by linarith [(abs_le.mp hlam_diff).1]
    have hlam_pos : 0 < lam := by linarith
    have hrem_id : (v - h) - ψ⁻¹ • Matrix.toEuclideanLin Q (Matrix.toEuclideanLin E h) =
        ψ⁻¹ • ((ψ - lam) • Matrix.toEuclideanLin Q v) +
          ψ⁻¹ • Matrix.toEuclideanLin Q (Matrix.toEuclideanLin E (v - h)) -
          (1 - ⟪v, h⟫) • h := by
      have h1 : Matrix.toEuclideanLin Q (Matrix.toEuclideanLin E v) =
          Matrix.toEuclideanLin Q (Matrix.toEuclideanLin E (v - h)) +
            Matrix.toEuclideanLin Q (Matrix.toEuclideanLin E h) := by
        rw [← map_add, ← map_add, sub_add_cancel]
      have h2 : ψ • (v - h) = lam • Matrix.toEuclideanLin Q v +
          (ψ - lam) • Matrix.toEuclideanLin Q v - ψ • ((1 - ⟪v, h⟫) • h) := by
        rw [hv_decomp, smul_sub]
        module
      have h3 : ψ • (v - h) - Matrix.toEuclideanLin Q (Matrix.toEuclideanLin E h) =
          (ψ - lam) • Matrix.toEuclideanLin Q v +
            Matrix.toEuclideanLin Q (Matrix.toEuclideanLin E (v - h)) -
            ψ • ((1 - ⟪v, h⟫) • h) := by
        rw [h2, hQv_eq, h1]
        abel
      have h4 := congrArg (fun x ↦ ψ⁻¹ • x) h3
      simp only [smul_sub, smul_add, smul_smul, inv_mul_cancel₀ hψ.ne', one_smul] at h4
      rw [← mul_assoc, inv_mul_cancel₀ hψ.ne', one_mul, ← smul_smul] at h4
      exact h4
    have hterm1 : ‖ψ⁻¹ • ((ψ - lam) • Matrix.toEuclideanLin Q v)‖ ≤ (6 / ψ ^ 2) * ‖E‖ ^ 2 := by
      have hQv_norm : ‖Matrix.toEuclideanLin Q v‖ ≤ (2 / ψ) * ‖E‖ := by
        have h1 : lam * ‖Matrix.toEuclideanLin Q v‖ =
            ‖Matrix.toEuclideanLin Q (Matrix.toEuclideanLin E v)‖ := by
          rw [← hQv_eq, norm_smul, Real.norm_of_nonneg hlam_pos.le]
        have h2 : ‖Matrix.toEuclideanLin Q (Matrix.toEuclideanLin E v)‖ ≤ ‖E‖ :=
          (hQ_norm_le _).trans hE_v
        have h3 : (ψ / 2) * ‖Matrix.toEuclideanLin Q v‖ ≤ ‖E‖ := by
          nlinarith [norm_nonneg (Matrix.toEuclideanLin Q v)]
        rw [div_mul_eq_mul_div, le_div_iff₀' hψ]
        linarith
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hψ.le), Real.norm_eq_abs,
        abs_sub_comm]
      calc
        ψ⁻¹ * (|lam - ψ| * ‖Matrix.toEuclideanLin Q v‖)
            ≤ ψ⁻¹ * ((3 * ‖E‖) * ((2 / ψ) * ‖E‖)) := by gcongr
        _ = (6 / ψ ^ 2) * ‖E‖ ^ 2 := by field_simp [hψ.ne']; ring
    have hterm2 : ‖ψ⁻¹ • Matrix.toEuclideanLin Q (Matrix.toEuclideanLin E (v - h))‖ ≤
        (12 / ψ ^ 2) * ‖E‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hψ.le)]
      have hq : ‖Matrix.toEuclideanLin Q (Matrix.toEuclideanLin E (v - h))‖ ≤ ‖E‖ * ‖v - h‖ :=
        (hQ_norm_le _).trans (hop (v - h))
      have hmul : ‖E‖ * ‖v - h‖ ≤ ‖E‖ * ((12 / ψ) * ‖E‖) :=
        mul_le_mul_of_nonneg_left hvh_bound (norm_nonneg E)
      calc
        ψ⁻¹ * ‖Matrix.toEuclideanLin Q (Matrix.toEuclideanLin E (v - h))‖
            ≤ ψ⁻¹ * (‖E‖ * ‖v - h‖) := mul_le_mul_of_nonneg_left hq (inv_nonneg.mpr hψ.le)
        _ ≤ ψ⁻¹ * (‖E‖ * ((12 / ψ) * ‖E‖)) :=
              mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hψ.le)
        _ = (12 / ψ ^ 2) * ‖E‖ ^ 2 := by field_simp [hψ.ne']
    have hterm3 : ‖(1 - ⟪v, h⟫) • h‖ ≤ (4 / ψ ^ 2) * ‖E‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith), hh, mul_one]
      have hQv_sq : ‖Matrix.toEuclideanLin Q v‖ ^ 2 = 1 - ⟪v, h⟫ ^ 2 := by
        rw [hQ_apply, norm_sub_sq_real, hv_norm, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          hh, one_pow, mul_one, real_inner_smul_right]
        ring
      have hQv_norm : ‖Matrix.toEuclideanLin Q v‖ ≤ (2 / ψ) * ‖E‖ := by
        have h1' : lam * ‖Matrix.toEuclideanLin Q v‖ =
            ‖Matrix.toEuclideanLin Q (Matrix.toEuclideanLin E v)‖ := by
          rw [← hQv_eq, norm_smul, Real.norm_of_nonneg hlam_pos.le]
        have h2' : ‖Matrix.toEuclideanLin Q (Matrix.toEuclideanLin E v)‖ ≤ ‖E‖ :=
          (hQ_norm_le _).trans hE_v
        have h3' : (ψ / 2) * ‖Matrix.toEuclideanLin Q v‖ ≤ ‖E‖ := by
          nlinarith [norm_nonneg (Matrix.toEuclideanLin Q v)]
        rw [div_mul_eq_mul_div, le_div_iff₀' hψ]
        linarith
      calc
        1 - ⟪v, h⟫ ≤ 1 - ⟪v, h⟫ ^ 2 := h1_sub_vh
        _ = ‖Matrix.toEuclideanLin Q v‖ ^ 2 := hQv_sq.symm
        _ ≤ ((2 / ψ) * ‖E‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hQv_norm 2
        _ = (4 / ψ ^ 2) * ‖E‖ ^ 2 := by ring
    have hsum : ‖(v - h) - ψ⁻¹ • Matrix.toEuclideanLin Q (Matrix.toEuclideanLin E h)‖ ≤
        (22 / ψ ^ 2) * ‖E‖ ^ 2 := by
      rw [hrem_id]
      refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
      linarith [hterm1, hterm2, hterm3,
        show (6 / ψ ^ 2) * ‖E‖ ^ 2 + (12 / ψ ^ 2) * ‖E‖ ^ 2 + (4 / ψ ^ 2) * ‖E‖ ^ 2 =
          (22 / ψ ^ 2) * ‖E‖ ^ 2 by ring]
    have h22_le : (22 / ψ ^ 2) * ‖E‖ ^ 2 ≤ (78 / ψ ^ 2) * ‖E‖ ^ 2 := by
      have : 0 ≤ ‖E‖ ^ 2 / ψ ^ 2 := div_nonneg (sq_nonneg _) (sq_nonneg _)
      linarith [show (22 / ψ ^ 2) * ‖E‖ ^ 2 = 22 * (‖E‖ ^ 2 / ψ ^ 2) by ring,
        show (78 / ψ ^ 2) * ‖E‖ ^ 2 = 78 * (‖E‖ ^ 2 / ψ ^ 2) by ring]
    exact hsum.trans h22_le
  · push Not at hsmall
    have htri : ‖(v - h) - ψ⁻¹ • Matrix.toEuclideanLin Q (Matrix.toEuclideanLin E h)‖ ≤
        2 + ψ⁻¹ * ‖E‖ := by
      refine (norm_sub_le _ _).trans (add_le_add
        ((norm_sub_le v h).trans (by rw [hv_norm, hh]; norm_num)) ?_)
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hψ.le)]
      exact mul_le_mul_of_nonneg_left ((hQ_norm_le _).trans hE_h) (inv_nonneg.mpr hψ.le)
    have h1 : 2 ≤ (72 / ψ ^ 2) * ‖E‖ ^ 2 := by
      have hsq : (ψ / 6) ^ 2 < ‖E‖ ^ 2 :=
        sq_lt_sq' (by linarith [norm_nonneg E]) hsmall
      have h72 : 2 * ψ ^ 2 ≤ 72 * ‖E‖ ^ 2 := by linarith [show (ψ / 6) ^ 2 = ψ ^ 2 / 36 by ring]
      have hdiv : (2 * ψ ^ 2) / ψ ^ 2 ≤ ((72 / ψ ^ 2) * ‖E‖ ^ 2) := by
        calc
          (2 * ψ ^ 2) / ψ ^ 2 ≤ (72 * ‖E‖ ^ 2) / ψ ^ 2 :=
            div_le_div_of_nonneg_right h72 (sq_nonneg ψ)
          _ = (72 / ψ ^ 2) * ‖E‖ ^ 2 := by ring
      simpa [hψ.ne'] using hdiv
    have h2 : ψ⁻¹ * ‖E‖ ≤ (6 / ψ ^ 2) * ‖E‖ ^ 2 := by
      have h6 : 1 ≤ (6 / ψ) * ‖E‖ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hψ]
        linarith
      calc
        ψ⁻¹ * ‖E‖ = (ψ⁻¹ * ‖E‖) * 1 := (mul_one _).symm
        _ ≤ (ψ⁻¹ * ‖E‖) * ((6 / ψ) * ‖E‖) := mul_le_mul_of_nonneg_left h6 (by positivity)
        _ = (6 / ψ ^ 2) * ‖E‖ ^ 2 := by field_simp [hψ.ne']
    have h3 : (2 + ψ⁻¹ * ‖E‖) ≤ (78 / ψ ^ 2) * ‖E‖ ^ 2 := by
      linarith [show (72 / ψ ^ 2) * ‖E‖ ^ 2 + (6 / ψ ^ 2) * ‖E‖ ^ 2 =
        (78 / ψ ^ 2) * ‖E‖ ^ 2 by ring]
    exact htri.trans h3

/-- **Perturbed rank-one leading eigenvector linearization**:
for `ψ > 0`, unit vector `h`, symmetric random matrices `H n` with
`√n • (H n - ψ h hᵀ) = O_P(1)`, and leading unit eigenvectors `u n` of `H n`, the
hemisphere-aligned eigenvectors `hemisphereSign h (u n) • u n` satisfy
`√n • (hemisphereSign h (u n) • u n - h) - ψ⁻¹ (I_p - h hᵀ) (√n • (H n - ψ h hᵀ) h) = o_P(1)`. -/
theorem leadingEigenvector_linearization {p : ℕ}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsFiniteMeasure (P n)]
    {ψ : ℝ} (hψ : 0 < ψ) {h : EuclideanSpace ℝ (Fin p)} (hh : ‖h‖ = 1)
    {H : (n : ℕ) → Ω n → Matrix (Fin p) (Fin p) ℝ}
    (hH_symm : ∀ n ω, (H n ω).IsSymm)
    (hH : IsBigOInProb P (fun n ω ↦ Real.sqrt n • (H n ω - ψ • Matrix.vecMulVec h.ofLp h.ofLp)))
    {u : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin p)}
    (hu : ∀ n ω, IsLeadingUnitEigenvector (H n ω) (u n ω)) :
    IsLittleOInProb P (fun n ω ↦
      Real.sqrt n • (hemisphereSign h (u n ω) • u n ω - h) -
        ψ⁻¹ • Matrix.toEuclideanLin ((1 : Matrix (Fin p) (Fin p) ℝ) -
          Matrix.vecMulVec h.ofLp h.ofLp)
          (Matrix.toEuclideanLin
            (Real.sqrt n • (H n ω - ψ • Matrix.vecMulVec h.ofLp h.ofLp)) h)) := by
  have hquad_o : IsLittleOInProb P
      (fun n ω ↦ Real.sqrt n * ‖H n ω - ψ • Matrix.vecMulVec h.ofLp h.ofLp‖ ^ 2) :=
    IsLittleOInProb.mul_norm_sq_of_tendsto_atTop_smul_isBigOInProb
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop) hH
  refine hquad_o.of_norm_le (C := 78 / ψ ^ 2) (by positivity) (Eventually.of_forall fun n ω ↦ ?_)
  let v : EuclideanSpace ℝ (Fin p) := hemisphereSign h (u n ω) • u n ω
  have hs_sq : hemisphereSign h (u n ω) ^ 2 = 1 := by
    rcases hemisphereSign_eq_one_or_neg_one h (u n ω) with h1 | h1 <;> simp [h1]
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, (hu n ω).1, mul_one]
    rcases hemisphereSign_eq_one_or_neg_one h (u n ω) with h1 | h1 <;> simp [h1]
  have hv_nn : 0 ≤ ⟪v, h⟫ := by
    dsimp only [v, hemisphereSign]
    rw [real_inner_smul_left]
    split_ifs with hnn
    · simpa using hnn
    · linarith
  have hv_eig : IsLeadingUnitEigenvector (H n ω) v := by
    refine ⟨hv_norm, fun w hw ↦ ?_⟩
    have hv_quad : v.ofLp ⬝ᵥ ((H n ω).mulVec v.ofLp) =
        (u n ω).ofLp ⬝ᵥ ((H n ω).mulVec (u n ω).ofLp) := by
      dsimp only [v]
      simp only [WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
        smul_eq_mul]
      calc
        hemisphereSign h (u n ω) * (hemisphereSign h (u n ω) *
            ((u n ω).ofLp ⬝ᵥ (H n ω).mulVec (u n ω).ofLp))
            = hemisphereSign h (u n ω) ^ 2 *
                ((u n ω).ofLp ⬝ᵥ (H n ω).mulVec (u n ω).ofLp) := by ring
        _ = (u n ω).ofLp ⬝ᵥ (H n ω).mulVec (u n ω).ofLp := by rw [hs_sq, one_mul]
    change w.ofLp ⬝ᵥ ((H n ω).mulVec w.ofLp) ≤ v.ofLp ⬝ᵥ ((H n ω).mulVec v.ofLp)
    rw [hv_quad]
    exact (hu n ω).2 w hw
  have hpert := (leadingEigenvector_perturbation_bound (hH_symm n ω) hψ hh hv_nn hv_eig).2
  have hscale :
      Real.sqrt n • (v - h) -
        ψ⁻¹ • Matrix.toEuclideanLin ((1 : Matrix (Fin p) (Fin p) ℝ) -
          Matrix.vecMulVec h.ofLp h.ofLp)
          (Matrix.toEuclideanLin
            (Real.sqrt n • (H n ω - ψ • Matrix.vecMulVec h.ofLp h.ofLp)) h) =
      Real.sqrt n • ((v - h) -
        ψ⁻¹ • Matrix.toEuclideanLin ((1 : Matrix (Fin p) (Fin p) ℝ) -
          Matrix.vecMulVec h.ofLp h.ofLp)
          (Matrix.toEuclideanLin (H n ω - ψ • Matrix.vecMulVec h.ofLp h.ofLp) h)) := by
    have hlin_s :
        Matrix.toEuclideanLin (Real.sqrt n • (H n ω - ψ • Matrix.vecMulVec h.ofLp h.ofLp)) h =
        Real.sqrt n •
          Matrix.toEuclideanLin (H n ω - ψ • Matrix.vecMulVec h.ofLp h.ofLp) h := by
      rw [map_smul]
      rfl
    rw [hlin_s, map_smul, smul_comm ψ⁻¹ (Real.sqrt n), ← smul_sub]
  dsimp only
  change ‖Real.sqrt n • (v - h) - _‖ ≤ _
  rw [hscale, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg n),
    Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg n) (sq_nonneg _))]
  calc
    Real.sqrt n * ‖(v - h) - ψ⁻¹ • Matrix.toEuclideanLin
        ((1 : Matrix (Fin p) (Fin p) ℝ) - Matrix.vecMulVec h.ofLp h.ofLp)
        (Matrix.toEuclideanLin (H n ω - ψ • Matrix.vecMulVec h.ofLp h.ofLp) h)‖
        ≤ Real.sqrt n * ((78 / ψ ^ 2) *
            ‖H n ω - ψ • Matrix.vecMulVec h.ofLp h.ofLp‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hpert (Real.sqrt_nonneg n)
    _ = 78 / ψ ^ 2 * (Real.sqrt n * ‖H n ω - ψ • Matrix.vecMulVec h.ofLp h.ofLp‖ ^ 2) := by ring

/-- Existential sign-sequence form of `leadingEigenvector_linearization`
matching `\label{lem:eigenvector_limdist}` directly. -/
theorem exists_sign_leadingEigenvector_linearization {p : ℕ}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsFiniteMeasure (P n)]
    {ψ : ℝ} (hψ : 0 < ψ) {h : EuclideanSpace ℝ (Fin p)} (hh : ‖h‖ = 1)
    {H : (n : ℕ) → Ω n → Matrix (Fin p) (Fin p) ℝ}
    (hH_symm : ∀ n ω, (H n ω).IsSymm)
    (hH : IsBigOInProb P (fun n ω ↦ Real.sqrt n • (H n ω - ψ • Matrix.vecMulVec h.ofLp h.ofLp)))
    {u : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin p)}
    (hu_meas : ∀ n, AEMeasurable (u n) (P n))
    (hu : ∀ n ω, IsLeadingUnitEigenvector (H n ω) (u n ω)) :
    ∃ s : (n : ℕ) → Ω n → ℝ,
      (∀ n, AEMeasurable (s n) (P n)) ∧
      (∀ n ω, s n ω = 1 ∨ s n ω = -1) ∧
      IsLittleOInProb P (fun n ω ↦
        Real.sqrt n • (s n ω • u n ω - h) -
          ψ⁻¹ • Matrix.toEuclideanLin ((1 : Matrix (Fin p) (Fin p) ℝ) -
            Matrix.vecMulVec h.ofLp h.ofLp)
            (Matrix.toEuclideanLin
              (Real.sqrt n • (H n ω - ψ • Matrix.vecMulVec h.ofLp h.ofLp)) h)) :=
  ⟨fun n ω ↦ hemisphereSign h (u n ω),
    fun n ↦ (measurable_hemisphereSign h).comp_aemeasurable (hu_meas n),
    fun n ω ↦ hemisphereSign_eq_one_or_neg_one h (u n ω),
    leadingEigenvector_linearization hψ hh hH_symm hH hu⟩

end EigenvectorLimdist

end Papers.arxiv_2508_02412
