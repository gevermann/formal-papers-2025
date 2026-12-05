module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Pietrzycki, "Cowen-Douglas operators
   and analytic continuation", arXiv:2505.05649, https://arxiv.org/abs/2505.05649. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.DSlope
public import Papers.arxiv_2505_05649.AnalyticContinuation
public import Papers.arxiv_2505_05649.Defs
public import Papers.arxiv_2505_05649.HardyWitnesses
public import Papers.arxiv_2505_05649.SpectralAndCowenDouglas
public import TauCeti.Analysis.Complex.HolomorphicFunctions.Bounded
public import TauCeti.Analysis.Fourier.Hardy.DiskFunction

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import TauCeti.Analysis.Complex.Annulus.Basic
import TauCeti.Analysis.Fourier.Hardy.ReproducingKernel

/-!
# Errata Counterexamples on Genuine Analytic Function Spaces

Compiling disproofs on canonical Hilbert and Banach spaces of analytic functions for the three
literal statement discrepancies in Paweł Pietrzycki, "Cowen-Douglas operators and analytic
continuation", `arXiv:2505.05649`, formalized under standard Lean axioms.

## Main declarations

* `errata_section3_standalone_counterexample` and `errata_section3_standalone_not_forall`:
  scaled unilateral shift `(1 / 3) • S` and backward shift `3 • S*` on `TauCeti.HardySpace` over
  `Metric.ball (2 / 3 : ℂ) (1 / 4)`, satisfying `L ∘L Mz = 1`, `rank (ker L) = 1`, and
  `HasBezoutProperty`, while `(2 / 3)⁻¹ ∈ spectrum ℂ L` via the Szegő reproducing kernel at `1 / 2`.
* `annulus_isSection2Space`, `errata_rpps_counterexample`, and `errata_rpps_not_forall`: genuine
  `n = 1` Section 2 Banach space `H^∞(A)` on the open annulus
  `A = {z : ℂ | 1 < ‖z - 2‖ ∧ ‖z - 2‖ < 3}` separating `polySpan annulusMz annulusL` from
  `resolventSpan annulusMz annulusL` via the contour integral over `C(2, 2)`.
* `half_isSection2Space`, `halfInvariantSubmodule_hconv`, and `errata_brzeg_counterexample`:
  genuine `n = 1` Section 2 Hardy space realization on `Metric.ball (0 : ℂ) (1 / 2)` with closed
  invariant subspace `ℂ ∙ e₀` satisfying the repaired norm-convergence condition, where `1 / 2`
  witnesses failure of the literal boundary set equality.

## Source correspondence

Disproves the literal statements of the standalone Section 3 Theorem, Lemma `rpps`, and Theorem
`brzeg` in `arXiv:2505.05649` (`Pietrzycki_analytic_continuation.tex`).

## Formalization Notes

See `README.md#formalization-notes` for full mathematical explanations and repaired statements.
-/

@[expose] public section

noncomputable section

open BoundedContinuousFunction Filter Metric Set Topology
open scoped ENNReal

namespace Papers.arxiv_2505_05649

/-! ### Private shift and rank helpers -/

section HardyShiftHelpers

private lemma rank_span_singleton_of_ne_zero {V : Type*} [AddCommGroup V] [Module ℂ V]
    {v : V} (hv : v ≠ 0) :
    Module.rank ℂ (Submodule.span ℂ {v}) = 1 := by
  have _ : FiniteDimensional ℂ (Submodule.span ℂ {v}) :=
    Module.Finite.span_of_finite ℂ (Set.finite_singleton v)
  rw [← Module.finrank_eq_rank, finrank_span_singleton hv, Nat.cast_one]

private lemma ker_smul_hardyBackwardShift {c : ℂ} (hc : c ≠ 0) :
    LinearMap.ker ((c • hardyBackwardShift : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) :
        TauCeti.HardySpace →ₗ[ℂ] TauCeti.HardySpace) =
      Submodule.span ℂ {TauCeti.hardyBasis 0} := by
  rw [← ker_hardyBackwardShift]
  ext f
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, smul_apply, smul_eq_zero, hc,
    false_or]

private lemma rank_ker_smul_hardyBackwardShift {c : ℂ} (hc : c ≠ 0) :
    Module.rank ℂ
        (LinearMap.ker
          ((c • hardyBackwardShift : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) :
            TauCeti.HardySpace →ₗ[ℂ] TauCeti.HardySpace)) = 1 := by
  rw [ker_smul_hardyBackwardShift hc]
  exact rank_span_singleton_of_ne_zero (TauCeti.hardyBasis.orthonormal.ne_zero 0)

private lemma diskFunction_hardyForwardShift (f : TauCeti.HardySpace) {w : ℂ} (hw : ‖w‖ < 1) :
    (hardyForwardShift f).diskFunction w = w * f.diskFunction w :=
  hardy_isMultiplicationOp f ⟨w, by simpa only [Metric.mem_ball, dist_zero_right] using hw⟩

end HardyShiftHelpers

/-! ### Counterexample 1: Standalone Section 3 Theorem -/

section Section3Counterexample

/-- Open disk `B(2/3, 1/4)` bounded away from `0` and `B(0, 1/3)`. -/
def section3Omega : Set ℂ :=
  Metric.ball (2 / 3 : ℂ) (1 / 4)

/-- Scaled forward shift `(1 / 3) • S` on `TauCeti.HardySpace`. -/
def section3Mz : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace :=
  (1 / 3 : ℂ) • hardyForwardShift

/-- Scaled backward shift `3 • S*` on `TauCeti.HardySpace`. -/
def section3L : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace :=
  (3 : ℂ) • hardyBackwardShift

/-- The domain `section3Omega` is open. -/
theorem section3Omega_isOpen : IsOpen section3Omega :=
  Metric.isOpen_ball

/-- The domain `section3Omega` is connected. -/
theorem section3Omega_isConnected : IsConnected section3Omega :=
  (convex_ball (2 / 3 : ℂ) (1 / 4)).isConnected (Metric.nonempty_ball.mpr (by norm_num))

/-- The point `2 / 3` belongs to `section3Omega`. -/
theorem two_thirds_mem_section3Omega : (2 / 3 : ℂ) ∈ section3Omega :=
  Metric.mem_ball_self (by norm_num)

/-- `section3L` is a bounded left inverse of `section3Mz`. -/
theorem section3L_comp_section3Mz : section3L ∘L section3Mz = 1 := by
  ext f
  have h : (hardyBackwardShift ∘L hardyForwardShift) f = f :=
    DFunLike.congr_fun hardy_left_inv f
  rw [ContinuousLinearMap.comp_apply] at h
  simp only [section3L, section3Mz, ContinuousLinearMap.comp_apply, smul_apply,
    one_apply_eq_self]
  rw [map_smul, h, smul_smul]
  norm_num

/-- The kernel of `section3L` is one-dimensional over `ℂ`. -/
theorem rank_ker_section3L :
    Module.rank ℂ
        (LinearMap.ker (section3L : TauCeti.HardySpace →ₗ[ℂ] TauCeti.HardySpace)) = 1 :=
  rank_ker_smul_hardyBackwardShift (by norm_num)

/-- The pair `(section3Mz, section3L)` satisfies `HasBezoutProperty` on `section3Omega` because
`1 - λ • section3L` is surjective (though not injective) for every `λ ∈ B(2/3, 1/4)`. -/
theorem section3_hasBezoutProperty : HasBezoutProperty section3Omega section3Mz section3L := by
  intro f lam hlam
  have hdist : ‖(2 / 3 : ℂ) - lam‖ < 1 / 4 := by
    simpa [section3Omega, Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hlam
  have h23 : ‖(2 / 3 : ℂ)‖ = 2 / 3 := by norm_num
  have htri : ‖(2 / 3 : ℂ)‖ - ‖lam‖ ≤ ‖(2 / 3 : ℂ) - lam‖ := norm_sub_norm_le _ _
  have hlam_gt : 5 / 12 < ‖lam‖ := by linarith
  have h3lam_gt : 5 / 4 < ‖(3 : ℂ) * lam‖ := by
    rw [norm_mul, show ‖(3 : ℂ)‖ = 3 by norm_num]
    linarith
  have h3lam_ne : (3 : ℂ) * lam ≠ 0 := norm_pos_iff.mp (by linarith)
  set μ : ℂ := ((3 : ℂ) * lam)⁻¹
  have hμ_norm : ‖μ‖ < 4 / 5 := by
    rw [norm_inv]
    refine inv_lt_of_inv_lt₀ (by positivity) ?_
    calc
      (4 / 5 : ℝ)⁻¹ = 5 / 4 := by norm_num
      _ < ‖(3 : ℂ) * lam‖ := h3lam_gt
  have hnorm_lt : ‖μ • hardyForwardShift‖ < 1 := by
    rw [norm_smul]
    calc
      ‖μ‖ * ‖hardyForwardShift‖ ≤ ‖μ‖ * 1 := by gcongr; exact norm_hardyForwardShift_le
      _ < 4 / 5 * 1 := by linarith
      _ < 1 := by norm_num
  let u := Units.oneSub (μ • hardyForwardShift) hnorm_lt
  let R : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace :=
    (-((3 : ℂ) * lam))⁻¹ •
      (hardyForwardShift ∘L (↑u⁻¹ : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace))
  have hsurj : ∀ y : TauCeti.HardySpace, (1 - lam • section3L) (R y) = y := by
    intro y
    let z : TauCeti.HardySpace := (↑u⁻¹ : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) y
    have hz : z - μ • hardyForwardShift z = y := by
      have hu := DFunLike.congr_fun (show ((u : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) *
        (↑u⁻¹ : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace)) = 1 from Units.mul_inv u) y
      simpa [u, z, mul_apply_eq_comp] using hu
    have hSz : hardyBackwardShift (hardyForwardShift z) = z := by
      have hcomp := DFunLike.congr_fun hardy_left_inv z
      simpa [ContinuousLinearMap.comp_apply] using hcomp
    calc
      (1 - lam • section3L) (R y)
          = (-((3 : ℂ) * lam))⁻¹ • hardyForwardShift z -
              lam • (3 : ℂ) •
                ((-((3 : ℂ) * lam))⁻¹ • hardyBackwardShift (hardyForwardShift z)) := by
            rw [sub_apply, one_apply_eq_self, smul_apply]
            dsimp only [R, section3L, z]
            rw [smul_apply, ContinuousLinearMap.comp_apply, map_smul, smul_apply,
              smul_comm (-(3 * lam))⁻¹ (3 : ℂ)]
      _ = (-((3 : ℂ) * lam))⁻¹ • hardyForwardShift z -
            (((3 : ℂ) * lam) * (-((3 : ℂ) * lam))⁻¹) • z := by
            rw [hSz, smul_smul, smul_smul]
            congr 1
            ring_nf
      _ = z - μ • hardyForwardShift z := by
            have hcoeff : ((3 : ℂ) * lam) * (-((3 : ℂ) * lam))⁻¹ = -1 := by
              rw [inv_neg, mul_neg, mul_inv_cancel₀ h3lam_ne]
            have hneg : (-((3 : ℂ) * lam))⁻¹ = -μ := by rw [inv_neg]
            rw [hcoeff, hneg, neg_one_smul, neg_smul, sub_neg_eq_add, add_comm, sub_eq_add_neg]
      _ = y := hz
  refine ⟨R (section3L f),
    f - (section3Mz - lam • (1 : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace)) (R (section3L f)),
    ?_, by abel⟩
  rw [LinearMap.mem_ker]
  change section3L
      (f - (section3Mz - lam • (1 : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace))
        (R (section3L f))) = 0
  have hLM : section3L ∘L (section3Mz - lam • (1 : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace)) =
      (1 : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) - lam • section3L := by
    ext x
    simp [ContinuousLinearMap.comp_apply, DFunLike.congr_fun section3L_comp_section3Mz x]
  rw [map_sub, ← ContinuousLinearMap.comp_apply, hLM, hsurj, sub_self]

/-- At `lam = 2 / 3 ∈ section3Omega`, `(2 / 3)⁻¹ = 3 / 2` is an eigenvalue of `section3L`
witnessed by the Szegő reproducing kernel at `1 / 2`, so `(2 / 3)⁻¹ ∈ spectrum ℂ section3L`. -/
theorem section3_inv_mem_spectrum : (2 / 3 : ℂ)⁻¹ ∈ spectrum ℂ section3L := by
  let w : Metric.ball (0 : ℂ) 1 := ⟨(1 / 2 : ℂ), by simp [Metric.mem_ball]; norm_num⟩
  let k : TauCeti.HardySpace := TauCeti.HardySpace.reproducingKernel w
  have hk_ne : k ≠ 0 := TauCeti.HardySpace.reproducingKernel_ne_zero w
  have hconj : starRingEnd ℂ (w : ℂ) = (1 / 2 : ℂ) := by
    rw [show (w : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal]
    norm_num
  have heig : section3L k = (2 / 3 : ℂ)⁻¹ • k := by
    calc
      section3L k = (3 : ℂ) • hardyBackwardShift k := rfl
      _ = (3 : ℂ) • ((1 / 2 : ℂ) • k) := by
            rw [hardyBackwardShift_reproducingKernel w, hconj]
      _ = (2 / 3 : ℂ)⁻¹ • k := by
            rw [smul_smul]
            congr 1
            norm_num
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
  intro hunit
  obtain ⟨u, hu⟩ := hunit
  have hzero :
      ((2 / 3 : ℂ)⁻¹ • (1 : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) - section3L) k = 0 := by
    simp only [sub_apply, smul_apply, one_apply_eq_self, heig, sub_self]
  have hk0 : k = 0 := by
    have h1 := DFunLike.congr_fun (Units.inv_mul u) k
    rw [mul_apply_eq_comp, one_apply_eq_self, hu, hzero, map_zero] at h1
    exact h1.symm
  exact hk_ne hk0

/-- Concrete counterexample to the standalone Section 3 Theorem: `(section3Mz, section3L)` on
`TauCeti.HardySpace` satisfies `section3L ∘L section3Mz = 1`, `rank (ker section3L) = 1`, and
`HasBezoutProperty` on `section3Omega`, while `(2 / 3)⁻¹ ∈ spectrum ℂ section3L`. -/
theorem errata_section3_standalone_counterexample :
    IsOpen section3Omega ∧ IsConnected section3Omega ∧
      section3L ∘L section3Mz = 1 ∧
      Module.rank ℂ
          (LinearMap.ker (section3L : TauCeti.HardySpace →ₗ[ℂ] TauCeti.HardySpace)) = 1 ∧
      HasBezoutProperty section3Omega section3Mz section3L ∧
      (2 / 3 : ℂ) ∈ section3Omega ∧ (2 / 3 : ℂ) ≠ 0 ∧
      (2 / 3 : ℂ)⁻¹ ∈ spectrum ℂ section3L :=
  ⟨section3Omega_isOpen, section3Omega_isConnected, section3L_comp_section3Mz, rank_ker_section3L,
    section3_hasBezoutProperty, two_thirds_mem_section3Omega, by norm_num,
    section3_inv_mem_spectrum⟩

/-- Direct refutation of the universally quantified standalone Section 3 implication. -/
theorem errata_section3_standalone_not_forall :
    ¬ (∀ (B : Type) [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]
        (Ω : Set ℂ) (Mz L : B →L[ℂ] B),
        IsOpen Ω → IsConnected Ω → L ∘L Mz = 1 →
        Module.rank ℂ (LinearMap.ker (L : B →ₗ[ℂ] B)) = 1 →
        HasBezoutProperty Ω Mz L →
        ∀ lam ∈ Ω, lam⁻¹ ∉ spectrum ℂ L) := by
  intro hall
  exact hall TauCeti.HardySpace section3Omega section3Mz section3L
    section3Omega_isOpen section3Omega_isConnected section3L_comp_section3Mz
    rank_ker_section3L section3_hasBezoutProperty (2 / 3 : ℂ) two_thirds_mem_section3Omega
    section3_inv_mem_spectrum

end Section3Counterexample

/-! ### Counterexample 2: Literal Lemma `rpps` on an Open Annulus -/

section RppsCounterexample

/-- The open annulus `{z : ℂ | 1 < ‖z - 2‖ ∧ ‖z - 2‖ < 3}` centered at `2`. -/
def annulusSet : Set ℂ :=
  {z : ℂ | 1 < ‖z - 2‖ ∧ ‖z - 2‖ < 3}

/-- `annulusSet` is open in `ℂ`. -/
theorem isOpen_annulusSet : IsOpen annulusSet :=
  (isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))).inter
    (isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const)

/-- `0` lies in `annulusSet` since `‖0 - 2‖ = 2 ∈ (1, 3)`. -/
theorem zero_mem_annulusSet : (0 : ℂ) ∈ annulusSet := by
  simp only [annulusSet, Set.mem_ofPred_eq, zero_sub, norm_neg]
  norm_num

private lemma annulusSet_eq_image :
    (Homeomorph.addRight (2 : ℂ)) '' (Metric.ball (0 : ℂ) 3 \ Metric.closedBall 0 1) =
      annulusSet := by
  ext z
  simp only [Set.mem_image, Set.mem_sdiff, Metric.mem_ball, Metric.mem_closedBall, dist_zero_right,
    Homeomorph.coe_addRight, annulusSet, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨w, ⟨hw3, hw1⟩, rfl⟩
    simp [not_le.mp hw1, hw3]
  · intro hz
    exact ⟨z - 2, ⟨hz.2, by simpa using hz.1⟩, sub_add_cancel z 2⟩

/-- `annulusSet` is connected. -/
theorem isConnected_annulusSet : IsConnected annulusSet := by
  refine ⟨⟨0, zero_mem_annulusSet⟩, ?_⟩
  rw [← annulusSet_eq_image]
  exact (TauCeti.Complex.isPreconnected_ball_diff_closedBall (by norm_num) 3).image _ (by fun_prop)

/-- The closure of `annulusSet` is `{z : ℂ | 1 ≤ ‖z - 2‖ ∧ ‖z - 2‖ ≤ 3}`. -/
theorem closure_annulusSet :
    closure annulusSet = {z : ℂ | 1 ≤ ‖z - 2‖ ∧ ‖z - 2‖ ≤ 3} := by
  rw [← annulusSet_eq_image, ← (Homeomorph.addRight (2 : ℂ)).image_closure,
    TauCeti.Complex.closure_ball_diff_closedBall (by norm_num) (by norm_num)]
  ext z
  simp only [Set.mem_image, Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball, dist_zero_right,
    Homeomorph.coe_addRight, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨w, ⟨hw3, hw1⟩, rfl⟩
    simp [not_lt.mp hw1, hw3]
  · intro hz
    exact ⟨z - 2, ⟨hz.2, by simpa using hz.1⟩, sub_add_cancel z 2⟩

/-- `annulusSet` packaged as an open set in `ℂ`. -/
def annulusOpen : TopologicalSpace.Opens ℂ :=
  ⟨annulusSet, isOpen_annulusSet⟩

/-- The Banach space `H^∞(annulusOpen)` of bounded holomorphic functions on `annulusSet`. -/
abbrev annulusB : Type :=
  TauCeti.boundedHolomorphicFunctions ℂ annulusOpen

/-- Canonical linear inclusion `annulusB →ₗ[ℂ] (↥annulusSet → ℂ)`. -/
def annulusToFun : annulusB →ₗ[ℂ] (↥annulusSet → ℂ) where
  toFun f z := (f : annulusOpen →ᵇ ℂ) ⟨z.1, z.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Extensionality for `annulusB` in terms of pointwise evaluation on `annulusOpen`. -/
theorem annulusB_ext {f g : annulusB}
    (h : ∀ z : annulusOpen, (f : annulusOpen →ᵇ ℂ) z = (g : annulusOpen →ᵇ ℂ) z) : f = g :=
  Subtype.ext (BoundedContinuousFunction.ext h)

/-- The zero extension on `annulusB` is additive everywhere on `ℂ`. -/
theorem annulus_extend_add (f g : annulusB) (z : ℂ) :
    TauCeti.BoundedHolomorphicFunctions.extend (f + g) z =
      TauCeti.BoundedHolomorphicFunctions.extend f z +
        TauCeti.BoundedHolomorphicFunctions.extend g z := by
  by_cases hz : z ∈ annulusOpen
  · rw [TauCeti.BoundedHolomorphicFunctions.extend_apply _ ⟨z, hz⟩,
      TauCeti.BoundedHolomorphicFunctions.extend_apply _ ⟨z, hz⟩,
      TauCeti.BoundedHolomorphicFunctions.extend_apply _ ⟨z, hz⟩]
    rfl
  · rw [TauCeti.BoundedHolomorphicFunctions.extend_apply_of_notMem _ hz,
      TauCeti.BoundedHolomorphicFunctions.extend_apply_of_notMem _ hz,
      TauCeti.BoundedHolomorphicFunctions.extend_apply_of_notMem _ hz, add_zero]

/-- The zero extension on `annulusB` commutes with scalar multiplication everywhere on `ℂ`. -/
theorem annulus_extend_smul (c : ℂ) (f : annulusB) (z : ℂ) :
    TauCeti.BoundedHolomorphicFunctions.extend (c • f) z =
      c * TauCeti.BoundedHolomorphicFunctions.extend f z := by
  by_cases hz : z ∈ annulusOpen
  · rw [TauCeti.BoundedHolomorphicFunctions.extend_apply _ ⟨z, hz⟩,
      TauCeti.BoundedHolomorphicFunctions.extend_apply _ ⟨z, hz⟩]
    rfl
  · rw [TauCeti.BoundedHolomorphicFunctions.extend_apply_of_notMem _ hz,
      TauCeti.BoundedHolomorphicFunctions.extend_apply_of_notMem _ hz, mul_zero]

/-- Points in `annulusSet` have norm at most `5`. -/
theorem norm_le_five_of_mem_annulusSet {z : ℂ} (hz : z ∈ annulusSet) : ‖z‖ ≤ 5 := by
  have h1 : ‖z - 2‖ < 3 := hz.2
  calc
    ‖z‖ = ‖(z - 2) + 2‖ := by ring_nf
    _ ≤ ‖z - 2‖ + ‖(2 : ℂ)‖ := norm_add_le _ _
    _ ≤ 3 + 2 := add_le_add h1.le (by norm_num)
    _ = 5 := by norm_num

/-- Multiplication by a bounded holomorphic scalar function on `annulusB`. -/
def annulusMulBy (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g annulusOpen) (C : ℝ) (hC : 0 ≤ C)
    (hgC : ∀ z ∈ annulusOpen, ‖g z‖ ≤ C) : annulusB →L[ℂ] annulusB :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ TauCeti.BoundedHolomorphicFunctions.of annulusOpen
        (fun z ↦ g z * TauCeti.BoundedHolomorphicFunctions.extend f z)
        (hg.mul (TauCeti.BoundedHolomorphicFunctions.differentiableOn_extend f))
        (C * ‖f‖)
        (fun z hz ↦ by
          rw [norm_mul]
          exact mul_le_mul (hgC z hz)
            (TauCeti.BoundedHolomorphicFunctions.norm_extend_apply_le f z) (norm_nonneg _) hC)
      map_add' := fun f₁ f₂ ↦ annulusB_ext fun z ↦ by
        simp only [Submodule.coe_add, FunLike.coe_add, Pi.add_apply,
          TauCeti.BoundedHolomorphicFunctions.of_apply, annulus_extend_add, mul_add]
      map_smul' := fun c f ↦ annulusB_ext fun z ↦ by
        simp only [Submodule.coe_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
          TauCeti.BoundedHolomorphicFunctions.of_apply, annulus_extend_smul, RingHom.id_apply]
        ring }
    C
    (fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [← Submodule.norm_coe]
      refine BoundedContinuousFunction.norm_le (by positivity) |>.mpr fun z ↦ ?_
      simp only [TauCeti.BoundedHolomorphicFunctions.of_apply, norm_mul]
      exact mul_le_mul (hgC z.1 z.2)
        (TauCeti.BoundedHolomorphicFunctions.norm_extend_apply_le f z.1) (norm_nonneg _) hC)

private lemma annulusMulBy_apply (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g annulusOpen) (C : ℝ)
    (hC : 0 ≤ C) (hgC : ∀ z ∈ annulusOpen, ‖g z‖ ≤ C) (f : annulusB) (z : annulusOpen) :
    (annulusMulBy g hg C hC hgC f : annulusOpen →ᵇ ℂ) z = g z.1 * (f : annulusOpen →ᵇ ℂ) z := by
  rw [annulusMulBy, LinearMap.mkContinuous_apply]
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [TauCeti.BoundedHolomorphicFunctions.of_apply,
    TauCeti.BoundedHolomorphicFunctions.extend_apply]

/-- Multiplication by the coordinate `z` on `annulusB`. -/
def annulusMz : annulusB →L[ℂ] annulusB :=
  annulusMulBy id differentiableOn_id 5 (by norm_num) (fun _ hz ↦ norm_le_five_of_mem_annulusSet hz)

private lemma annulusMz_apply (f : annulusB) (z : annulusOpen) :
    (annulusMz f : annulusOpen →ᵇ ℂ) z = z.1 * (f : annulusOpen →ᵇ ℂ) z :=
  annulusMulBy_apply id differentiableOn_id 5 (by norm_num)
    (fun _ hz ↦ norm_le_five_of_mem_annulusSet hz) f z

private lemma ball_sub_annulusSet (lam : ℂ) :
    Metric.ball lam (min (‖lam - 2‖ - 1) (3 - ‖lam - 2‖)) ⊆ annulusSet := by
  intro w hw
  rw [Metric.mem_ball, dist_eq_norm] at hw
  have hr1 : ‖w - lam‖ < ‖lam - 2‖ - 1 := hw.trans_le (min_le_left _ _)
  have hr2 : ‖w - lam‖ < 3 - ‖lam - 2‖ := hw.trans_le (min_le_right _ _)
  refine ⟨?_, ?_⟩
  · have htri : ‖lam - 2‖ - ‖lam - w‖ ≤ ‖(lam - 2) - (lam - w)‖ :=
      norm_sub_norm_le (lam - 2) (lam - w)
    have hEq : (lam - 2) - (lam - w) = w - 2 := by ring
    rw [hEq, norm_sub_rev lam w] at htri
    linarith
  · calc
      ‖w - 2‖ = ‖(w - lam) + (lam - 2)‖ := by ring_nf
      _ ≤ ‖w - lam‖ + ‖lam - 2‖ := norm_add_le _ _
      _ < (3 - ‖lam - 2‖) + ‖lam - 2‖ := by linarith
      _ = 3 := by ring

/-- Pointwise bound on `dslope (extend f) lam` over `ℂ` for `lam ∈ annulusSet`. -/
theorem annulusDslope_norm_bound {lam : ℂ} (hlam : lam ∈ annulusSet) (f : annulusB) {z : ℂ} :
    ‖dslope (TauCeti.BoundedHolomorphicFunctions.extend f) lam z‖ ≤
      (2 / min (‖lam - 2‖ - 1) (3 - ‖lam - 2‖)) * ‖f‖ := by
  set r : ℝ := min (‖lam - 2‖ - 1) (3 - ‖lam - 2‖)
  have hr_pos : 0 < r := lt_min (sub_pos.mpr hlam.1) (sub_pos.mpr hlam.2)
  have hball : Metric.ball lam r ⊆ annulusSet := ball_sub_annulusSet lam
  let F := TauCeti.BoundedHolomorphicFunctions.extend f
  by_cases hzB : z ∈ Metric.ball lam r
  · have hmaps : Set.MapsTo F (Metric.ball lam r) (Metric.closedBall (F lam) (2 * ‖f‖)) := by
      intro w _
      rw [Metric.mem_closedBall, dist_eq_norm]
      calc
        ‖F w - F lam‖ ≤ ‖F w‖ + ‖F lam‖ := norm_sub_le _ _
        _ ≤ ‖f‖ + ‖f‖ := add_le_add
            (TauCeti.BoundedHolomorphicFunctions.norm_extend_apply_le f w)
            (TauCeti.BoundedHolomorphicFunctions.norm_extend_apply_le f lam)
        _ = 2 * ‖f‖ := by ring
    have hds := Complex.norm_dslope_le_div_of_mapsTo_ball
      ((TauCeti.BoundedHolomorphicFunctions.differentiableOn_extend f).mono hball) hmaps hzB
    simpa only [div_eq_mul_inv, mul_assoc, mul_comm ‖f‖ r⁻¹] using hds
  · have hz_ge : r ≤ ‖z - lam‖ := by simpa [Metric.mem_ball, dist_eq_norm, not_lt] using hzB
    have hz_ne : z ≠ lam := by
      intro hEq
      rw [hEq, sub_self, norm_zero] at hz_ge
      linarith
    rw [dslope_of_ne _ hz_ne, slope_def_module, norm_smul, norm_inv]
    have hnum : ‖F z - F lam‖ ≤ 2 * ‖f‖ := calc
      ‖F z - F lam‖ ≤ ‖F z‖ + ‖F lam‖ := norm_sub_le _ _
      _ ≤ ‖f‖ + ‖f‖ := add_le_add
          (TauCeti.BoundedHolomorphicFunctions.norm_extend_apply_le f z)
          (TauCeti.BoundedHolomorphicFunctions.norm_extend_apply_le f lam)
      _ = 2 * ‖f‖ := by ring
    calc
      ‖z - lam‖⁻¹ * ‖F z - F lam‖ ≤ r⁻¹ * (2 * ‖f‖) :=
        mul_le_mul (inv_anti₀ hr_pos hz_ge) hnum (norm_nonneg _) (by positivity)
      _ = (2 / r) * ‖f‖ := by ring

/-- Difference-quotient operator `f ↦ dslope f lam` on `annulusB` for `lam ∈ annulusSet`. -/
def annulusDslope (lam : ℂ) (hlam : lam ∈ annulusSet) (f : annulusB) : annulusB :=
  TauCeti.BoundedHolomorphicFunctions.of annulusOpen
    (dslope (TauCeti.BoundedHolomorphicFunctions.extend f) lam)
    (((TauCeti.BoundedHolomorphicFunctions.differentiableOn_extend f).analyticOnNhd
      isOpen_annulusSet).dslope lam).differentiableOn
    ((2 / min (‖lam - 2‖ - 1) (3 - ‖lam - 2‖)) * ‖f‖)
    (fun _ _ ↦ annulusDslope_norm_bound hlam f)

private lemma annulusDslope_apply {lam : ℂ} (hlam : lam ∈ annulusSet) (f : annulusB)
    (z : annulusOpen) :
    (annulusDslope lam hlam f : annulusOpen →ᵇ ℂ) z =
      dslope (TauCeti.BoundedHolomorphicFunctions.extend f) lam z.1 :=
  TauCeti.BoundedHolomorphicFunctions.of_apply _ _ _ _ z

/-- The backward-shift difference-quotient operator `L f = dslope f 0` on `annulusB`. -/
def annulusL : annulusB →L[ℂ] annulusB :=
  LinearMap.mkContinuous
    { toFun := annulusDslope 0 zero_mem_annulusSet
      map_add' := fun f g ↦ annulusB_ext fun z ↦ by
        rw [Submodule.coe_add, FunLike.coe_add, Pi.add_apply, annulusDslope_apply,
          annulusDslope_apply, annulusDslope_apply]
        have hext : TauCeti.BoundedHolomorphicFunctions.extend (f + g) =
            TauCeti.BoundedHolomorphicFunctions.extend f +
              TauCeti.BoundedHolomorphicFunctions.extend g :=
          funext (annulus_extend_add f g)
        rw [hext]
        by_cases hz0 : z.1 = 0
        · rw [hz0, dslope_same, dslope_same, dslope_same]
          have hf0 :=
            (TauCeti.BoundedHolomorphicFunctions.differentiableOn_extend f).differentiableAt
              (isOpen_annulusSet.mem_nhds zero_mem_annulusSet)
          have hg0 :=
            (TauCeti.BoundedHolomorphicFunctions.differentiableOn_extend g).differentiableAt
              (isOpen_annulusSet.mem_nhds zero_mem_annulusSet)
          exact deriv_add hf0 hg0
        · simp only [dslope_of_ne _ hz0, slope_def_module, Pi.add_apply]
          ring
      map_smul' := fun c f ↦ annulusB_ext fun z ↦ by
        rw [RingHom.id_apply, Submodule.coe_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
          annulusDslope_apply, annulusDslope_apply]
        have hext : TauCeti.BoundedHolomorphicFunctions.extend (c • f) =
            c • TauCeti.BoundedHolomorphicFunctions.extend f :=
          funext (annulus_extend_smul c f)
        rw [hext]
        by_cases hz0 : z.1 = 0
        · rw [hz0, dslope_same, dslope_same]
          have hf0 :=
            (TauCeti.BoundedHolomorphicFunctions.differentiableOn_extend f).differentiableAt
              (isOpen_annulusSet.mem_nhds zero_mem_annulusSet)
          exact deriv_const_mul c hf0
        · simp only [dslope_of_ne _ hz0, slope_def_module, Pi.smul_apply, smul_eq_mul]
          ring }
    2
    (fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [← Submodule.norm_coe]
      refine BoundedContinuousFunction.norm_le (by positivity) |>.mpr fun z ↦ ?_
      rw [annulusDslope_apply]
      have hr : min (‖(0 : ℂ) - 2‖ - 1) (3 - ‖(0 : ℂ) - 2‖) = 1 := by norm_num
      have hbd := annulusDslope_norm_bound zero_mem_annulusSet f (z := z.1)
      rwa [hr, div_one] at hbd)

private lemma annulusL_apply (f : annulusB) (z : annulusOpen) :
    (annulusL f : annulusOpen →ᵇ ℂ) z =
      dslope (TauCeti.BoundedHolomorphicFunctions.extend f) 0 z.1 := by
  rw [annulusL, LinearMap.mkContinuous_apply]
  exact annulusDslope_apply zero_mem_annulusSet f z

/-- The constant function `1` in `annulusB`. -/
def annulusOne : annulusB :=
  TauCeti.BoundedHolomorphicFunctions.of annulusOpen (fun _ ↦ 1) (differentiableOn_const 1) 1
    (fun _ _ ↦ by norm_num)

private lemma annulusOne_apply (z : annulusOpen) : (annulusOne : annulusOpen →ᵇ ℂ) z = 1 :=
  TauCeti.BoundedHolomorphicFunctions.of_apply _ _ _ _ z

private lemma annulusOne_ne_zero : annulusOne ≠ 0 := by
  intro h
  have h0 := congrArg (fun f : annulusB ↦ (f : annulusOpen →ᵇ ℂ) ⟨0, zero_mem_annulusSet⟩) h
  rw [annulusOne_apply] at h0
  exact one_ne_zero h0

private lemma annulusOne_mem_ker_annulusL :
    annulusOne ∈ LinearMap.ker (annulusL : annulusB →ₗ[ℂ] annulusB) := by
  rw [LinearMap.mem_ker]
  refine annulusB_ext fun z ↦ ?_
  rw [ContinuousLinearMap.coe_coe, annulusL_apply, Submodule.coe_zero, FunLike.coe_zero,
    Pi.zero_apply]
  by_cases hz0 : z.1 = 0
  · rw [hz0, dslope_same]
    have hev : TauCeti.BoundedHolomorphicFunctions.extend annulusOne =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ 1 := by
      filter_upwards [isOpen_annulusSet.mem_nhds zero_mem_annulusSet] with w hw
      rw [TauCeti.BoundedHolomorphicFunctions.extend_apply _ ⟨w, hw⟩, annulusOne_apply]
    rw [hev.deriv_eq, deriv_const]
  · rw [dslope_of_ne _ hz0, slope_def_module,
      TauCeti.BoundedHolomorphicFunctions.extend_apply annulusOne z,
      TauCeti.BoundedHolomorphicFunctions.extend_apply annulusOne ⟨0, zero_mem_annulusSet⟩,
      annulusOne_apply, annulusOne_apply, sub_self, smul_zero]

/-- `annulusToFun` realizes `annulusB` as a Banach space of analytic functions on `annulusSet`. -/
theorem annulus_isBanachAnalyticSpace : IsBanachAnalyticSpace annulusSet annulusToFun := by
  refine ⟨?_, ?_, ?_⟩
  · intro f g hfg
    exact annulusB_ext fun z ↦ by simpa [annulusToFun] using congrFun hfg ⟨z.1, z.2⟩
  · intro f
    refine (TauCeti.BoundedHolomorphicFunctions.differentiableOn_extend f).congr fun z hz ↦ ?_
    have h1 := TauCeti.BoundedHolomorphicFunctions.extend_apply f ⟨z, hz⟩
    have h2 := Subtype.val_injective.extend_apply (annulusToFun f) (fun _ ↦ 0) ⟨z, hz⟩
    exact h2.trans h1.symm
  · intro K _ _
    refine ⟨1, zero_le_one, fun f z _ ↦ ?_⟩
    have hle := BoundedContinuousFunction.norm_coe_le_norm (f : annulusOpen →ᵇ ℂ) ⟨z.1, z.2⟩
    rw [Submodule.norm_coe] at hle
    simpa [annulusToFun] using hle

/-- `annulusMz` acts as coordinate multiplication on `annulusSet`. -/
theorem annulus_isMultiplicationOp : IsMultiplicationOp annulusSet annulusToFun annulusMz :=
  fun f z ↦ annulusMz_apply f ⟨z.1, z.2⟩

/-- `annulusL` is a bounded left inverse of `annulusMz`. -/
theorem annulusL_comp_annulusMz : annulusL ∘L annulusMz = 1 := by
  refine ContinuousLinearMap.ext fun f ↦ annulusB_ext fun z ↦ ?_
  rw [ContinuousLinearMap.comp_apply, one_apply_eq_self, annulusL_apply]
  by_cases hz0 : z.1 = 0
  · rw [hz0, dslope_same]
    have hev : TauCeti.BoundedHolomorphicFunctions.extend (annulusMz f) =ᶠ[𝓝 (0 : ℂ)]
        fun w ↦ w * TauCeti.BoundedHolomorphicFunctions.extend f w := by
      filter_upwards [isOpen_annulusSet.mem_nhds zero_mem_annulusSet] with w hw
      rw [TauCeti.BoundedHolomorphicFunctions.extend_apply _ ⟨w, hw⟩, annulusMz_apply,
        TauCeti.BoundedHolomorphicFunctions.extend_apply _ ⟨w, hw⟩]
    have hf0 := (TauCeti.BoundedHolomorphicFunctions.differentiableOn_extend f).differentiableAt
      (isOpen_annulusSet.mem_nhds zero_mem_annulusSet)
    have hmul : HasDerivAt (fun w : ℂ ↦ w * TauCeti.BoundedHolomorphicFunctions.extend f w)
        (1 * TauCeti.BoundedHolomorphicFunctions.extend f 0 + 0 * deriv
          (TauCeti.BoundedHolomorphicFunctions.extend f) 0) 0 :=
      (hasDerivAt_id 0).mul hf0.hasDerivAt
    rw [hev.deriv_eq, hmul.deriv, one_mul, zero_mul, add_zero,
      TauCeti.BoundedHolomorphicFunctions.extend_apply _ ⟨0, zero_mem_annulusSet⟩]
    congr 1
    exact Subtype.ext hz0.symm
  · rw [dslope_of_ne _ hz0, slope_def_module, sub_zero,
      TauCeti.BoundedHolomorphicFunctions.extend_apply _ z,
      TauCeti.BoundedHolomorphicFunctions.extend_apply _ ⟨0, zero_mem_annulusSet⟩,
      annulusMz_apply, annulusMz_apply, zero_mul, sub_zero, smul_eq_mul,
      inv_mul_cancel_left₀ hz0]

/-- The kernel of `annulusL` is the one-dimensional span of `annulusOne`. -/
theorem ker_annulusL :
    LinearMap.ker (annulusL : annulusB →ₗ[ℂ] annulusB) = Submodule.span ℂ {annulusOne} := by
  apply le_antisymm
  · intro f hf
    rw [LinearMap.mem_ker] at hf
    change annulusL f = 0 at hf
    have hf_eq : f = (TauCeti.BoundedHolomorphicFunctions.extend f 0) • annulusOne := by
      refine annulusB_ext fun z ↦ ?_
      rw [Submodule.coe_smul, FunLike.coe_smul, Pi.smul_apply, annulusOne_apply, smul_eq_mul,
        mul_one]
      by_cases hz0 : z.1 = 0
      · rw [← TauCeti.BoundedHolomorphicFunctions.extend_apply f z, hz0]
      · have hzero : (annulusL f : annulusOpen →ᵇ ℂ) z = 0 := by rw [hf]; rfl
        rw [annulusL_apply, dslope_of_ne _ hz0, slope_def_module, sub_zero, smul_eq_mul,
          mul_eq_zero, inv_eq_zero, or_iff_right hz0, sub_eq_zero,
          TauCeti.BoundedHolomorphicFunctions.extend_apply f z] at hzero
        exact hzero
    rw [hf_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  · rw [Submodule.span_le]
    rintro _ rfl
    exact annulusOne_mem_ker_annulusL

/-- The kernel of `annulusL` has rank `1` over `ℂ`. -/
theorem rank_ker_annulusL :
    Module.rank ℂ (LinearMap.ker (annulusL : annulusB →ₗ[ℂ] annulusB)) = 1 := by
  rw [ker_annulusL]
  exact rank_span_singleton_of_ne_zero annulusOne_ne_zero

/-- Every element of `ker annulusL` is constant, hence entire. -/
theorem annulus_isKerAnalyticNearClosure :
    IsKerAnalyticNearClosure annulusSet annulusToFun annulusL := by
  intro h hh
  rw [ker_annulusL, Submodule.mem_span_singleton] at hh
  rcases hh with ⟨c, rfl⟩
  refine ⟨Set.univ, isOpen_univ, Set.subset_univ _, fun _ ↦ c, analyticOnNhd_const, fun z ↦ ?_⟩
  change c = c * (annulusOne : annulusOpen →ᵇ ℂ) ⟨z.1, z.2⟩
  rw [annulusOne_apply, mul_one]

/-- `(annulusMz, annulusL)` satisfies `HasBezoutProperty` on `annulusSet`. -/
theorem annulus_hasBezoutProperty : HasBezoutProperty annulusSet annulusMz annulusL := by
  intro f lam hlam
  refine ⟨annulusDslope lam hlam f,
    (TauCeti.BoundedHolomorphicFunctions.extend f lam) • annulusOne,
    Submodule.smul_mem _ _ annulusOne_mem_ker_annulusL, annulusB_ext fun z ↦ ?_⟩
  simp only [Submodule.coe_add, FunLike.coe_add, Pi.add_apply, Submodule.coe_sub, FunLike.coe_sub,
    Pi.sub_apply, Submodule.coe_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    one_apply_eq_self, annulusMz_apply, annulusDslope_apply, annulusOne_apply, mul_one]
  have hds := sub_smul_dslope (TauCeti.BoundedHolomorphicFunctions.extend f) lam z.1
  rw [smul_eq_mul] at hds
  rw [← sub_mul, hds, sub_add_cancel, TauCeti.BoundedHolomorphicFunctions.extend_apply]

/-- The spectrum of `annulusMz` equals `closure annulusSet`. -/
theorem spectrum_annulusMz : spectrum ℂ annulusMz = closure annulusSet := by
  apply le_antisymm
  · intro lam hlam
    by_contra hnot
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl lam hnot
    have hdist : ∀ z ∈ annulusSet, δ ≤ ‖z - lam‖ := by
      intro z hz
      by_contra hlt
      rw [not_le, ← dist_eq_norm] at hlt
      exact hδ_ball hlt (subset_closure hz)
    have hne_all : ∀ z ∈ annulusSet, z - lam ≠ 0 := fun z hz h0 ↦ by
      have hz_ge := hdist z hz
      rw [h0, norm_zero] at hz_ge
      linarith
    have hdiff_inv : DifferentiableOn ℂ (fun z : ℂ ↦ (z - lam)⁻¹) annulusOpen :=
      (differentiableOn_id.sub_const lam).inv hne_all
    have hbd_inv : ∀ z ∈ annulusOpen, ‖(z - lam)⁻¹‖ ≤ δ⁻¹ := fun z hz ↦ by
      rw [norm_inv]
      exact inv_anti₀ hδ_pos (hdist z hz)
    let invOp := annulusMulBy (fun z : ℂ ↦ (z - lam)⁻¹) hdiff_inv δ⁻¹ (by positivity) hbd_inv
    have hmul_r : (annulusMz - lam • (1 : annulusB →L[ℂ] annulusB)) * invOp = 1 := by
      refine ContinuousLinearMap.ext fun f ↦ annulusB_ext fun z ↦ ?_
      simp only [mul_apply_eq_comp, sub_apply, smul_apply, one_apply_eq_self, Submodule.coe_sub,
        Submodule.coe_smul, smul_eq_mul, annulusMz_apply]
      dsimp only [invOp]
      rw [annulusMulBy_apply, ← sub_mul, mul_inv_cancel_left₀ (hne_all z.1 z.2)]
    have hmul_l : invOp * (annulusMz - lam • (1 : annulusB →L[ℂ] annulusB)) = 1 := by
      refine ContinuousLinearMap.ext fun f ↦ annulusB_ext fun z ↦ ?_
      rw [mul_apply_eq_comp, one_apply_eq_self]
      dsimp only [invOp]
      rw [annulusMulBy_apply]
      simp only [sub_apply, smul_apply, one_apply_eq_self, Submodule.coe_sub, Submodule.coe_smul,
        smul_eq_mul, annulusMz_apply, ← sub_mul, inv_mul_cancel_left₀ (hne_all z.1 z.2)]
    have hunit : IsUnit (algebraMap ℂ (annulusB →L[ℂ] annulusB) lam - annulusMz) := by
      have hunit' : IsUnit (annulusMz - lam • (1 : annulusB →L[ℂ] annulusB)) :=
        ⟨⟨annulusMz - lam • (1 : annulusB →L[ℂ] annulusB), invOp, hmul_r, hmul_l⟩, rfl⟩
      simpa [Algebra.algebraMap_eq_smul_one, neg_sub] using hunit'.neg
    exact (spectrum.mem_iff.mp hlam) hunit
  · refine closure_minimal ?_ (spectrum.isClosed annulusMz)
    intro lam hlam
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
    intro hunit
    obtain ⟨u, hu⟩ := hunit
    let g : annulusB := (↑u⁻¹ : annulusB →L[ℂ] annulusB) annulusOne
    have hg : (lam • (1 : annulusB →L[ℂ] annulusB) - annulusMz) g = annulusOne := by
      have h1 := DFunLike.congr_fun (Units.mul_inv u) annulusOne
      simpa [g, mul_apply_eq_comp, one_apply_eq_self, hu] using h1
    have hev := congrArg (fun x : annulusB ↦ (x : annulusOpen →ᵇ ℂ) ⟨lam, hlam⟩) hg
    simp only [sub_apply, smul_apply, one_apply_eq_self, Submodule.coe_sub, Submodule.coe_smul,
      smul_eq_mul, annulusMz_apply, annulusOne_apply, sub_self] at hev
    exact zero_ne_one hev

/-- `annulusB` equipped with `(annulusToFun, annulusMz, annulusL)` satisfies all 9 fields of
`IsSection2Space 1` on the open annulus `annulusSet`. -/
theorem annulus_isSection2Space :
    IsSection2Space 1 annulusSet annulusToFun annulusMz annulusL where
  isOpen := isOpen_annulusSet
  isConnected := isConnected_annulusSet
  isBanachAnalyticSpace := annulus_isBanachAnalyticSpace
  isMultiplicationOp := annulus_isMultiplicationOp
  left_inv := annulusL_comp_annulusMz
  rank_ker_eq := rank_ker_annulusL
  isKerAnalyticNearClosure := annulus_isKerAnalyticNearClosure
  hasBezoutProperty := annulus_hasBezoutProperty
  spectrum_eq := spectrum_annulusMz

/-- The center `2` of the annulus lies outside `spectrum ℂ annulusMz`. -/
theorem two_notMem_spectrum_annulusMz : (2 : ℂ) ∉ spectrum ℂ annulusMz := by
  rw [spectrum_annulusMz, closure_annulusSet]
  simp only [Set.mem_ofPred_eq, sub_self, norm_zero, not_and]
  intro h1
  norm_num at h1

private lemma sphere_two_two_subset_annulusSet :
    Metric.sphere (2 : ℂ) 2 ⊆ annulusSet := by
  intro z hz
  rw [Metric.mem_sphere, dist_eq_norm] at hz
  refine ⟨?_, ?_⟩ <;> linarith

private def annulusCauchyFunctional : annulusB →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∮ z in C((2 : ℂ), 2), TauCeti.BoundedHolomorphicFunctions.extend f z
      map_add' := fun f g ↦ by
        have hcont (x : annulusB) : ContinuousOn
            (TauCeti.BoundedHolomorphicFunctions.extend x) (Metric.sphere (2 : ℂ) 2) :=
          (TauCeti.BoundedHolomorphicFunctions.differentiableOn_extend x).continuousOn.mono
            sphere_two_two_subset_annulusSet
        have hcongr :
            (∮ z in C((2 : ℂ), 2), TauCeti.BoundedHolomorphicFunctions.extend (f + g) z) =
              ∮ z in C((2 : ℂ), 2),
                (TauCeti.BoundedHolomorphicFunctions.extend f z +
                  TauCeti.BoundedHolomorphicFunctions.extend g z) :=
          circleIntegral.integral_congr (by norm_num) fun z _ ↦ annulus_extend_add f g z
        rw [hcongr, circleIntegral.integral_add
          ((hcont f).circleIntegrable (by norm_num))
          ((hcont g).circleIntegrable (by norm_num))]
      map_smul' := fun c f ↦ by
        have hcongr :
            (∮ z in C((2 : ℂ), 2), TauCeti.BoundedHolomorphicFunctions.extend (c • f) z) =
              ∮ z in C((2 : ℂ), 2), c • TauCeti.BoundedHolomorphicFunctions.extend f z :=
          circleIntegral.integral_congr (by norm_num) fun z _ ↦ annulus_extend_smul c f z
        rw [hcongr, circleIntegral.integral_smul]
        rfl }
    (4 * Real.pi)
    (fun f ↦ by
      have hle := circleIntegral.norm_integral_le_of_norm_le_const (c := (2 : ℂ)) (R := 2)
        (f := TauCeti.BoundedHolomorphicFunctions.extend f) (C := ‖f‖) (by norm_num)
        (fun z _ ↦ TauCeti.BoundedHolomorphicFunctions.norm_extend_apply_le f z)
      calc
        ‖∮ z in C((2 : ℂ), 2), TauCeti.BoundedHolomorphicFunctions.extend f z‖
            ≤ 2 * Real.pi * 2 * ‖f‖ := hle
        _ = 4 * Real.pi * ‖f‖ := by ring)

private lemma annulusCauchyFunctional_polySpan_eq_zero {x : annulusB}
    (hx : x ∈ polySpan annulusMz annulusL) :
    annulusCauchyFunctional x = 0 := by
  have hle : polySpan annulusMz annulusL ≤
      LinearMap.ker (annulusCauchyFunctional : annulusB →ₗ[ℂ] ℂ) := by
    rw [polySpan_def]
    refine Submodule.topologicalClosure_minimal _ ?_ annulusCauchyFunctional.isClosed_ker
    refine iSup_le fun k ↦ ?_
    rintro _ ⟨h, hh, rfl⟩
    rw [SetLike.mem_coe, ker_annulusL, Submodule.mem_span_singleton] at hh
    rcases hh with ⟨c, rfl⟩
    rw [LinearMap.mem_ker]
    have hpow : ∀ z ∈ annulusSet,
        TauCeti.BoundedHolomorphicFunctions.extend ((annulusMz ^ k) (c • annulusOne)) z =
          c * z ^ k := by
      intro z hz
      let z₀ : annulusOpen := ⟨z, hz⟩
      rw [TauCeti.BoundedHolomorphicFunctions.extend_apply _ z₀]
      induction k with
      | zero =>
        simp only [pow_zero, one_apply_eq_self, Submodule.coe_smul, FunLike.coe_smul,
          Pi.smul_apply, annulusOne_apply, smul_eq_mul, mul_one]
      | succ k ih =>
        rw [pow_succ', mul_apply_eq_comp, annulusMz_apply, ih, pow_succ']
        ring
    have hcongr :
        (∮ z in C((2 : ℂ), 2),
          TauCeti.BoundedHolomorphicFunctions.extend ((annulusMz ^ k) (c • annulusOne)) z) =
          ∮ z in C((2 : ℂ), 2), c * z ^ k :=
      circleIntegral.integral_congr (by norm_num) fun z hz ↦
        hpow z (sphere_two_two_subset_annulusSet hz)
    change ∮ z in C((2 : ℂ), 2),
        TauCeti.BoundedHolomorphicFunctions.extend ((annulusMz ^ k) (c • annulusOne)) z = 0
    rw [hcongr]
    have hdiff : DiffContOnCl ℂ (fun z : ℂ ↦ c * z ^ k) (Metric.ball (2 : ℂ) 2) :=
      ((differentiable_const c).mul (differentiable_id.pow k)).diffContOnCl
    exact hdiff.circleIntegral_eq_zero (by norm_num)
  exact hle hx

private lemma annulusCauchyFunctional_resolvent_ne_zero :
    annulusCauchyFunctional (Ring.inverse (annulusMz - (2 : ℂ) • 1) annulusOne) ≠ 0 := by
  let g : annulusB := Ring.inverse (annulusMz - (2 : ℂ) • 1) annulusOne
  have hunit : IsUnit (annulusMz - (2 : ℂ) • (1 : annulusB →L[ℂ] annulusB)) := by
    have hnot := two_notMem_spectrum_annulusMz
    rw [spectrum.notMem_iff, Algebra.algebraMap_eq_smul_one] at hnot
    simpa [neg_sub] using hnot.neg
  have hg_eq : (annulusMz - (2 : ℂ) • (1 : annulusB →L[ℂ] annulusB)) g = annulusOne :=
    DFunLike.congr_fun (Ring.mul_inverse_cancel _ hunit) annulusOne
  have hg_val : ∀ z ∈ annulusSet,
      TauCeti.BoundedHolomorphicFunctions.extend g z = (z - 2)⁻¹ := by
    intro z hz
    have hev := congrArg (fun x : annulusB ↦ (x : annulusOpen →ᵇ ℂ) ⟨z, hz⟩) hg_eq
    simp only [sub_apply, smul_apply, one_apply_eq_self, Submodule.coe_sub, Submodule.coe_smul,
      smul_eq_mul, annulusMz_apply, annulusOne_apply] at hev
    rw [← sub_mul] at hev
    rw [TauCeti.BoundedHolomorphicFunctions.extend_apply _ ⟨z, hz⟩]
    exact eq_inv_of_mul_eq_one_right hev
  have hcongr : annulusCauchyFunctional g = ∮ z in C((2 : ℂ), 2), (z - 2)⁻¹ :=
    circleIntegral.integral_congr (by norm_num) fun z hz ↦
      hg_val z (sphere_two_two_subset_annulusSet hz)
  rw [hcongr, circleIntegral.integral_sub_inv_of_mem_ball (Metric.mem_ball_self (by norm_num))]
  simp [Real.pi_ne_zero, Complex.I_ne_zero]

/-- Concrete counterexample to literal Lemma `rpps`: even in a complete `n = 1` Section 2 space,
`(annulusMz - 2 • 1)⁻¹ annulusOne` belongs to `resolventSpan` but not to `polySpan`. -/
theorem errata_rpps_counterexample :
    polySpan annulusMz annulusL ≠ resolventSpan annulusMz annulusL := by
  let g : annulusB := Ring.inverse (annulusMz - (2 : ℂ) • 1) annulusOne
  have hg_res : g ∈ resolventSpan annulusMz annulusL :=
    ringInverse_apply_mem_resolventSpan two_notMem_spectrum_annulusMz annulusOne_mem_ker_annulusL
  intro hEq
  have hg_poly : g ∈ polySpan annulusMz annulusL := hEq.symm ▸ hg_res
  exact annulusCauchyFunctional_resolvent_ne_zero (annulusCauchyFunctional_polySpan_eq_zero hg_poly)

/-- Direct refutation of the universally quantified Section 2 claim
`polySpan Mz L = resolventSpan Mz L`. -/
theorem errata_rpps_not_forall :
    ¬ (∀ (E B : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
        [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]
        (n : ℕ) (Ω : Set ℂ) (toFun : B →ₗ[ℂ] (↥Ω → E)) (Mz L : B →L[ℂ] B),
        IsSection2Space n Ω toFun Mz L →
        polySpan Mz L = resolventSpan Mz L) := by
  intro hall
  exact errata_rpps_counterexample
    (hall ℂ annulusB 1 annulusSet annulusToFun annulusMz annulusL annulus_isSection2Space)

end RppsCounterexample

/-! ### Counterexample 3: Literal Theorem `brzeg` on `B(0, 1 / 2)` -/

section BrzegCounterexample

/-- Open disk `B(0, 1 / 2)` of radius `1 / 2` centered at `0`. -/
def halfOmega : Set ℂ :=
  Metric.ball (0 : ℂ) (1 / 2)

/-- Weighted disk-function realization `f ↦ (z ↦ (2 - z)⁻¹ * F_f(2z))` on `B(0, 1 / 2)`. -/
def halfToFun : TauCeti.HardySpace →ₗ[ℂ] (↥halfOmega → ℂ) where
  toFun f z := (2 - z.1)⁻¹ * f.diskFunction (2 * z.1)
  map_add' f g := by
    ext z
    have hz : ‖(2 : ℂ) * z.1‖ < 1 := by
      have hz0 : ‖z.1‖ < 1 / 2 := by simpa [halfOmega, Metric.mem_ball, dist_zero_right] using z.2
      rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
      linarith
    rw [Pi.add_apply, f.diskFunction_add g hz, mul_add]
  map_smul' c f := by
    ext z
    rw [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, f.diskFunction_smul c]
    ring

/-- Scaled forward shift `(1 / 2) • S` on `TauCeti.HardySpace`. -/
def halfMz : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace :=
  (1 / 2 : ℂ) • hardyForwardShift

/-- Scaled backward shift `2 • S*` on `TauCeti.HardySpace`. -/
def halfL : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace :=
  (2 : ℂ) • hardyBackwardShift

private lemma two_sub_ne_zero_of_mem_halfOmega {z : ℂ} (hz : z ∈ halfOmega) : 2 - z ≠ 0 := by
  have hz0 : ‖z‖ < 1 / 2 := by simpa [halfOmega, Metric.mem_ball, dist_zero_right] using hz
  have htri : ‖(2 : ℂ)‖ - ‖z‖ ≤ ‖(2 : ℂ) - z‖ := norm_sub_norm_le _ _
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  exact norm_pos_iff.mp (by linarith)

/-- `halfToFun` embeds `TauCeti.HardySpace` as a Banach space of analytic functions
on `halfOmega`. -/
theorem half_isBanachAnalyticSpace : IsBanachAnalyticSpace halfOmega halfToFun := by
  refine ⟨?_, ?_, ?_⟩
  · intro f g hfg
    have hsub : f - g = 0 := by
      rw [← TauCeti.HardySpace.eqOn_diskFunction_zero_iff]
      intro w hw
      have hw1 : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
      have hw' : (1 / 2 : ℂ) * w ∈ halfOmega := by
        rw [halfOmega, Metric.mem_ball, dist_zero_right, norm_mul,
          show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
        linarith
      have hev := congrFun hfg ⟨(1 / 2 : ℂ) * w, hw'⟩
      change (2 - (1 / 2 : ℂ) * w)⁻¹ * f.diskFunction (2 * ((1 / 2 : ℂ) * w)) =
        (2 - (1 / 2 : ℂ) * w)⁻¹ * g.diskFunction (2 * ((1 / 2 : ℂ) * w)) at hev
      rw [show (2 : ℂ) * ((1 / 2 : ℂ) * w) = w by ring] at hev
      have hfgw := mul_left_cancel₀ (inv_ne_zero (two_sub_ne_zero_of_mem_halfOmega hw')) hev
      rw [sub_eq_add_neg, f.diskFunction_add (-g) hw1, show (-g).diskFunction w = -g.diskFunction w
        from by simpa using g.diskFunction_smul (-1), hfgw, add_neg_cancel, Pi.zero_apply]
    exact sub_eq_zero.mp hsub
  · intro f
    have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ (2 - z)⁻¹ * f.diskFunction (2 * z)) halfOmega := by
      refine DifferentiableOn.mul ?_ ?_
      · exact (differentiableOn_const 2 |>.sub differentiableOn_id).inv
          (fun z hz ↦ two_sub_ne_zero_of_mem_halfOmega hz)
      · exact f.differentiableOn_diskFunction.comp (differentiableOn_id.const_mul 2)
          fun z hz ↦ by
            have hz0 : ‖z‖ < 1 / 2 := by
              simpa [halfOmega, Metric.mem_ball, dist_zero_right] using hz
            rw [Metric.mem_ball, dist_zero_right, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
            linarith
    refine hdiff.congr fun z hz ↦ ?_
    exact Subtype.coe_injective.extend_apply (halfToFun f) (fun _ ↦ 0) ⟨z, hz⟩
  · intro K hK_sub hK_comp
    rcases K.eq_empty_or_nonempty with rfl | hK_ne
    · exact ⟨0, le_rfl, fun _ _ hz ↦ False.elim (Set.notMem_empty _ hz)⟩
    · obtain ⟨z₀, hz₀_K, hz₀_max⟩ := hK_comp.exists_isMaxOn hK_ne continuous_norm.continuousOn
      have hz₀_norm : ‖z₀‖ < 1 / 2 := by
        simpa [halfOmega, Metric.mem_ball, dist_zero_right] using hK_sub hz₀_K
      have hr_lt : (2 * ‖z₀‖) ^ 2 < 1 := by nlinarith [norm_nonneg z₀]
      have hsqrt_pos : 0 < √(1 - (2 * ‖z₀‖) ^ 2) := Real.sqrt_pos.mpr (sub_pos.mpr hr_lt)
      refine ⟨(2 / 3) * (√(1 - (2 * ‖z₀‖) ^ 2))⁻¹, by positivity, fun f z hzK ↦ ?_⟩
      change ‖(2 - z.1)⁻¹ * f.diskFunction (2 * z.1)‖ ≤ _
      have hz_norm : ‖z.1‖ ≤ ‖z₀‖ := hz₀_max hzK
      have hinv_le : ‖(2 - z.1)⁻¹‖ ≤ 2 / 3 := by
        have htri : ‖(2 : ℂ)‖ - ‖z.1‖ ≤ ‖(2 : ℂ) - z.1‖ := norm_sub_norm_le _ _
        have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
        rw [norm_inv]
        calc
          ‖(2 : ℂ) - z.1‖⁻¹ ≤ (3 / 2)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
          _ = 2 / 3 := by norm_num
      have h2z_lt : ‖(2 : ℂ) * z.1‖ < 1 := by
        rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
        linarith
      have h2z_le : ‖(2 : ℂ) * z.1‖ ≤ 2 * ‖z₀‖ := by
        rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
        linarith
      have hdisk_le : ‖f.diskFunction (2 * z.1)‖ ≤ (√(1 - (2 * ‖z₀‖) ^ 2))⁻¹ * ‖f‖ := by
        have h1 := f.norm_diskFunction_le h2z_lt
        have hsq : √(1 - (2 * ‖z₀‖) ^ 2) ≤ √(1 - ‖(2 : ℂ) * z.1‖ ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith [norm_nonneg ((2 : ℂ) * z.1)])
        rw [div_eq_mul_inv] at h1
        calc
          ‖f.diskFunction (2 * z.1)‖ ≤ ‖f‖ * (√(1 - ‖(2 : ℂ) * z.1‖ ^ 2))⁻¹ := h1
          _ ≤ ‖f‖ * (√(1 - (2 * ‖z₀‖) ^ 2))⁻¹ :=
            mul_le_mul_of_nonneg_left (inv_anti₀ hsqrt_pos hsq) (norm_nonneg f)
          _ = (√(1 - (2 * ‖z₀‖) ^ 2))⁻¹ * ‖f‖ := mul_comm _ _
      rw [norm_mul]
      calc
        ‖(2 - z.1)⁻¹‖ * ‖f.diskFunction (2 * z.1)‖
            ≤ (2 / 3) * ((√(1 - (2 * ‖z₀‖) ^ 2))⁻¹ * ‖f‖) :=
              mul_le_mul hinv_le hdisk_le (norm_nonneg _) (by positivity)
        _ = (2 / 3) * (√(1 - (2 * ‖z₀‖) ^ 2))⁻¹ * ‖f‖ := by ring

/-- `halfMz` acts as coordinate multiplication on `halfOmega`. -/
theorem half_isMultiplicationOp : IsMultiplicationOp halfOmega halfToFun halfMz := by
  intro f z
  have hz : ‖(2 : ℂ) * z.1‖ < 1 := by
    have hz0 : ‖z.1‖ < 1 / 2 := by simpa [halfOmega, Metric.mem_ball, dist_zero_right] using z.2
    rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    linarith
  change (2 - z.1)⁻¹ * ((1 / 2 : ℂ) • hardyForwardShift f).diskFunction (2 * z.1) =
    z.1 * ((2 - z.1)⁻¹ * f.diskFunction (2 * z.1))
  rw [TauCeti.HardySpace.diskFunction_smul, diskFunction_hardyForwardShift f hz]
  ring

/-- `halfL` is a bounded left inverse of `halfMz`. -/
theorem halfL_comp_halfMz : halfL ∘L halfMz = 1 := by
  ext f
  have h : (hardyBackwardShift ∘L hardyForwardShift) f = f :=
    DFunLike.congr_fun hardy_left_inv f
  rw [ContinuousLinearMap.comp_apply] at h
  simp only [halfL, halfMz, ContinuousLinearMap.comp_apply, smul_apply, one_apply_eq_self]
  rw [map_smul, h, smul_smul]
  norm_num

/-- The kernel of `halfL` has rank `1` over `ℂ`. -/
theorem rank_ker_halfL :
    Module.rank ℂ
        (LinearMap.ker (halfL : TauCeti.HardySpace →ₗ[ℂ] TauCeti.HardySpace)) = 1 :=
  rank_ker_smul_hardyBackwardShift (by norm_num)

/-- Every element of `ker halfL` is a scalar multiple of `hardyBasis 0`, whose realization
`z ↦ c * (2 - z)⁻¹` is analytic on `ball 0 2 ⊇ closedBall 0 (1 / 2)`. -/
theorem half_isKerAnalyticNearClosure :
    IsKerAnalyticNearClosure halfOmega halfToFun halfL := by
  intro h hh
  rw [halfL, ker_smul_hardyBackwardShift (by norm_num), Submodule.mem_span_singleton] at hh
  rcases hh with ⟨c, rfl⟩
  refine ⟨Metric.ball (0 : ℂ) 2, Metric.isOpen_ball, ?_, fun z ↦ c * (2 - z)⁻¹, ?_, fun z ↦ ?_⟩
  · rw [halfOmega, closure_ball (0 : ℂ) (by norm_num)]
    exact Metric.closedBall_subset_ball (by norm_num)
  · refine DifferentiableOn.analyticOnNhd ?_ Metric.isOpen_ball
    refine (differentiableOn_const c).mul ((differentiableOn_const 2 |>.sub differentiableOn_id).inv
      fun z hz ↦ ?_)
    have hz2 : ‖z‖ < 2 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have htri : ‖(2 : ℂ)‖ - ‖z‖ ≤ ‖(2 : ℂ) - z‖ := norm_sub_norm_le _ _
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    exact norm_pos_iff.mp (by linarith)
  · change c * (2 - z.1)⁻¹ =
      (2 - z.1)⁻¹ * (c • TauCeti.hardyBasis 0).diskFunction (2 * z.1)
    rw [TauCeti.HardySpace.diskFunction_smul, TauCeti.HardySpace.diskFunction_hardyBasis, pow_zero,
      mul_one, mul_comm]

/-- `(halfMz, halfL)` satisfies `HasBezoutProperty` on `halfOmega` since `‖λ • halfL‖ < 1`. -/
theorem half_hasBezoutProperty : HasBezoutProperty halfOmega halfMz halfL := by
  intro f lam hlam
  have hlam0 : ‖lam‖ < 1 / 2 := by simpa [halfOmega, Metric.mem_ball, dist_zero_right] using hlam
  have hL_norm : ‖halfL‖ ≤ 2 := by
    rw [halfL, norm_smul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    linarith [norm_hardyBackwardShift_le]
  have hnorm_lt : ‖lam • halfL‖ < 1 := by
    rw [norm_smul]
    calc
      ‖lam‖ * ‖halfL‖ ≤ ‖lam‖ * 2 := by gcongr
      _ < (1 / 2) * 2 := by gcongr
      _ = 1 := by norm_num
  exact bezout_at_of_isUnit_one_sub_smul halfL_comp_halfMz
    (Units.oneSub (lam • halfL) hnorm_lt).isUnit f

/-- The spectrum of `halfMz` equals `Metric.closedBall 0 (1 / 2)`. -/
theorem spectrum_halfMz : spectrum ℂ halfMz = Metric.closedBall (0 : ℂ) (1 / 2) := by
  apply le_antisymm
  · intro lam hlam
    by_contra hnot
    have hlam_gt : 1 / 2 < ‖lam‖ := by
      simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hnot
    have hlam0 : lam ≠ 0 := norm_pos_iff.mp (by linarith)
    have hMz_norm : ‖halfMz‖ ≤ 1 / 2 := by
      rw [halfMz, norm_smul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
      linarith [norm_hardyForwardShift_le]
    have hnorm_lt : ‖lam⁻¹ • halfMz‖ < 1 := by
      rw [norm_smul, norm_inv]
      calc
        ‖lam‖⁻¹ * ‖halfMz‖ ≤ ‖lam‖⁻¹ * (1 / 2) := by gcongr
        _ < ‖lam‖⁻¹ * ‖lam‖ := by gcongr
        _ = 1 := inv_mul_cancel₀ (norm_ne_zero_iff.mpr hlam0)
    let u := Units.oneSub (lam⁻¹ • halfMz) hnorm_lt
    have hunit :
        IsUnit (algebraMap ℂ (TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) lam - halfMz) := by
      let w : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace :=
        lam • (u : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace)
      let wInv : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace :=
        lam⁻¹ • (↑u⁻¹ : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace)
      have hw_eq : algebraMap ℂ (TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) lam - halfMz = w := by
        rw [Algebra.algebraMap_eq_smul_one]
        change lam • 1 - halfMz = lam • (1 - lam⁻¹ • halfMz)
        rw [smul_sub, smul_smul, mul_inv_cancel₀ hlam0, one_smul]
      have hrl : w * wInv = 1 := by
        change (lam • (u : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace)) ∘L
            (lam⁻¹ • (↑u⁻¹ : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace)) = 1
        rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, smul_smul,
          inv_mul_cancel₀ hlam0, one_smul]
        exact Units.mul_inv u
      have hlr : wInv * w = 1 := by
        change (lam⁻¹ • (↑u⁻¹ : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace)) ∘L
            (lam • (u : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace)) = 1
        rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, smul_smul,
          mul_inv_cancel₀ hlam0, one_smul]
        exact Units.inv_mul u
      rw [hw_eq]
      exact ⟨⟨w, wInv, hrl, hlr⟩, rfl⟩
    exact (spectrum.mem_iff.mp hlam) hunit
  · rw [← closure_ball (0 : ℂ) (by norm_num)]
    refine closure_minimal ?_ (spectrum.isClosed halfMz)
    intro lam hlam
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
    intro hunit
    obtain ⟨u, hu⟩ := hunit
    let g : TauCeti.HardySpace :=
      (↑u⁻¹ : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) (TauCeti.hardyBasis 0)
    have hg : (lam • (1 : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) - halfMz) g =
        TauCeti.hardyBasis 0 := by
      have h1 := DFunLike.congr_fun (Units.mul_inv u) (TauCeti.hardyBasis 0)
      simpa [g, mul_apply_eq_comp, one_apply_eq_self, hu] using h1
    have hev := congrFun (congrArg halfToFun hg) ⟨lam, hlam⟩
    rw [sub_apply, smul_apply, one_apply_eq_self, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply,
      half_isMultiplicationOp g ⟨lam, hlam⟩, sub_self] at hev
    change 0 = (2 - lam)⁻¹ * (TauCeti.hardyBasis 0).diskFunction (2 * lam) at hev
    rw [TauCeti.HardySpace.diskFunction_hardyBasis, pow_zero, mul_one] at hev
    exact inv_ne_zero (two_sub_ne_zero_of_mem_halfOmega hlam) hev.symm

/-- `TauCeti.HardySpace` equipped with `(halfToFun, halfMz, halfL)` satisfies all 9 fields of
`IsSection2Space 1` on `Metric.ball (0 : ℂ) (1 / 2)`. -/
theorem half_isSection2Space :
    IsSection2Space 1 (Metric.ball (0 : ℂ) (1 / 2)) halfToFun halfMz halfL where
  isOpen := Metric.isOpen_ball
  isConnected := (convex_ball (0 : ℂ) (1 / 2)).isConnected (Metric.nonempty_ball.mpr (by norm_num))
  isBanachAnalyticSpace := half_isBanachAnalyticSpace
  isMultiplicationOp := half_isMultiplicationOp
  left_inv := halfL_comp_halfMz
  rank_ker_eq := rank_ker_halfL
  isKerAnalyticNearClosure := half_isKerAnalyticNearClosure
  hasBezoutProperty := half_hasBezoutProperty
  spectrum_eq := by rw [spectrum_halfMz, closure_ball (0 : ℂ) (by norm_num)]

/-- The closed `1`-dimensional subspace `ℂ ∙ e₀` of `TauCeti.HardySpace`. -/
def halfInvariantSubmodule : Submodule ℂ TauCeti.HardySpace :=
  Submodule.span ℂ {TauCeti.hardyBasis 0}

/-- `halfInvariantSubmodule` is closed in `TauCeti.HardySpace`. -/
theorem isClosed_halfInvariantSubmodule :
    IsClosed (halfInvariantSubmodule : Set TauCeti.HardySpace) := by
  have _ : FiniteDimensional ℂ halfInvariantSubmodule :=
    Module.Finite.span_of_finite ℂ (Set.finite_singleton _)
  exact halfInvariantSubmodule.isClosed_of_finiteDimensional

/-- `halfInvariantSubmodule` is `halfL`-invariant (in fact `halfL` vanishes on it). -/
theorem halfL_mapsTo_halfInvariantSubmodule :
    ∀ f ∈ halfInvariantSubmodule, halfL f ∈ halfInvariantSubmodule := by
  intro f hf
  rw [halfInvariantSubmodule, Submodule.mem_span_singleton] at hf
  rcases hf with ⟨c, rfl⟩
  have hzero : halfL (c • TauCeti.hardyBasis 0) = 0 := by
    rw [halfL, smul_apply, map_smul, hardyBackwardShift_hardyBasis_zero, smul_zero, smul_zero]
  rw [hzero]
  exact Submodule.zero_mem _

/-- `restrictInvariant halfL halfInvariantSubmodule ...` is the zero operator. -/
theorem restrictInvariant_halfL_eq_zero :
    restrictInvariant halfL halfInvariantSubmodule halfL_mapsTo_halfInvariantSubmodule = 0 := by
  refine ContinuousLinearMap.ext fun ⟨f, hf⟩ ↦ Subtype.ext ?_
  change halfL f = 0
  rw [halfInvariantSubmodule, Submodule.mem_span_singleton] at hf
  rcases hf with ⟨c, rfl⟩
  rw [halfL, smul_apply, map_smul, hardyBackwardShift_hardyBasis_zero, smul_zero, smul_zero]

/-- The spectrum of `restrictInvariant halfL halfInvariantSubmodule ...` is `{0}`. -/
theorem spectrum_restrictInvariant_halfL :
    spectrum ℂ
        (restrictInvariant halfL halfInvariantSubmodule halfL_mapsTo_halfInvariantSubmodule) =
      {0} := by
  rw [restrictInvariant_halfL_eq_zero]
  ext μ
  simp only [Set.mem_singleton_iff]
  constructor
  · intro hμ
    by_contra hne
    have hunit : IsUnit
        (algebraMap ℂ (halfInvariantSubmodule →L[ℂ] halfInvariantSubmodule) μ - 0) := by
      rw [sub_zero, Algebra.algebraMap_eq_smul_one]
      let w : halfInvariantSubmodule →L[ℂ] halfInvariantSubmodule := μ • 1
      let wInv : halfInvariantSubmodule →L[ℂ] halfInvariantSubmodule := μ⁻¹ • 1
      have hrl : w * wInv = 1 := by
        ext x
        simp [w, wInv, mul_apply_eq_comp, smul_smul, hne]
      have hlr : wInv * w = 1 := by
        ext x
        simp [w, wInv, mul_apply_eq_comp, smul_smul, hne]
      exact ⟨⟨w, wInv, hrl, hlr⟩, rfl⟩
    exact (spectrum.mem_iff.mp hμ) hunit
  · rintro rfl
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, zero_smul, sub_self]
    intro ⟨u, hu⟩
    let e₀ : halfInvariantSubmodule :=
      ⟨TauCeti.hardyBasis 0, Submodule.subset_span (Set.mem_singleton _)⟩
    have h1 := DFunLike.congr_fun (Units.mul_inv u) e₀
    rw [mul_apply_eq_comp, one_apply_eq_self] at h1
    have hu0 : (u : halfInvariantSubmodule →L[ℂ] halfInvariantSubmodule) = 0 := hu
    rw [hu0, zero_apply] at h1
    exact TauCeti.hardyBasis.orthonormal.ne_zero 0 (congrArg Subtype.val h1).symm

/-- The repaired norm-convergence condition holds trivially on `halfInvariantSubmodule` at every
point of `frontier (spectrum ℂ halfMz)` because the restricted resolvent is identically `1`. -/
theorem halfInvariantSubmodule_hconv :
    ∀ ξ ∈ frontier (spectrum ℂ halfMz), ξ ≠ 0 →
      ∀ (f : TauCeti.HardySpace) (hf : f ∈ halfInvariantSubmodule),
        (∃ V : Set ℂ, IsOpen V ∧ ξ ∈ V ∧ ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F V ∧
          ∀ z : ↥(Metric.ball (0 : ℂ) (1 / 2)), z.1 ∈ V → F z.1 = halfToFun f z) →
        ∃ (u : ℕ → ℂ) (hlim : TauCeti.HardySpace),
          (∀ k, u k ∈ Metric.ball (0 : ℂ) (1 / 2)) ∧ Tendsto u atTop (𝓝 ξ) ∧
            Tendsto
              (fun k ↦ (leftInvResolvent
                (restrictInvariant halfL halfInvariantSubmodule halfL_mapsTo_halfInvariantSubmodule)
                (u k) ⟨f, hf⟩ : TauCeti.HardySpace))
              atTop (𝓝 hlim) := by
  intro ξ hξ _ f hf _
  have hξ_cl : ξ ∈ closure (Metric.ball (0 : ℂ) (1 / 2)) := by
    rw [closure_ball (0 : ℂ) (by norm_num), ← spectrum_halfMz,
      ← (spectrum.isClosed halfMz).closure_eq]
    exact frontier_subset_closure hξ
  obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp hξ_cl
  refine ⟨u, f, hu_mem, hu_lim, ?_⟩
  have hconst : ∀ k, (leftInvResolvent
      (restrictInvariant halfL halfInvariantSubmodule halfL_mapsTo_halfInvariantSubmodule)
      (u k) ⟨f, hf⟩ : TauCeti.HardySpace) = f := fun k ↦ by
    rw [leftInvResolvent_def, restrictInvariant_halfL_eq_zero, smul_zero, sub_zero,
      Ring.inverse_one, one_apply_eq_self]
  simpa only [hconst] using tendsto_const_nhds

/-- Furthermore, `halfToFun (hardyBasis 0)` admits no analytic continuation across any connected
open domain containing `B(0, 1/2)` and `2`, since `(2 - z) * (2 - z)⁻¹ - 1` vanishes on `B(0, 1/2)`
and cannot vanish at `2`. -/
theorem not_exists_connected_analyticOnNhd_hardyBasis_zero_at_two :
    ¬ ∃ W : Set ℂ, IsOpen W ∧ IsConnected W ∧ Metric.ball (0 : ℂ) (1 / 2) ⊆ W ∧ (2 : ℂ) ∈ W ∧
      ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F W ∧
        ∀ z : ↥(Metric.ball (0 : ℂ) (1 / 2)), F z.1 = halfToFun (TauCeti.hardyBasis 0) z := by
  rintro ⟨W, _, hWc, hΩW, h2W, F, hF_an, hF_eq⟩
  let G : ℂ → ℂ := fun z ↦ (2 - z) * F z - 1
  have hG_an : AnalyticOnNhd ℂ G W :=
    ((analyticOnNhd_const.sub analyticOnNhd_id).mul hF_an).sub analyticOnNhd_const
  have hG_ev : G =ᶠ[𝓝 (0 : ℂ)] 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with z hz
    have hFz : F z = (2 - z)⁻¹ := by
      have h1 := hF_eq ⟨z, hz⟩
      change F z = (2 - z)⁻¹ * (TauCeti.hardyBasis 0).diskFunction (2 * z) at h1
      rwa [TauCeti.HardySpace.diskFunction_hardyBasis, pow_zero, mul_one] at h1
    change (2 - z) * F z - 1 = 0
    rw [hFz, mul_inv_cancel₀ (two_sub_ne_zero_of_mem_halfOmega hz), sub_self]
  have hG2 := hG_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero hWc.isPreconnected
    (hΩW (Metric.mem_ball_self (by norm_num))) hG_ev h2W
  change (2 - (2 : ℂ)) * F 2 - 1 = 0 at hG2
  norm_num at hG2

/-- Concrete counterexample to literal Theorem `brzeg`: `(1 / 2 : ℂ)` belongs to the literal
right-hand side `frontier (spectrum ℂ halfMz) \ {1 / ξ ∈ spectrum ℂ halfMz | ...}`, whereas
`spectrum ℂ (halfL|_{ℂ ∙ e₀}) ∩ frontier (spectrum ℂ halfMz) = {0} ∩ sphere 0 (1 / 2) = ∅`. -/
theorem errata_brzeg_counterexample :
    (1 / 2 : ℂ) ∈ frontier (spectrum ℂ halfMz) ∧
      spectrum ℂ
          (restrictInvariant halfL halfInvariantSubmodule halfL_mapsTo_halfInvariantSubmodule) ∩
          frontier (spectrum ℂ halfMz) = ∅ ∧
      (1 / 2 : ℂ) ∈
        frontier (spectrum ℂ halfMz) \
          ((fun ξ : ℂ ↦ ξ⁻¹) ''
            {ξ ∈ spectrum ℂ halfMz | ∀ f ∈ halfInvariantSubmodule,
              ∃ V : Set ℂ, IsOpen V ∧ ξ ∈ V ∧ ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F V ∧
                ∀ z : ↥(Metric.ball (0 : ℂ) (1 / 2)), z.1 ∈ V → F z.1 = halfToFun f z}) ∧
      spectrum ℂ
          (restrictInvariant halfL halfInvariantSubmodule halfL_mapsTo_halfInvariantSubmodule) ∩
          frontier (spectrum ℂ halfMz) ≠
        frontier (spectrum ℂ halfMz) \
          ((fun ξ : ℂ ↦ ξ⁻¹) ''
            {ξ ∈ spectrum ℂ halfMz | ∀ f ∈ halfInvariantSubmodule,
              ∃ V : Set ℂ, IsOpen V ∧ ξ ∈ V ∧ ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F V ∧
                ∀ z : ↥(Metric.ball (0 : ℂ) (1 / 2)), z.1 ∈ V → F z.1 = halfToFun f z}) := by
  have hfr_eq : frontier (spectrum ℂ halfMz) = Metric.sphere (0 : ℂ) (1 / 2) := by
    rw [spectrum_halfMz, frontier_closedBall (0 : ℂ) (by norm_num)]
  have hmem_fr : (1 / 2 : ℂ) ∈ frontier (spectrum ℂ halfMz) := by
    rw [hfr_eq, Metric.mem_sphere, dist_zero_right]
    norm_num
  have hinter_empty :
      spectrum ℂ
          (restrictInvariant halfL halfInvariantSubmodule halfL_mapsTo_halfInvariantSubmodule) ∩
          frontier (spectrum ℂ halfMz) = ∅ := by
    rw [spectrum_restrictInvariant_halfL, hfr_eq]
    ext w
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Metric.mem_sphere, dist_zero_right,
      Set.mem_empty_iff_false, iff_false, not_and]
    rintro rfl
    norm_num
  have hmem_rhs :
      (1 / 2 : ℂ) ∈
        frontier (spectrum ℂ halfMz) \
          ((fun ξ : ℂ ↦ ξ⁻¹) ''
            {ξ ∈ spectrum ℂ halfMz | ∀ f ∈ halfInvariantSubmodule,
              ∃ V : Set ℂ, IsOpen V ∧ ξ ∈ V ∧ ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F V ∧
                ∀ z : ↥(Metric.ball (0 : ℂ) (1 / 2)), z.1 ∈ V → F z.1 = halfToFun f z}) := by
    refine ⟨hmem_fr, ?_⟩
    rintro ⟨ξ, ⟨hξ_spec, _⟩, hξ_inv⟩
    have hξ_two : ξ = 2 := by
      have := congrArg Inv.inv hξ_inv
      simpa using this
    rw [hξ_two, spectrum_halfMz, Metric.mem_closedBall, dist_zero_right] at hξ_spec
    norm_num at hξ_spec
  refine ⟨hmem_fr, hinter_empty, hmem_rhs, fun hEq ↦ ?_⟩
  have h12_lhs :
      (1 / 2 : ℂ) ∈
        spectrum ℂ
          (restrictInvariant halfL halfInvariantSubmodule halfL_mapsTo_halfInvariantSubmodule) ∩
          frontier (spectrum ℂ halfMz) :=
    hEq.symm ▸ hmem_rhs
  rw [hinter_empty] at h12_lhs
  exact Set.notMem_empty _ h12_lhs

end BrzegCounterexample

end Papers.arxiv_2505_05649

end
