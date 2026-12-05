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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2505_05649.AnalyticContinuation
public import Papers.arxiv_2505_05649.Defs
public import Papers.arxiv_2505_05649.SpectralAndCowenDouglas
public import TauCeti.Analysis.Fourier.Hardy.DiskFunction
public import TauCeti.Analysis.Fourier.Hardy.ReproducingKernel
public import TauCeti.Analysis.Fourier.Hardy.Toeplitz

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Analysis.Fourier.Hardy.Index

/-!
# Hardy-Space Witnesses for Section 2, Cowen--Douglas Class, and Boundary Spectra

Concrete intended-domain witnesses in `TauCeti.HardySpace` (`n = 1`) and
`PiLp 2 (fun _ : Fin 2 ↦ TauCeti.HardySpace)` (`n = 2`) for the Section 2 analytic function space
axioms, the Cowen--Douglas classification theorem, the three-way spectral characterization `dopel`,
and the boundary analytic-continuation spectral theorem, formalized under standard Lean axioms.

## Main declarations

* `hardyForwardShift`, `hardyBackwardShift`, `hardyToFun`: the unilateral forward shift, backward
  shift, and holomorphic disk-function realization on `TauCeti.HardySpace` over `ball 0 1`.
* `hardy_spectrum_forwardShift`, `hardy_isSection2Space`, `hardy_sot_tendsto_zero`,
  `hardy_isCowenDouglas`: full verification of `spectrum ℂ Mz = closedBall 0 1`,
  `IsSection2Space 1 (ball 0 1)`, strong operator convergence `Mz^k ∘L L^k → 0`, and
  `IsCowenDouglas 1 (ball 0 1 \ {0})`.
* `hardySub2`: the 2-dimensional `L`-invariant subspace `span {e₀, e₁}`, instantiating
  `IsSection2Space.dopel` and `spectrum_inter_frontier_eq_of_inv_frontier`, plus `⊤`
  reproducing-kernel eigenvector matching in `IsSection2Space.dopel`.
* `HardySpace2`, `hardy2ForwardShift`, `hardy2BackwardShift`, `hardy2ToFun`,
  `hardy2_isSection2Space`, `hardy2_sot_tendsto_zero`, `hardy2_isCowenDouglas`: genuine `n = 2`
  vector-valued Hardy-space witness over `EuclideanSpace ℂ (Fin 2)`.
* `hardy2Sub3`: a 3-dimensional `L₂`-invariant subspace jointly instantiating
  `IsSection2Space.dopel` and `inv_notMem_spectrum_iff_forall_analytic_at_frontier`.

## Source correspondence

Provides concrete Hardy-space models satisfying the Section 2 hypotheses, Theorem `iscd`,
Theorem `dopel`, and the boundary spectral characterization of Paweł Pietrzycki,
"Cowen-Douglas operators and analytic continuation", `arXiv:2505.05649`.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2505_05649

/-! ### Common algebraic and geometric helpers -/

section Helpers

private lemma inv_image_compl_closedBall :
    {lam⁻¹ | lam ∉ Metric.closedBall (0 : ℂ) 1} = Metric.ball (0 : ℂ) 1 \ {0} := by
  ext μ
  simp only [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right, not_le,
    Set.mem_sdiff, Metric.mem_ball, mem_singleton_iff]
  constructor
  · rintro ⟨lam, hlam, rfl⟩
    have hlam_pos : 0 < ‖lam‖ := zero_lt_one.trans hlam
    refine ⟨?_, inv_ne_zero (norm_pos_iff.mp hlam_pos)⟩
    rw [norm_inv]
    exact inv_lt_one_of_one_lt₀ hlam
  · rintro ⟨hμ_lt, hμ0⟩
    refine ⟨μ⁻¹, ?_, inv_inv μ⟩
    rw [norm_inv]
    exact (one_lt_inv₀ (norm_pos_iff.mpr hμ0)).mpr hμ_lt

private lemma frontier_closedBall_zero_one :
    frontier (Metric.closedBall (0 : ℂ) 1) = Metric.sphere (0 : ℂ) 1 :=
  frontier_closedBall (0 : ℂ) one_ne_zero

private lemma inv_mem_sphere_of_mem_sphere {ξ : ℂ} (hξ : ξ ∈ Metric.sphere (0 : ℂ) 1) :
    ξ ≠ 0 ∧ ξ⁻¹ ∈ Metric.sphere (0 : ℂ) 1 := by
  rw [Metric.mem_sphere, dist_zero_right] at hξ ⊢
  have hξ0 : ξ ≠ 0 := by
    intro rfl
    simp at hξ
  exact ⟨hξ0, by rw [norm_inv, hξ, inv_one]⟩

private lemma leftInvResolvent_of_sq_eq_zero {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {T : X →L[ℂ] X} (hT : T ^ 2 = 0) (μ : ℂ) :
    leftInvResolvent T μ = 1 + μ • T := by
  have hsq : (μ • T) * (μ • T) = 0 := by
    rw [smul_mul_smul_comm, ← sq T, hT, smul_zero]
  have hmul_r : (1 - μ • T) * (1 + μ • T) = 1 := by
    have h1 : (1 - μ • T) * (1 + μ • T) = 1 - (μ • T) * (μ • T) := by
      simp only [sub_mul, mul_add, one_mul, mul_one]
      abel_nf
    rw [h1, hsq, sub_zero]
  have hmul_l : (1 + μ • T) * (1 - μ • T) = 1 := by
    have h1 : (1 + μ • T) * (1 - μ • T) = 1 - (μ • T) * (μ • T) := by
      simp only [add_mul, mul_sub, one_mul, mul_one]
      abel_nf
    rw [h1, hsq, sub_zero]
  let u : (X →L[ℂ] X)ˣ := ⟨1 - μ • T, 1 + μ • T, hmul_r, hmul_l⟩
  rw [leftInvResolvent_def]
  change Ring.inverse (u : X →L[ℂ] X) = (↑u⁻¹ : X →L[ℂ] X)
  exact Ring.inverse_unit u

private lemma tendsto_radial_seq_to_sphere {ξ : ℂ} (hξ : ξ ∈ Metric.sphere (0 : ℂ) 1) :
    let u : ℕ → ℂ := fun k ↦ (((k + 1 : ℝ) / (k + 2 : ℝ) : ℝ) : ℂ) * ξ
    (∀ k : ℕ, u k ∈ Metric.ball (0 : ℂ) 1) ∧ Tendsto u atTop (𝓝 ξ) := by
  intro u
  have hξ_norm : ‖ξ‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hξ
  constructor
  · intro k
    rw [Metric.mem_ball, dist_zero_right]
    dsimp [u]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hξ_norm, mul_one]
    have hpos : (0 : ℝ) < (k + 1 : ℝ) / (k + 2 : ℝ) := by positivity
    rw [abs_of_pos hpos, div_lt_one (by positivity)]
    linarith
  · have hratio : Tendsto (fun k : ℕ ↦ ((k + 1 : ℝ) / (k + 2 : ℝ) : ℝ)) atTop (𝓝 1) := by
      have hsub : ∀ k : ℕ, (k + 1 : ℝ) / (k + 2 : ℝ) = 1 - ((k + 2 : ℝ)⁻¹) := fun k ↦ by
        have hk : (k + 2 : ℝ) ≠ 0 := by positivity
        field_simp
        ring
      simp_rw [hsub]
      have hinv : Tendsto (fun k : ℕ ↦ (k + 2 : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
    have hratioC :
        Tendsto (fun k : ℕ ↦ (((k + 1 : ℝ) / (k + 2 : ℝ) : ℝ) : ℂ)) atTop (𝓝 (1 : ℂ)) :=
      (Complex.continuous_ofReal.continuousAt.tendsto).comp hratio
    simpa [u, one_mul] using hratioC.mul (tendsto_const_nhds (x := ξ))

end Helpers

/-! ### Part 1: `n = 1` Hardy space witness -/

section Hardy1

/-- The unilateral forward shift `S = T_{e_1}` on `TauCeti.HardySpace`. -/
def hardyForwardShift : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace :=
  TauCeti.toeplitz (fourierLp (T := 1) ∞ 1)

/-- Definitional unfolding of `hardyForwardShift`. -/
theorem hardyForwardShift_def :
    hardyForwardShift = TauCeti.toeplitz (fourierLp (T := 1) ∞ 1) :=
  rfl

/-- The unilateral backward shift `S^*` on `TauCeti.HardySpace`. -/
def hardyBackwardShift : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace :=
  ContinuousLinearMap.adjoint hardyForwardShift

/-- Definitional unfolding of `hardyBackwardShift`. -/
theorem hardyBackwardShift_def :
    hardyBackwardShift = ContinuousLinearMap.adjoint hardyForwardShift :=
  rfl

/-- The backward shift coincides with the Toeplitz operator `T_{e_{-1}}`. -/
theorem hardyBackwardShift_eq_toeplitz :
    hardyBackwardShift = TauCeti.toeplitz (fourierLp (T := 1) ∞ (-1)) := by
  rw [hardyBackwardShift_def, hardyForwardShift_def, TauCeti.toeplitz_fourierLp_neg 1]

/-- Evaluation of Hardy functions on the open unit disk via `TauCeti.HardySpace.diskFunction`. -/
def hardyToFun : TauCeti.HardySpace →ₗ[ℂ] (↥(Metric.ball (0 : ℂ) 1) → ℂ) where
  toFun f z := f.diskFunction z.1
  map_add' f g := funext fun z ↦
    f.diskFunction_add g (by simpa only [Metric.mem_ball, dist_zero_right] using z.2)
  map_smul' c f := funext fun z ↦ f.diskFunction_smul c

/-- Pointwise formula for `hardyToFun`. -/
@[simp]
theorem hardyToFun_apply (f : TauCeti.HardySpace) (z : ↥(Metric.ball (0 : ℂ) 1)) :
    hardyToFun f z = f.diskFunction z.1 :=
  rfl

/-- `hardyForwardShift` is an isometry on `TauCeti.HardySpace`. -/
theorem isometry_hardyForwardShift : Isometry hardyForwardShift := by
  simpa only [hardyForwardShift_def, Nat.cast_one] using
    TauCeti.isometry_toeplitz_fourierLp_natCast 1

/-- The operator norm of `hardyForwardShift` is at most `1`. -/
theorem norm_hardyForwardShift_le : ‖hardyForwardShift‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
  rw [one_mul, ← dist_zero_right (hardyForwardShift f), ← map_zero hardyForwardShift,
    isometry_hardyForwardShift.dist_eq, dist_zero_right]

/-- The operator norm of `hardyBackwardShift` is at most `1`. -/
theorem norm_hardyBackwardShift_le : ‖hardyBackwardShift‖ ≤ 1 := by
  rw [hardyBackwardShift_def, LinearIsometryEquiv.norm_map]
  exact norm_hardyForwardShift_le

/-- `hardyBackwardShift` is a bounded left inverse of `hardyForwardShift`. -/
theorem hardy_left_inv : hardyBackwardShift ∘L hardyForwardShift = 1 :=
  (ContinuousLinearMap.isometry_iff_adjoint_comp_self _).mp isometry_hardyForwardShift

/-- `hardyForwardShift` acts on disk functions as multiplication by `z`. -/
theorem hardy_isMultiplicationOp :
    IsMultiplicationOp (Metric.ball (0 : ℂ) 1) hardyToFun hardyForwardShift := by
  intro f z
  change (hardyForwardShift f).diskFunction z.1 = z.1 * f.diskFunction z.1
  have hz : ‖z.1‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using z.2
  have h1 : HasSum (fun n : ℕ ↦
      fourierCoeff
        (hardyForwardShift f : MeasureTheory.Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) n *
        z.1 ^ n)
      ((hardyForwardShift f).diskFunction z.1) :=
    (hardyForwardShift f).hasSum_diskFunction hz
  have h2 : HasSum (fun n : ℕ ↦
      fourierCoeff (f : MeasureTheory.Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) n * z.1 ^ n)
      (f.diskFunction z.1) :=
    f.hasSum_diskFunction hz
  have h3 : HasSum (fun k : ℕ ↦
      z.1 * (fourierCoeff
        (f : MeasureTheory.Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) k * z.1 ^ k))
      (z.1 * f.diskFunction z.1) :=
    h2.mul_left z.1
  have hcoeff0 : fourierCoeff
      (hardyForwardShift f : MeasureTheory.Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))
      (0 : ℤ) = 0 := by
    rw [hardyForwardShift_def, TauCeti.coe_toeplitz_fourierLp_one_apply,
      TauCeti.fourierCoeff_fourierLp_smul]
    exact TauCeti.HardySpace.fourierCoeff_eq_zero f (by norm_num)
  have hcoeff_succ : ∀ k : ℕ, fourierCoeff
      (hardyForwardShift f : MeasureTheory.Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))
      ((k + 1 : ℕ) : ℤ) =
      fourierCoeff (f : MeasureTheory.Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) (k : ℤ) := by
    intro k
    rw [hardyForwardShift_def, TauCeti.coe_toeplitz_fourierLp_one_apply,
      TauCeti.fourierCoeff_fourierLp_smul]
    simp
  have hshift : HasSum (fun k : ℕ ↦
      fourierCoeff
        (hardyForwardShift f : MeasureTheory.Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))
        (k + 1 : ℕ) * z.1 ^ (k + 1))
      ((hardyForwardShift f).diskFunction z.1) := by
    have h := (hasSum_nat_add_iff' 1).mpr h1
    simpa [hcoeff0] using h
  refine hshift.unique (h3.congr_fun fun k ↦ ?_)
  rw [hcoeff_succ k, pow_succ']
  ring

/-- The Fourier coordinates of `hardyForwardShift f`. -/
@[simp]
theorem hardyBasis_repr_hardyForwardShift (f : TauCeti.HardySpace) (n : ℕ) :
    TauCeti.hardyBasis.repr (hardyForwardShift f) n =
      if n = 0 then 0 else TauCeti.hardyBasis.repr f (n - 1) := by
  rw [TauCeti.hardyBasis_repr, hardyForwardShift_def, TauCeti.coe_toeplitz_fourierLp_one_apply,
    TauCeti.fourierCoeff_fourierLp_smul]
  rcases n with _ | m
  · simp only [Nat.cast_zero, zero_sub, ↓reduceIte]
    exact TauCeti.HardySpace.fourierCoeff_eq_zero f (by norm_num)
  · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.cast_succ, add_sub_cancel_right,
      Nat.add_sub_cancel]
    exact (TauCeti.hardyBasis_repr f m).symm

/-- The Fourier coordinates of `hardyBackwardShift f` shift left by one index. -/
@[simp]
theorem hardyBasis_repr_hardyBackwardShift (f : TauCeti.HardySpace) (m : ℕ) :
    TauCeti.hardyBasis.repr (hardyBackwardShift f) m = TauCeti.hardyBasis.repr f (m + 1) := by
  rw [HilbertBasis.repr_apply_apply, hardyBackwardShift_def,
    ContinuousLinearMap.adjoint_inner_right, hardyForwardShift_def,
    TauCeti.toeplitz_fourierLp_one_hardyBasis, ← HilbertBasis.repr_apply_apply]

/-- Iterating `hardyBackwardShift` shifts Fourier coordinates by `k`. -/
@[simp]
theorem hardyBasis_repr_hardyBackwardShift_pow (k : ℕ) (f : TauCeti.HardySpace) (m : ℕ) :
    TauCeti.hardyBasis.repr ((hardyBackwardShift ^ k) f) m =
      TauCeti.hardyBasis.repr f (m + k) := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp,
        hardyBasis_repr_hardyBackwardShift, ih, add_assoc, add_comm 1 k]

/-- `hardyBackwardShift` annihilates `hardyBasis 0`. -/
@[simp]
theorem hardyBackwardShift_hardyBasis_zero :
    hardyBackwardShift (TauCeti.hardyBasis 0) = 0 := by
  apply TauCeti.hardyBasis.repr.injective
  apply lp.ext
  funext m
  simp [TauCeti.hardyBasis.repr_self]

/-- `hardyBackwardShift` sends `hardyBasis (n + 1)` to `hardyBasis n`. -/
@[simp]
theorem hardyBackwardShift_hardyBasis_succ (n : ℕ) :
    hardyBackwardShift (TauCeti.hardyBasis (n + 1)) = TauCeti.hardyBasis n := by
  apply TauCeti.hardyBasis.repr.injective
  apply lp.ext
  funext m
  simp only [hardyBasis_repr_hardyBackwardShift, TauCeti.hardyBasis.repr_self, lp.single_apply]
  by_cases h : m = n
  · subst h; simp
  · simp [h]

/-- The kernel of `hardyBackwardShift` is `ℂ ∙ hardyBasis 0`. -/
theorem ker_hardyBackwardShift :
    LinearMap.ker (hardyBackwardShift : TauCeti.HardySpace →ₗ[ℂ] TauCeti.HardySpace) =
      ℂ ∙ TauCeti.hardyBasis 0 := by
  ext f
  rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  change hardyBackwardShift f = 0 ↔ ∃ c : ℂ, c • TauCeti.hardyBasis 0 = f
  constructor
  · intro hf
    refine ⟨TauCeti.hardyBasis.repr f 0, ?_⟩
    apply TauCeti.hardyBasis.repr.injective
    apply lp.ext
    funext n
    rcases n with _ | m
    · simp [TauCeti.hardyBasis.repr_self]
    · have hm := congrArg (fun g ↦ TauCeti.hardyBasis.repr g m) hf
      rw [hardyBasis_repr_hardyBackwardShift, map_zero, lp.coeFn_zero, Pi.zero_apply] at hm
      simp [TauCeti.hardyBasis.repr_self, hm]
  · rintro ⟨c, rfl⟩
    simp

/-- The spectrum of the unilateral forward shift equals the closed unit disk. -/
theorem hardy_spectrum_forwardShift :
    spectrum ℂ hardyForwardShift = Metric.closedBall (0 : ℂ) 1 := by
  apply le_antisymm
  · refine (spectrum.subset_closedBall_norm_mul hardyForwardShift).trans
      (Metric.closedBall_subset_closedBall ?_)
    calc ‖hardyForwardShift‖ * ‖(1 : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace)‖
        ≤ 1 * 1 := mul_le_mul norm_hardyForwardShift_le ContinuousLinearMap.norm_id_le
          (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  · have hball : Metric.ball (0 : ℂ) 1 ⊆ spectrum ℂ hardyForwardShift := by
      intro lam hlam
      by_contra hnot
      have hunit : IsUnit (hardyForwardShift - lam • (1 : TauCeti.HardySpace →L[ℂ]
          TauCeti.HardySpace)) := by
        rw [spectrum.notMem_iff, Algebra.algebraMap_eq_smul_one] at hnot
        simpa [neg_sub] using hnot.neg
      have hsurj : Function.Surjective (hardyForwardShift - lam • (1 :
          TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace)) :=
        (ContinuousLinearMap.isUnit_iff_bijective.mp hunit).2
      obtain ⟨g, hg⟩ := hsurj (TauCeti.hardyBasis 0)
      have happ := congrFun (congrArg hardyToFun hg) ⟨lam, hlam⟩
      rw [sub_apply, smul_apply, one_apply_eq_self, map_sub, map_smul, Pi.sub_apply,
        Pi.smul_apply, hardy_isMultiplicationOp g ⟨lam, hlam⟩, sub_self] at happ
      simp only [hardyToFun_apply, TauCeti.HardySpace.diskFunction_hardyBasis, pow_zero] at happ
      exact zero_ne_one happ
    rw [← closure_ball (0 : ℂ) one_ne_zero]
    exact closure_minimal hball (spectrum.isClosed hardyForwardShift)

/-- `TauCeti.HardySpace` realizes a Section 2 space of rank `n = 1` on `Metric.ball 0 1`. -/
theorem hardy_isSection2Space :
    IsSection2Space 1 (Metric.ball (0 : ℂ) 1) hardyToFun hardyForwardShift hardyBackwardShift := by
  refine ⟨Metric.isOpen_ball, isConnected_ball zero_lt_one, ?_, hardy_isMultiplicationOp,
    hardy_left_inv, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · rw [injective_iff_map_eq_zero]
      intro f hf
      refine (TauCeti.HardySpace.eqOn_diskFunction_zero_iff f).mp fun z hz ↦ ?_
      simpa only [hardyToFun_apply, Pi.zero_apply] using congrFun hf ⟨z, hz⟩
    · intro f
      refine (f.differentiableOn_diskFunction).congr fun z hz ↦ ?_
      exact Subtype.coe_injective.extend_apply (hardyToFun f) (fun _ ↦ 0) ⟨z, hz⟩
    · intro K hK hKcomp
      rcases K.eq_empty_or_nonempty with rfl | hKne
      · exact ⟨0, le_rfl, fun _ _ hzK ↦ by simp at hzK⟩
      · obtain ⟨z₀, hz₀, hz₀_max⟩ := hKcomp.exists_isMaxOn hKne continuous_norm.continuousOn
        have hz₀_norm : ‖z₀‖ < 1 := by
          simpa only [Metric.mem_ball, dist_zero_right] using hK hz₀
        have hpos₀ : 0 < 1 - ‖z₀‖ ^ 2 := by nlinarith [norm_nonneg z₀]
        refine ⟨(√(1 - ‖z₀‖ ^ 2))⁻¹, by positivity, fun f z hzK ↦ ?_⟩
        have hz_lt : ‖z.1‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using z.2
        have hz_le : ‖z.1‖ ≤ ‖z₀‖ := hz₀_max hzK
        have hsq_le : 1 - ‖z₀‖ ^ 2 ≤ 1 - ‖z.1‖ ^ 2 := by
          nlinarith [norm_nonneg z.1, norm_nonneg z₀]
        have hsqrt_le : √(1 - ‖z₀‖ ^ 2) ≤ √(1 - ‖z.1‖ ^ 2) := Real.sqrt_le_sqrt hsq_le
        have hinv_le : (√(1 - ‖z.1‖ ^ 2))⁻¹ ≤ (√(1 - ‖z₀‖ ^ 2))⁻¹ :=
          inv_anti₀ (Real.sqrt_pos.mpr hpos₀) hsqrt_le
        calc ‖hardyToFun f z‖ = ‖f.diskFunction z.1‖ := rfl
          _ ≤ ‖f‖ / √(1 - ‖z.1‖ ^ 2) := f.norm_diskFunction_le hz_lt
          _ = (√(1 - ‖z.1‖ ^ 2))⁻¹ * ‖f‖ := by rw [div_eq_mul_inv, mul_comm]
          _ ≤ (√(1 - ‖z₀‖ ^ 2))⁻¹ * ‖f‖ := by gcongr
  · rw [ker_hardyBackwardShift, ← Module.finrank_eq_rank,
      finrank_span_singleton (TauCeti.hardyBasis.orthonormal.ne_zero 0), Nat.cast_one]
  · intro h hh
    change h ∈ LinearMap.ker (hardyBackwardShift : TauCeti.HardySpace →ₗ[ℂ] TauCeti.HardySpace)
      at hh
    rw [ker_hardyBackwardShift, Submodule.mem_span_singleton] at hh
    obtain ⟨c, rfl⟩ := hh
    refine ⟨Set.univ, isOpen_univ, subset_univ _, fun _ ↦ c, analyticOnNhd_const, fun z ↦ ?_⟩
    simp [hardyToFun_apply, TauCeti.HardySpace.diskFunction_smul]
  · intro f lam hlam
    have hnorm : ‖lam • hardyBackwardShift‖ < 1 := by
      have hlam_lt : ‖lam‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hlam
      rw [norm_smul]
      calc ‖lam‖ * ‖hardyBackwardShift‖ ≤ ‖lam‖ * 1 := by
            gcongr; exact norm_hardyBackwardShift_le
        _ = ‖lam‖ := mul_one _
        _ < 1 := hlam_lt
    exact bezout_at_of_isUnit_one_sub_smul hardy_left_inv
      (Units.oneSub (lam • hardyBackwardShift) hnorm).isUnit f
  · exact hardy_spectrum_forwardShift.trans (closure_ball (0 : ℂ) one_ne_zero).symm

/-- `(hardyForwardShift ^ k) ∘L (hardyBackwardShift ^ k) → 0` strongly on `TauCeti.HardySpace`. -/
theorem hardy_sot_tendsto_zero :
    ∀ f : TauCeti.HardySpace,
      Tendsto (fun k ↦ ((hardyForwardShift ^ k) ∘L (hardyBackwardShift ^ k)) f) atTop (𝓝 0) := by
  intro f
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp_rw [sub_zero]
  have hnorm_eq : ∀ k : ℕ,
      ‖((hardyForwardShift ^ k) ∘L (hardyBackwardShift ^ k)) f‖ =
        ‖(hardyBackwardShift ^ k) f‖ := fun k ↦ by
    have hk : Isometry (hardyForwardShift ^ k) := by
      rw [hardyForwardShift_def, ← TauCeti.toeplitz_fourierLp_natCast k]
      exact TauCeti.isometry_toeplitz_fourierLp_natCast k
    rw [ContinuousLinearMap.comp_apply, ← dist_zero_right, ← map_zero (hardyForwardShift ^ k),
      hk.dist_eq, dist_zero_right]
  simp_rw [hnorm_eq]
  let a : ℕ → ℝ := fun n ↦ ‖TauCeti.hardyBasis.repr f n‖ ^ 2
  have ha_sum : Summable a := by
    simpa only [a, ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp (TauCeti.hardyBasis.repr f)).summable (by norm_num)
  have hsq_eq : ∀ k : ℕ, ‖(hardyBackwardShift ^ k) f‖ ^ 2 = ∑' m : ℕ, a (m + k) := fun k ↦ by
    have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num)
      (TauCeti.hardyBasis.repr ((hardyBackwardShift ^ k) f))
    rw [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map] at h
    rw [h]
    congr 1
    funext m
    simp [a]
  have htail : Tendsto (fun k : ℕ ↦ ∑' m : ℕ, a (m + k)) atTop (𝓝 0) := by
    have hsum_eq : ∀ k : ℕ, ∑' m : ℕ, a (m + k) = (∑' n : ℕ, a n) - ∑ j ∈ Finset.range k, a j :=
      fun k ↦ eq_sub_of_add_eq' (ha_sum.sum_add_tsum_nat_add k)
    simp_rw [hsum_eq]
    have hpart : Tendsto (fun k : ℕ ↦ ∑ j ∈ Finset.range k, a j) atTop (𝓝 (∑' n : ℕ, a n)) :=
      ha_sum.hasSum.tendsto_sum_nat
    simpa [sub_self] using (tendsto_const_nhds (x := ∑' n : ℕ, a n)).sub hpart
  have hsq_tend : Tendsto (fun k : ℕ ↦ ‖(hardyBackwardShift ^ k) f‖ ^ 2) atTop (𝓝 0) :=
    htail.congr (fun k ↦ (hsq_eq k).symm)
  simpa only [Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hsq_tend.sqrt

/-- The backward shift `hardyBackwardShift` belongs to `B_1(ball 0 1 \ {0})`. -/
theorem hardy_isCowenDouglas :
    IsCowenDouglas 1 (Metric.ball (0 : ℂ) 1 \ {0}) hardyBackwardShift := by
  have hcd := hardy_isSection2Space.isCowenDouglas_of_sot_tendsto_zero hardy_sot_tendsto_zero
  rwa [hardy_spectrum_forwardShift, inv_image_compl_closedBall] at hcd

end Hardy1

/-! ### Part 1b: Invariant subspace `hardySub2` and `⊤` reproducing-kernel check -/

section Hardy1Subspaces

/-- The 2-dimensional `hardyBackwardShift`-invariant subspace spanned by `e₀` and `e₁`. -/
def hardySub2 : Submodule ℂ TauCeti.HardySpace :=
  Submodule.span ℂ {TauCeti.hardyBasis 0, TauCeti.hardyBasis 1}

/-- Definitional unfolding of `hardySub2`. -/
theorem hardySub2_def :
    hardySub2 = Submodule.span ℂ {TauCeti.hardyBasis 0, TauCeti.hardyBasis 1} :=
  rfl

/-- Membership characterization of `hardySub2`. -/
@[simp]
theorem mem_hardySub2_iff (f : TauCeti.HardySpace) :
    f ∈ hardySub2 ↔ f ∈ Submodule.span ℂ {TauCeti.hardyBasis 0, TauCeti.hardyBasis 1} :=
  Iff.rfl

private lemma hardyBasis_repr_comb1 (a : ℂ) (j : ℕ) :
    TauCeti.hardyBasis.repr (a • TauCeti.hardyBasis 0) j = if j = 0 then a else 0 := by
  rw [HilbertBasis.repr_apply_apply, inner_smul_right,
    orthonormal_iff_ite.mp TauCeti.hardyBasis.orthonormal j 0]
  rcases j with _ | k <;> simp

private lemma hardyBasis_repr_comb2 (a b : ℂ) (j : ℕ) :
    TauCeti.hardyBasis.repr (a • TauCeti.hardyBasis 0 + b • TauCeti.hardyBasis 1) j =
      if j = 0 then a else if j = 1 then b else 0 := by
  rw [HilbertBasis.repr_apply_apply, inner_add_right, inner_smul_right, inner_smul_right,
    orthonormal_iff_ite.mp TauCeti.hardyBasis.orthonormal j 0,
    orthonormal_iff_ite.mp TauCeti.hardyBasis.orthonormal j 1]
  rcases j with _ | _ | k <;> simp

/-- Explicit coordinate linear equivalence `hardySub2 ≃ₗ[ℂ] (Fin 2 → ℂ)`. -/
def hardySub2Equiv : hardySub2 ≃ₗ[ℂ] (Fin 2 → ℂ) where
  toFun f := ![TauCeti.hardyBasis.repr f.1 0, TauCeti.hardyBasis.repr f.1 1]
  invFun c := ⟨c 0 • TauCeti.hardyBasis 0 + c 1 • TauCeti.hardyBasis 1,
    Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))⟩
  left_inv f := by
    have hf : f.1 ∈ Submodule.span ℂ {TauCeti.hardyBasis 0, TauCeti.hardyBasis 1} := f.2
    rw [Submodule.mem_span_pair] at hf
    obtain ⟨a, b, hab⟩ := hf
    apply Subtype.ext
    set x : TauCeti.HardySpace := f.1
    have hx : x = a • TauCeti.hardyBasis 0 + b • TauCeti.hardyBasis 1 := hab.symm
    change TauCeti.hardyBasis.repr x 0 • TauCeti.hardyBasis 0 +
      TauCeti.hardyBasis.repr x 1 • TauCeti.hardyBasis 1 = x
    rw [hx, hardyBasis_repr_comb2, hardyBasis_repr_comb2]
    simp
  right_inv c := by
    ext i
    fin_cases i <;> dsimp
    · rw [hardyBasis_repr_comb2]; simp
    · rw [hardyBasis_repr_comb2]; simp
  map_add' f g := by
    ext i
    fin_cases i <;> simp
  map_smul' r f := by
    ext i
    fin_cases i <;> simp

/-- Forward action of `hardySub2Equiv`. -/
@[simp]
theorem hardySub2Equiv_apply (f : hardySub2) :
    hardySub2Equiv f = ![TauCeti.hardyBasis.repr f.1 0, TauCeti.hardyBasis.repr f.1 1] :=
  rfl

/-- Inverse action of `hardySub2Equiv`. -/
@[simp]
theorem hardySub2Equiv_symm_apply (c : Fin 2 → ℂ) :
    (hardySub2Equiv.symm c : TauCeti.HardySpace) =
      c 0 • TauCeti.hardyBasis 0 + c 1 • TauCeti.hardyBasis 1 :=
  rfl

/-- `hardySub2` is 2-dimensional over `ℂ`. -/
theorem hardySub2_finrank : Module.finrank ℂ hardySub2 = 2 := by
  rw [hardySub2Equiv.finrank_eq, Module.finrank_fin_fun]

/-- `hardySub2` has `ℂ`-rank `2`. -/
theorem hardySub2_rank : Module.rank ℂ hardySub2 = 2 := by
  rw [hardySub2Equiv.rank_eq, rank_fun']
  simp

/-- `hardySub2` is finite-dimensional over `ℂ`. -/
instance hardySub2_finiteDimensional : FiniteDimensional ℂ hardySub2 :=
  hardySub2Equiv.symm.finiteDimensional

/-- `hardySub2` is a closed submodule of `TauCeti.HardySpace`. -/
theorem hardySub2_isClosed : IsClosed (hardySub2 : Set TauCeti.HardySpace) :=
  Submodule.isClosed_of_finiteDimensional hardySub2

/-- Every vector in `hardySub2` expands in `{e₀, e₁}`. -/
theorem hardySub2_eq_span_repr {f : TauCeti.HardySpace} (hf : f ∈ hardySub2) :
    f = TauCeti.hardyBasis.repr f 0 • TauCeti.hardyBasis 0 +
      TauCeti.hardyBasis.repr f 1 • TauCeti.hardyBasis 1 :=
  (congrArg Subtype.val (hardySub2Equiv.left_inv ⟨f, hf⟩)).symm

/-- `hardySub2` is invariant under `hardyBackwardShift`. -/
theorem hardySub2_invariant : ∀ f ∈ hardySub2, hardyBackwardShift f ∈ hardySub2 := by
  intro f hf
  rw [hardySub2_eq_span_repr hf, map_add, map_smul, map_smul,
    hardyBackwardShift_hardyBasis_zero, hardyBackwardShift_hardyBasis_succ, smul_zero, zero_add]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

/-- The restriction of `hardyBackwardShift` to `hardySub2` squares to `0`. -/
theorem hardySub2_restrict_sq :
    restrictInvariant hardyBackwardShift hardySub2 hardySub2_invariant ^ 2 = 0 := by
  refine ContinuousLinearMap.ext fun f ↦ Subtype.ext ?_
  rw [sq, mul_apply_eq_comp]
  change hardyBackwardShift (hardyBackwardShift f.1) = 0
  rw [hardySub2_eq_span_repr f.2, map_add, map_smul, map_smul,
    hardyBackwardShift_hardyBasis_zero, hardyBackwardShift_hardyBasis_succ,
    smul_zero, zero_add, map_smul, hardyBackwardShift_hardyBasis_zero, smul_zero]

/-- Every element of `hardySub2` extends analytically to the entire complex plane. -/
theorem hardySub2_analyticOnNhd_univ (f : TauCeti.HardySpace) (hf : f ∈ hardySub2) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F Set.univ ∧ ∀ z : ↥(Metric.ball (0 : ℂ) 1),
      F z.1 = hardyToFun f z := by
  let c₀ := TauCeti.hardyBasis.repr f 0
  let c₁ := TauCeti.hardyBasis.repr f 1
  refine ⟨fun w ↦ c₀ + c₁ * w,
    analyticOnNhd_const.add (analyticOnNhd_const.mul analyticOnNhd_id), fun z ↦ ?_⟩
  have hz : ‖z.1‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using z.2
  rw [hardyToFun_apply]
  conv_rhs => rw [hardySub2_eq_span_repr hf]
  rw [TauCeti.HardySpace.diskFunction_add _ _ hz]
  simp [c₀, c₁, TauCeti.HardySpace.diskFunction_smul]

private lemma hardySub2_hconv {ξ : ℂ} (hξ : ξ ∈ frontier (spectrum ℂ hardyForwardShift))
    (f : TauCeti.HardySpace) (hf : f ∈ hardySub2) :
    (∃ V : Set ℂ, IsOpen V ∧ ξ ∈ V ∧ ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F V ∧
      ∀ z : ↥(Metric.ball (0 : ℂ) 1), z.1 ∈ V → F z.1 = hardyToFun f z) →
    ∃ (u : ℕ → ℂ) (hlim : TauCeti.HardySpace),
      (∀ k, u k ∈ Metric.ball (0 : ℂ) 1) ∧ Tendsto u atTop (𝓝 ξ) ∧
      Tendsto (fun k ↦ (leftInvResolvent
        (restrictInvariant hardyBackwardShift hardySub2 hardySub2_invariant)
        (u k) ⟨f, hf⟩ : TauCeti.HardySpace)) atTop (𝓝 hlim) := by
  intro _
  rw [hardy_spectrum_forwardShift, frontier_closedBall_zero_one] at hξ
  obtain ⟨hu_ball, hu_tend⟩ := tendsto_radial_seq_to_sphere hξ
  refine ⟨fun k ↦ (((k + 1 : ℝ) / (k + 2 : ℝ) : ℝ) : ℂ) * ξ,
    f + ξ • hardyBackwardShift f, hu_ball, hu_tend, ?_⟩
  have hres_eq : ∀ k : ℕ,
      (leftInvResolvent (restrictInvariant hardyBackwardShift hardySub2 hardySub2_invariant)
        ((((k + 1 : ℝ) / (k + 2 : ℝ) : ℝ) : ℂ) * ξ) ⟨f, hf⟩ : TauCeti.HardySpace) =
      f + ((((k + 1 : ℝ) / (k + 2 : ℝ) : ℝ) : ℂ) * ξ) • hardyBackwardShift f := fun k ↦ by
    rw [leftInvResolvent_of_sq_eq_zero hardySub2_restrict_sq]
    simp [restrictInvariant_apply]
  simp_rw [hres_eq]
  exact tendsto_const_nhds.add (hu_tend.smul tendsto_const_nhds)

/-- Instantiation of `IsSection2Space.dopel` on the invariant subspace `hardySub2`. -/
theorem hardySub2_dopel :
    (restrictInvariant hardyBackwardShift hardySub2 hardySub2_invariant).approximatePointSpectrum ∩
        {lam⁻¹ | lam ∉ spectrum ℂ hardyForwardShift} =
      {μ : ℂ | Module.End.HasEigenvalue
        ((restrictInvariant hardyBackwardShift hardySub2 hardySub2_invariant :
          hardySub2 →ₗ[ℂ] hardySub2)) μ} ∩
        {lam⁻¹ | lam ∉ spectrum ℂ hardyForwardShift} ∧
    {μ : ℂ | Module.End.HasEigenvalue
      ((restrictInvariant hardyBackwardShift hardySub2 hardySub2_invariant :
        hardySub2 →ₗ[ℂ] hardySub2)) μ} ∩
      {lam⁻¹ | lam ∉ spectrum ℂ hardyForwardShift} =
    {μ : ℂ | ∃ lam ∉ spectrum ℂ hardyForwardShift, lam⁻¹ = μ ∧
      ∃ hker ∈ LinearMap.ker (hardyBackwardShift : TauCeti.HardySpace →ₗ[ℂ] TauCeti.HardySpace),
        hker ≠ 0 ∧
        Ring.inverse (hardyForwardShift - lam • (1 : TauCeti.HardySpace →L[ℂ]
          TauCeti.HardySpace)) hker ∈ hardySub2} :=
  hardy_isSection2Space.dopel hardySub2_isClosed hardySub2_invariant

/-- On `hardySub2`, the spectrum of `L|_{hardySub2}` is disjoint from the unit circle
`frontier (spectrum ℂ hardyForwardShift)`. -/
theorem hardySub2_spectrum_inter_frontier_eq_empty :
    spectrum ℂ (restrictInvariant hardyBackwardShift hardySub2 hardySub2_invariant) ∩
        frontier (spectrum ℂ hardyForwardShift) = ∅ := by
  have hinv : ∀ ξ ∈ frontier (spectrum ℂ hardyForwardShift),
      ξ ≠ 0 ∧ ξ⁻¹ ∈ frontier (spectrum ℂ hardyForwardShift) := by
    intro ξ hξ
    rw [hardy_spectrum_forwardShift, frontier_closedBall_zero_one] at hξ ⊢
    exact inv_mem_sphere_of_mem_sphere hξ
  have hspec := spectrum_inter_frontier_eq_of_inv_frontier hardy_isSection2Space hardySub2_isClosed
    hardySub2_invariant hinv fun ξ hξ _ f hf ↦ hardySub2_hconv hξ f hf
  rw [hspec, Set.sdiff_eq_empty]
  intro w hw
  obtain ⟨hw0, _⟩ := hinv w hw
  refine ⟨w⁻¹, ⟨inv_ne_zero hw0, fun f hf ↦ ?_⟩, inv_inv w⟩
  obtain ⟨F, hFan, hFeq⟩ := hardySub2_analyticOnNhd_univ f hf
  exact ⟨Set.univ, isOpen_univ, mem_univ _, F, hFan, fun z _ ↦ hFeq z⟩

/-- The Szegő reproducing kernel `reproducingKernel w` is an eigenvector of `hardyBackwardShift`
with eigenvalue `conj w`. -/
theorem hardyBackwardShift_reproducingKernel (w : Metric.ball (0 : ℂ) 1) :
    hardyBackwardShift (TauCeti.HardySpace.reproducingKernel w) =
      (starRingEnd ℂ (w : ℂ)) • TauCeti.HardySpace.reproducingKernel w := by
  apply TauCeti.hardyBasis.repr.injective
  apply lp.ext
  funext n
  simp [pow_succ']

/-- Every `conj w` for `w ∈ ball 0 1` is an eigenvalue of `hardyBackwardShift`. -/
theorem hasEigenvalue_hardyBackwardShift (w : Metric.ball (0 : ℂ) 1) :
    Module.End.HasEigenvalue (hardyBackwardShift : TauCeti.HardySpace →ₗ[ℂ] TauCeti.HardySpace)
      (starRingEnd ℂ (w : ℂ)) := by
  refine Module.End.hasEigenvalue_of_hasEigenvector
    (x := TauCeti.HardySpace.reproducingKernel w)
    ⟨?_, TauCeti.HardySpace.reproducingKernel_ne_zero w⟩
  rw [Module.End.mem_eigenspace_iff]
  exact hardyBackwardShift_reproducingKernel w

/-- For nonzero `w ∈ ball 0 1`, `(Mz - (conj w)⁻¹ • 1)⁻¹ e₀ = (-conj w) • reproducingKernel w`. -/
theorem ringInverse_hardyForwardShift_sub_inv_conj_hardyBasis_zero
    (w : Metric.ball (0 : ℂ) 1) (hw0 : (w : ℂ) ≠ 0) :
    Ring.inverse (hardyForwardShift -
        (starRingEnd ℂ (w : ℂ))⁻¹ • (1 : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace))
      (TauCeti.hardyBasis 0) =
      (-starRingEnd ℂ (w : ℂ)) • TauCeti.HardySpace.reproducingKernel w := by
  have hconj0 : starRingEnd ℂ (w : ℂ) ≠ 0 := (map_ne_zero _).mpr hw0
  set lam : ℂ := (starRingEnd ℂ (w : ℂ))⁻¹
  have hw_lt : ‖(w : ℂ)‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using w.2
  have hlam_not : lam ∉ spectrum ℂ hardyForwardShift := by
    rw [hardy_spectrum_forwardShift, Metric.mem_closedBall, dist_zero_right, not_le]
    dsimp [lam]
    rw [norm_inv, Complex.norm_conj]
    exact (one_lt_inv₀ (norm_pos_iff.mpr hw0)).mpr hw_lt
  have hunit : IsUnit (hardyForwardShift - lam • (1 : TauCeti.HardySpace →L[ℂ]
      TauCeti.HardySpace)) := by
    rw [spectrum.notMem_iff, Algebra.algebraMap_eq_smul_one] at hlam_not
    simpa [neg_sub] using hlam_not.neg
  have heq : (hardyForwardShift - lam • (1 : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace))
      ((-starRingEnd ℂ (w : ℂ)) • TauCeti.HardySpace.reproducingKernel w) =
      TauCeti.hardyBasis 0 := by
    apply TauCeti.hardyBasis.repr.injective
    apply lp.ext
    funext n
    simp only [sub_apply, smul_apply, one_apply_eq_self, map_sub, map_smul,
      lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, hardyBasis_repr_hardyForwardShift,
      TauCeti.HardySpace.hardyBasis_repr_reproducingKernel,
      TauCeti.hardyBasis.repr_self, lp.single_apply]
    rcases n with _ | m
    · simp [lam, mul_inv_cancel₀ hconj0]
    · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
        Pi.single_eq_of_ne (Nat.succ_ne_zero m), pow_succ]
      dsimp [lam]
      field_simp [hconj0]
      ring
  have hinv := congrArg (⇑(Ring.inverse (hardyForwardShift -
    lam • (1 : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace)))) heq
  have hcancel :
      Ring.inverse (hardyForwardShift - lam • (1 : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace))
        ((hardyForwardShift - lam • (1 : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace))
          ((-starRingEnd ℂ (w : ℂ)) • TauCeti.HardySpace.reproducingKernel w)) =
        (-starRingEnd ℂ (w : ℂ)) • TauCeti.HardySpace.reproducingKernel w := by
    simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply] using
      congrArg (fun op : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace ↦
        op ((-starRingEnd ℂ (w : ℂ)) • TauCeti.HardySpace.reproducingKernel w))
        (Ring.inverse_mul_cancel
          (hardyForwardShift - lam • (1 : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace)) hunit)
  exact hinv.symm.trans hcancel

/-- Instantiation of `IsSection2Space.dopel` on the full Hardy space `⊤`. -/
theorem hardy_top_dopel :
    (restrictInvariant hardyBackwardShift (⊤ : Submodule ℂ TauCeti.HardySpace)
        (fun _ _ ↦ Submodule.mem_top)).approximatePointSpectrum ∩
        {lam⁻¹ | lam ∉ spectrum ℂ hardyForwardShift} =
      {μ : ℂ | Module.End.HasEigenvalue
        ((restrictInvariant hardyBackwardShift (⊤ : Submodule ℂ TauCeti.HardySpace)
          (fun _ _ ↦ Submodule.mem_top) :
            (⊤ : Submodule ℂ TauCeti.HardySpace) →ₗ[ℂ]
              (⊤ : Submodule ℂ TauCeti.HardySpace))) μ} ∩
        {lam⁻¹ | lam ∉ spectrum ℂ hardyForwardShift} ∧
    {μ : ℂ | Module.End.HasEigenvalue
      ((restrictInvariant hardyBackwardShift (⊤ : Submodule ℂ TauCeti.HardySpace)
        (fun _ _ ↦ Submodule.mem_top) :
          (⊤ : Submodule ℂ TauCeti.HardySpace) →ₗ[ℂ]
            (⊤ : Submodule ℂ TauCeti.HardySpace))) μ} ∩
      {lam⁻¹ | lam ∉ spectrum ℂ hardyForwardShift} =
    {μ : ℂ | ∃ lam ∉ spectrum ℂ hardyForwardShift, lam⁻¹ = μ ∧
      ∃ hker ∈ LinearMap.ker (hardyBackwardShift : TauCeti.HardySpace →ₗ[ℂ] TauCeti.HardySpace),
        hker ≠ 0 ∧
        Ring.inverse (hardyForwardShift - lam • (1 : TauCeti.HardySpace →L[ℂ]
          TauCeti.HardySpace)) hker ∈ (⊤ : Submodule ℂ TauCeti.HardySpace)} :=
  hardy_isSection2Space.dopel isClosed_univ (fun _ _ ↦ Submodule.mem_top)

/-- Matching `reproducingKernel` eigenvalues `(conj w)` on `⊤` with the explicit `dopel` witness
`(Mz - (conj w)⁻¹ • 1)⁻¹ e₀ ∈ ⊤`. -/
theorem reproducingKernel_mem_top_dopel (w : Metric.ball (0 : ℂ) 1) (hw0 : (w : ℂ) ≠ 0) :
    (starRingEnd ℂ (w : ℂ)) ∈
        {μ : ℂ | Module.End.HasEigenvalue
          ((restrictInvariant hardyBackwardShift (⊤ : Submodule ℂ TauCeti.HardySpace)
            (fun _ _ ↦ Submodule.mem_top) :
              (⊤ : Submodule ℂ TauCeti.HardySpace) →ₗ[ℂ]
                (⊤ : Submodule ℂ TauCeti.HardySpace))) μ} ∩
          {lam⁻¹ | lam ∉ spectrum ℂ hardyForwardShift} ∧
      (starRingEnd ℂ (w : ℂ))⁻¹ ∉ spectrum ℂ hardyForwardShift ∧
      ((starRingEnd ℂ (w : ℂ))⁻¹)⁻¹ = starRingEnd ℂ (w : ℂ) ∧
      Ring.inverse (hardyForwardShift - (starRingEnd ℂ (w : ℂ))⁻¹ •
        (1 : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace)) (TauCeti.hardyBasis 0) =
        (-starRingEnd ℂ (w : ℂ)) • TauCeti.HardySpace.reproducingKernel w ∧
      Ring.inverse (hardyForwardShift - (starRingEnd ℂ (w : ℂ))⁻¹ •
        (1 : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace)) (TauCeti.hardyBasis 0) ∈
          (⊤ : Submodule ℂ TauCeti.HardySpace) := by
  have hw_lt : ‖(w : ℂ)‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using w.2
  have hlam_not : (starRingEnd ℂ (w : ℂ))⁻¹ ∉ spectrum ℂ hardyForwardShift := by
    rw [hardy_spectrum_forwardShift, Metric.mem_closedBall, dist_zero_right, not_le,
      norm_inv, Complex.norm_conj]
    exact (one_lt_inv₀ (norm_pos_iff.mpr hw0)).mpr hw_lt
  have heig : Module.End.HasEigenvalue
      ((restrictInvariant hardyBackwardShift (⊤ : Submodule ℂ TauCeti.HardySpace)
        (fun _ _ ↦ Submodule.mem_top) :
          (⊤ : Submodule ℂ TauCeti.HardySpace) →ₗ[ℂ]
            (⊤ : Submodule ℂ TauCeti.HardySpace))) (starRingEnd ℂ (w : ℂ)) := by
    refine Module.End.hasEigenvalue_of_hasEigenvector
      (x := (⟨TauCeti.HardySpace.reproducingKernel w, Submodule.mem_top⟩ :
        (⊤ : Submodule ℂ TauCeti.HardySpace)))
      ⟨?_, fun hz ↦ TauCeti.HardySpace.reproducingKernel_ne_zero w (congrArg Subtype.val hz)⟩
    rw [Module.End.mem_eigenspace_iff]
    refine Subtype.ext ?_
    exact hardyBackwardShift_reproducingKernel w
  have hmem : (starRingEnd ℂ (w : ℂ)) ∈
      {μ : ℂ | Module.End.HasEigenvalue
        ((restrictInvariant hardyBackwardShift (⊤ : Submodule ℂ TauCeti.HardySpace)
          (fun _ _ ↦ Submodule.mem_top) :
            (⊤ : Submodule ℂ TauCeti.HardySpace) →ₗ[ℂ]
              (⊤ : Submodule ℂ TauCeti.HardySpace))) μ} ∩
        {lam⁻¹ | lam ∉ spectrum ℂ hardyForwardShift} :=
    ⟨heig, (starRingEnd ℂ (w : ℂ))⁻¹, hlam_not, inv_inv _⟩
  refine ⟨hmem, hlam_not, inv_inv _,
    ringInverse_hardyForwardShift_sub_inv_conj_hardyBasis_zero w hw0, Submodule.mem_top⟩

end Hardy1Subspaces

/-! ### Part 2: `n = 2` Hilbert-valued Hardy space witness -/

section Hardy2

/-- The two-component vector-valued Hardy Hilbert space `H²(𝔻; ℂ²)`. -/
abbrev HardySpace2 := PiLp 2 (fun _ : Fin 2 ↦ TauCeti.HardySpace)

/-- The componentwise unilateral forward shift on `HardySpace2`. -/
def hardy2ForwardShift : HardySpace2 →L[ℂ] HardySpace2 where
  toFun f := WithLp.toLp 2 fun i ↦ hardyForwardShift (f i)
  map_add' f g := PiLp.ext fun i ↦ by simp
  map_smul' c f := PiLp.ext fun i ↦ by simp
  cont := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i ↦ hardyForwardShift.continuous.comp (PiLp.continuous_apply 2 _ i))

/-- Applying `hardy2ForwardShift` acts componentwise via `hardyForwardShift`. -/
@[simp]
theorem hardy2ForwardShift_apply (f : HardySpace2) (i : Fin 2) :
    hardy2ForwardShift f i = hardyForwardShift (f i) :=
  rfl

/-- The componentwise unilateral backward shift on `HardySpace2`. -/
def hardy2BackwardShift : HardySpace2 →L[ℂ] HardySpace2 where
  toFun f := WithLp.toLp 2 fun i ↦ hardyBackwardShift (f i)
  map_add' f g := PiLp.ext fun i ↦ by simp
  map_smul' c f := PiLp.ext fun i ↦ by simp
  cont := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i ↦ hardyBackwardShift.continuous.comp (PiLp.continuous_apply 2 _ i))

/-- Applying `hardy2BackwardShift` acts componentwise via `hardyBackwardShift`. -/
@[simp]
theorem hardy2BackwardShift_apply (f : HardySpace2) (i : Fin 2) :
    hardy2BackwardShift f i = hardyBackwardShift (f i) :=
  rfl

private def compwiseOp (T : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) :
    HardySpace2 →L[ℂ] HardySpace2 where
  toFun f := WithLp.toLp 2 fun i ↦ T (f i)
  map_add' f g := PiLp.ext fun i ↦ by simp
  map_smul' c f := PiLp.ext fun i ↦ by simp
  cont := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i ↦ T.continuous.comp (PiLp.continuous_apply 2 _ i))

@[simp]
private lemma compwiseOp_apply (T : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace)
    (f : HardySpace2) (i : Fin 2) : compwiseOp T f i = T (f i) :=
  rfl

private lemma hardy2ForwardShift_eq_compwiseOp :
    hardy2ForwardShift = compwiseOp hardyForwardShift :=
  rfl

private lemma hardy2BackwardShift_eq_compwiseOp :
    hardy2BackwardShift = compwiseOp hardyBackwardShift :=
  rfl

private lemma compwiseOp_one :
    compwiseOp (1 : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) = 1 :=
  ContinuousLinearMap.ext fun f ↦ PiLp.ext fun i ↦ by simp

private lemma compwiseOp_comp (S T : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) :
    compwiseOp S ∘L compwiseOp T = compwiseOp (S ∘L T) :=
  ContinuousLinearMap.ext fun f ↦ PiLp.ext fun i ↦ by simp

private lemma compwiseOp_pow (T : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) (k : ℕ) :
    compwiseOp T ^ k = compwiseOp (T ^ k) := by
  induction k with
  | zero => simp [compwiseOp_one]
  | succ k ih =>
      rw [pow_succ, pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def, ih,
        compwiseOp_comp]

private lemma norm_compwiseOp_le (T : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) :
    ‖compwiseOp T‖ ≤ ‖T‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun f ↦ ?_
  have hsq : ‖compwiseOp T f‖ ^ 2 ≤ (‖T‖ * ‖f‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [compwiseOp_apply, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm (f i)) 2
  exact le_of_sq_le_sq hsq (by positivity)

private lemma isUnit_compwiseOp_iff (T : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) :
    IsUnit (compwiseOp T) ↔ IsUnit T := by
  constructor
  · rintro ⟨v, hv⟩
    let inj0 : TauCeti.HardySpace →L[ℂ] HardySpace2 :=
      { toFun := fun x ↦ WithLp.toLp 2 ![x, 0]
        map_add' := fun x y ↦ PiLp.ext fun i ↦ by fin_cases i <;> simp
        map_smul' := fun c x ↦ PiLp.ext fun i ↦ by fin_cases i <;> simp
        cont := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
          fin_cases i
          · exact continuous_id
          · exact continuous_const) }
    let S : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace :=
      (PiLp.proj 2 (fun _ : Fin 2 ↦ TauCeti.HardySpace) 0).comp
        ((↑v⁻¹ : HardySpace2 →L[ℂ] HardySpace2).comp inj0)
    have hsingle : ∀ x : TauCeti.HardySpace,
        compwiseOp T (inj0 x) = inj0 (T x) := fun x ↦ PiLp.ext fun i ↦ by
      fin_cases i <;> simp [inj0]
    have hTS : T * S = 1 := by
      refine ContinuousLinearMap.ext fun x ↦ ?_
      change T (((↑v⁻¹ : HardySpace2 →L[ℂ] HardySpace2) (inj0 x)) 0) = x
      have h0 : (compwiseOp T ((↑v⁻¹ : HardySpace2 →L[ℂ] HardySpace2) (inj0 x))) 0 =
          ((↑v * ↑v⁻¹ : HardySpace2 →L[ℂ] HardySpace2) (inj0 x)) 0 := by
        rw [← hv]
        rfl
      rw [compwiseOp_apply, Units.mul_inv] at h0
      simpa [inj0] using h0
    have hST : S * T = 1 := by
      refine ContinuousLinearMap.ext fun x ↦ ?_
      change ((↑v⁻¹ : HardySpace2 →L[ℂ] HardySpace2) (inj0 (T x))) 0 = x
      rw [← hsingle x]
      have h0 : ((↑v⁻¹ : HardySpace2 →L[ℂ] HardySpace2) (compwiseOp T (inj0 x))) 0 =
          ((↑v⁻¹ * ↑v : HardySpace2 →L[ℂ] HardySpace2) (inj0 x)) 0 := by
        rw [← hv]
        rfl
      rw [Units.inv_mul] at h0
      simpa [inj0] using h0
    exact ⟨⟨T, S, hTS, hST⟩, rfl⟩
  · rintro ⟨u, hu⟩
    have hTR : compwiseOp T * compwiseOp (↑u⁻¹ : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) =
        1 := by
      rw [ContinuousLinearMap.mul_def, compwiseOp_comp, ← ContinuousLinearMap.mul_def, ← hu,
        Units.mul_inv, compwiseOp_one]
    have hLT : compwiseOp (↑u⁻¹ : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) * compwiseOp T =
        1 := by
      rw [ContinuousLinearMap.mul_def, compwiseOp_comp, ← ContinuousLinearMap.mul_def, ← hu,
        Units.inv_mul, compwiseOp_one]
    exact ⟨⟨compwiseOp T, compwiseOp (↑u⁻¹ : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace),
      hTR, hLT⟩, rfl⟩

private lemma spectrum_compwiseOp (T : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) :
    spectrum ℂ (compwiseOp T) = spectrum ℂ T := by
  ext lam
  simp only [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
  have heq : lam • (1 : HardySpace2 →L[ℂ] HardySpace2) - compwiseOp T =
      compwiseOp (lam • (1 : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) - T) :=
    ContinuousLinearMap.ext fun f ↦ PiLp.ext fun i ↦ by simp
  rw [heq, isUnit_compwiseOp_iff]

/-- `hardy2BackwardShift` is the Hilbert-space adjoint of `hardy2ForwardShift`. -/
theorem hardy2BackwardShift_eq_adjoint :
    hardy2BackwardShift = ContinuousLinearMap.adjoint hardy2ForwardShift := by
  refine ContinuousLinearMap.ext fun y ↦ ext_inner_left ℂ fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hardy2ForwardShift_apply, hardy2BackwardShift_apply, hardyBackwardShift_def,
    ContinuousLinearMap.adjoint_inner_right]

/-- Evaluation of `HardySpace2` elements as `EuclideanSpace ℂ (Fin 2)`-valued disk functions. -/
def hardy2ToFun :
    HardySpace2 →ₗ[ℂ] (↥(Metric.ball (0 : ℂ) 1) → EuclideanSpace ℂ (Fin 2)) where
  toFun f z := WithLp.toLp 2 fun i ↦ (f i).diskFunction z.1
  map_add' f g := funext fun z ↦ PiLp.ext fun i ↦ by
    have hz : ‖z.1‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using z.2
    simp [(f i).diskFunction_add (g i) hz]
  map_smul' c f := funext fun z ↦ PiLp.ext fun i ↦ by
    simp [(f i).diskFunction_smul c]

/-- Pointwise evaluation formula for `hardy2ToFun`. -/
@[simp]
theorem hardy2ToFun_apply (f : HardySpace2) (z : ↥(Metric.ball (0 : ℂ) 1)) (i : Fin 2) :
    hardy2ToFun f z i = (f i).diskFunction z.1 :=
  rfl

/-- The spectrum of `hardy2ForwardShift` equals the closed unit disk. -/
theorem hardy2_spectrum_forwardShift :
    spectrum ℂ hardy2ForwardShift = Metric.closedBall (0 : ℂ) 1 := by
  rw [hardy2ForwardShift_eq_compwiseOp, spectrum_compwiseOp, hardy_spectrum_forwardShift]

/-- The kernel of `hardy2BackwardShift` is isomorphic to `Fin 2 → ℂ`. -/
def kerHardy2BackwardShiftEquiv :
    LinearMap.ker (hardy2BackwardShift : HardySpace2 →ₗ[ℂ] HardySpace2) ≃ₗ[ℂ] (Fin 2 → ℂ) where
  toFun f i := TauCeti.hardyBasis.repr (f.1 i) 0
  invFun c := ⟨WithLp.toLp 2 fun i ↦ c i • TauCeti.hardyBasis 0, by
    rw [LinearMap.mem_ker]
    refine PiLp.ext fun i ↦ ?_
    rw [ContinuousLinearMap.coe_coe, hardy2BackwardShift_apply, PiLp.toLp_apply, PiLp.zero_apply]
    simp⟩
  left_inv f := by
    apply Subtype.ext
    refine PiLp.ext fun i ↦ ?_
    have hker : f.1 i ∈ LinearMap.ker (hardyBackwardShift : TauCeti.HardySpace →ₗ[ℂ]
        TauCeti.HardySpace) :=
      congrArg (fun g : HardySpace2 ↦ g i) (LinearMap.mem_ker.mp f.2)
    rw [ker_hardyBackwardShift, Submodule.mem_span_singleton] at hker
    obtain ⟨a, ha⟩ := hker
    change TauCeti.hardyBasis.repr (f.1 i) 0 • TauCeti.hardyBasis 0 = f.1 i
    rw [← ha]
    simp [TauCeti.hardyBasis.repr_self, lp.single_apply]
  right_inv c := by
    ext i
    simp [TauCeti.hardyBasis.repr_self, lp.single_apply]
  map_add' f g := by
    ext i
    simp
  map_smul' r f := by
    ext i
    simp

/-- Forward action of `kerHardy2BackwardShiftEquiv`. -/
@[simp]
theorem kerHardy2BackwardShiftEquiv_apply
    (f : LinearMap.ker (hardy2BackwardShift : HardySpace2 →ₗ[ℂ] HardySpace2)) (i : Fin 2) :
    kerHardy2BackwardShiftEquiv f i = TauCeti.hardyBasis.repr (f.1 i) 0 :=
  rfl

/-- Inverse action of `kerHardy2BackwardShiftEquiv`. -/
@[simp]
theorem kerHardy2BackwardShiftEquiv_symm_apply (c : Fin 2 → ℂ) (i : Fin 2) :
    ((kerHardy2BackwardShiftEquiv.symm c :
        LinearMap.ker (hardy2BackwardShift : HardySpace2 →ₗ[ℂ] HardySpace2)) : HardySpace2) i =
      c i • TauCeti.hardyBasis 0 :=
  rfl

/-- `HardySpace2` realizes a Section 2 space of rank `n = 2` on `Metric.ball 0 1`. -/
theorem hardy2_isSection2Space :
    IsSection2Space 2 (Metric.ball (0 : ℂ) 1) hardy2ToFun hardy2ForwardShift
      hardy2BackwardShift := by
  refine ⟨Metric.isOpen_ball, isConnected_ball zero_lt_one, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · rw [injective_iff_map_eq_zero]
      intro f hf
      refine PiLp.ext fun i ↦ ?_
      refine (TauCeti.HardySpace.eqOn_diskFunction_zero_iff (f i)).mp fun z hz ↦ ?_
      have hzi := congrArg (fun g : EuclideanSpace ℂ (Fin 2) ↦ g i) (congrFun hf ⟨z, hz⟩)
      simpa using hzi
    · intro f
      let E_to : (Fin 2 → ℂ) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
        (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 2 ↦ ℂ)).symm.toContinuousLinearMap
      have hdiff_pi : DifferentiableOn ℂ (fun w : ℂ ↦ fun i : Fin 2 ↦ (f i).diskFunction w)
          (Metric.ball (0 : ℂ) 1) :=
        differentiableOn_pi.mpr fun i ↦ (f i).differentiableOn_diskFunction
      have hdiff : DifferentiableOn ℂ (fun w : ℂ ↦ WithLp.toLp 2 fun i : Fin 2 ↦
          (f i).diskFunction w) (Metric.ball (0 : ℂ) 1) :=
        E_to.differentiable.comp_differentiableOn hdiff_pi
      refine hdiff.congr fun z hz ↦ ?_
      exact Subtype.coe_injective.extend_apply (hardy2ToFun f) (fun _ ↦ 0) ⟨z, hz⟩
    · intro K hK hKcomp
      obtain ⟨C, hC0, hC⟩ := hardy_isSection2Space.isBanachAnalyticSpace.2.2 K hK hKcomp
      refine ⟨C, hC0, fun f z hzK ↦ ?_⟩
      have hsq : ‖hardy2ToFun f z‖ ^ 2 ≤ (C * ‖f‖) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hC (f i) z hzK) 2
      exact le_of_sq_le_sq hsq (by positivity)
  · intro f z
    refine PiLp.ext fun i ↦ ?_
    simpa [hardy2ToFun_apply] using hardy_isMultiplicationOp (f i) z
  · rw [hardy2BackwardShift_eq_compwiseOp, hardy2ForwardShift_eq_compwiseOp, compwiseOp_comp,
      hardy_left_inv, compwiseOp_one]
  · rw [kerHardy2BackwardShiftEquiv.rank_eq, rank_fun']
    simp
  · intro h hh
    let c : Fin 2 → ℂ := kerHardy2BackwardShiftEquiv ⟨h, hh⟩
    have hker := congrArg Subtype.val (kerHardy2BackwardShiftEquiv.left_inv ⟨h, hh⟩)
    refine ⟨Set.univ, isOpen_univ, subset_univ _, fun _ ↦ WithLp.toLp 2 c, analyticOnNhd_const,
      fun z ↦ ?_⟩
    refine PiLp.ext fun i ↦ ?_
    have hi : h i = c i • TauCeti.hardyBasis 0 :=
      (congrArg (fun g : HardySpace2 ↦ g i) hker).symm
    simp [hardy2ToFun_apply, hi, TauCeti.HardySpace.diskFunction_smul]
  · intro f lam hlam
    have hnorm : ‖lam • hardy2BackwardShift‖ < 1 := by
      have hlam_lt : ‖lam‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hlam
      have hL2 : ‖hardy2BackwardShift‖ ≤ 1 := by
        rw [hardy2BackwardShift_eq_compwiseOp]
        exact (norm_compwiseOp_le hardyBackwardShift).trans norm_hardyBackwardShift_le
      rw [norm_smul]
      calc ‖lam‖ * ‖hardy2BackwardShift‖ ≤ ‖lam‖ * 1 := by gcongr
        _ = ‖lam‖ := mul_one _
        _ < 1 := hlam_lt
    have hleft : hardy2BackwardShift ∘L hardy2ForwardShift = 1 := by
      rw [hardy2BackwardShift_eq_compwiseOp, hardy2ForwardShift_eq_compwiseOp, compwiseOp_comp,
        hardy_left_inv, compwiseOp_one]
    exact bezout_at_of_isUnit_one_sub_smul hleft
      (Units.oneSub (lam • hardy2BackwardShift) hnorm).isUnit f
  · exact hardy2_spectrum_forwardShift.trans (closure_ball (0 : ℂ) one_ne_zero).symm

/-- `(hardy2ForwardShift ^ k) ∘L (hardy2BackwardShift ^ k) → 0` strongly on `HardySpace2`. -/
theorem hardy2_sot_tendsto_zero :
    ∀ f : HardySpace2,
      Tendsto (fun k ↦ ((hardy2ForwardShift ^ k) ∘L (hardy2BackwardShift ^ k)) f) atTop (𝓝 0) := by
  intro f
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp_rw [sub_zero]
  have hsq : ∀ k : ℕ,
      ‖((hardy2ForwardShift ^ k) ∘L (hardy2BackwardShift ^ k)) f‖ ^ 2 =
        ∑ i : Fin 2, ‖((hardyForwardShift ^ k) ∘L (hardyBackwardShift ^ k)) (f i)‖ ^ 2 :=
    fun k ↦ by
      rw [PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [ContinuousLinearMap.comp_apply, hardy2ForwardShift_eq_compwiseOp,
        hardy2BackwardShift_eq_compwiseOp, compwiseOp_pow, compwiseOp_pow, compwiseOp_apply,
        compwiseOp_apply, ContinuousLinearMap.comp_apply]
  have hsum_tend : Tendsto (fun k : ℕ ↦
      ∑ i : Fin 2, ‖((hardyForwardShift ^ k) ∘L (hardyBackwardShift ^ k)) (f i)‖ ^ 2)
      atTop (𝓝 0) := by
    have hcomp : ∀ i : Fin 2, Tendsto (fun k : ℕ ↦
        ‖((hardyForwardShift ^ k) ∘L (hardyBackwardShift ^ k)) (f i)‖ ^ 2) atTop (𝓝 0) :=
      fun i ↦ by
        have h1 := ((hardy_sot_tendsto_zero (f i)).norm).pow 2
        simpa using h1
    simp_rw [Fin.sum_univ_two]
    simpa using (hcomp 0).add (hcomp 1)
  have hsq_tend : Tendsto (fun k : ℕ ↦
      ‖((hardy2ForwardShift ^ k) ∘L (hardy2BackwardShift ^ k)) f‖ ^ 2) atTop (𝓝 0) :=
    hsum_tend.congr (fun k ↦ (hsq k).symm)
  simpa only [Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hsq_tend.sqrt

/-- The componentwise backward shift `hardy2BackwardShift` belongs to `B_2(ball 0 1 \ {0})`. -/
theorem hardy2_isCowenDouglas :
    IsCowenDouglas 2 (Metric.ball (0 : ℂ) 1 \ {0}) hardy2BackwardShift := by
  have hcd := hardy2_isSection2Space.isCowenDouglas_of_sot_tendsto_zero hardy2_sot_tendsto_zero
  rwa [hardy2_spectrum_forwardShift, inv_image_compl_closedBall] at hcd

end Hardy2

/-! ### Part 2b: Invariant subspace `hardy2Sub3` and boundary spectral theorem -/

section Hardy2Subspace

/-- A nontrivial 3-dimensional `hardy2BackwardShift`-invariant subspace of `HardySpace2`. -/
def hardy2Sub3 : Submodule ℂ HardySpace2 where
  carrier := {f : HardySpace2 |
    f 0 ∈ Submodule.span ℂ {TauCeti.hardyBasis 0} ∧
    f 1 ∈ Submodule.span ℂ {TauCeti.hardyBasis 0, TauCeti.hardyBasis 1}}
  zero_mem' := ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
  add_mem' ha hb := ⟨Submodule.add_mem _ ha.1 hb.1, Submodule.add_mem _ ha.2 hb.2⟩
  smul_mem' c _ ha := ⟨Submodule.smul_mem _ c ha.1, Submodule.smul_mem _ c ha.2⟩

/-- Membership characterization of `hardy2Sub3`. -/
@[simp]
theorem mem_hardy2Sub3_iff (f : HardySpace2) :
    f ∈ hardy2Sub3 ↔
      f 0 ∈ Submodule.span ℂ {TauCeti.hardyBasis 0} ∧
      f 1 ∈ Submodule.span ℂ {TauCeti.hardyBasis 0, TauCeti.hardyBasis 1} :=
  Iff.rfl

/-- Explicit coordinate linear equivalence `hardy2Sub3 ≃ₗ[ℂ] (Fin 3 → ℂ)`. -/
def hardy2Sub3Equiv : hardy2Sub3 ≃ₗ[ℂ] (Fin 3 → ℂ) where
  toFun f := ![TauCeti.hardyBasis.repr (f.1 0) 0,
    TauCeti.hardyBasis.repr (f.1 1) 0,
    TauCeti.hardyBasis.repr (f.1 1) 1]
  invFun c := ⟨WithLp.toLp 2 ![c 0 • TauCeti.hardyBasis 0,
      c 1 • TauCeti.hardyBasis 0 + c 2 • TauCeti.hardyBasis 1], by
    rw [mem_hardy2Sub3_iff]
    refine ⟨Submodule.smul_mem _ _ (Submodule.subset_span (by simp)),
      Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))⟩⟩
  left_inv f := by
    obtain ⟨hf0, hf1⟩ := (mem_hardy2Sub3_iff f.1).mp f.2
    rw [Submodule.mem_span_singleton] at hf0
    rw [Submodule.mem_span_pair] at hf1
    obtain ⟨a, ha⟩ := hf0
    obtain ⟨b, d, hbd⟩ := hf1
    apply Subtype.ext
    refine PiLp.ext fun i ↦ ?_
    set x : HardySpace2 := f.1
    have hx0 : x 0 = a • TauCeti.hardyBasis 0 := ha.symm
    have hx1 : x 1 = b • TauCeti.hardyBasis 0 + d • TauCeti.hardyBasis 1 := hbd.symm
    fin_cases i
    · change TauCeti.hardyBasis.repr (x 0) 0 • TauCeti.hardyBasis 0 = x 0
      rw [hx0, hardyBasis_repr_comb1]
      simp
    · change TauCeti.hardyBasis.repr (x 1) 0 • TauCeti.hardyBasis 0 +
        TauCeti.hardyBasis.repr (x 1) 1 • TauCeti.hardyBasis 1 = x 1
      rw [hx1, hardyBasis_repr_comb2, hardyBasis_repr_comb2]
      simp
  right_inv c := by
    ext i
    fin_cases i
    · change TauCeti.hardyBasis.repr (c 0 • TauCeti.hardyBasis 0) 0 = c 0
      rw [hardyBasis_repr_comb1]; simp
    · change TauCeti.hardyBasis.repr
        (c 1 • TauCeti.hardyBasis 0 + c 2 • TauCeti.hardyBasis 1) 0 = c 1
      rw [hardyBasis_repr_comb2]; simp
    · change TauCeti.hardyBasis.repr
        (c 1 • TauCeti.hardyBasis 0 + c 2 • TauCeti.hardyBasis 1) 1 = c 2
      rw [hardyBasis_repr_comb2]; simp
  map_add' f g := by
    ext i
    fin_cases i <;> simp
  map_smul' r f := by
    ext i
    fin_cases i <;> simp

/-- Forward action of `hardy2Sub3Equiv`. -/
@[simp]
theorem hardy2Sub3Equiv_apply (f : hardy2Sub3) :
    hardy2Sub3Equiv f = ![TauCeti.hardyBasis.repr (f.1 0) 0,
      TauCeti.hardyBasis.repr (f.1 1) 0, TauCeti.hardyBasis.repr (f.1 1) 1] :=
  rfl

/-- Inverse action of `hardy2Sub3Equiv`. -/
@[simp]
theorem hardy2Sub3Equiv_symm_apply (c : Fin 3 → ℂ) :
    (hardy2Sub3Equiv.symm c : HardySpace2) =
      WithLp.toLp 2 ![c 0 • TauCeti.hardyBasis 0,
        c 1 • TauCeti.hardyBasis 0 + c 2 • TauCeti.hardyBasis 1] :=
  rfl

/-- `hardy2Sub3` is 3-dimensional over `ℂ`. -/
theorem hardy2Sub3_finrank : Module.finrank ℂ hardy2Sub3 = 3 := by
  rw [hardy2Sub3Equiv.finrank_eq, Module.finrank_fin_fun]

/-- `hardy2Sub3` is finite-dimensional over `ℂ`. -/
instance hardy2Sub3_finiteDimensional : FiniteDimensional ℂ hardy2Sub3 :=
  hardy2Sub3Equiv.symm.finiteDimensional

/-- `hardy2Sub3` is a closed submodule of `HardySpace2`. -/
theorem hardy2Sub3_isClosed : IsClosed (hardy2Sub3 : Set HardySpace2) :=
  Submodule.isClosed_of_finiteDimensional hardy2Sub3

private lemma hardy2Sub3_coord0_eq {f : HardySpace2} (hf : f ∈ hardy2Sub3) :
    f 0 = TauCeti.hardyBasis.repr (f 0) 0 • TauCeti.hardyBasis 0 :=
  (congrArg (fun g : HardySpace2 ↦ g 0)
    (congrArg Subtype.val (hardy2Sub3Equiv.left_inv ⟨f, hf⟩))).symm

private lemma hardy2Sub3_coord1_eq {f : HardySpace2} (hf : f ∈ hardy2Sub3) :
    f 1 = TauCeti.hardyBasis.repr (f 1) 0 • TauCeti.hardyBasis 0 +
      TauCeti.hardyBasis.repr (f 1) 1 • TauCeti.hardyBasis 1 :=
  (congrArg (fun g : HardySpace2 ↦ g 1)
    (congrArg Subtype.val (hardy2Sub3Equiv.left_inv ⟨f, hf⟩))).symm

/-- `hardy2Sub3` is invariant under `hardy2BackwardShift`. -/
theorem hardy2Sub3_invariant : ∀ f ∈ hardy2Sub3, hardy2BackwardShift f ∈ hardy2Sub3 := by
  intro f hf
  rw [mem_hardy2Sub3_iff]
  constructor
  · rw [hardy2BackwardShift_apply, hardy2Sub3_coord0_eq hf, map_smul,
      hardyBackwardShift_hardyBasis_zero, smul_zero]
    exact Submodule.zero_mem _
  · rw [hardy2BackwardShift_apply, hardy2Sub3_coord1_eq hf, map_add, map_smul, map_smul,
      hardyBackwardShift_hardyBasis_zero, hardyBackwardShift_hardyBasis_succ, smul_zero, zero_add]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

/-- The restriction of `hardy2BackwardShift` to `hardy2Sub3` squares to `0`. -/
theorem hardy2Sub3_restrict_sq :
    restrictInvariant hardy2BackwardShift hardy2Sub3 hardy2Sub3_invariant ^ 2 = 0 := by
  refine ContinuousLinearMap.ext fun f ↦ Subtype.ext (PiLp.ext fun i ↦ ?_)
  rw [sq, mul_apply_eq_comp]
  change hardyBackwardShift (hardyBackwardShift (f.1 i)) = 0
  fin_cases i
  · change hardyBackwardShift (hardyBackwardShift (f.1 0)) = 0
    rw [hardy2Sub3_coord0_eq f.2, map_smul, hardyBackwardShift_hardyBasis_zero, smul_zero,
      map_zero]
  · change hardyBackwardShift (hardyBackwardShift (f.1 1)) = 0
    rw [hardy2Sub3_coord1_eq f.2, map_add, map_smul, map_smul,
      hardyBackwardShift_hardyBasis_zero, hardyBackwardShift_hardyBasis_succ,
      smul_zero, zero_add, map_smul, hardyBackwardShift_hardyBasis_zero, smul_zero]

/-- Every element of `hardy2Sub3` extends analytically to the entire complex plane. -/
theorem hardy2Sub3_analyticOnNhd_univ (f : HardySpace2) (hf : f ∈ hardy2Sub3) :
    ∃ F : ℂ → EuclideanSpace ℂ (Fin 2),
      AnalyticOnNhd ℂ F Set.univ ∧ ∀ z : ↥(Metric.ball (0 : ℂ) 1), F z.1 = hardy2ToFun f z := by
  let a₀ := TauCeti.hardyBasis.repr (f 0) 0
  let b₀ := TauCeti.hardyBasis.repr (f 1) 0
  let b₁ := TauCeti.hardyBasis.repr (f 1) 1
  let F : ℂ → EuclideanSpace ℂ (Fin 2) := fun w ↦ WithLp.toLp 2 ![a₀, b₀ + b₁ * w]
  have hE : AnalyticOnNhd ℂ (fun w : ℂ ↦ ![a₀, b₀ + b₁ * w]) Set.univ := by
    intro w _
    refine AnalyticAt.pi fun i ↦ ?_
    fin_cases i
    · exact analyticAt_const
    · exact analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  let E_to : (Fin 2 → ℂ) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 2 ↦ ℂ)).symm.toContinuousLinearMap
  have hF : AnalyticOnNhd ℂ F Set.univ := fun w hw ↦
    (E_to.analyticAt _).comp (hE w hw)
  refine ⟨F, hF, fun z ↦ PiLp.ext fun i ↦ ?_⟩
  have hz : ‖z.1‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using z.2
  fin_cases i
  · change a₀ = (f 0).diskFunction z.1
    conv_rhs => rw [hardy2Sub3_coord0_eq hf]
    rw [TauCeti.HardySpace.diskFunction_smul]
    simp [a₀]
  · change b₀ + b₁ * z.1 = (f 1).diskFunction z.1
    conv_rhs => rw [hardy2Sub3_coord1_eq hf]
    rw [TauCeti.HardySpace.diskFunction_add _ _ hz,
      TauCeti.HardySpace.diskFunction_smul, TauCeti.HardySpace.diskFunction_smul]
    simp [b₀, b₁]

private lemma hardy2Sub3_hconv {ξ : ℂ} (hξ : ξ ∈ frontier (spectrum ℂ hardy2ForwardShift))
    (f : HardySpace2) (hf : f ∈ hardy2Sub3) :
    (∃ V : Set ℂ, IsOpen V ∧ ξ ∈ V ∧ ∃ F : ℂ → EuclideanSpace ℂ (Fin 2),
      AnalyticOnNhd ℂ F V ∧ ∀ z : ↥(Metric.ball (0 : ℂ) 1), z.1 ∈ V → F z.1 = hardy2ToFun f z) →
    ∃ (u : ℕ → ℂ) (hlim : HardySpace2),
      (∀ k, u k ∈ Metric.ball (0 : ℂ) 1) ∧ Tendsto u atTop (𝓝 ξ) ∧
      Tendsto (fun k ↦ (leftInvResolvent
        (restrictInvariant hardy2BackwardShift hardy2Sub3 hardy2Sub3_invariant)
        (u k) ⟨f, hf⟩ : HardySpace2)) atTop (𝓝 hlim) := by
  intro _
  rw [hardy2_spectrum_forwardShift, frontier_closedBall_zero_one] at hξ
  obtain ⟨hu_ball, hu_tend⟩ := tendsto_radial_seq_to_sphere hξ
  refine ⟨fun k ↦ (((k + 1 : ℝ) / (k + 2 : ℝ) : ℝ) : ℂ) * ξ,
    f + ξ • hardy2BackwardShift f, hu_ball, hu_tend, ?_⟩
  have hres_eq : ∀ k : ℕ,
      (leftInvResolvent (restrictInvariant hardy2BackwardShift hardy2Sub3 hardy2Sub3_invariant)
        ((((k + 1 : ℝ) / (k + 2 : ℝ) : ℝ) : ℂ) * ξ) ⟨f, hf⟩ : HardySpace2) =
      f + ((((k + 1 : ℝ) / (k + 2 : ℝ) : ℝ) : ℂ) * ξ) • hardy2BackwardShift f := fun k ↦ by
    rw [leftInvResolvent_of_sq_eq_zero hardy2Sub3_restrict_sq]
    simp [restrictInvariant_apply]
  simp_rw [hres_eq]
  exact tendsto_const_nhds.add (hu_tend.smul tendsto_const_nhds)

/-- Instantiation of `IsSection2Space.dopel` on the `L₂`-invariant subspace `hardy2Sub3`. -/
theorem hardy2Sub3_dopel :
    (restrictInvariant hardy2BackwardShift hardy2Sub3 hardy2Sub3_invariant).approximatePointSpectrum
        ∩ {lam⁻¹ | lam ∉ spectrum ℂ hardy2ForwardShift} =
      {μ : ℂ | Module.End.HasEigenvalue
        ((restrictInvariant hardy2BackwardShift hardy2Sub3 hardy2Sub3_invariant :
          hardy2Sub3 →ₗ[ℂ] hardy2Sub3)) μ} ∩
        {lam⁻¹ | lam ∉ spectrum ℂ hardy2ForwardShift} ∧
    {μ : ℂ | Module.End.HasEigenvalue
      ((restrictInvariant hardy2BackwardShift hardy2Sub3 hardy2Sub3_invariant :
        hardy2Sub3 →ₗ[ℂ] hardy2Sub3)) μ} ∩
      {lam⁻¹ | lam ∉ spectrum ℂ hardy2ForwardShift} =
    {μ : ℂ | ∃ lam ∉ spectrum ℂ hardy2ForwardShift, lam⁻¹ = μ ∧
      ∃ hker ∈ LinearMap.ker (hardy2BackwardShift : HardySpace2 →ₗ[ℂ] HardySpace2),
        hker ≠ 0 ∧
        Ring.inverse (hardy2ForwardShift - lam • (1 : HardySpace2 →L[ℂ] HardySpace2)) hker ∈
          hardy2Sub3} :=
  hardy2_isSection2Space.dopel hardy2Sub3_isClosed hardy2Sub3_invariant

/-- Joint instantiation of `inv_notMem_spectrum_iff_forall_analytic_at_frontier` on
`hardy2Sub3` at every unit-circle boundary point `ξ ∈ frontier (spectrum ℂ hardy2ForwardShift)`. -/
theorem hardy2Sub3_inv_notMem_spectrum_iff {ξ : ℂ}
    (hξ : ξ ∈ frontier (spectrum ℂ hardy2ForwardShift)) :
    ξ⁻¹ ∉ spectrum ℂ (restrictInvariant hardy2BackwardShift hardy2Sub3 hardy2Sub3_invariant) ↔
      ∀ f ∈ hardy2Sub3, ∃ V : Set ℂ, IsOpen V ∧ ξ ∈ V ∧
        ∃ F : ℂ → EuclideanSpace ℂ (Fin 2), AnalyticOnNhd ℂ F V ∧
          ∀ z : ↥(Metric.ball (0 : ℂ) 1), z.1 ∈ V → F z.1 = hardy2ToFun f z := by
  have hξ0 : ξ ≠ 0 := by
    rw [hardy2_spectrum_forwardShift, frontier_closedBall_zero_one] at hξ
    exact (inv_mem_sphere_of_mem_sphere hξ).1
  exact inv_notMem_spectrum_iff_forall_analytic_at_frontier hardy2_isSection2Space
    hardy2Sub3_isClosed hardy2Sub3_invariant hξ hξ0 (hardy2Sub3_hconv hξ)

/-- Consequently `ξ⁻¹` avoids the spectrum of `L₂|_{hardy2Sub3}` for every
`ξ ∈ frontier (spectrum ℂ hardy2ForwardShift)`. -/
theorem hardy2Sub3_inv_notMem_spectrum {ξ : ℂ}
    (hξ : ξ ∈ frontier (spectrum ℂ hardy2ForwardShift)) :
    ξ⁻¹ ∉ spectrum ℂ (restrictInvariant hardy2BackwardShift hardy2Sub3 hardy2Sub3_invariant) := by
  rw [hardy2Sub3_inv_notMem_spectrum_iff hξ]
  intro f hf
  obtain ⟨F, hFan, hFeq⟩ := hardy2Sub3_analyticOnNhd_univ f hf
  exact ⟨Set.univ, isOpen_univ, mem_univ _, F, hFan, fun z _ ↦ hFeq z⟩

end Hardy2Subspace

end Papers.arxiv_2505_05649

end
