module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kansei Ushiyama, Shun Sato, Takayasu
   Matsuo, "Essential Convergence Rates of Continuous-Time Models for Optimization Methods",
   arXiv:2512.23317, https://arxiv.org/abs/2512.23317v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.DiscreteStability.Basic
public import PaperLib.Dynamics.FixedPoints.OstrowskiStability
public import PaperLib.Dynamics.Flow.InvariantSubmanifold
public import PaperLib.NumericalAnalysis.TimeIntegration.DeferredCorrection
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.ODE.Basic

import PaperLib.Dynamics.DiscreteStability.Jury
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Shared Definitions for Essential Convergence Rates

Canonical definitions for Section 2 and Section 3 of Ushiyama, Sato, and Matsuo,
*"Essential Convergence Rates of Continuous-Time Models for Optimization Methods"*
(`arXiv:2512.23317`):

* Complexified linear spectral radius `linearSpectralRadius` and vector-field Jacobian spectral
  radius `vecFieldSpectralRadius`, built on `Dynamics.complexifiedSpectrum`.
* Dahlquist linear stability radius `stabilityRadius` on `Dahlquist.stabilityRegion`.
* Smooth and strongly convex objective class `SmoothStronglyConvex` ($\mathcal{S}_{\mu, L}$)
  built on `StrongConvexOn` and `TauCeti.HasLipschitzGrad`.
* Time-rescaling functions `IsTimeRescaling`, rescaled vector fields `rescaledVecField`, and the
  time-rescaling equivalence relation `TimeRescalingEquiv` (`~`).
* Global ODE solutions `IsOdeSolution`, well-posedness `IsWellPosedOn`, `$c$-essential` dynamics
  `IsEssentialDynamics`, worst-case rates `IsWorstCaseRate`, and essential convergence rates
  `essentialRate`.

## Source correspondence

* `arxiv.tex` Section 2.1: `stabilityRadius` and
  `Dahlquist.stabilityRegion`.
* `arxiv.tex` Section 2.2: `SmoothStronglyConvex`, `IsTimeRescaling`,
  `IsOdeSolution`, `IsWellPosedOn`.
* `arxiv.tex` Section 3 (`\label{sec:essential}`, Definition 2): `rescaledVecField`,
  `TimeRescalingEquiv`,
  `timeRescalingEquiv_equivalence`, `convergingDomain`, `IsEssentialDynamics`,
  `sup_convergingDomain_le_sup_all`, `isEssentialDynamics_of_ub_of_lb`, `IsWorstCaseRate`,
  `essentialRate`.

## Formalization Notes

None in this module (Definition 2 requires $\dot{\alpha}(t) > 0$ on $(0, \infty)$ for
invertibility; `prop:welldef` and downstream discrepancies are formalized in dedicated modules).
-/

public section

open Filter Set Topology
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2512_23317

/-! ### 1. Spectral radius of real linear maps and vector-field Jacobians -/

section LinearSpectralRadius

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- Complexified spectral radius $\rho(L) = \sup \{|z| : z \in \sigma_{\mathbb{C}}(L)\}$ of an
$\mathbb{R}$-linear endomorphism `L : V →ₗ[ℝ] V`, returning `0` when the spectrum is empty. -/
noncomputable def linearSpectralRadius (L : V →ₗ[ℝ] V) : ℝ :=
  sSup ((fun z : ℂ ↦ ‖z‖) '' Dynamics.complexifiedSpectrum L)

/-- Definitional unfolding of `linearSpectralRadius`. -/
theorem linearSpectralRadius_def (L : V →ₗ[ℝ] V) :
    linearSpectralRadius L = sSup ((fun z : ℂ ↦ ‖z‖) '' Dynamics.complexifiedSpectrum L) := by
  rfl

/-- `linearSpectralRadius L` is always nonnegative. -/
theorem linearSpectralRadius_nonneg (L : V →ₗ[ℝ] V) : 0 ≤ linearSpectralRadius L := by
  rw [linearSpectralRadius_def]
  exact Real.sSup_nonneg fun r ⟨z, _, hz⟩ ↦ hz ▸ norm_nonneg z

/-- Every complexified spectral value has modulus bounded by `linearSpectralRadius L` in finite
dimensions. -/
theorem norm_le_linearSpectralRadius_of_mem [FiniteDimensional ℝ V] {L : V →ₗ[ℝ] V} {z : ℂ}
    (hz : z ∈ Dynamics.complexifiedSpectrum L) : ‖z‖ ≤ linearSpectralRadius L := by
  rw [linearSpectralRadius_def]
  have hfin : (Dynamics.complexifiedSpectrum L).Finite := by
    have hne : L.charpoly.map (algebraMap ℝ ℂ) ≠ 0 :=
      (L.charpoly_monic.map (algebraMap ℝ ℂ)).ne_zero
    have hsub : Dynamics.complexifiedSpectrum L ⊆
        ((L.charpoly.map (algebraMap ℝ ℂ)).roots.toFinset : Set ℂ) := by
      intro w hw
      rw [Dynamics.mem_complexifiedSpectrum_iff_aeval_charpoly] at hw
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne,
        Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def]
      exact hw
    exact (Finset.finite_toSet _).subset hsub
  exact le_csSup (hfin.image _).bddAbove ⟨z, hz, rfl⟩

/-- Upper bound criterion for `linearSpectralRadius L` from a uniform modulus bound on
`Dynamics.complexifiedSpectrum L`. -/
theorem linearSpectralRadius_le_of_forall_mem {L : V →ₗ[ℝ] V} {r : ℝ} (hr : 0 ≤ r)
    (hspec : ∀ z ∈ Dynamics.complexifiedSpectrum L, ‖z‖ ≤ r) :
    linearSpectralRadius L ≤ r := by
  rw [linearSpectralRadius_def]
  exact Real.sSup_le (fun _ ⟨z, hz, hzx⟩ ↦ hzx ▸ hspec z hz) hr

/-- Lower bound criterion for `linearSpectralRadius L` from an exhibited spectral value. -/
theorem le_linearSpectralRadius_of_mem [FiniteDimensional ℝ V] {L : V →ₗ[ℝ] V} {r : ℝ}
    {z : ℂ} (hz : z ∈ Dynamics.complexifiedSpectrum L) (hr : r ≤ ‖z‖) :
    r ≤ linearSpectralRadius L :=
  hr.trans (norm_le_linearSpectralRadius_of_mem hz)

/-- The spectral radius of the zero endomorphism vanishes. -/
@[simp, grind =]
theorem linearSpectralRadius_zero : linearSpectralRadius (0 : V →ₗ[ℝ] V) = 0 := by
  refine le_antisymm ?_ (linearSpectralRadius_nonneg 0)
  refine linearSpectralRadius_le_of_forall_mem le_rfl fun z hz ↦ ?_
  rw [Dynamics.mem_complexifiedSpectrum_iff, LinearMap.baseChange_zero, spectrum.mem_iff] at hz
  by_contra hlt
  have hne : z ≠ 0 := fun hz0 ↦ hlt (by simp [hz0])
  have hu : IsUnit (algebraMap ℂ (Module.End ℂ (TensorProduct ℝ ℂ V)) z) :=
    (Ne.isUnit hne).map _
  exact hz (by simpa only [sub_zero] using hu)

/-- The spectral radius of the identity endomorphism is `1` on nontrivial finite-dimensional
spaces. -/
@[simp]
theorem linearSpectralRadius_id [FiniteDimensional ℝ V] [Nontrivial V] :
    linearSpectralRadius (LinearMap.id : V →ₗ[ℝ] V) = 1 := by
  refine le_antisymm ?_ ?_
  · refine linearSpectralRadius_le_of_forall_mem zero_le_one fun z hz ↦ ?_
    rw [Dynamics.mem_complexifiedSpectrum_iff, LinearMap.baseChange_id, spectrum.mem_iff] at hz
    by_contra hne
    have hsub : z - 1 ≠ 0 := sub_ne_zero.2 fun hz1 ↦ hne (by simp [hz1])
    have hu : IsUnit (algebraMap ℂ (Module.End ℂ (TensorProduct ℝ ℂ V)) z - 1) := by
      have := (Ne.isUnit hsub).map (algebraMap ℂ (Module.End ℂ (TensorProduct ℝ ℂ V)))
      simpa using this
    exact hz hu
  · have h1 : (1 : ℂ) ∈ Dynamics.complexifiedSpectrum (LinearMap.id : V →ₗ[ℝ] V) := by
      rw [Dynamics.mem_complexifiedSpectrum_iff, LinearMap.baseChange_id, spectrum.mem_iff]
      have h0 : algebraMap ℂ (Module.End ℂ (TensorProduct ℝ ℂ V)) 1 -
          (LinearMap.id : Module.End ℂ (TensorProduct ℝ ℂ V)) = 0 := by
        rw [map_one]
        exact sub_self 1
      rw [h0]
      have hnt : Nontrivial (TensorProduct ℝ ℂ V) := by
        have hpos : 0 < Module.finrank ℝ V := Module.finrank_pos
        have hposC : 0 < Module.finrank ℂ (TensorProduct ℝ ℂ V) := by
          simpa [Module.finrank_tensorProduct] using hpos
        exact Module.finrank_pos_iff.1 hposC
      exact not_isUnit_zero
    exact le_linearSpectralRadius_of_mem h1 (by simp)

/-- Conjugation by an `ℝ`-linear equivalence preserves `linearSpectralRadius` in finite
dimensions. -/
theorem linearSpectralRadius_conj [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (e : V ≃ₗ[ℝ] W) (L : V →ₗ[ℝ] V) :
    linearSpectralRadius (e.conj L) = linearSpectralRadius L := by
  have hspec : Dynamics.complexifiedSpectrum (e.conj L) = Dynamics.complexifiedSpectrum L := by
    ext z
    simp only [Dynamics.mem_complexifiedSpectrum_iff_aeval_charpoly, LinearEquiv.charpoly_conj]
  rw [linearSpectralRadius_def, linearSpectralRadius_def, hspec]

/-- Scaling an endomorphism scales `linearSpectralRadius` by `|c|` in finite dimensions. -/
theorem linearSpectralRadius_smul [FiniteDimensional ℝ V] (c : ℝ) (L : V →ₗ[ℝ] V) :
    linearSpectralRadius (c • L) = |c| * linearSpectralRadius L := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have hsmul : (c • L).baseChange ℂ = (c : ℂ) • L.baseChange ℂ := by
    refine LinearMap.ext fun t ↦ TensorProduct.inductionOn t ?_ ?_
    · intro a v
      simp only [LinearMap.baseChange_tmul, LinearMap.smul_apply, TensorProduct.smul_tmul',
        smul_eq_mul]
      rw [← TensorProduct.smul_tmul, ← Complex.real_smul]
    · intro x y hx hy
      rw [map_add, map_add, hx, hy]
  have hmem : ∀ z : ℂ, z ∈ Dynamics.complexifiedSpectrum (c • L) ↔
      (z / (c : ℂ)) ∈ Dynamics.complexifiedSpectrum L := by
    intro z
    rw [Dynamics.mem_complexifiedSpectrum_iff, Dynamics.mem_complexifiedSpectrum_iff, hsmul,
      ← Module.End.hasEigenvalue_iff_mem_spectrum, ← Module.End.hasEigenvalue_iff_mem_spectrum,
      Module.End.hasEigenvalue_iff, Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff,
      Submodule.ne_bot_iff]
    have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc
    refine ⟨fun ⟨v, hv_mem, hv_ne⟩ ↦ ⟨v, ?_, hv_ne⟩,
      fun ⟨v, hv_mem, hv_ne⟩ ↦ ⟨v, ?_, hv_ne⟩⟩
    · rw [Module.End.mem_eigenspace_iff] at hv_mem ⊢
      rw [LinearMap.smul_apply] at hv_mem
      calc
        L.baseChange ℂ v = (c : ℂ)⁻¹ • ((c : ℂ) • L.baseChange ℂ v) := by
          rw [inv_smul_smul₀ hcC]
        _ = (c : ℂ)⁻¹ • (z • v) := by rw [hv_mem]
        _ = (z / (c : ℂ)) • v := by rw [smul_smul, div_eq_inv_mul]
    · rw [Module.End.mem_eigenspace_iff] at hv_mem ⊢
      rw [LinearMap.smul_apply, hv_mem, smul_smul, mul_div_cancel₀ _ hcC]
  refine le_antisymm ?_ ?_
  · refine linearSpectralRadius_le_of_forall_mem (mul_nonneg (abs_nonneg c)
        (linearSpectralRadius_nonneg L)) fun z hz ↦ ?_
    have hz' := (hmem z).1 hz
    have hnorm := norm_le_linearSpectralRadius_of_mem hz'
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_le_iff₀ (abs_pos.2 hc)] at hnorm
    linarith [mul_comm (|c|) (linearSpectralRadius L)]
  · by_cases hne : (Dynamics.complexifiedSpectrum L).Nonempty
    · rw [mul_comm, ← le_div_iff₀ (abs_pos.2 hc)]
      refine linearSpectralRadius_le_of_forall_mem
        (div_nonneg (linearSpectralRadius_nonneg _) (abs_nonneg c)) fun w hw ↦ ?_
      have hcw : ((c : ℂ) * w) ∈ Dynamics.complexifiedSpectrum (c • L) := by
        rw [hmem, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hc)]
        exact hw
      have hle := norm_le_linearSpectralRadius_of_mem hcw
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at hle
      exact (le_div_iff₀' (abs_pos.2 hc)).2 hle
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      have hsub : Subsingleton V := (Dynamics.complexifiedSpectrum_eq_empty_iff L).1 hne
      have hL0 : L = 0 := Subsingleton.elim L 0
      simp [hL0]

/-- On finite coordinate spaces, `linearSpectralRadius (Matrix.toLin' A)` equals
`Dynamics.realMatrixSpectralRadius A`. -/
theorem linearSpectralRadius_toLin'_eq_realMatrixSpectralRadius {ι : Type*} [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι ℝ) :
    linearSpectralRadius (Matrix.toLin' A) = Dynamics.realMatrixSpectralRadius A := by
  have hchar : ∀ z : ℂ, z ∈ Dynamics.complexifiedSpectrum (Matrix.toLin' A) ↔
      Module.End.HasEigenvalue (Matrix.toLin' (A.map Complex.ofReal)) z := by
    intro z
    have hmap : A.map Complex.ofReal = A.map Complex.ofRealHom := rfl
    rw [Dynamics.complexifiedSpectrum_toLin'_eq_spectrum_map, ← hmap,
      ← Matrix.spectrum_toLin', Module.End.hasEigenvalue_iff_mem_spectrum]
  refine le_antisymm ?_ ?_
  · refine linearSpectralRadius_le_of_forall_mem (Dynamics.realMatrixSpectralRadius_nonneg A)
        fun z hz ↦ ?_
    exact Dynamics.norm_eigenvalue_le_realMatrixSpectralRadius ((hchar z).1 hz)
  · by_contra hlt
    push Not at hlt
    have hlt' := Dynamics.realMatrixSpectralRadius_lt_of_forall_eigenvalue_lt (A := A)
      ((linearSpectralRadius_nonneg _).trans_lt hlt) fun μ hμ ↦ ?_
    · linarith
    · exact (norm_le_linearSpectralRadius_of_mem ((hchar μ).2 hμ)).trans_lt hlt

end LinearSpectralRadius

section VecFieldJacobian

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- Spatial Jacobian $\partial g / \partial y$ of a time-dependent vector field `g : E' → ℝ → E'`
at `(y, t)`. -/
noncomputable def vecFieldJacobian (g : E' → ℝ → E') (y : E') (t : ℝ) : E' →ₗ[ℝ] E' :=
  (fderiv ℝ (fun z ↦ g z t) y).toLinearMap

/-- Definitional unfolding of `vecFieldJacobian`. -/
theorem vecFieldJacobian_def (g : E' → ℝ → E') (y : E') (t : ℝ) :
    vecFieldJacobian g y t = (fderiv ℝ (fun z ↦ g z t) y).toLinearMap := by
  rfl

/-- Spectral radius $\rho(\partial g(y, t) / \partial y)$ of the spatial Jacobian at `(y, t)`. -/
noncomputable def vecFieldSpectralRadius (g : E' → ℝ → E') (y : E') (t : ℝ) : ℝ :=
  linearSpectralRadius (vecFieldJacobian g y t)

/-- Definitional unfolding of `vecFieldSpectralRadius`. -/
theorem vecFieldSpectralRadius_def (g : E' → ℝ → E') (y : E') (t : ℝ) :
    vecFieldSpectralRadius g y t = linearSpectralRadius (vecFieldJacobian g y t) := by
  rfl

/-- `vecFieldSpectralRadius` is nonnegative. -/
theorem vecFieldSpectralRadius_nonneg (g : E' → ℝ → E') (y : E') (t : ℝ) :
    0 ≤ vecFieldSpectralRadius g y t :=
  linearSpectralRadius_nonneg _

/-- Spatial Jacobian of a scalar multiple of a vector field at time `t` (for `c ≠ 0`). -/
theorem vecFieldJacobian_smul {c : ℝ} (hc : c ≠ 0) (g : E' → ℝ → E') (y : E') (t : ℝ) :
    vecFieldJacobian (fun z s ↦ c • g z s) y t = c • vecFieldJacobian g y t := by
  ext v
  simp only [vecFieldJacobian_def, ContinuousLinearMap.coe_coe, LinearMap.smul_apply]
  by_cases hd : DifferentiableAt ℝ (fun z ↦ g z t) y
  · have hfd : fderiv ℝ (fun z ↦ c • g z t) y = c • fderiv ℝ (fun z ↦ g z t) y :=
      (hd.hasFDerivAt.const_smul c).fderiv
    rw [hfd, smul_apply]
  · have hd' : ¬ DifferentiableAt ℝ (fun z ↦ c • g z t) y := by
      intro hc_d
      have : DifferentiableAt ℝ (fun z ↦ c⁻¹ • (c • g z t)) y := hc_d.const_smul c⁻¹
      have heq : (fun z ↦ c⁻¹ • (c • g z t)) = (fun z ↦ g z t) := by
        ext z; simp [inv_smul_smul₀ hc]
      rw [heq] at this
      exact hd this
    rw [fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hd']
    simp

/-- Scaling a vector field by `c ≠ 0` scales `vecFieldSpectralRadius` by `|c|` in finite
dimensions. -/
theorem vecFieldSpectralRadius_smul [FiniteDimensional ℝ E'] {c : ℝ} (hc : c ≠ 0)
    (g : E' → ℝ → E') (y : E') (t : ℝ) :
    vecFieldSpectralRadius (fun z s ↦ c • g z s) y t = |c| * vecFieldSpectralRadius g y t := by
  rw [vecFieldSpectralRadius_def, vecFieldJacobian_smul hc, linearSpectralRadius_smul,
    ← vecFieldSpectralRadius_def]

end VecFieldJacobian

/-! ### 2. Dahlquist linear stability radius -/

section StabilityRadius

/-- Stability radius $r := \sup \{|z| : z \in S\}$ of a Dahlquist linear stability domain
`S : Set ℂ`. -/
noncomputable def stabilityRadius (S : Set ℂ) : ℝ :=
  sSup ((fun z : ℂ ↦ ‖z‖) '' S)

/-- Definitional unfolding of `stabilityRadius`. -/
theorem stabilityRadius_def (S : Set ℂ) :
    stabilityRadius S = sSup ((fun z : ℂ ↦ ‖z‖) '' S) := by
  rfl

/-- `stabilityRadius S` is always nonnegative. -/
theorem stabilityRadius_nonneg (S : Set ℂ) : 0 ≤ stabilityRadius S := by
  rw [stabilityRadius_def]
  exact Real.sSup_nonneg fun r ⟨z, _, hz⟩ ↦ hz ▸ norm_nonneg z

/-- Every member of a bounded stability domain `S` has modulus at most `stabilityRadius S`. -/
theorem norm_le_stabilityRadius_of_mem {S : Set ℂ} (hS : Bornology.IsBounded S) {z : ℂ}
    (hz : z ∈ S) : ‖z‖ ≤ stabilityRadius S := by
  rw [stabilityRadius_def]
  have hbdd : BddAbove ((fun w : ℂ ↦ ‖w‖) '' S) := by
    obtain ⟨R, hR⟩ := hS.subset_closedBall (0 : ℂ)
    refine ⟨R, fun r ⟨w, hw, hr⟩ ↦ hr ▸ ?_⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using hR hw
  exact le_csSup hbdd ⟨z, hz, rfl⟩

/-- Upper bound for `stabilityRadius S`. -/
theorem stabilityRadius_le_of_forall_mem {S : Set ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hS : ∀ z ∈ S, ‖z‖ ≤ r) : stabilityRadius S ≤ r := by
  rw [stabilityRadius_def]
  exact Real.sSup_le (fun _ ⟨z, hz, hzx⟩ ↦ hzx ▸ hS z hz) hr

end StabilityRadius

/-! ### 3. Smooth and strongly convex objective class $\mathcal{S}_{\mu, L}$ -/

section ObjectiveClass

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Function class $\mathcal{S}_{\mu, L}$ of `μ`-strongly convex and `L`-smooth objectives
with respect to the Euclidean norm on `E`. -/
def SmoothStronglyConvex (μ L : ℝ) (f : E → ℝ) : Prop :=
  StrongConvexOn Set.univ μ f ∧ TauCeti.HasLipschitzGrad L f (gradient f)

/-- Definitional unfolding of `SmoothStronglyConvex`. -/
theorem smoothStronglyConvex_def (μ L : ℝ) (f : E → ℝ) :
    SmoothStronglyConvex μ L f =
      (StrongConvexOn Set.univ μ f ∧ TauCeti.HasLipschitzGrad L f (gradient f)) := by
  rfl

/-- Characterization of `SmoothStronglyConvex μ L f`. -/
@[simp, grind =]
theorem smoothStronglyConvex_iff {μ L : ℝ} {f : E → ℝ} :
    SmoothStronglyConvex μ L f ↔
      StrongConvexOn Set.univ μ f ∧ TauCeti.HasLipschitzGrad L f (gradient f) := by
  rfl

namespace SmoothStronglyConvex

/-- Extract `StrongConvexOn Set.univ μ f` from `SmoothStronglyConvex μ L f`. -/
theorem strongConvexOn {μ L : ℝ} {f : E → ℝ} (hf : SmoothStronglyConvex μ L f) :
    StrongConvexOn Set.univ μ f :=
  hf.1

/-- Extract `TauCeti.HasLipschitzGrad L f (gradient f)` from `SmoothStronglyConvex μ L f`. -/
theorem hasLipschitzGrad {μ L : ℝ} {f : E → ℝ} (hf : SmoothStronglyConvex μ L f) :
    TauCeti.HasLipschitzGrad L f (gradient f) :=
  hf.2

/-- When `μ = 0`, `SmoothStronglyConvex 0 L f` yields `ConvexOn ℝ Set.univ f`. -/
theorem convexOn {L : ℝ} {f : E → ℝ} (hf : SmoothStronglyConvex 0 L f) :
    ConvexOn ℝ Set.univ f :=
  strongConvexOn_zero.1 hf.1

/-- First-order strong-convexity inequality for `f ∈ \mathcal{S}_{\mu, L}`. -/
theorem add_inner_add_half_le {μ L : ℝ} {f : E → ℝ} (hf : SmoothStronglyConvex μ L f)
    (x y : E) : f x + ⟪gradient f x, y - x⟫ + μ / 2 * ‖y - x‖ ^ 2 ≤ f y :=
  hf.1.add_inner_add_half_le_of_hasFDerivAt (hf.2.hasFDerivAt x) y

/-- Strong monotonicity of the gradient of `f ∈ \mathcal{S}_{\mu, L}`:
`μ * ‖x - y‖ ^ 2 ≤ ⟪gradient f x - gradient f y, x - y⟫`. -/
theorem mul_norm_sub_sq_le_inner_grad_sub {μ L : ℝ} {f : E → ℝ}
    (hf : SmoothStronglyConvex μ L f) (x y : E) :
    μ * ‖x - y‖ ^ 2 ≤ ⟪gradient f x - gradient f y, x - y⟫ := by
  have h1 := hf.add_inner_add_half_le x y
  have h2 := hf.add_inner_add_half_le y x
  rw [norm_sub_rev y x] at h1
  have hsum : ⟪gradient f x, y - x⟫ + ⟪gradient f y, x - y⟫ + μ * ‖x - y‖ ^ 2 ≤ 0 := by
    linarith
  have hid : ⟪gradient f x, y - x⟫ + ⟪gradient f y, x - y⟫ =
      -⟪gradient f x - gradient f y, x - y⟫ := by
    have hyx : y - x = -(x - y) := by abel
    rw [hyx, inner_neg_right, inner_sub_left]
    ring
  linarith

/-- Quadratic lower growth at a global minimizer `xStar`. -/
theorem half_mul_norm_sub_sq_le_of_isMin {μ L : ℝ} {f : E → ℝ}
    (hf : SmoothStronglyConvex μ L f) {xStar : E} (hmin : IsMinOn f Set.univ xStar) (x : E) :
    μ / 2 * ‖x - xStar‖ ^ 2 ≤ f x - f xStar :=
  hf.1.half_mul_norm_sub_sq_le_of_isMin hmin x

/-- Polyak–Łojasiewicz inequality `2 * μ * (f x - f y) ≤ ‖gradient f x‖ ^ 2` for `0 < μ`. -/
theorem two_mul_sub_le_norm_grad_sq {μ L : ℝ} {f : E → ℝ}
    (hf : SmoothStronglyConvex μ L f) (hμ : 0 < μ) (x y : E) :
    2 * μ * (f x - f y) ≤ ‖gradient f x‖ ^ 2 := by
  have hsc := hf.add_inner_add_half_le x y
  have hcs : -⟪gradient f x, y - x⟫ ≤ ‖gradient f x‖ * ‖y - x‖ := by
    simpa [inner_neg_right, norm_sub_rev] using
      real_inner_le_norm (gradient f x) (-(y - x))
  have hsq : 0 ≤ (‖gradient f x‖ - μ * ‖y - x‖) ^ 2 := sq_nonneg _
  nlinarith

end SmoothStronglyConvex

end ObjectiveClass

/-! ### 4. Time-rescaling functions and equivalence relation (`~`) -/

section TimeRescaling

/-- A time-rescaling function `α : ℝ → ℝ` on `[0, ∞)`: `α 0 = 0`, continuous on `[0, ∞)`,
differentiable with strictly positive derivative on `(0, ∞)`, and `α(t) → ∞` as `t → ∞`. -/
def IsTimeRescaling (α : ℝ → ℝ) : Prop :=
  α 0 = 0 ∧ ContinuousOn α (Set.Ici 0) ∧
    (∀ t > 0, DifferentiableAt ℝ α t ∧ 0 < deriv α t) ∧
    Filter.Tendsto α Filter.atTop Filter.atTop

/-- Definitional unfolding of `IsTimeRescaling`. -/
theorem isTimeRescaling_def (α : ℝ → ℝ) :
    IsTimeRescaling α =
      (α 0 = 0 ∧ ContinuousOn α (Set.Ici 0) ∧
        (∀ t > 0, DifferentiableAt ℝ α t ∧ 0 < deriv α t) ∧
        Filter.Tendsto α Filter.atTop Filter.atTop) := by
  rfl

/-- Characterization of `IsTimeRescaling`. -/
@[simp, grind =]
theorem isTimeRescaling_iff {α : ℝ → ℝ} :
    IsTimeRescaling α ↔
      α 0 = 0 ∧ ContinuousOn α (Set.Ici 0) ∧
        (∀ t > 0, DifferentiableAt ℝ α t ∧ 0 < deriv α t) ∧
        Filter.Tendsto α Filter.atTop Filter.atTop := by
  rfl

namespace IsTimeRescaling

/-- `α 0 = 0`. -/
theorem map_zero {α : ℝ → ℝ} (hα : IsTimeRescaling α) : α 0 = 0 := hα.1

/-- `α` is continuous on `[0, ∞)`. -/
theorem continuousOn {α : ℝ → ℝ} (hα : IsTimeRescaling α) : ContinuousOn α (Set.Ici 0) :=
  hα.2.1

/-- `α` is differentiable at every `t > 0`. -/
theorem differentiableAt_pos {α : ℝ → ℝ} (hα : IsTimeRescaling α) {t : ℝ} (ht : 0 < t) :
    DifferentiableAt ℝ α t :=
  (hα.2.2.1 t ht).1

/-- `0 < deriv α t` for every `t > 0`. -/
theorem deriv_pos {α : ℝ → ℝ} (hα : IsTimeRescaling α) {t : ℝ} (ht : 0 < t) :
    0 < deriv α t :=
  (hα.2.2.1 t ht).2

/-- `α(t) → ∞` as `t → ∞`. -/
theorem tendsto_atTop {α : ℝ → ℝ} (hα : IsTimeRescaling α) :
    Filter.Tendsto α Filter.atTop Filter.atTop :=
  hα.2.2.2

/-- A time-rescaling function is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn {α : ℝ → ℝ} (hα : IsTimeRescaling α) : StrictMonoOn α (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) hα.continuousOn fun t ht ↦ ?_
  rw [interior_Ici] at ht
  exact hα.deriv_pos ht

/-- `α t ≥ 0` for `t ≥ 0`. -/
theorem nonneg_of_nonneg {α : ℝ → ℝ} (hα : IsTimeRescaling α) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ α t := by
  rcases ht.eq_or_lt with rfl | hpos
  · simp [hα.map_zero]
  · exact (hα.map_zero ▸ hα.strictMonoOn (Set.mem_Ici.2 le_rfl) ht hpos).le

/-- `α t > 0` for `t > 0`. -/
theorem pos_of_pos {α : ℝ → ℝ} (hα : IsTimeRescaling α) {t : ℝ} (ht : 0 < t) : 0 < α t :=
  hα.map_zero ▸ hα.strictMonoOn (Set.mem_Ici.2 le_rfl) ht.le ht

/-- `α` maps `[0, ∞)` into `[0, ∞)`. -/
theorem mapsTo_Ici {α : ℝ → ℝ} (hα : IsTimeRescaling α) :
    Set.MapsTo α (Set.Ici 0) (Set.Ici 0) :=
  fun _ ht ↦ hα.nonneg_of_nonneg ht

/-- `α` maps `(0, ∞)` into `(0, ∞)`. -/
theorem mapsTo_Ioi {α : ℝ → ℝ} (hα : IsTimeRescaling α) :
    Set.MapsTo α (Set.Ioi 0) (Set.Ioi 0) :=
  fun _ ht ↦ hα.pos_of_pos ht

/-- `α` maps `[a, ∞)` onto `[α a, ∞)` for any `a ≥ 0`. -/
theorem surjOn_Ici_of_nonneg {α : ℝ → ℝ} (hα : IsTimeRescaling α) {a : ℝ} (ha : 0 ≤ a) :
    Set.SurjOn α (Set.Ici a) (Set.Ici (α a)) := by
  intro y hy
  have hcont : ContinuousOn α (Set.Ici a) := hα.continuousOn.mono (Set.Ici_subset_Ici.2 ha)
  rcases (hy : α a ≤ y).eq_or_lt with rfl | hlt
  · exact ⟨a, (Set.mem_Ici.2 le_rfl), rfl⟩
  · have hev : ∀ᶠ t in Filter.atTop, y ≤ α t :=
      hα.tendsto_atTop.eventually (Filter.eventually_ge_atTop y)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨B, hB⟩ := hev
    let b := max a B
    have hb : a ≤ b := le_max_left a B
    have hcont_ab : ContinuousOn α (Set.Icc a b) := hcont.mono Set.Icc_subset_Ici_self
    have hy_mem : y ∈ Set.Icc (α a) (α b) := ⟨hlt.le, hB b (le_max_right a B)⟩
    obtain ⟨t, ht_mem, rfl⟩ := intermediate_value_Icc hb hcont_ab hy_mem
    exact ⟨t, ht_mem.1, rfl⟩

/-- `α` maps `[0, ∞)` onto `[0, ∞)`. -/
theorem surjOn_Ici {α : ℝ → ℝ} (hα : IsTimeRescaling α) :
    Set.SurjOn α (Set.Ici 0) (Set.Ici 0) := by
  simpa [hα.map_zero] using hα.surjOn_Ici_of_nonneg le_rfl

/-- Under a time-rescaling `α`, `Filter.map α atTop = atTop`. -/
theorem map_atTop {α : ℝ → ℝ} (hα : IsTimeRescaling α) :
    Filter.map α Filter.atTop = Filter.atTop := by
  refine le_antisymm hα.tendsto_atTop ?_
  intro s hs
  rw [Filter.mem_map, Filter.mem_atTop_sets] at hs
  obtain ⟨T, hT⟩ := hs
  rw [Filter.mem_atTop_sets]
  refine ⟨α (max T 0), fun u hu ↦ ?_⟩
  obtain ⟨t, ht, rfl⟩ := hα.surjOn_Ici_of_nonneg (le_max_right T 0) hu
  exact hT t ((le_max_left T 0).trans ht)

/-- The identity `fun t ↦ t` is a time-rescaling. -/
theorem id : IsTimeRescaling (fun t ↦ t) := by
  refine ⟨rfl, continuousOn_id, fun t _ ↦ ⟨differentiableAt_id, ?_⟩, tendsto_id⟩
  simp

/-- Positive linear scaling `fun t ↦ c * t` is a time-rescaling for `0 < c`. -/
theorem linear {c : ℝ} (hc : 0 < c) : IsTimeRescaling (fun t ↦ c * t) := by
  refine ⟨by simp, (continuous_const.mul continuous_id).continuousOn, fun t _ ↦ ?_, ?_⟩
  · have hd : HasDerivAt (fun s : ℝ ↦ c * s) c t := by simpa using (hasDerivAt_id t).const_mul c
    exact ⟨hd.differentiableAt, by simpa [hd.deriv] using hc⟩
  · exact Filter.Tendsto.const_mul_atTop hc tendsto_id

/-- Time-rescalings are closed under composition. -/
theorem comp {α β : ℝ → ℝ} (hα : IsTimeRescaling α) (hβ : IsTimeRescaling β) :
    IsTimeRescaling (fun t ↦ α (β t)) := by
  refine ⟨by simp [hβ.map_zero, hα.map_zero],
    hα.continuousOn.comp hβ.continuousOn hβ.mapsTo_Ici, fun t ht ↦ ?_,
    hα.tendsto_atTop.comp hβ.tendsto_atTop⟩
  have hβt : 0 < β t := hβ.pos_of_pos ht
  have hdα := (hα.differentiableAt_pos hβt).hasDerivAt
  have hdβ := (hβ.differentiableAt_pos ht).hasDerivAt
  have hcomp : HasDerivAt (fun s ↦ α (β s)) (deriv α (β t) * deriv β t) t :=
    hdα.comp t hdβ
  refine ⟨hcomp.differentiableAt, ?_⟩
  rw [hcomp.deriv]
  exact mul_pos (hα.deriv_pos hβt) (hβ.deriv_pos ht)

/-- Every time-rescaling `α` admits a time-rescaling inverse `β` on `[0, ∞)` satisfying the
inverse derivative formula `deriv β u = (deriv α (β u))⁻¹` for `u > 0`. -/
theorem exists_inv {α : ℝ → ℝ} (hα : IsTimeRescaling α) :
    ∃ β : ℝ → ℝ, IsTimeRescaling β ∧
      (∀ t ≥ 0, β (α t) = t) ∧ (∀ u ≥ 0, α (β u) = u) ∧
      (∀ u > 0, deriv β u = (deriv α (β u))⁻¹) := by
  classical
  let β : ℝ → ℝ := fun u ↦ if hu : 0 ≤ u then
    Classical.choose (hα.surjOn_Ici hu) else 0
  have hβ_spec : ∀ u ≥ 0, β u ∈ Set.Ici (0 : ℝ) ∧ α (β u) = u := by
    intro u hu
    simp only [β, hu, ↓reduceDIte]
    exact Classical.choose_spec (hα.surjOn_Ici hu)
  have hβ_zero : β 0 = 0 := by
    have h0 := (hβ_spec 0 le_rfl).1
    have h1 := (hβ_spec 0 le_rfl).2
    exact hα.strictMonoOn.injOn h0 (Set.mem_Ici.2 le_rfl) (h1.trans hα.map_zero.symm)
  have hβ_left : ∀ t ≥ 0, β (α t) = t := fun t ht ↦
    hα.strictMonoOn.injOn (hβ_spec (α t) (hα.nonneg_of_nonneg ht)).1 ht
      (hβ_spec (α t) (hα.nonneg_of_nonneg ht)).2
  have hβ_mono : StrictMonoOn β (Set.Ici 0) := by
    intro u₁ hu₁ u₂ hu₂ hlt
    by_contra hge
    push Not at hge
    have ha := hα.strictMonoOn.monotoneOn (hβ_spec u₂ hu₂).1 (hβ_spec u₁ hu₁).1 hge
    rw [(hβ_spec u₂ hu₂).2, (hβ_spec u₁ hu₁).2] at ha
    exact hlt.not_ge ha
  have hβ_cont : ContinuousOn β (Set.Ici 0) := by
    intro u₀ hu₀
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    let t₂ : ℝ := β u₀ + ε
    have ht₂_nonneg : 0 ≤ t₂ := by
      have : 0 ≤ β u₀ := (hβ_spec u₀ hu₀).1
      linarith
    have hu_lt₂ : u₀ < α t₂ := by
      rw [← (hβ_spec u₀ hu₀).2]
      exact hα.strictMonoOn (hβ_spec u₀ hu₀).1 ht₂_nonneg (by linarith)
    rcases (hu₀ : 0 ≤ u₀).eq_or_lt with rfl | hu₀_pos
    · refine ⟨α t₂ - 0, sub_pos.2 hu_lt₂, fun u hu hdist ↦ ?_⟩
      have hβu_nonneg : 0 ≤ β u := (hβ_spec u hu).1
      have hlt_u : u < α t₂ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hu] at hdist
        linarith
      have hlt_β : β u < t₂ := by
        rw [← hβ_left t₂ ht₂_nonneg]
        exact hβ_mono hu (hα.nonneg_of_nonneg ht₂_nonneg) hlt_u
      rw [Real.dist_eq, hβ_zero, sub_zero, abs_of_nonneg hβu_nonneg]
      linarith [show t₂ = ε by simp [t₂, hβ_zero]]
    · have hβu₀_pos : 0 < β u₀ := by
        rw [← hβ_zero]
        exact hβ_mono (Set.mem_Ici.2 le_rfl) hu₀ hu₀_pos
      let t₁ : ℝ := max 0 (β u₀ - ε / 2)
      have ht₁_nonneg : 0 ≤ t₁ := le_max_left _ _
      have ht₁_lt : t₁ < β u₀ := max_lt hβu₀_pos (by linarith)
      have hu_gt₁ : α t₁ < u₀ := by
        rw [← (hβ_spec u₀ hu₀).2]
        exact hα.strictMonoOn ht₁_nonneg (hβ_spec u₀ hu₀).1 ht₁_lt
      refine ⟨min (α t₂ - u₀) (u₀ - α t₁), lt_min (sub_pos.2 hu_lt₂) (sub_pos.2 hu_gt₁),
        fun u hu hdist ↦ ?_⟩
      rw [Real.dist_eq, abs_lt] at hdist
      have h1 : α t₁ < u := by linarith [min_le_right (α t₂ - u₀) (u₀ - α t₁)]
      have h2 : u < α t₂ := by linarith [min_le_left (α t₂ - u₀) (u₀ - α t₁)]
      have hb1 : t₁ < β u := by
        rw [← hβ_left t₁ ht₁_nonneg]
        exact hβ_mono (hα.nonneg_of_nonneg ht₁_nonneg) hu h1
      have hb2 : β u < t₂ := by
        rw [← hβ_left t₂ ht₂_nonneg]
        exact hβ_mono hu (hα.nonneg_of_nonneg ht₂_nonneg) h2
      rw [Real.dist_eq, abs_lt]
      refine ⟨?_, ?_⟩
      · have : β u₀ - ε / 2 ≤ t₁ := le_max_right _ _
        linarith
      · linarith
  have hβ_deriv : ∀ u > 0, HasDerivAt β (deriv α (β u))⁻¹ u := by
    intro u hu
    have hβu_pos : 0 < β u := by
      rw [← hβ_zero]
      exact hβ_mono (Set.mem_Ici.2 le_rfl) hu.le hu
    have hcont_at : ContinuousAt β u := hβ_cont.continuousAt (Ici_mem_nhds hu)
    have hdα := (hα.differentiableAt_pos hβu_pos).hasDerivAt
    have hdα_ne : deriv α (β u) ≠ 0 := (hα.deriv_pos hβu_pos).ne'
    have hev : ∀ᶠ y in 𝓝 u, α (β y) = y := by
      filter_upwards [Ioi_mem_nhds hu] with y hy
      exact (hβ_spec y hy.le).2
    exact hdα.of_local_left_inverse hcont_at hdα_ne hev
  have hβ_top : Filter.Tendsto β Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro M
    refine ⟨α (max M 0), fun u hu ↦ ?_⟩
    have hu0 : 0 ≤ u := (hα.nonneg_of_nonneg (le_max_right M 0)).trans hu
    have hle : max M 0 ≤ β u := by
      rw [← hβ_left (max M 0) (le_max_right M 0)]
      exact hβ_mono.monotoneOn (hα.nonneg_of_nonneg (le_max_right M 0)) hu0 hu
    exact (le_max_left M 0).trans hle
  refine ⟨β, ⟨hβ_zero, hβ_cont, fun u hu ↦ ?_, hβ_top⟩, hβ_left,
    fun u hu ↦ (hβ_spec u hu).2, fun u hu ↦ (hβ_deriv u hu).deriv⟩
  have hβu_pos : 0 < β u := by
    rw [← hβ_zero]
    exact hβ_mono (Set.mem_Ici.2 le_rfl) hu.le hu
  exact ⟨(hβ_deriv u hu).differentiableAt, by
    rw [(hβ_deriv u hu).deriv]
    exact inv_pos.2 (hα.deriv_pos hβu_pos)⟩

end IsTimeRescaling

/-- Rescaled vector field $\hat{g}[f](y, t) = \dot{\alpha}(t) g[f](y, \alpha(t))$. -/
noncomputable def rescaledVecField {E E' : Type*} [SMul ℝ E']
    (α : ℝ → ℝ) (g : (E → ℝ) → E' → ℝ → E') : (E → ℝ) → E' → ℝ → E' :=
  fun f y t ↦ deriv α t • g f y (α t)

/-- Definitional unfolding of `rescaledVecField`. -/
theorem rescaledVecField_def {E E' : Type*} [SMul ℝ E']
    (α : ℝ → ℝ) (g : (E → ℝ) → E' → ℝ → E') :
    rescaledVecField α g = fun f y t ↦ deriv α t • g f y (α t) := by
  rfl

/-- Pointwise evaluation of `rescaledVecField`. -/
@[simp, grind =]
theorem rescaledVecField_apply {E E' : Type*} [SMul ℝ E']
    (α : ℝ → ℝ) (g : (E → ℝ) → E' → ℝ → E') (f : E → ℝ) (y : E') (t : ℝ) :
    rescaledVecField α g f y t = deriv α t • g f y (α t) := by
  rfl

/-- Time-rescaling equivalence `g₁ ~ g₂` on `ℱ`: there exists a time-rescaling `α` such that
`g₁[f](y, t) = deriv α t • g₂[f](y, α t)` for all `f ∈ ℱ`, `t > 0`, and `y : E'`. -/
def TimeRescalingEquiv {E E' : Type*} [SMul ℝ E'] (ℱ : Set (E → ℝ))
    (g₁ g₂ : (E → ℝ) → E' → ℝ → E') : Prop :=
  ∃ α : ℝ → ℝ, IsTimeRescaling α ∧
    ∀ f ∈ ℱ, ∀ t > 0, ∀ y : E', g₁ f y t = deriv α t • g₂ f y (α t)

/-- Definitional unfolding of `TimeRescalingEquiv`. -/
theorem timeRescalingEquiv_def {E E' : Type*} [SMul ℝ E'] (ℱ : Set (E → ℝ))
    (g₁ g₂ : (E → ℝ) → E' → ℝ → E') :
    TimeRescalingEquiv ℱ g₁ g₂ =
      (∃ α : ℝ → ℝ, IsTimeRescaling α ∧
        ∀ f ∈ ℱ, ∀ t > 0, ∀ y : E', g₁ f y t = deriv α t • g₂ f y (α t)) := by
  rfl

/-- Characterization of `TimeRescalingEquiv`. -/
@[simp, grind =]
theorem timeRescalingEquiv_iff {E E' : Type*} [SMul ℝ E'] (ℱ : Set (E → ℝ))
    (g₁ g₂ : (E → ℝ) → E' → ℝ → E') :
    TimeRescalingEquiv ℱ g₁ g₂ ↔
      ∃ α : ℝ → ℝ, IsTimeRescaling α ∧
        ∀ f ∈ ℱ, ∀ t > 0, ∀ y : E', g₁ f y t = deriv α t • g₂ f y (α t) := by
  rfl

/-- `TimeRescalingEquiv ℱ` is an equivalence relation on vector-field mappings. -/
theorem timeRescalingEquiv_equivalence {E E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (ℱ : Set (E → ℝ)) : Equivalence (TimeRescalingEquiv (E' := E') ℱ) where
  refl g := ⟨fun t ↦ t, IsTimeRescaling.id, fun _ _ t _ y ↦ by simp⟩
  symm {g₁ g₂} h := by
    obtain ⟨α, hα, hrel⟩ := h
    obtain ⟨β, hβ, _, hαβ, hderiv⟩ := hα.exists_inv
    refine ⟨β, hβ, fun f hf u hu y ↦ ?_⟩
    have hβu : 0 < β u := hβ.pos_of_pos hu
    have heq := hrel f hf (β u) hβu y
    rw [hαβ u hu.le] at heq
    have hda : deriv α (β u) ≠ 0 := (hα.deriv_pos hβu).ne'
    calc
      g₂ f y u = (deriv α (β u))⁻¹ • (deriv α (β u) • g₂ f y u) := by
        rw [inv_smul_smul₀ hda]
      _ = deriv β u • g₁ f y (β u) := by rw [← heq, hderiv u hu]
  trans {g₁ g₂ g₃} h₁₂ h₂₃ := by
    obtain ⟨α, hα, h12⟩ := h₁₂
    obtain ⟨β, hβ, h23⟩ := h₂₃
    refine ⟨fun t ↦ β (α t), hβ.comp hα, fun f hf t ht y ↦ ?_⟩
    have hαt : 0 < α t := hα.pos_of_pos ht
    have hcomp : HasDerivAt (fun s ↦ β (α s)) (deriv β (α t) * deriv α t) t :=
      (hβ.differentiableAt_pos hαt).hasDerivAt.comp t
        (hα.differentiableAt_pos ht).hasDerivAt
    rw [hcomp.deriv, h12 f hf t ht y, h23 f hf (α t) hαt y, smul_smul, mul_comm]

end TimeRescaling

/-! ### 5. ODE solutions, $c$-essential dynamics, and essential rates -/

section EssentialDynamics

section NormedSol

variable {E E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- Global solution of $\dot{y} = v(y, t)$ with initial condition $y(0) = y_0$ on `[0, ∞)`:
`y 0 = y₀`, continuous at `0` from the right, and satisfying `IsIntegralCurveOn` on `(0, ∞)`. -/
def IsOdeSolution (v : E' → ℝ → E') (y₀ : E') (y : ℝ → E') : Prop :=
  y 0 = y₀ ∧ ContinuousWithinAt y (Set.Ici 0) 0 ∧
    IsIntegralCurveOn y (fun t z ↦ v z t) (Set.Ioi 0)

/-- Definitional unfolding of `IsOdeSolution`. -/
theorem isOdeSolution_def (v : E' → ℝ → E') (y₀ : E') (y : ℝ → E') :
    IsOdeSolution v y₀ y =
      (y 0 = y₀ ∧ ContinuousWithinAt y (Set.Ici 0) 0 ∧
        IsIntegralCurveOn y (fun t z ↦ v z t) (Set.Ioi 0)) := by
  rfl

/-- Characterization of `IsOdeSolution`. -/
@[simp, grind =]
theorem isOdeSolution_iff {v : E' → ℝ → E'} {y₀ : E'} {y : ℝ → E'} :
    IsOdeSolution v y₀ y ↔
      y 0 = y₀ ∧ ContinuousWithinAt y (Set.Ici 0) 0 ∧
        IsIntegralCurveOn y (fun t z ↦ v z t) (Set.Ioi 0) := by
  rfl

/-- Global well-posedness of `g` on `ℱ × 𝒱` with associated solution family `sol`: for each
`(f, y₀) ∈ ℱ × 𝒱`, `sol f y₀` is the unique global solution on `[0, ∞)`. -/
def IsWellPosedOn (ℱ : Set (E → ℝ)) (𝒱 : Set E')
    (g : (E → ℝ) → E' → ℝ → E') (sol : (E → ℝ) → E' → ℝ → E') : Prop :=
  ∀ f ∈ ℱ, ∀ y₀ ∈ 𝒱,
    IsOdeSolution (g f) y₀ (sol f y₀) ∧
      ∀ y : ℝ → E', IsOdeSolution (g f) y₀ y → Set.EqOn y (sol f y₀) (Set.Ici 0)

/-- Definitional unfolding of `IsWellPosedOn`. -/
theorem isWellPosedOn_def (ℱ : Set (E → ℝ)) (𝒱 : Set E')
    (g : (E → ℝ) → E' → ℝ → E') (sol : (E → ℝ) → E' → ℝ → E') :
    IsWellPosedOn ℱ 𝒱 g sol =
      (∀ f ∈ ℱ, ∀ y₀ ∈ 𝒱,
        IsOdeSolution (g f) y₀ (sol f y₀) ∧
          ∀ y : ℝ → E', IsOdeSolution (g f) y₀ y → Set.EqOn y (sol f y₀) (Set.Ici 0)) := by
  rfl

/-- Time-rescaling an ODE solution `y` via `α` yields a solution of `rescaledVecField α v`. -/
theorem isOdeSolution_comp_timeRescaling {v : E' → ℝ → E'} {y₀ : E'} {y : ℝ → E'}
    {α : ℝ → ℝ} (hy : IsOdeSolution v y₀ y) (hα : IsTimeRescaling α) :
    IsOdeSolution (fun z t ↦ deriv α t • v z (α t)) y₀ (fun t ↦ y (α t)) := by
  refine ⟨by simp [hα.map_zero, hy.1], ?_, ?_⟩
  · have hcont_α : ContinuousWithinAt α (Set.Ici 0) 0 := hα.continuousOn 0 (Set.mem_Ici.2 le_rfl)
    have hy0 : ContinuousWithinAt y (Set.Ici 0) (α 0) := by simpa [hα.map_zero] using hy.2.1
    exact hy0.comp hcont_α hα.mapsTo_Ici
  · intro t ht
    have hαt : 0 < α t := hα.pos_of_pos ht
    have hdy : HasDerivAt y (v (y (α t)) (α t)) (α t) :=
      (hy.2.2 (α t) hαt).hasDerivAt (Ioi_mem_nhds hαt)
    have hdα : HasDerivAt α (deriv α t) t := (hα.differentiableAt_pos ht).hasDerivAt
    exact (hdy.scomp t hdα).hasDerivWithinAt

/-- Solutions of time-rescaled well-posed dynamics satisfy `sol₁ f y₀ t = sol₂ f y₀ (α t)` for
all `t ≥ 0`. -/
theorem sol_eq_comp_timeRescaling {ℱ : Set (E → ℝ)} {𝒱 : Set E'}
    {g₁ g₂ : (E → ℝ) → E' → ℝ → E'} {sol₁ sol₂ : (E → ℝ) → E' → ℝ → E'}
    (hw₁ : IsWellPosedOn ℱ 𝒱 g₁ sol₁) (hw₂ : IsWellPosedOn ℱ 𝒱 g₂ sol₂)
    {α : ℝ → ℝ} (hα : IsTimeRescaling α)
    (hrel : ∀ f ∈ ℱ, ∀ t > 0, ∀ y : E', g₁ f y t = deriv α t • g₂ f y (α t))
    {f : E → ℝ} (hf : f ∈ ℱ) {y₀ : E'} (hy₀ : y₀ ∈ 𝒱) {t : ℝ} (ht : 0 ≤ t) :
    sol₁ f y₀ t = sol₂ f y₀ (α t) := by
  have hsol_comp := isOdeSolution_comp_timeRescaling (hw₂ f hf y₀ hy₀).1 hα
  have hsol₁ : IsOdeSolution (g₁ f) y₀ (fun s ↦ sol₂ f y₀ (α s)) := by
    refine ⟨hsol_comp.1, hsol_comp.2.1, fun s hs ↦ ?_⟩
    have hd := hsol_comp.2.2 s hs
    simpa [hrel f hf s hs (sol₂ f y₀ (α s))] using hd
  exact (hw₁ f hf y₀ hy₀).2 (fun s ↦ sol₂ f y₀ (α s)) hsol₁ ht |>.symm

/-- Subset $\mathcal{L}_g \subseteq \mathcal{F} \times \mathcal{V}$ of pairs `(f, y₀)` for
which $\lim_{t \to \infty} \rho(\partial g[f](y_{g[f], y_0}(t), t) / \partial y)$ exists. -/
def convergingDomain (ℱ : Set (E → ℝ)) (𝒱 : Set E')
    (g : (E → ℝ) → E' → ℝ → E') (sol : (E → ℝ) → E' → ℝ → E') :
    Set ((E → ℝ) × E') :=
  {p | p.1 ∈ ℱ ∧ p.2 ∈ 𝒱 ∧
    ∃ l : ℝ, Filter.Tendsto
      (fun t ↦ vecFieldSpectralRadius (g p.1) (sol p.1 p.2 t) t)
      Filter.atTop (𝓝 l)}

/-- Definitional unfolding of `convergingDomain`. -/
theorem convergingDomain_def (ℱ : Set (E → ℝ)) (𝒱 : Set E')
    (g : (E → ℝ) → E' → ℝ → E') (sol : (E → ℝ) → E' → ℝ → E') :
    convergingDomain ℱ 𝒱 g sol =
      {p | p.1 ∈ ℱ ∧ p.2 ∈ 𝒱 ∧
        ∃ l : ℝ, Filter.Tendsto
          (fun t ↦ vecFieldSpectralRadius (g p.1) (sol p.1 p.2 t) t)
          Filter.atTop (𝓝 l)} := by
  rfl

/-- Membership characterization for `convergingDomain`. -/
@[simp, grind =]
theorem mem_convergingDomain_iff {ℱ : Set (E → ℝ)} {𝒱 : Set E'}
    {g : (E → ℝ) → E' → ℝ → E'} {sol : (E → ℝ) → E' → ℝ → E'} {p : (E → ℝ) × E'} :
    p ∈ convergingDomain ℱ 𝒱 g sol ↔
      p.1 ∈ ℱ ∧ p.2 ∈ 𝒱 ∧
        ∃ l : ℝ, Filter.Tendsto
          (fun t ↦ vecFieldSpectralRadius (g p.1) (sol p.1 p.2 t) t)
          Filter.atTop (𝓝 l) := by
  rfl

/-- Condition `\label{def:ed}`: `g` (with solution `sol`) is `$c$-essential` on `ℱ × 𝒱` if
`c > 0`, `ℒ_g` is nonempty, and both suprema in `\eqref{cond:sup}` equal `(c : ℝ≥0∞)`. Using
`ℝ≥0∞` avoids `ℝ`-valued `limsup`/`sSup` default values on unbounded trajectories. -/
def IsEssentialDynamics (ℱ : Set (E → ℝ)) (𝒱 : Set E')
    (g : (E → ℝ) → E' → ℝ → E') (sol : (E → ℝ) → E' → ℝ → E') (c : ℝ) : Prop :=
  0 < c ∧
    (convergingDomain ℱ 𝒱 g sol).Nonempty ∧
    (⨆ f ∈ ℱ, ⨆ y₀ ∈ 𝒱,
      Filter.limsup (fun t ↦ ENNReal.ofReal (vecFieldSpectralRadius (g f) (sol f y₀ t) t))
        Filter.atTop) = ENNReal.ofReal c ∧
    (⨆ p ∈ convergingDomain ℱ 𝒱 g sol,
      Filter.limsup (fun t ↦ ENNReal.ofReal (vecFieldSpectralRadius (g p.1) (sol p.1 p.2 t) t))
        Filter.atTop) = ENNReal.ofReal c

/-- Definitional unfolding of `IsEssentialDynamics`. -/
theorem isEssentialDynamics_def (ℱ : Set (E → ℝ)) (𝒱 : Set E')
    (g : (E → ℝ) → E' → ℝ → E') (sol : (E → ℝ) → E' → ℝ → E') (c : ℝ) :
    IsEssentialDynamics ℱ 𝒱 g sol c =
      (0 < c ∧
        (convergingDomain ℱ 𝒱 g sol).Nonempty ∧
        (⨆ f ∈ ℱ, ⨆ y₀ ∈ 𝒱,
          Filter.limsup (fun t ↦ ENNReal.ofReal (vecFieldSpectralRadius (g f) (sol f y₀ t) t))
            Filter.atTop) = ENNReal.ofReal c ∧
        (⨆ p ∈ convergingDomain ℱ 𝒱 g sol,
          Filter.limsup (fun t ↦ ENNReal.ofReal (vecFieldSpectralRadius (g p.1) (sol p.1 p.2 t) t))
            Filter.atTop) = ENNReal.ofReal c) := by
  rfl

/-- Remark `\label{rem:ed}`: since $\mathcal{L}_g \subseteq \mathcal{F} \times \mathcal{V}$,
the supremum over $\mathcal{L}_g$ is always at most the supremum over
$\mathcal{F} \times \mathcal{V}$. -/
theorem sup_convergingDomain_le_sup_all (ℱ : Set (E → ℝ)) (𝒱 : Set E')
    (g : (E → ℝ) → E' → ℝ → E') (sol : (E → ℝ) → E' → ℝ → E') :
    (⨆ p ∈ convergingDomain ℱ 𝒱 g sol,
      Filter.limsup (fun t ↦ ENNReal.ofReal (vecFieldSpectralRadius (g p.1) (sol p.1 p.2 t) t))
        Filter.atTop) ≤
      (⨆ f ∈ ℱ, ⨆ y₀ ∈ 𝒱,
        Filter.limsup (fun t ↦ ENNReal.ofReal (vecFieldSpectralRadius (g f) (sol f y₀ t) t))
          Filter.atTop) := by
  refine iSup₂_le fun p hp ↦ ?_
  exact le_iSup₂_of_le p.1 hp.1 (le_iSup₂_of_le p.2 hp.2.1 le_rfl)

/-- Sufficient criterion for `IsEssentialDynamics` corresponding to inequalities
`\eqref{cond:ed:ub}` and `\eqref{cond:ed:lb}`. -/
theorem isEssentialDynamics_of_ub_of_lb {ℱ : Set (E → ℝ)} {𝒱 : Set E'}
    {g : (E → ℝ) → E' → ℝ → E'} {sol : (E → ℝ) → E' → ℝ → E'} {c : ℝ}
    (hc : 0 < c) (hne : (convergingDomain ℱ 𝒱 g sol).Nonempty)
    (hub : ∀ f ∈ ℱ, ∀ y₀ ∈ 𝒱,
      Filter.limsup (fun t ↦ ENNReal.ofReal (vecFieldSpectralRadius (g f) (sol f y₀ t) t))
        Filter.atTop ≤ ENNReal.ofReal c)
    (hlb : ENNReal.ofReal c ≤ ⨆ p ∈ convergingDomain ℱ 𝒱 g sol,
      Filter.limsup (fun t ↦ ENNReal.ofReal (vecFieldSpectralRadius (g p.1) (sol p.1 p.2 t) t))
        Filter.atTop) :
    IsEssentialDynamics ℱ 𝒱 g sol c := by
  have hsup_le :
      (⨆ f ∈ ℱ, ⨆ y₀ ∈ 𝒱,
        Filter.limsup (fun t ↦ ENNReal.ofReal (vecFieldSpectralRadius (g f) (sol f y₀ t) t))
          Filter.atTop) ≤ ENNReal.ofReal c :=
    iSup₂_le fun f hf ↦ iSup₂_le fun y₀ hy₀ ↦ hub f hf y₀ hy₀
  have hgen := sup_convergingDomain_le_sup_all ℱ 𝒱 g sol
  refine ⟨hc, hne, le_antisymm hsup_le (hlb.trans hgen),
    le_antisymm (hgen.trans hsup_le) hlb⟩

end NormedSol

/-- Definition `\label{def:ec}` (worst-case rate): `β_c` is a worst-case rate for `sol_c` with
respect to indicator `Φ` on `ℱ × 𝒱` if `Φ f (sol_c f y₀) t ≤ β_c t` holds for all
`(f, y₀) ∈ ℱ × 𝒱` and sufficiently large `t > 0`. -/
def IsWorstCaseRate {E E' : Type*} (ℱ : Set (E → ℝ)) (𝒱 : Set E')
    (sol : (E → ℝ) → E' → ℝ → E')
    (Φ : (E → ℝ) → (ℝ → E') → ℝ → ℝ) (β : ℝ → ℝ) : Prop :=
  ∀ f ∈ ℱ, ∀ y₀ ∈ 𝒱, ∃ T > 0, ∀ t ≥ T, Φ f (sol f y₀) t ≤ β t

/-- Definitional unfolding of `IsWorstCaseRate`. -/
theorem isWorstCaseRate_def {E E' : Type*} (ℱ : Set (E → ℝ)) (𝒱 : Set E')
    (sol : (E → ℝ) → E' → ℝ → E')
    (Φ : (E → ℝ) → (ℝ → E') → ℝ → ℝ) (β : ℝ → ℝ) :
    IsWorstCaseRate ℱ 𝒱 sol Φ β =
      (∀ f ∈ ℱ, ∀ y₀ ∈ 𝒱, ∃ T > 0, ∀ t ≥ T, Φ f (sol f y₀) t ≤ β t) := by
  rfl

/-- Characterization of `IsWorstCaseRate`. -/
@[simp, grind =]
theorem isWorstCaseRate_iff {E E' : Type*} (ℱ : Set (E → ℝ)) (𝒱 : Set E')
    (sol : (E → ℝ) → E' → ℝ → E')
    (Φ : (E → ℝ) → (ℝ → E') → ℝ → ℝ) (β : ℝ → ℝ) :
    IsWorstCaseRate ℱ 𝒱 sol Φ β ↔
      ∀ f ∈ ℱ, ∀ y₀ ∈ 𝒱, ∃ T > 0, ∀ t ≥ T, Φ f (sol f y₀) t ≤ β t := by
  rfl

/-- Essential convergence rate `t ↦ β_c (t / c)` associated to a worst-case rate `β_c` of a
`c`-essential dynamics. -/
noncomputable def essentialRate (β : ℝ → ℝ) (c t : ℝ) : ℝ :=
  β (t / c)

/-- Definitional unfolding of `essentialRate`. -/
theorem essentialRate_def (β : ℝ → ℝ) (c t : ℝ) :
    essentialRate β c t = β (t / c) := by
  rfl

/-- Pointwise evaluation of `essentialRate`. -/
@[simp, grind =]
theorem essentialRate_apply (β : ℝ → ℝ) (c t : ℝ) :
    essentialRate β c t = β (t / c) := by
  rfl

end EssentialDynamics

end Papers.arxiv_2512_23317
