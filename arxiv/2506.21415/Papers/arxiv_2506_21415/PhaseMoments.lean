module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. W. Burby, D. A. Kaltsas, P. J. Morrison,
   E. Tassi, G. N. Throumoulopoulos, "Hamiltonian formulation of the quasineutral Vlasov-Poisson
   system", arXiv:2506.21415 (v2), https://arxiv.org/abs/2506.21415. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2506_21415.PhaseSpace

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.PDE.HeatKernel.Bounds
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Velocity Moments, Parametric Differentiation, Shifts, and Maxwellians

This module develops velocity integration, moments, velocity shifts, and Gaussian/Maxwellian
equilibria on the kinetic phase space $\mathbb{T}^2 \times \mathbb{R}^2$ for the Hamiltonian
formulation of the magnetized quasineutral Vlasov-Poisson system (`arXiv:2506.21415v2`). It proves
integrability and Fubini swap on $\mathbb{T}^2 \times \mathbb{R}^2$, spatial differentiation under
$\int d\bm{\xi}$, smoothness of conditional velocity moments $\langle Q \rangle$, velocity
integration by parts, regularity and chain-rule identities for the velocity-shift pullback
$\tau_{\bm{u}}^*$, local Maxwellian moment identities, and non-degeneracy of the kinetic
phase-space $L^2$ pairing.

## Main declarations

* `Papers.«arxiv-2506.21415».IsSchwartzPhase.integrable_vel`,
  `Papers.«arxiv-2506.21415».IsSchwartzPhase.integrable_prod`,
  `Papers.«arxiv-2506.21415».integral_torus_vel_comm`: velocity and product integrability and
  Fubini swap on $\mathbb{T}^2 \times \mathbb{R}^2$.
* `Papers.«arxiv-2506.21415».velMoment`, `Papers.«arxiv-2506.21415».velVecMoment`,
  `Papers.«arxiv-2506.21415».velDensity`, `Papers.«arxiv-2506.21415».velMomentum`,
  `Papers.«arxiv-2506.21415».velMeanVec`, `Papers.«arxiv-2506.21415».velSecondMoment`:
  velocity moments $\langle Q \rangle$, differentiation under $\int d\bm{\xi}$
  (`torusPartial_integral_vel`, `torusPartial_velMoment`), and velocity integration by parts
  (`integral_velPartial_mul`, `integral_velPartial_eq_zero`, `integral_velDiv_eq_zero`).
* `Papers.«arxiv-2506.21415».velShift`: velocity-shift pullback
  $(\tau_{\bm{u}}^* h)(\bm{q}, \bm{v}) = h(\bm{q}, \bm{v} - \bm{u}(\bm{q}))$ and its algebraic,
  regularity, integral-invariance, and chain-rule identities.
* `Papers.«arxiv-2506.21415».phaseGaussian`, `Papers.«arxiv-2506.21415».localMaxwellian`,
  `Papers.«arxiv-2506.21415».unitMaxwellian`,
  `Papers.«arxiv-2506.21415».eq_zero_of_phase_integral_mul_eq_zero`: Gaussian and local Maxwellian
  equilibria and non-degeneracy of the phase-space pairing.

## Source correspondence

* `manuscript.tex:129, 214, 231, 238, 242, 280-282`: moments $\int f\,d\bm{v}$,
  $\int \bm{v} f\,d\bm{v}$, $\langle Q \rangle = \int Q\,\varrho\,d\bm{\xi}$,
  $\langle\bm{\xi}\rangle$, $\langle\bm{\xi}\bm{\xi}\rangle$, and the velocity shift
  $\tau_{\bm{u}}^*$.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_21415

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace Nat

/-! ### 1. Integrability, Velocity Moments, Parametric Differentiation, and Velocity IBP -/

private lemma integrable_inv_one_add_norm_cube :
    Integrable (fun v : Vec2 ↦ (1 + ‖v‖) ^ (-3 : ℝ)) volume := by
  have hdim : (Module.finrank ℝ Vec2 : ℝ) < 3 := by
    rw [finrank_euclideanSpace_fin]
    norm_num
  exact integrable_one_add_norm hdim

private lemma exists_uniform_vel_dominator {f : PhaseFn} (hf : IsSchwartzPhase f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Torus2, ∀ v : Vec2, ‖f z v‖ ≤ C * (1 + ‖v‖) ^ (-3 : ℝ) := by
  obtain ⟨C, hC0, hC⟩ := ((isSchwartzPhase_iff f).mp hf).2 0 3
  refine ⟨C, hC0, fun z v ↦ ?_⟩
  obtain ⟨q, rfl⟩ := toTorus2_surjective z
  have hpos : 0 < 1 + ‖v‖ := by positivity
  have h1 : (1 + ‖v‖) ^ 3 * ‖f (toTorus2 q) v‖ ≤ C := by
    simpa [norm_iteratedFDeriv_zero, phaseLift_apply] using hC q v
  have hrpow : (1 + ‖v‖) ^ (-3 : ℝ) = ((1 + ‖v‖) ^ 3)⁻¹ := by
    rw [Real.rpow_neg hpos.le, Real.rpow_ofNat]
  rw [hrpow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hpos 3), mul_comm]
  exact h1

/-- Every Schwartz-in-velocity phase-space distribution is integrable in velocity at each spatial
point $z \in \mathbb{T}^2$. -/
theorem IsSchwartzPhase.integrable_vel {f : PhaseFn} (hf : IsSchwartzPhase f) (z : Torus2) :
    Integrable (f z) volume := by
  obtain ⟨C, -, hC⟩ := exists_uniform_vel_dominator hf
  exact (integrable_inv_one_add_norm_cube.const_mul C).mono'
    (hf.isSmoothPhase.smooth_vel z).continuous.aestronglyMeasurable
    (Eventually.of_forall (hC z))

/-- Every Schwartz-in-velocity phase-space distribution is jointly integrable on
$\mathbb{T}^2 \times \mathbb{R}^2$ against $d\bm{q}\,d\bm{v}$. -/
theorem IsSchwartzPhase.integrable_prod {f : PhaseFn} (hf : IsSchwartzPhase f) :
    Integrable (Function.uncurry f) (torusMeasure.prod volume) := by
  obtain ⟨C, -, hC⟩ := exists_uniform_vel_dominator hf
  have hdom : Integrable (fun p : Torus2 × Vec2 ↦ (1 : ℝ) * (C * (1 + ‖p.2‖) ^ (-3 : ℝ)))
      (torusMeasure.prod volume) :=
    (integrable_const (1 : ℝ)).mul_prod (integrable_inv_one_add_norm_cube.const_mul C)
  refine hdom.mono' hf.isSmoothPhase.continuous.aestronglyMeasurable
    (Eventually.of_forall fun ⟨z, v⟩ ↦ ?_)
  simpa using hC z v

/-- Fubini swap of spatial and velocity integrals for a Schwartz-in-velocity distribution. -/
theorem integral_torus_vel_comm {f : PhaseFn} (hf : IsSchwartzPhase f) :
    (∫ z, ∫ v, f z v ∂volume ∂torusMeasure) = ∫ v, ∫ z, f z v ∂torusMeasure ∂volume :=
  MeasureTheory.integral_integral_swap hf.integrable_prod

/-- Conditional velocity moment $\langle Q \rangle(z) = \int_{\mathbb{R}^2} Q(z, \bm{\xi})\,
\varrho(z, \bm{\xi})\,d\bm{\xi}$. -/
def velMoment (Q ϱ : PhaseFn) (z : Torus2) : ℝ :=
  ∫ ξ, Q z ξ * ϱ z ξ

/-- Unfolding identity for `velMoment`. -/
theorem velMoment_def (Q ϱ : PhaseFn) (z : Torus2) :
    velMoment Q ϱ z = ∫ ξ, Q z ξ * ϱ z ξ := by rfl

/-- Vector-valued conditional velocity moment
$\langle \bm{W} \rangle(z) = \int_{\mathbb{R}^2} \bm{W}(z, \bm{\xi})\,\varrho(z, \bm{\xi})\,
d\bm{\xi}$. -/
def velVecMoment (W : PhaseVec) (ϱ : PhaseFn) (z : Torus2) : Vec2 :=
  vec2Mk (∫ ξ, W z ξ 0 * ϱ z ξ) (∫ ξ, W z ξ 1 * ϱ z ξ)

/-- Unfolding identity for `velVecMoment`. -/
theorem velVecMoment_def (W : PhaseVec) (ϱ : PhaseFn) (z : Torus2) :
    velVecMoment W ϱ z = vec2Mk (∫ ξ, W z ξ 0 * ϱ z ξ) (∫ ξ, W z ξ 1 * ϱ z ξ) := by rfl

/-- Coordinate evaluation of `velVecMoment`. -/
@[simp]
theorem velVecMoment_apply (W : PhaseVec) (ϱ : PhaseFn) (z : Torus2) (i : Fin 2) :
    velVecMoment W ϱ z i = ∫ ξ, W z ξ i * ϱ z ξ := by
  fin_cases i <;> simp [velVecMoment_def]

/-- Zeroth velocity moment (number density) $\int_{\mathbb{R}^2} f(z, \bm{v})\,d\bm{v}$. -/
def velDensity (f : PhaseFn) (z : Torus2) : ℝ :=
  ∫ v, f z v

/-- Unfolding identity for `velDensity`. -/
theorem velDensity_def (f : PhaseFn) (z : Torus2) :
    velDensity f z = ∫ v, f z v := by rfl

/-- First velocity moment (momentum density) $\int_{\mathbb{R}^2} \bm{v}\,f(z, \bm{v})\,d\bm{v}$. -/
def velMomentum (f : PhaseFn) (z : Torus2) : Vec2 :=
  velVecMoment (fun _ v ↦ v) f z

/-- Unfolding identity for `velMomentum`. -/
theorem velMomentum_def (f : PhaseFn) (z : Torus2) :
    velMomentum f z = velVecMoment (fun _ v ↦ v) f z := by rfl

/-- Coordinate evaluation of `velMomentum`. -/
@[simp]
theorem velMomentum_apply (f : PhaseFn) (z : Torus2) (i : Fin 2) :
    velMomentum f z i = ∫ v, v i * f z v := by
  simp [velMomentum_def]

/-- First centered velocity moment $\langle \bm{\xi} \rangle(z) = \int_{\mathbb{R}^2} \bm{\xi}\,
\varrho(z, \bm{\xi})\,d\bm{\xi}$. -/
def velMeanVec (ϱ : PhaseFn) (z : Torus2) : Vec2 :=
  velMomentum ϱ z

/-- Unfolding identity for `velMeanVec`. -/
theorem velMeanVec_def (ϱ : PhaseFn) (z : Torus2) :
    velMeanVec ϱ z = velMomentum ϱ z := by rfl

/-- Coordinate evaluation of `velMeanVec`. -/
@[simp]
theorem velMeanVec_apply (ϱ : PhaseFn) (z : Torus2) (i : Fin 2) :
    velMeanVec ϱ z i = ∫ ξ, ξ i * ϱ z ξ := by
  simp [velMeanVec_def]

/-- Second velocity moment tensor $\langle \bm{\xi}\bm{\xi} \rangle_{ij}(z) =
\int_{\mathbb{R}^2} \xi_i \xi_j\,\varrho(z, \bm{\xi})\,d\bm{\xi}$. -/
def velSecondMoment (ϱ : PhaseFn) (z : Torus2) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j ↦ ∫ ξ, ξ i * ξ j * ϱ z ξ

/-- Unfolding identity for `velSecondMoment`. -/
theorem velSecondMoment_def (ϱ : PhaseFn) (z : Torus2) :
    velSecondMoment ϱ z = fun i j ↦ ∫ ξ, ξ i * ξ j * ϱ z ξ := by rfl

/-- Entrywise evaluation of `velSecondMoment`. -/
@[simp]
theorem velSecondMoment_apply (ϱ : PhaseFn) (z : Torus2) (i j : Fin 2) :
    velSecondMoment ϱ z i j = ∫ ξ, ξ i * ξ j * ϱ z ξ := by rfl

private lemma hasFDerivAt_torusLift_integral_vel {g : PhaseFn} (hg : IsSchwartzPhase g)
    (q₀ : Vec2) :
    HasFDerivAt (torusLift (fun z ↦ ∫ ξ, g z ξ))
      (∫ ξ, (fderiv ℝ (phaseLift g) (q₀, ξ)).comp (ContinuousLinearMap.inl ℝ Vec2 Vec2)) q₀ ∧
    Integrable
      (fun ξ ↦ (fderiv ℝ (phaseLift g) (q₀, ξ)).comp (ContinuousLinearMap.inl ℝ Vec2 Vec2))
      volume := by
  let F' : Vec2 → Vec2 → Vec2 →L[ℝ] ℝ :=
    fun q ξ ↦ (fderiv ℝ (phaseLift g) (q, ξ)).comp (ContinuousLinearMap.inl ℝ Vec2 Vec2)
  obtain ⟨C, -, hC⟩ := ((isSchwartzPhase_iff g).mp hg).2 1 3
  let bound : Vec2 → ℝ := fun ξ ↦ C * (1 + ‖ξ‖) ^ (-3 : ℝ)
  have hbound_int : Integrable bound volume := integrable_inv_one_add_norm_cube.const_mul C
  have hnorm_le : ∀ q ξ : Vec2, ‖F' q ξ‖ ≤ bound ξ := fun q ξ ↦ by
    have hpos : 0 < 1 + ‖ξ‖ := by positivity
    have h1 : (1 + ‖ξ‖) ^ 3 * ‖fderiv ℝ (phaseLift g) (q, ξ)‖ ≤ C := by
      simpa [norm_iteratedFDeriv_one] using hC q ξ
    have hrpow : (1 + ‖ξ‖) ^ (-3 : ℝ) = ((1 + ‖ξ‖) ^ 3)⁻¹ := by
      rw [Real.rpow_neg hpos.le, Real.rpow_ofNat]
    have hinl : ‖ContinuousLinearMap.inl ℝ Vec2 Vec2‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
    calc ‖F' q ξ‖
        ≤ ‖fderiv ℝ (phaseLift g) (q, ξ)‖ * ‖ContinuousLinearMap.inl ℝ Vec2 Vec2‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖fderiv ℝ (phaseLift g) (q, ξ)‖ * 1 := by gcongr
      _ = ‖fderiv ℝ (phaseLift g) (q, ξ)‖ := mul_one _
      _ ≤ bound ξ := by
          dsimp [bound]
          rw [hrpow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hpos 3), mul_comm]
          exact h1
  have hF'_cont : Continuous (F' q₀) := by
    have hfd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ (phaseLift g)) :=
      ((isSmoothPhase_iff g).mp hg.isSmoothPhase).fderiv_right (m := (⊤ : ℕ∞)) (by simp)
    exact ((ContinuousLinearMap.compL ℝ Vec2 (Vec2 × Vec2) ℝ).flip
      (ContinuousLinearMap.inl ℝ Vec2 Vec2)).continuous.comp
      (hfd.continuous.comp (continuous_const.prodMk continuous_id))
  have hF'_int : Integrable (F' q₀) volume :=
    hbound_int.mono' hF'_cont.aestronglyMeasurable (Eventually.of_forall (hnorm_le q₀))
  have hdiff : ∀ ξ : Vec2, ∀ q ∈ (Set.univ : Set Vec2),
      HasFDerivAt (fun y ↦ phaseLift g (y, ξ)) (F' q ξ) q := fun ξ q _ ↦ by
    have hin : HasFDerivAt (fun y : Vec2 ↦ (y, ξ)) (ContinuousLinearMap.inl ℝ Vec2 Vec2) q :=
      (hasFDerivAt_id q).prodMk (hasFDerivAt_const ξ q)
    have hgf : HasFDerivAt (phaseLift g) (fderiv ℝ (phaseLift g) (q, ξ)) (q, ξ) :=
      (((isSmoothPhase_iff g).mp hg.isSmoothPhase).differentiable (by simp)).differentiableAt
        |>.hasFDerivAt
    exact hgf.comp q hin
  have hphase_eq : ∀ q : Vec2, (fun ξ ↦ phaseLift g (q, ξ)) = g (toTorus2 q) := fun q ↦ by
    ext ξ
    exact phaseLift_apply g (q, ξ)
  have hmeas : ∀ᶠ q in 𝓝 q₀, AEStronglyMeasurable (fun ξ ↦ phaseLift g (q, ξ)) volume :=
    Eventually.of_forall fun q ↦ by
      rw [hphase_eq q]
      exact (hg.isSmoothPhase.smooth_vel (toTorus2 q)).continuous.aestronglyMeasurable
  have hint₀ : Integrable (fun ξ ↦ phaseLift g (q₀, ξ)) volume := by
    rw [hphase_eq q₀]
    exact hg.integrable_vel (toTorus2 q₀)
  have hmain := hasFDerivAt_integral_of_dominated_of_fderiv_le (s := Set.univ) univ_mem
    hmeas hint₀ hF'_cont.aestronglyMeasurable
    (Eventually.of_forall fun ξ q _ ↦ hnorm_le q ξ) hbound_int (Eventually.of_forall hdiff)
  have hlift : (fun q ↦ ∫ ξ, phaseLift g (q, ξ)) = torusLift (fun z ↦ ∫ ξ, g z ξ) := by
    ext q
    simp [phaseLift_apply, torusLift_apply]
  rw [hlift] at hmain
  exact ⟨hmain, hF'_int⟩

private lemma fderiv_torusLift_integral_vel_eq {g : PhaseFn} (hg : IsSchwartzPhase g) (q : Vec2) :
    fderiv ℝ (torusLift (fun z ↦ ∫ ξ, g z ξ)) q =
      torusLift (fun z ↦ ∫ ξ, phaseSpatialPartial 0 g z ξ) q • EuclideanSpace.proj 0 +
        torusLift (fun z ↦ ∫ ξ, phaseSpatialPartial 1 g z ξ) q • EuclideanSpace.proj 1 := by
  obtain ⟨hfd, hint⟩ := hasFDerivAt_torusLift_integral_vel hg q
  rw [hfd.fderiv]
  have happ : ∀ i : Fin 2,
      (∫ ξ, (fderiv ℝ (phaseLift g) (q, ξ)).comp (ContinuousLinearMap.inl ℝ Vec2 Vec2))
        (EuclideanSpace.single i 1) =
        torusLift (fun z ↦ ∫ ξ, phaseSpatialPartial i g z ξ) q := fun i ↦ by
    have hcomm :=
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).integral_comp_comm hint
    change (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ)))
      (∫ ξ, (fderiv ℝ (phaseLift g) (q, ξ)).comp (ContinuousLinearMap.inl ℝ Vec2 Vec2)) = _
    rw [← hcomm, torusLift_apply]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    simpa [ContinuousLinearMap.comp_apply, phaseLift_apply] using
      (hg.isSmoothPhase.phaseLift_phaseSpatialPartial i (q, ξ)).symm
  ext w
  have hw : w = w 0 • EuclideanSpace.single 0 1 + w 1 • EuclideanSpace.single 1 1 := by
    ext i
    fin_cases i <;> simp
  conv_lhs => rw [hw]
  rw [map_add, map_smul, map_smul, happ 0, happ 1]
  simp [smul_eq_mul, mul_comm]

private lemma contDiff_nat_torusLift_integral_vel (n : ℕ) :
    ∀ {g : PhaseFn}, IsSchwartzPhase g → ContDiff ℝ n (torusLift (fun z ↦ ∫ ξ, g z ξ)) := by
  induction n with
  | zero =>
    intro g hg
    have hd : Differentiable ℝ (torusLift (fun z ↦ ∫ ξ, g z ξ)) := fun q ↦
      (hasFDerivAt_torusLift_integral_vel hg q).1.differentiableAt
    exact contDiff_zero.mpr hd.continuous
  | succ n ih =>
    intro g hg
    have hd : Differentiable ℝ (torusLift (fun z ↦ ∫ ξ, g z ξ)) := fun q ↦
      (hasFDerivAt_torusLift_integral_vel hg q).1.differentiableAt
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
    refine ⟨hd, by simp, ?_⟩
    have hfeq : fderiv ℝ (torusLift (fun z ↦ ∫ ξ, g z ξ)) = fun q ↦
        torusLift (fun z ↦ ∫ ξ, phaseSpatialPartial 0 g z ξ) q • EuclideanSpace.proj 0 +
          torusLift (fun z ↦ ∫ ξ, phaseSpatialPartial 1 g z ξ) q • EuclideanSpace.proj 1 :=
      funext (fderiv_torusLift_integral_vel_eq hg)
    rw [hfeq]
    exact ((ih (hg.phaseSpatialPartial 0)).smul contDiff_const).add
      ((ih (hg.phaseSpatialPartial 1)).smul contDiff_const)

/-- Integrating a Schwartz-in-velocity phase-space function over velocity produces a smooth function
on $\mathbb{T}^2$. -/
theorem IsSchwartzPhase.isSmoothTorus_integral {g : PhaseFn} (hg : IsSchwartzPhase g) :
    IsSmoothTorus (fun z ↦ ∫ ξ, g z ξ) := by
  rw [isSmoothTorus_iff, contDiff_infty]
  exact fun n ↦ contDiff_nat_torusLift_integral_vel n hg

/-- Spatial partial differentiation commutes with velocity integration
$\int_{\mathbb{R}^2} d\bm{\xi}$ for any Schwartz-in-velocity phase-space function. -/
theorem torusPartial_integral_vel {g : PhaseFn} (hg : IsSchwartzPhase g) (i : Fin 2)
    (z : Torus2) :
    torusPartial i (fun w ↦ ∫ ξ, g w ξ) z = ∫ ξ, phaseSpatialPartial i g z ξ := by
  obtain ⟨q, rfl⟩ := toTorus2_surjective z
  have h1 := hg.isSmoothTorus_integral.torusLift_torusPartial i q
  rw [torusLift_apply] at h1
  rw [h1, fderiv_torusLift_integral_vel_eq hg q]
  fin_cases i <;> simp [torusLift_apply]

/-- For a polynomial-growth observable $Q$ and Schwartz-in-velocity distribution $\varrho$, the
velocity moment $\langle Q \rangle$ is smooth on $\mathbb{T}^2$. -/
theorem IsPolyGrowthPhase.isSmoothTorus_velMoment {Q ϱ : PhaseFn} (hQ : IsPolyGrowthPhase Q)
    (hϱ : IsSchwartzPhase ϱ) : IsSmoothTorus (velMoment Q ϱ) :=
  (hQ.mul_isSchwartzPhase hϱ).isSmoothTorus_integral

/-- Spatial Leibniz rule under the velocity moment $\langle Q \rangle$:
$\partial_{q_i}\langle Q \rangle = \langle \partial_{q_i} Q \rangle +
\int Q\,\partial_{q_i}\varrho\,d\bm{\xi}$. -/
theorem torusPartial_velMoment {Q ϱ : PhaseFn} (hQ : IsPolyGrowthPhase Q) (hϱ : IsSchwartzPhase ϱ)
    (i : Fin 2) (z : Torus2) :
    torusPartial i (velMoment Q ϱ) z =
      velMoment (phaseSpatialPartial i Q) ϱ z + velMoment Q (phaseSpatialPartial i ϱ) z := by
  have h1 := torusPartial_integral_vel (hQ.mul_isSchwartzPhase hϱ) i z
  have hvel : velMoment Q ϱ = fun w ↦ ∫ ξ, Q w ξ * ϱ w ξ := rfl
  rw [hvel, h1, velMoment_def, velMoment_def]
  have heq : (fun ξ ↦ phaseSpatialPartial i (fun w v ↦ Q w v * ϱ w v) z ξ) =
      fun ξ ↦ phaseSpatialPartial i Q z ξ * ϱ z ξ + Q z ξ * phaseSpatialPartial i ϱ z ξ := by
    ext ξ
    exact phaseSpatialPartial_mul hQ.isSmoothPhase hϱ.isSmoothPhase i z ξ
  rw [heq]
  exact integral_add (((hQ.phaseSpatialPartial i).mul_isSchwartzPhase hϱ).integrable_vel z)
    ((hQ.mul_isSchwartzPhase (hϱ.phaseSpatialPartial i)).integrable_vel z)

/-- Smoothness of `velDensity` for a Schwartz-in-velocity distribution. -/
theorem IsSchwartzPhase.isSmoothTorus_velDensity {f : PhaseFn} (hf : IsSchwartzPhase f) :
    IsSmoothTorus (velDensity f) :=
  hf.isSmoothTorus_integral

/-- Smoothness of `velVecMoment` for a polynomial-growth phase-space vector observable and
Schwartz-in-velocity distribution. -/
theorem IsSchwartzPhase.isSmoothTorusVec_velVecMoment {W : PhaseVec} {ϱ : PhaseFn}
    (hW : ∀ i : Fin 2, IsPolyGrowthPhase (fun z ξ ↦ W z ξ i)) (hϱ : IsSchwartzPhase ϱ) :
    IsSmoothTorusVec (velVecMoment W ϱ) := by
  rw [isSmoothTorusVec_iff]
  intro i
  have heq : (fun z ↦ velVecMoment W ϱ z i) = velMoment (fun z ξ ↦ W z ξ i) ϱ := by
    ext z
    rw [velVecMoment_apply, velMoment_def]
  rw [heq]
  exact (hW i).isSmoothTorus_velMoment hϱ

/-- Smoothness of `velMomentum` for a Schwartz-in-velocity distribution. -/
theorem IsSchwartzPhase.isSmoothTorusVec_velMomentum {f : PhaseFn} (hf : IsSchwartzPhase f) :
    IsSmoothTorusVec (velMomentum f) :=
  hf.isSmoothTorusVec_velVecMoment isPolyGrowthPhase_velCoord

/-- Smoothness of the first centered velocity moment $\langle \bm{\xi} \rangle$ on
$\mathbb{T}^2$. -/
theorem IsSchwartzPhase.isSmoothTorusVec_velMeanVec {ϱ : PhaseFn} (hϱ : IsSchwartzPhase ϱ) :
    IsSmoothTorusVec (velMeanVec ϱ) :=
  hϱ.isSmoothTorusVec_velMomentum

/-- Smoothness of the second velocity moment tensor $\langle \bm{\xi}\bm{\xi} \rangle$ on
$\mathbb{T}^2$. -/
theorem IsSchwartzPhase.isSmoothTorusMat_velSecondMoment {ϱ : PhaseFn} (hϱ : IsSchwartzPhase ϱ) :
    IsSmoothTorusMat (velSecondMoment ϱ) := by
  rw [isSmoothTorusMat_iff]
  intro i j
  have hQ : IsPolyGrowthPhase (fun _ ξ ↦ ξ i * ξ j) :=
    (isPolyGrowthPhase_velCoord i).mul (isPolyGrowthPhase_velCoord j)
  have heq : (fun z ↦ velSecondMoment ϱ z i j) = velMoment (fun _ ξ ↦ ξ i * ξ j) ϱ := by
    ext z
    rw [velSecondMoment_apply, velMoment_def]
  rw [heq]
  exact hQ.isSmoothTorus_velMoment hϱ

/-- Velocity integration by parts between a polynomial-growth observable $Q$ and a
Schwartz-in-velocity distribution $\varrho$:
$\int_{\mathbb{R}^2} (\partial_{\xi_i} Q)\,\varrho\,d\bm{\xi} =
-\int_{\mathbb{R}^2} Q\,\partial_{\xi_i}\varrho\,d\bm{\xi}$. -/
theorem integral_velPartial_mul {Q ϱ : PhaseFn} (hQ : IsPolyGrowthPhase Q) (hϱ : IsSchwartzPhase ϱ)
    (i : Fin 2) (z : Torus2) :
    (∫ ξ, velPartial i Q z ξ * ϱ z ξ) = -∫ ξ, Q z ξ * velPartial i ϱ z ξ := by
  have heqQ : (fun ξ ↦ velPartial i Q z ξ * ϱ z ξ) =
      fun ξ ↦ fderiv ℝ (Q z) ξ (EuclideanSpace.single i 1) * ϱ z ξ := by
    ext ξ; rw [hQ.isSmoothPhase.velPartial_eq_fderiv]
  have heqϱ : (fun ξ ↦ Q z ξ * velPartial i ϱ z ξ) =
      fun ξ ↦ Q z ξ * fderiv ℝ (ϱ z) ξ (EuclideanSpace.single i 1) := by
    ext ξ; rw [hϱ.isSmoothPhase.velPartial_eq_fderiv]
  have h1 : Integrable (fun ξ ↦ fderiv ℝ (Q z) ξ (EuclideanSpace.single i 1) * ϱ z ξ) volume := by
    rw [← heqQ]; exact ((hQ.velPartial i).mul_isSchwartzPhase hϱ).integrable_vel z
  have h2 : Integrable (fun ξ ↦ Q z ξ * fderiv ℝ (ϱ z) ξ (EuclideanSpace.single i 1)) volume := by
    rw [← heqϱ]; exact (hQ.mul_isSchwartzPhase (hϱ.velPartial i)).integrable_vel z
  have h3 : Integrable (fun ξ ↦ Q z ξ * ϱ z ξ) volume :=
    (hQ.mul_isSchwartzPhase hϱ).integrable_vel z
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h1 h2 h3
    (fun ξ _ ↦ (hQ.isSmoothPhase.smooth_vel z).differentiable (by simp) ξ)
    (fun ξ _ ↦ (hϱ.isSmoothPhase.smooth_vel z).differentiable (by simp) ξ)
  rw [heqQ, heqϱ, hibp, neg_neg]

/-- Integral of a velocity partial derivative of a Schwartz-in-velocity function vanishes. -/
theorem integral_velPartial_eq_zero {f : PhaseFn} (hf : IsSchwartzPhase f) (i : Fin 2)
    (z : Torus2) : (∫ ξ, velPartial i f z ξ) = 0 := by
  have hibp := integral_velPartial_mul (isPolyGrowthPhase_const 1) hf i z
  simp only [velPartial_const, zero_mul, integral_zero, one_mul] at hibp
  linarith

/-- Integral of the velocity divergence of a Schwartz-in-velocity phase-space vector field
vanishes. -/
theorem integral_velDiv_eq_zero {F : PhaseVec}
    (hF : ∀ j : Fin 2, IsSchwartzPhase (fun z ξ ↦ F z ξ j)) (z : Torus2) :
    (∫ ξ, velDiv F z ξ) = 0 := by
  simp only [velDiv_def]
  rw [integral_add (((hF 0).velPartial 0).integrable_vel z)
    (((hF 1).velPartial 1).integrable_vel z),
    integral_velPartial_eq_zero (hF 0), integral_velPartial_eq_zero (hF 1), add_zero]

/-! ### 2. Velocity Shift $\tau_{\bm{u}}^*$, Maxwellian Equilibria, and Pairing Non-Degeneracy -/

/-- Velocity-shift pullback $(\tau_{\bm{u}}^* h)(z, \bm{v}) = h(z, \bm{v} - \bm{u}(z))$ along a
spatial velocity field $\bm{u} : \mathbb{T}^2 \to \mathbb{R}^2$. -/
def velShift (u : Torus2 → Vec2) (h : PhaseFn) (z : Torus2) (v : Vec2) : ℝ :=
  h z (v - u z)

/-- Unfolding identity for `velShift`. -/
theorem velShift_def (u : Torus2 → Vec2) (h : PhaseFn) (z : Torus2) (v : Vec2) :
    velShift u h z v = h z (v - u z) := by rfl

/-- Pointwise evaluation of `velShift`. -/
theorem velShift_apply (u : Torus2 → Vec2) (h : PhaseFn) (z : Torus2) (v : Vec2) :
    velShift u h z v = h z (v - u z) := by rfl

/-- Shifting velocity by the zero vector field acts as the identity. -/
@[simp]
theorem velShift_zero (h : PhaseFn) : velShift 0 h = h := by
  ext z v
  simp [velShift_apply]

/-- Composition law $\tau_{\bm{u}_1}^* (\tau_{\bm{u}_2}^* h) = \tau_{\bm{u}_1 + \bm{u}_2}^* h$. -/
theorem velShift_velShift (u₁ u₂ : Torus2 → Vec2) (h : PhaseFn) :
    velShift u₁ (velShift u₂ h) = velShift (u₁ + u₂) h := by
  ext z v
  simp [velShift_apply, sub_sub]

/-- Left-inverse identity $\tau_{-\bm{u}}^* (\tau_{\bm{u}}^* h) = h$. -/
@[simp]
theorem velShift_neg_velShift (u : Torus2 → Vec2) (h : PhaseFn) :
    velShift (-u) (velShift u h) = h := by
  rw [velShift_velShift, neg_add_cancel, velShift_zero]

/-- Right-inverse identity $\tau_{\bm{u}}^* (\tau_{-\bm{u}}^* h) = h$. -/
@[simp]
theorem velShift_velShift_neg (u : Torus2 → Vec2) (h : PhaseFn) :
    velShift u (velShift (-u) h) = h := by
  rw [velShift_velShift, add_neg_cancel, velShift_zero]

private def shiftMap (u : Torus2 → Vec2) (p : Vec2 × Vec2) : Vec2 × Vec2 :=
  (p.1, p.2 - torusLift u p.1)

@[simp]
private lemma shiftMap_apply (u : Torus2 → Vec2) (q v : Vec2) :
    shiftMap u (q, v) = (q, v - u (toTorus2 q)) := by
  simp [shiftMap, torusLift_apply]

private lemma phaseLift_velShift_eq (u : Torus2 → Vec2) (h : PhaseFn) :
    phaseLift (velShift u h) = phaseLift h ∘ shiftMap u := by
  ext ⟨q, v⟩
  simp [phaseLift_apply, velShift_apply, shiftMap, torusLift_apply]

private lemma contDiff_torusLift_vec {u : Torus2 → Vec2} (hu : IsSmoothTorusVec u) :
    ContDiff ℝ (⊤ : ℕ∞) (torusLift u) := by
  rw [isSmoothTorusVec_iff] at hu
  have heq : torusLift u = fun q ↦
      torusLift (fun z ↦ u z 0) q • EuclideanSpace.single 0 (1 : ℝ) +
        torusLift (fun z ↦ u z 1) q • EuclideanSpace.single 1 (1 : ℝ) := by
    ext q i
    fin_cases i <;> simp [torusLift_apply]
  rw [heq]
  exact (((isSmoothTorus_iff _).mp (hu 0)).smul contDiff_const).add
    (((isSmoothTorus_iff _).mp (hu 1)).smul contDiff_const)

private lemma contDiff_shiftMap {u : Torus2 → Vec2} (hu : IsSmoothTorusVec u) :
    ContDiff ℝ (⊤ : ℕ∞) (shiftMap u) :=
  contDiff_fst.prodMk (contDiff_snd.sub ((contDiff_torusLift_vec hu).comp contDiff_fst))

private lemma exists_shiftMap_deriv_bounds {u : Torus2 → Vec2} (hu : IsSmoothTorusVec u) (j : ℕ) :
    ∃ (M D : ℝ), 0 ≤ M ∧ 1 ≤ D ∧ (∀ z : Torus2, ‖u z‖ ≤ M) ∧
      ∀ i, 1 ≤ i → i ≤ j → ∀ p : Vec2 × Vec2, ‖iteratedFDeriv ℝ i (shiftMap u) p‖ ≤ D ^ i := by
  have hU := contDiff_torusLift_vec hu
  obtain ⟨M, hM0, hM⟩ := exists_norm_iteratedFDeriv_torusLift_le hU 0
  have hMz : ∀ z : Torus2, ‖u z‖ ≤ M := fun z ↦ by
    obtain ⟨q, rfl⟩ := toTorus2_surjective z
    simpa [norm_iteratedFDeriv_zero, torusLift_apply] using hM q
  choose B hB0 hB using fun i ↦ exists_norm_iteratedFDeriv_torusLift_le hU i
  let D : ℝ := 1 + ∑ i ∈ Finset.range (j + 1), B i
  have hD1 : 1 ≤ D := by
    have : 0 ≤ ∑ i ∈ Finset.range (j + 1), B i := Finset.sum_nonneg fun i _ ↦ hB0 i
    linarith
  refine ⟨M, D, hM0, hD1, hMz, fun i hi1 hij p ↦ ?_⟩
  let g : Vec2 × Vec2 → Vec2 × Vec2 :=
    (ContinuousLinearMap.inr ℝ Vec2 Vec2) ∘ torusLift u ∘ Prod.fst
  have hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g :=
    (ContinuousLinearMap.inr ℝ Vec2 Vec2).contDiff.comp (hU.comp contDiff_fst)
  have hsub : shiftMap u =
      fun x : Vec2 × Vec2 ↦ ContinuousLinearMap.id ℝ (Vec2 × Vec2) x - g x := by
    ext x <;> simp [shiftMap, g]
  have hid_at : ContDiffAt ℝ i (ContinuousLinearMap.id ℝ (Vec2 × Vec2)) p :=
    (ContinuousLinearMap.id ℝ (Vec2 × Vec2)).contDiff.contDiffAt
  have hg_at : ContDiffAt ℝ i g p := hg_smooth.contDiffAt.of_le (by simp)
  rw [hsub, fun_iteratedFDeriv_sub_apply hid_at hg_at]
  have hid : ‖iteratedFDeriv ℝ i (ContinuousLinearMap.id ℝ (Vec2 × Vec2)) p‖ ≤ 1 :=
    ((ContinuousLinearMap.id ℝ (Vec2 × Vec2)).norm_iteratedFDeriv_le_norm hi1 p).trans
      ContinuousLinearMap.norm_id_le
  let hinr_iso : LinearIsometry (RingHom.id ℝ) Vec2 (Vec2 × Vec2) :=
    { toLinearMap := (ContinuousLinearMap.inr ℝ Vec2 Vec2).toLinearMap
      norm_map' := fun x ↦ by simp }
  have hg_le : ‖iteratedFDeriv ℝ i g p‖ ≤ B i := by
    have hge : g = hinr_iso ∘ (torusLift u ∘ Prod.fst) := by
      ext ⟨q, v⟩ <;> simp [g, hinr_iso]
    rw [hge]
    have h1 : ‖iteratedFDeriv ℝ i (hinr_iso ∘ (torusLift u ∘ Prod.fst)) p‖ =
        ‖iteratedFDeriv ℝ i (torusLift u ∘ Prod.fst) p‖ :=
      hinr_iso.norm_iteratedFDeriv_comp_left ((hU.comp contDiff_fst).contDiffAt) (by simp)
    exact (le_of_eq h1).trans ((TauCeti.norm_iteratedFDeriv_comp_fst_le p).trans (hB i p.1))
  have hBi_sum : B i ≤ ∑ l ∈ Finset.range (j + 1), B l :=
    Finset.single_le_sum (fun l _ ↦ hB0 l) (Finset.mem_range.mpr (Nat.lt_succ_of_le hij))
  calc ‖iteratedFDeriv ℝ i (ContinuousLinearMap.id ℝ (Vec2 × Vec2)) p -
          iteratedFDeriv ℝ i g p‖
      ≤ ‖iteratedFDeriv ℝ i (ContinuousLinearMap.id ℝ (Vec2 × Vec2)) p‖ +
          ‖iteratedFDeriv ℝ i g p‖ := norm_sub_le _ _
    _ ≤ 1 + B i := add_le_add hid hg_le
    _ ≤ D := by dsimp [D]; linarith
    _ ≤ D ^ i := le_self_pow₀ hD1 (by omega)

/-- Smoothness on phase space is preserved by velocity shift along a smooth spatial vector field. -/
theorem IsSmoothPhase.velShift {u : Torus2 → Vec2} (hu : IsSmoothTorusVec u) {h : PhaseFn}
    (hh : IsSmoothPhase h) : IsSmoothPhase (Papers.arxiv_2506_21415.velShift u h) := by
  rw [isSmoothPhase_iff] at hh ⊢
  rw [phaseLift_velShift_eq]
  exact hh.comp (contDiff_shiftMap hu)

/-- Polynomial-growth regularity on phase space is preserved by velocity shift along a smooth
spatial vector field. -/
theorem IsPolyGrowthPhase.velShift {u : Torus2 → Vec2} (hu : IsSmoothTorusVec u) {h : PhaseFn}
    (hh : IsPolyGrowthPhase h) : IsPolyGrowthPhase (Papers.arxiv_2506_21415.velShift u h) := by
  rw [isPolyGrowthPhase_iff]
  refine ⟨hh.isSmoothPhase.velShift hu, fun j ↦ ?_⟩
  obtain ⟨k, C₀, hC₀0, hC₀⟩ := uniform_polyGrowth_bound hh j
  obtain ⟨M, D, hM0, hD1, hMz, hD⟩ := exists_shiftMap_deriv_bounds hu j
  have hD0 : 0 ≤ D := by linarith
  refine ⟨k, j ! * C₀ * (1 + M) ^ k * D ^ j, by positivity, fun q v ↦ ?_⟩
  have h1 : 1 + ‖v - u (toTorus2 q)‖ ≤ (1 + M) * (1 + ‖v‖) := by
    have htri : ‖v - u (toTorus2 q)‖ ≤ ‖v‖ + ‖u (toTorus2 q)‖ := norm_sub_le _ _
    have huq := hMz (toTorus2 q)
    nlinarith [norm_nonneg v, hM0]
  have himg : ∀ i ≤ j, ‖iteratedFDeriv ℝ i (phaseLift h) (shiftMap u (q, v))‖ ≤
      C₀ * (1 + M) ^ k * (1 + ‖v‖) ^ k := fun i hi ↦ by
    rw [shiftMap_apply]
    calc ‖iteratedFDeriv ℝ i (phaseLift h) (q, v - u (toTorus2 q))‖
        ≤ C₀ * (1 + ‖v - u (toTorus2 q)‖) ^ k := hC₀ i hi q (v - u (toTorus2 q))
      _ ≤ C₀ * ((1 + M) * (1 + ‖v‖)) ^ k := by
          gcongr
      _ = C₀ * (1 + M) ^ k * (1 + ‖v‖) ^ k := by rw [mul_pow]; ring
  have hcomp := norm_iteratedFDeriv_comp_le ((isSmoothPhase_iff h).mp hh.isSmoothPhase)
    (contDiff_shiftMap hu) (n := j) (by simp) (q, v) himg (fun i hi1 hij ↦ hD i hi1 hij (q, v))
  rw [phaseLift_velShift_eq]
  exact hcomp.trans_eq (by ring)

/-- Schwartz-in-velocity regularity on phase space is preserved by velocity shift along a smooth
spatial vector field. -/
theorem IsSchwartzPhase.velShift {u : Torus2 → Vec2} (hu : IsSmoothTorusVec u) {f : PhaseFn}
    (hf : IsSchwartzPhase f) : IsSchwartzPhase (Papers.arxiv_2506_21415.velShift u f) := by
  rw [isSchwartzPhase_iff]
  refine ⟨hf.isSmoothPhase.velShift hu, fun j k ↦ ?_⟩
  obtain ⟨C₀, hC₀0, hC₀⟩ := uniform_schwartz_bound hf j k
  obtain ⟨M, D, hM0, hD1, hMz, hD⟩ := exists_shiftMap_deriv_bounds hu j
  have hD0 : 0 ≤ D := by linarith
  refine ⟨j ! * C₀ * (1 + M) ^ k * D ^ j, by positivity, fun q v ↦ ?_⟩
  let ξ := v - u (toTorus2 q)
  have hξpos : 0 < (1 + ‖ξ‖) ^ k := pow_pos (by positivity) k
  have hv_le : (1 + ‖v‖) ^ k ≤ (1 + M) ^ k * (1 + ‖ξ‖) ^ k := by
    have htri : ‖v‖ ≤ ‖ξ‖ + ‖u (toTorus2 q)‖ := by
      have hv : v = ξ + u (toTorus2 q) := by simp [ξ]
      rw [hv]
      exact norm_add_le ξ (u (toTorus2 q))
    have hbase : 1 + ‖v‖ ≤ (1 + M) * (1 + ‖ξ‖) := by
      nlinarith [htri, hMz (toTorus2 q), norm_nonneg ξ, hM0]
    exact (pow_le_pow_left₀ (by positivity) hbase k).trans_eq (mul_pow _ _ _)
  have himg : ∀ i ≤ j, ‖iteratedFDeriv ℝ i (phaseLift f) (shiftMap u (q, v))‖ ≤
      C₀ * ((1 + ‖ξ‖) ^ k)⁻¹ := fun i hi ↦ by
    rw [shiftMap_apply, ← div_eq_mul_inv, le_div_iff₀ hξpos, mul_comm]
    exact hC₀ i hi q ξ
  have hcomp := norm_iteratedFDeriv_comp_le ((isSmoothPhase_iff f).mp hf.isSmoothPhase)
    (contDiff_shiftMap hu) (n := j) (by simp) (q, v) himg (fun i hi1 hij ↦ hD i hi1 hij (q, v))
  rw [phaseLift_velShift_eq]
  calc (1 + ‖v‖) ^ k * ‖iteratedFDeriv ℝ j (phaseLift f ∘ shiftMap u) (q, v)‖
      ≤ ((1 + M) ^ k * (1 + ‖ξ‖) ^ k) *
          (j ! * (C₀ * ((1 + ‖ξ‖) ^ k)⁻¹) * D ^ j) :=
        mul_le_mul hv_le hcomp (norm_nonneg _) (by positivity)
    _ = j ! * C₀ * (1 + M) ^ k * D ^ j * ((1 + ‖ξ‖) ^ k * ((1 + ‖ξ‖) ^ k)⁻¹) := by ring
    _ = j ! * C₀ * (1 + M) ^ k * D ^ j := by rw [mul_inv_cancel₀ hξpos.ne', mul_one]

/-- Velocity translation invariance of $\int_{\mathbb{R}^2} d\bm{v}$ under $\tau_{\bm{u}}^*$. -/
theorem integral_velShift (u : Torus2 → Vec2) (f : PhaseFn) (z : Torus2) :
    (∫ v, velShift u f z v) = ∫ ξ, f z ξ := by
  simp only [velShift_apply]
  exact MeasureTheory.integral_sub_right_eq_self (f z) (u z)

/-- Chain rule for velocity partial derivatives of a velocity-shifted function:
$\partial_{v_i}(\tau_{\bm{u}}^* h)(z, \bm{v}) = (\partial_{v_i} h)(z, \bm{v} - \bm{u}(z))$. -/
theorem velPartial_velShift (u : Torus2 → Vec2) (h : PhaseFn) (i : Fin 2) (z : Torus2)
    (v : Vec2) :
    velPartial i (velShift u h) z v = velPartial i h z (v - u z) := by
  simp only [velPartial_def, velShift_apply, add_sub_right_comm]

/-- Velocity gradient of a velocity-shifted function equals the shifted velocity gradient. -/
theorem velGrad_velShift (u : Torus2 → Vec2) (h : PhaseFn) (z : Torus2) (v : Vec2) :
    velGrad (velShift u h) z v = velGrad h z (v - u z) := by
  ext i
  simp [velPartial_velShift]

/-- Spatial chain rule for a velocity-shifted smooth phase-space function:
$\partial_{q_i}(\tau_{\bm{u}}^* h)(z, \bm{v}) = (\partial_{q_i} h)(z, \bm{v} - \bm{u}(z)) -
\partial_{\bm{v}} h(z, \bm{v} - \bm{u}(z)) \cdot \partial_{q_i}\bm{u}(z)$. -/
theorem phaseSpatialPartial_velShift {u : Torus2 → Vec2} (hu : IsSmoothTorusVec u) {h : PhaseFn}
    (hh : IsSmoothPhase h) (i : Fin 2) (z : Torus2) (v : Vec2) :
    phaseSpatialPartial i (velShift u h) z v =
      phaseSpatialPartial i h z (v - u z) -
        ⟪velGrad h z (v - u z),
          vec2Mk (torusPartial i (fun w ↦ u w 0) z) (torusPartial i (fun w ↦ u w 1) z)⟫_ℝ := by
  rw [isSmoothTorusVec_iff] at hu
  obtain ⟨q, rfl⟩ := toTorus2_surjective z
  let du : Vec2 :=
    vec2Mk (torusPartial i (fun w ↦ u w 0) (toTorus2 q))
      (torusPartial i (fun w ↦ u w 1) (toTorus2 q))
  have hcurve1 : HasDerivAt (fun t : ℝ ↦ q + t • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i (1 : ℝ)) 0 := by
    simpa [one_smul] using
      ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add q
  have hu0 := (hu 0).hasDerivAt i (toTorus2 q)
  have hu1 := (hu 1).hasDerivAt i (toTorus2 q)
  have hu_curve : HasDerivAt
      (fun t : ℝ ↦ u (toTorus2 q + toTorus2 (t • EuclideanSpace.single i 1))) du 0 := by
    have heq : (fun t : ℝ ↦ u (toTorus2 q + toTorus2 (t • EuclideanSpace.single i 1))) =
        fun t : ℝ ↦ u (toTorus2 q + toTorus2 (t • EuclideanSpace.single i 1)) 0 •
          EuclideanSpace.single 0 (1 : ℝ) +
          u (toTorus2 q + toTorus2 (t • EuclideanSpace.single i 1)) 1 •
            EuclideanSpace.single 1 (1 : ℝ) := by
      ext t j; fin_cases j <;> simp
    have hdu : du = torusPartial i (fun w ↦ u w 0) (toTorus2 q) •
        EuclideanSpace.single 0 (1 : ℝ) +
        torusPartial i (fun w ↦ u w 1) (toTorus2 q) • EuclideanSpace.single 1 (1 : ℝ) := by
      ext j; fin_cases j <;> simp [du]
    rw [heq, hdu]
    exact (hu0.smul_const _).add (hu1.smul_const _)
  have hcurve2 : HasDerivAt
      (fun t : ℝ ↦ v - u (toTorus2 q + toTorus2 (t • EuclideanSpace.single i 1))) (-du) 0 := by
    have h0 : (0 : Vec2) - du = -du := zero_sub du
    rw [← h0]
    exact (hasDerivAt_const (0 : ℝ) v).sub hu_curve
  let p₀ : Vec2 × Vec2 := (q, v - u (toTorus2 q))
  have hdf : HasFDerivAt (phaseLift h) (fderiv ℝ (phaseLift h) p₀)
      (q + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ),
        v - u (toTorus2 q + toTorus2 ((0 : ℝ) • EuclideanSpace.single i 1))) := by
    simpa [p₀, zero_smul, toTorus2_zero, add_zero] using
      (((isSmoothPhase_iff h).mp hh).differentiable (by simp)).differentiableAt.hasFDerivAt
  have hcomp := hdf.comp_hasDerivAt (0 : ℝ) (hcurve1.prodMk hcurve2)
  have hfun : (phaseLift h ∘ fun t : ℝ ↦ (q + t • EuclideanSpace.single i (1 : ℝ),
        v - u (toTorus2 q + toTorus2 (t • EuclideanSpace.single i 1)))) =
      fun t : ℝ ↦ velShift u h (toTorus2 q + toTorus2 (t • EuclideanSpace.single i 1)) v := by
    ext t
    simp [Function.comp_apply, phaseLift_apply, velShift_apply, toTorus2_add]
  rw [hfun] at hcomp
  have hderiv_eq : phaseSpatialPartial i (velShift u h) (toTorus2 q) v =
      fderiv ℝ (phaseLift h) p₀ (EuclideanSpace.single i 1, -du) := by
    simpa [phaseSpatialPartial_def, torusPartial_def] using hcomp.deriv
  have hsplit : (EuclideanSpace.single i (1 : ℝ), -du) =
      (EuclideanSpace.single i (1 : ℝ), (0 : Vec2)) -
        du 0 • ((0 : Vec2), EuclideanSpace.single 0 (1 : ℝ)) -
        du 1 • ((0 : Vec2), EuclideanSpace.single 1 (1 : ℝ)) := by
    ext j <;> fin_cases j <;> simp
  rw [hderiv_eq, hsplit, map_sub, map_sub, map_smul, map_smul,
    ← hh.phaseLift_phaseSpatialPartial i p₀, ← hh.phaseLift_velPartial 0 p₀,
    ← hh.phaseLift_velPartial 1 p₀, inner_vec2_eq]
  simp only [p₀, phaseLift_apply, velGrad_apply, smul_eq_mul, du, vec2Mk_zero_apply,
    vec2Mk_one_apply]
  ring

private lemma isSchwartzPhase_heatKernel {t : ℝ} (ht : 0 < t) :
    IsSchwartzPhase (fun _ (v : Vec2) ↦ TauCeti.heatKernel t v) := by
  have heq : phaseLift (fun _ (v : Vec2) ↦ TauCeti.heatKernel t v) =
      (TauCeti.heatKernel t : Vec2 → ℝ) ∘ Prod.snd := by
    ext ⟨q, v⟩
    simp [phaseLift_apply]
  rw [isSchwartzPhase_iff, isSmoothPhase_iff, heq]
  refine ⟨(TauCeti.contDiff_heatKernel t).comp contDiff_snd, fun j k ↦ ?_⟩
  obtain ⟨C, hCpos, hC⟩ :=
    TauCeti.exists_one_add_norm_pow_mul_norm_iteratedFDeriv_heatKernel_le (E := Vec2) ht j k
  let Kmax : ℝ := (4 * Real.pi * (2 * t)) ^ (-(Module.finrank ℝ Vec2 : ℝ) / 2)
  have hKmax : 0 ≤ Kmax := by positivity
  refine ⟨C * Kmax, mul_nonneg hCpos.le hKmax, fun q v ↦ ?_⟩
  calc (1 + ‖v‖) ^ k * ‖iteratedFDeriv ℝ j ((TauCeti.heatKernel t : Vec2 → ℝ) ∘ Prod.snd) (q, v)‖
      ≤ (1 + ‖v‖) ^ k * ‖iteratedFDeriv ℝ j (TauCeti.heatKernel t : Vec2 → ℝ) v‖ := by
        gcongr
        exact TauCeti.norm_iteratedFDeriv_comp_snd_le (q, v)
    _ ≤ C * TauCeti.heatKernel (2 * t) v := hC v
    _ ≤ C * Kmax :=
        mul_le_mul_of_nonneg_left (TauCeti.heatKernel_le (mul_pos zero_lt_two ht) v) hCpos.le

private lemma heatKernel_vec2_eq (t : ℝ) (v : Vec2) :
    TauCeti.heatKernel t v = (4 * Real.pi * t)⁻¹ * Real.exp (-‖v‖ ^ 2 / (4 * t)) := by
  rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin]
  have h1 : (-(2 : ℕ) : ℝ) / 2 = -1 := by norm_num
  rw [h1, Real.rpow_neg_one]

/-- Standard phase-space Gaussian weight $G(z, \bm{v}) = e^{-|\bm{v}|^2}$. -/
def phaseGaussian : PhaseFn :=
  fun _ v ↦ Real.exp (-‖v‖ ^ 2)

/-- Unfolding identity for `phaseGaussian`. -/
theorem phaseGaussian_def (z : Torus2) (v : Vec2) :
    phaseGaussian z v = Real.exp (-‖v‖ ^ 2) := by rfl

/-- Pointwise evaluation of `phaseGaussian`. -/
theorem phaseGaussian_apply (z : Torus2) (v : Vec2) :
    phaseGaussian z v = Real.exp (-‖v‖ ^ 2) := by rfl

/-- Strict positivity of `phaseGaussian` everywhere on $\mathbb{T}^2 \times \mathbb{R}^2$. -/
theorem phaseGaussian_pos (z : Torus2) (v : Vec2) : 0 < phaseGaussian z v :=
  Real.exp_pos _

/-- The Gaussian weight `phaseGaussian` belongs to `IsSchwartzPhase`. -/
theorem isSchwartzPhase_phaseGaussian : IsSchwartzPhase phaseGaussian := by
  have heq : phaseGaussian = fun _ (v : Vec2) ↦
      Real.pi * TauCeti.heatKernel (1 / 4) v := by
    ext z v
    rw [phaseGaussian_apply, heatKernel_vec2_eq]
    have hpi : 4 * Real.pi * (1 / 4 : ℝ) = Real.pi := by ring
    have h4 : (4 : ℝ) * (1 / 4) = 1 := by norm_num
    rw [hpi, h4, div_one, mul_inv_cancel_left₀ Real.pi_ne_zero]
  rw [heq]
  exact (isSchwartzPhase_heatKernel (by norm_num : (0 : ℝ) < 1 / 4)).const_mul Real.pi

/-- Local planar Maxwellian distribution
$M_{n, \bm{u}, T}(z, \bm{v}) = n(z)\,(2\pi T)^{-1} \exp(-|\bm{v} - \bm{u}(z)|^2 / (2T))$. -/
def localMaxwellian (n : Torus2 → ℝ) (u : Torus2 → Vec2) (T : ℝ) (z : Torus2) (v : Vec2) : ℝ :=
  n z * (2 * Real.pi * T)⁻¹ * Real.exp (-‖v - u z‖ ^ 2 / (2 * T))

/-- Unfolding identity for `localMaxwellian`. -/
theorem localMaxwellian_def (n : Torus2 → ℝ) (u : Torus2 → Vec2) (T : ℝ) (z : Torus2) (v : Vec2) :
    localMaxwellian n u T z v =
      n z * (2 * Real.pi * T)⁻¹ * Real.exp (-‖v - u z‖ ^ 2 / (2 * T)) := by rfl

/-- Pointwise evaluation of `localMaxwellian`. -/
theorem localMaxwellian_apply (n : Torus2 → ℝ) (u : Torus2 → Vec2) (T : ℝ) (z : Torus2)
    (v : Vec2) :
    localMaxwellian n u T z v =
      n z * (2 * Real.pi * T)⁻¹ * Real.exp (-‖v - u z‖ ^ 2 / (2 * T)) := by rfl

private lemma localMaxwellian_eq_velShift_heatKernel (n : Torus2 → ℝ) (u : Torus2 → Vec2)
    (T : ℝ) :
    localMaxwellian n u T = velShift u (fun z ξ ↦ n z * TauCeti.heatKernel (T / 2) ξ) := by
  ext z v
  rw [localMaxwellian_apply, velShift_apply, heatKernel_vec2_eq]
  have h1 : 4 * Real.pi * (T / 2) = 2 * Real.pi * T := by ring
  have h2 : 4 * (T / 2) = 2 * T := by ring
  rw [h1, h2]
  ring

/-- A local Maxwellian with smooth density $n$, smooth bulk velocity $\bm{u}$, and temperature
$T > 0$ belongs to `IsSchwartzPhase`. -/
theorem isSchwartzPhase_localMaxwellian {n : Torus2 → ℝ} {u : Torus2 → Vec2} {T : ℝ}
    (hn : IsSmoothTorus n) (hu : IsSmoothTorusVec u) (hT : 0 < T) :
    IsSchwartzPhase (localMaxwellian n u T) := by
  rw [localMaxwellian_eq_velShift_heatKernel n u T]
  exact (hn.mul_isSchwartzPhase (isSchwartzPhase_heatKernel (half_pos hT))).velShift hu

/-- Strict positivity of `localMaxwellian` when $n > 0$ everywhere and $T > 0$. -/
theorem localMaxwellian_pos {n : Torus2 → ℝ} (hn : ∀ z, 0 < n z) (u : Torus2 → Vec2) {T : ℝ}
    (hT : 0 < T) (z : Torus2) (v : Vec2) :
    0 < localMaxwellian n u T z v := by
  have hnz : 0 < n z := hn z
  rw [localMaxwellian_apply]
  positivity

/-- Zeroth velocity moment of `localMaxwellian n u T` recovers the density $n(z)$. -/
theorem velDensity_localMaxwellian (n : Torus2 → ℝ) (u : Torus2 → Vec2) {T : ℝ} (hT : 0 < T)
    (z : Torus2) :
    velDensity (localMaxwellian n u T) z = n z := by
  rw [velDensity_def, localMaxwellian_eq_velShift_heatKernel n u T, integral_velShift]
  simp [integral_const_mul, TauCeti.integral_heatKernel (half_pos hT)]

/-- First velocity moment of `localMaxwellian n u T` recovers the momentum density
$n(z)\,\bm{u}(z)$. -/
theorem velMomentum_localMaxwellian (n : Torus2 → ℝ) (u : Torus2 → Vec2) {T : ℝ} (hT : 0 < T)
    (z : Torus2) :
    velMomentum (localMaxwellian n u T) z = n z • u z := by
  have hK_schwartz := isSchwartzPhase_heatKernel (half_pos hT)
  ext i
  rw [velMomentum_apply, localMaxwellian_eq_velShift_heatKernel n u T]
  have hshift : (∫ v : Vec2, v i * velShift u (fun w ξ ↦ n w * TauCeti.heatKernel (T / 2) ξ) z v) =
      ∫ ξ : Vec2, (ξ i + u z i) * (n z * TauCeti.heatKernel (T / 2) ξ) := by
    have hsub := MeasureTheory.integral_sub_right_eq_self (μ := volume)
      (fun ξ : Vec2 ↦ (ξ + u z) i * (n z * TauCeti.heatKernel (T / 2) ξ)) (u z)
    simpa [velShift_apply, sub_add_cancel] using hsub
  rw [hshift]
  have hexp : (fun ξ : Vec2 ↦ (ξ i + u z i) * (n z * TauCeti.heatKernel (T / 2) ξ)) =
      fun ξ : Vec2 ↦ n z * (ξ i * TauCeti.heatKernel (T / 2) ξ) +
        (n z * u z i) * TauCeti.heatKernel (T / 2) ξ := by
    ext ξ; ring
  have hint1 : Integrable (fun ξ : Vec2 ↦ ξ i * TauCeti.heatKernel (T / 2) ξ) volume :=
    ((isPolyGrowthPhase_velCoord i).mul_isSchwartzPhase hK_schwartz).integrable_vel z
  have hint2 : Integrable (TauCeti.heatKernel (T / 2) : Vec2 → ℝ) volume :=
    hK_schwartz.integrable_vel z
  have hodd : (∫ ξ : Vec2, ξ i * TauCeti.heatKernel (T / 2) ξ) = 0 := by
    have hneg := MeasureTheory.integral_neg_eq_self
      (fun ξ : Vec2 ↦ ξ i * TauCeti.heatKernel (T / 2) ξ) volume
    simp only [PiLp.neg_apply, TauCeti.heatKernel_neg, neg_mul, integral_neg] at hneg
    linarith
  rw [hexp, integral_add (hint1.const_mul (n z)) (hint2.const_mul (n z * u z i)),
    integral_const_mul, integral_const_mul, hodd, TauCeti.integral_heatKernel (half_pos hT)]
  simp

/-- Centered unit Maxwellian distribution $M_{1, \bm{0}, 1}(z, \bm{\xi}) = (2\pi)^{-1}
e^{-|\bm{\xi}|^2 / 2}$ with unit density and zero mean velocity. -/
def unitMaxwellian : PhaseFn :=
  localMaxwellian (fun _ ↦ 1) 0 1

/-- Unfolding identity for `unitMaxwellian`. -/
theorem unitMaxwellian_def : unitMaxwellian = localMaxwellian (fun _ ↦ 1) 0 1 := by rfl

/-- The centered `unitMaxwellian` belongs to `IsSchwartzPhase`. -/
theorem isSchwartzPhase_unitMaxwellian : IsSchwartzPhase unitMaxwellian :=
  isSchwartzPhase_localMaxwellian (isSmoothTorus_const 1) (isSmoothTorusVec_const 0) one_pos

/-- Strict positivity of `unitMaxwellian` everywhere on $\mathbb{T}^2 \times \mathbb{R}^2$. -/
theorem unitMaxwellian_pos (z : Torus2) (v : Vec2) : 0 < unitMaxwellian z v :=
  localMaxwellian_pos (fun _ ↦ one_pos) 0 one_pos z v

/-- Unit total velocity integral $\int_{\mathbb{R}^2} M_{1, \bm{0}, 1}\,d\bm{\xi} = 1$. -/
@[simp]
theorem velDensity_unitMaxwellian (z : Torus2) : velDensity unitMaxwellian z = 1 :=
  velDensity_localMaxwellian (fun _ ↦ 1) 0 one_pos z

/-- Vanishing first centered velocity moment $\langle \bm{\xi} \rangle = \bm{0}$ of
`unitMaxwellian`. -/
@[simp]
theorem velMeanVec_unitMaxwellian (z : Torus2) : velMeanVec unitMaxwellian z = 0 := by
  simpa [velMeanVec_def, unitMaxwellian_def] using
    velMomentum_localMaxwellian (fun _ ↦ 1) 0 one_pos z

/-- Non-degeneracy of the kinetic phase-space $L^2$ pairing: if a polynomial-growth observable $h$
pairs to zero against every Schwartz-in-velocity perturbation $\delta\varrho$, then $h \equiv 0$. -/
theorem eq_zero_of_phase_integral_mul_eq_zero {h : PhaseFn} (hh : IsPolyGrowthPhase h)
    (hpair : ∀ δϱ : PhaseFn, IsSchwartzPhase δϱ →
      (∫ z, ∫ ξ, h z ξ * δϱ z ξ ∂volume ∂torusMeasure) = 0)
    (z : Torus2) (ξ : Vec2) : h z ξ = 0 := by
  let δϱ : PhaseFn := fun w v ↦ h w v * phaseGaussian w v
  have hδ : IsSchwartzPhase δϱ := hh.mul_isSchwartzPhase isSchwartzPhase_phaseGaussian
  have hprod : IsSchwartzPhase (fun w v ↦ h w v * δϱ w v) := hh.mul_isSchwartzPhase hδ
  let g : Torus2 → ℝ := fun w ↦ ∫ v, h w v * δϱ w v
  have hg_smooth : IsSmoothTorus g := hprod.isSmoothTorus_integral
  have hnn_inner : ∀ w v, 0 ≤ h w v * δϱ w v := fun w v ↦ by
    dsimp [δϱ]
    have hsq : 0 ≤ h w v * h w v := mul_self_nonneg (h w v)
    nlinarith [phaseGaussian_pos w v]
  have hg_nn : 0 ≤ g := fun w ↦ integral_nonneg fun v ↦ hnn_inner w v
  have hg_int_zero : ∫ w, g w ∂torusMeasure = 0 := hpair δϱ hδ
  have hg_ae_torus : g =ᵐ[torusMeasure] 0 :=
    (integral_eq_zero_iff_of_nonneg hg_nn hg_smooth.integrable).mp hg_int_zero
  have hg_ae_vol : g =ᵐ[volume] 0 := by
    rw [Filter.EventuallyEq, torusMeasure_def,
      UnitAddTorus.ae_periodicBoxMeasure_iff (by positivity)] at hg_ae_torus
    exact hg_ae_torus
  have hopen_torus : (volume : Measure Torus2).IsOpenPosMeasure := by
    rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
    infer_instance
  have hg_zero : g = 0 :=
    (hg_smooth.continuous.ae_eq_iff_eq volume continuous_const).mp hg_ae_vol
  have hgz : ∫ v, h z v * δϱ z v = 0 := congr_fun hg_zero z
  have hf_ae : (fun v ↦ h z v * δϱ z v) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun v ↦ hnn_inner z v) (hprod.integrable_vel z)).mp hgz
  have hf_zero : (fun v ↦ h z v * δϱ z v) = 0 :=
    ((hprod.isSmoothPhase.smooth_vel z).continuous.ae_eq_iff_eq volume continuous_const).mp hf_ae
  have hval : (h z ξ * h z ξ) * phaseGaussian z ξ = 0 := by
    have h0 : h z ξ * δϱ z ξ = 0 := congr_fun hf_zero ξ
    dsimp only [δϱ] at h0
    rwa [← mul_assoc] at h0
  have hexp_ne : phaseGaussian z ξ ≠ 0 := (phaseGaussian_pos z ξ).ne'
  have hsq : h z ξ * h z ξ = 0 := (mul_eq_zero.mp hval).resolve_right hexp_ne
  exact mul_self_eq_zero.mp hsq

end Papers.arxiv_2506_21415
