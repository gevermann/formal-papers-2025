module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Santos Gutierrez, Niccolo Zagli,
   Giulia Carigi, "Markov matrix perturbations to optimize dynamical and entropy functionals",
   arXiv:2507.14040, https://arxiv.org/abs/2507.14040. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.PDE.IncompressibleVorticity.Basic
public import PaperLib.Analysis.PDE.IncompressibleFluid
public import PaperLib.InformationTheory.FisherInformation.ScoreMatching.FokkerPlanck
public import PaperLib.Probability.Diffusion.LangevinFokkerPlanck.Basic
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2507_14040.LinearResponse
public import Papers.arxiv_2507_14040.MarkovPerturbation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Continuous-Time Flow Models: Double-Well Fokker–Planck, Kolmogorov NS, and UPOs

Formalization of the analytical continuous-time ODE/PDE/SDE models in Section 4.1.1
(`\eqref{eq:dwp_symm}`, lines 820–835), Section 5.2 (`\eqref{eq:rotation}`, lines 971–1012),
and Section 5.5 (`\eqref{eq: Kolmogorov flow}`, `\eqref{eq: weighted average UPO}`,
`\eqref{eq: perturbation weights}`, lines 1084–1156) of
`revised_arxiv.tex` (`arXiv:2507.14040v2`), proved under standard
Lean axioms:

1. **2D double-well Langevin & Fokker–Planck PDEs with Hamiltonian rotation**:
   `doubleWellPotential`, `doubleWellDrift`, `rotField`, `doubleWellGibbs`,
   `ProbabilityTheory.langevinFokkerPlanck`, `InformationTheory.fokkerPlanckRhsMat`, zero-flux
   rotational PDE, and `doubleWellPaperWitness`.
2. **3D steady Kolmogorov laminar Navier–Stokes solution**: `kolmogorovForcing`,
   `kolmogorovLaminarVel`, `isClassicalNavierStokesOn_kolmogorovLaminarVel`, spatial periodicity,
   vorticity `vecCurl_kolmogorovLaminarVel`, and `kolmogorovPaperWitness`.
3. **Unstable periodic orbit (UPO) residence-time expectation derivatives**: `upoOrbitalAvg`,
   `upoKineticEnergy`, `upoDissipation`, `upoWeight`, `upoExpect`, `upoWeightJacobian`,
   `upoExpectGrad`, `hasDerivAt_upoWeight`, `hasDerivAt_upoExpect_eq_dotProduct`,
   `hasDerivAt_upoExpect_perturbedStationary`, and `upoPaperWitness`.

## Main declarations

* `doubleWellPotential`, `doubleWellDrift`, `rotField`, `doubleWellGibbs`,
  `isClassicalAndWeakDivergenceFreeOn_doubleWellGibbs_smul_rotField`,
  `doubleWell_equilibrium_flux_eq_zero`, `pointwiseDiv_doubleWell_perturbed_flux_eq_zero`,
  `langevinFokkerPlanck_doubleWellGibbs_eq_zero`, `fokkerPlanckRhsMat_doubleWell_eq_zero`,
  `fokkerPlanckRhsMat_doubleWell_rot_eq_zero`, `doubleWellPaperWitness`
* `kolmogorovForcing`, `kolmogorovLaminarVel`, `isClassicalNavierStokesOn_kolmogorovLaminarVel`,
  `kolmogorovLaminarVel_periodic`, `vecCurl_kolmogorovLaminarVel`, `kolmogorovPaperWitness`
* `upoOrbitalAvg`, `upoKineticEnergy`, `upoDissipation`, `upoWeight`, `upoExpect`,
  `upoWeightJacobian`, `upoExpectGrad`, `hasDerivAt_upoWeight`,
  `hasDerivAt_upoExpect_eq_dotProduct`, `hasDerivAt_upoExpect_perturbedStationary`,
  `upoPaperWitness`

## Source correspondence

Corresponds to `arXiv:2507.14040v2` (`revised_arxiv.tex`):
* Section 4.1.1 (lines 820–835, `\eqref{eq:dwp_symm}`): 2D symmetric/asymmetric double-well
  Langevin & Fokker–Planck stationarity.
* Section 5.2 (lines 971–1012, `\eqref{eq:rotation}`): 2D double-well Langevin & Fokker–Planck
  stationarity and zero-flux rotational PDE.
* Section 5.5 (lines 1084–1156, `\eqref{eq: Kolmogorov flow}`, `\eqref{eq: weighted average UPO}`,
  `\eqref{eq: perturbation weights}`): 3D steady Kolmogorov laminar NS solution and UPO response.
-/

public section

namespace Papers.arxiv_2507_14040

open Filter Function MeasureTheory PaperLib Set
open scoped BigOperators ContDiff Gradient InnerProductSpace Laplacian Matrix NNReal Topology

section DoubleWellRotation
local notation "E2" => EuclideanSpace ℝ (Fin 2)
/-- Double-well potential `V(x, y) = x^4 / 4 - x^2 / 2 - α x + y^2 / 2`. -/
@[expose] noncomputable def doubleWellPotential (α : ℝ) (p : E2) : ℝ :=
  p 0 ^ 4 / 4 - p 0 ^ 2 / 2 - α * p 0 + p 1 ^ 2 / 2
@[simp, grind =] theorem doubleWellPotential_apply (α : ℝ) (p : E2) :
    doubleWellPotential α p = p 0 ^ 4 / 4 - p 0 ^ 2 / 2 - α * p 0 + p 1 ^ 2 / 2 := rfl
/-- Double-well gradient drift `-∇V(x, y)`. -/
@[expose] noncomputable def doubleWellDrift (α : ℝ) (p : E2) : E2 :=
  WithLp.toLp 2 ![p 0 - p 0 ^ 3 + α, -p 1]
@[simp, grind =] theorem doubleWellDrift_apply_zero (α : ℝ) (p : E2) :
    doubleWellDrift α p 0 = p 0 - p 0 ^ 3 + α := rfl
@[simp, grind =] theorem doubleWellDrift_apply_one (α : ℝ) (p : E2) :
    doubleWellDrift α p 1 = -p 1 := rfl
/-- Divergence-free Hamiltonian rotation forcing `(1 / 2) • (y, x - x ^ 3)`. -/
@[expose] noncomputable def rotField (p : E2) : E2 :=
  WithLp.toLp 2 ![(1 / 2 : ℝ) * p 1, (1 / 2 : ℝ) * (p 0 - p 0 ^ 3)]
@[simp, grind =] theorem rotField_apply_zero (p : E2) : rotField p 0 = (1 / 2 : ℝ) * p 1 := rfl
@[simp, grind =] theorem rotField_apply_one (p : E2) :
    rotField p 1 = (1 / 2 : ℝ) * (p 0 - p 0 ^ 3) := rfl
/-- Equilibrium Gibbs density `exp(-2 V(x, y) / σ²)`. -/
@[expose] noncomputable def doubleWellGibbs (α σ : ℝ) (p : E2) : ℝ :=
  Real.exp (-doubleWellPotential α p / (σ ^ 2 / 2))
@[simp, grind =] theorem doubleWellGibbs_apply (α σ : ℝ) (p : E2) :
    doubleWellGibbs α σ p = Real.exp (-doubleWellPotential α p / (σ ^ 2 / 2)) := rfl
private noncomputable abbrev eproj {n : ℕ} (i : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  EuclideanSpace.proj (𝕜 := ℝ) i
private lemma toDual_symm_proj {n : ℕ} (i : Fin n) : (InnerProductSpace.toDual ℝ
    (EuclideanSpace ℝ (Fin n))).symm (eproj i) = EuclideanSpace.single i 1 := by
  refine ext_inner_left ℝ fun v => ?_; rw [real_inner_comm, InnerProductSpace.toDual_symm_apply,
    EuclideanSpace.coe_proj, PiLp.inner_apply, Finset.sum_eq_single i (fun j _ hj => by simp [hj])
      (fun h => absurd (Finset.mem_univ i) h)]; simp
private lemma rotField_eq_sum : rotField = fun q : E2 => ((1 / 2 : ℝ) * q 1) •
    EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + ((1 / 2 : ℝ) * (q 0 - q 0 ^ 3)) •
    EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by ext q i; fin_cases i <;> simp
/-- Smoothness (`C^∞`) of `doubleWellPotential α`, `rotField`, and `doubleWellGibbs α σ`. -/
theorem contDiff_doubleWellPotential (α : ℝ) : ContDiff ℝ ∞ (doubleWellPotential α) :=
  let h0 := (eproj (0 : Fin 2)).contDiff (𝕜 := ℝ) (n := ∞)
  let h1 := (eproj (1 : Fin 2)).contDiff (𝕜 := ℝ) (n := ∞)
  ((((h0.pow 4).div_const 4).sub ((h0.pow 2).div_const 2)).sub (contDiff_const.mul h0)).add
    ((h1.pow 2).div_const 2)
/-- `rotField` is smooth (`C^∞`) on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_rotField : ContDiff ℝ ∞ rotField := by
  rw [rotField_eq_sum]; exact ((contDiff_const.mul ((eproj (1 : Fin 2)).contDiff)).smul
    contDiff_const).add ((contDiff_const.mul (((eproj (0 : Fin 2)).contDiff).sub
      (((eproj (0 : Fin 2)).contDiff).pow 3))).smul contDiff_const)
/-- `doubleWellGibbs α σ` is smooth (`C^∞`) on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_doubleWellGibbs (α σ : ℝ) : ContDiff ℝ ∞ (doubleWellGibbs α σ) :=
  ((contDiff_doubleWellPotential α).neg.div_const (σ ^ 2 / 2)).exp
/-- Exact gradient `∇ V(x, y) = (x^3 - x - α, y)` and negative-gradient identity. -/
theorem gradient_doubleWellPotential (α : ℝ) (p : E2) :
    ∇ (doubleWellPotential α) p = WithLp.toLp 2 ![p 0 ^ 3 - p 0 - α, p 1] := by
  have h0 := (eproj (0 : Fin 2)).hasFDerivAt (x := p)
  have h1 := (eproj (1 : Fin 2)).hasFDerivAt (x := p)
  have hV := ((((h0.pow 4).mul_const (4 : ℝ)⁻¹).sub ((h0.pow 2).mul_const (2 : ℝ)⁻¹)).sub
    (h0.const_mul α)).add ((h1.pow 2).mul_const (2 : ℝ)⁻¹)
  have hfn : ((((fun y => eproj (0 : Fin 2) y ^ 4 * (4 : ℝ)⁻¹) - fun y => eproj (0 : Fin 2) y ^ 2
      * (2 : ℝ)⁻¹) - fun y => α * eproj (0 : Fin 2) y) + fun y => eproj (1 : Fin 2) y ^ 2 *
      (2 : ℝ)⁻¹) = doubleWellPotential α := by
    ext q; simp [doubleWellPotential_apply, div_eq_mul_inv]
  rw [hfn] at hV; have hfd : HasFDerivAt (doubleWellPotential α) ((p 0 ^ 3 - p 0 - α) •
      eproj (0 : Fin 2) + p 1 • eproj (1 : Fin 2)) p := hV.congr_fderiv (by ext v; simp; ring)
  rw [hfd.hasGradientAt.gradient, map_add, map_smul, map_smul, toDual_symm_proj, toDual_symm_proj]
  ext i; fin_cases i <;> simp
/-- Identity `doubleWellDrift α p = -∇ (doubleWellPotential α) p`. -/
theorem doubleWellDrift_eq_neg_gradient (α : ℝ) (p : E2) :
    doubleWellDrift α p = -∇ (doubleWellPotential α) p := by
  rw [gradient_doubleWellPotential]; ext i; fin_cases i <;> simp; ring
/-- Divergence-freeness of `rotField` (`∇ · R = 0`) and orthogonality to `∇ V_0`. -/
theorem pointwiseDiv_rotField (p : E2) : TauCeti.PDE.pointwiseDiv rotField p = 0 := by
  have h0 := (eproj (0 : Fin 2)).hasFDerivAt (x := p)
  have h1 := (eproj (1 : Fin 2)).hasFDerivAt (x := p)
  have hR : HasFDerivAt rotField (((1 / 2 : ℝ) • eproj (1 : Fin 2)).smulRight
    (EuclideanSpace.single (0 : Fin 2) 1) + (((1 / 2 : ℝ) * (1 - 3 * p 0 ^ 2)) •
      eproj (0 : Fin 2)).smulRight (EuclideanSpace.single (1 : Fin 2) 1)) p := by
    rw [rotField_eq_sum]; exact ((h1.const_mul (1 / 2 : ℝ)).smul_const _).add ((((h0.sub
      (h0.pow 3)).const_mul (1 / 2 : ℝ)).congr_fderiv (by ext v; simp; ring)).smul_const _)
  rw [TauCeti.PDE.pointwiseDiv_apply, hR.fderiv]; simp [LinearMap.trace_smulRight]
/-- Inner product `⟪rotField p, ∇ (doubleWellPotential α) p⟫_ℝ = -(1 / 2) * α * p 1`. -/
theorem inner_rotField_gradient_doubleWellPotential (α : ℝ) (p : E2) :
    ⟪rotField p, ∇ (doubleWellPotential α) p⟫_ℝ = -(1 / 2 : ℝ) * α * p 1 := by
  rw [gradient_doubleWellPotential, PiLp.inner_apply, Fin.sum_univ_two]; simp; ring
/-- Product rule `pointwiseDiv (f • u) = f * pointwiseDiv u + ⟪u, ∇ f⟫` for
`TauCeti.PDE.pointwiseDiv`. -/
theorem pointwiseDiv_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → ℝ} {u : E → E} {x : E} (hf : DifferentiableAt ℝ f x)
    (hu : DifferentiableAt ℝ u x) : TauCeti.PDE.pointwiseDiv (fun y => f y • u y) x =
      f x * TauCeti.PDE.pointwiseDiv u x + ⟪u x, ∇ f x⟫_ℝ := by
  rw [TauCeti.PDE.pointwiseDiv_apply, TauCeti.PDE.pointwiseDiv_apply, show fderiv ℝ
    (fun y => f y • u y) x = f x • fderiv ℝ u x + (fderiv ℝ f x).smulRight (u x) from
      (hf.hasFDerivAt.smul hu.hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
    ContinuousLinearMap.coe_smulRight, LinearMap.map_add, LinearMap.map_smul,
    LinearMap.trace_smulRight, smul_eq_mul]; congr 1; rw [inner_gradient_right]; simp
/-- For any differentiable `g`, `g (doubleWellPotential 0 q) • rotField q` is divergence-free. -/
theorem pointwiseDiv_comp_doubleWellPotential_smul_rotField {g : ℝ → ℝ}
    (hg : Differentiable ℝ g) (p : E2) :
    TauCeti.PDE.pointwiseDiv (fun q => g (doubleWellPotential 0 q) • rotField q) p = 0 := by
  have hV := (contDiff_doubleWellPotential 0).differentiable (by simp) p
  have hgV : DifferentiableAt ℝ (fun q => g (doubleWellPotential 0 q)) p := (hg _).comp p hV
  rw [pointwiseDiv_smul hgV (contDiff_rotField.differentiable (by simp) p),
    pointwiseDiv_rotField, mul_zero, zero_add]
  have hgrad : ∇ (fun q => g (doubleWellPotential 0 q)) p =
      deriv g (doubleWellPotential 0 p) • ∇ (doubleWellPotential 0) p :=
    ((hg _).hasDerivAt.comp_hasGradientAt hV.hasGradientAt).gradient
  rw [hgrad, real_inner_smul_right, inner_rotField_gradient_doubleWellPotential]; ring
/-- At `α = 0`, `doubleWellGibbs 0 σ q • rotField q` has zero pointwise divergence everywhere. -/
theorem pointwiseDiv_doubleWellGibbs_smul_rotField (σ : ℝ) (p : E2) :
    TauCeti.PDE.pointwiseDiv (fun q => doubleWellGibbs 0 σ q • rotField q) p = 0 :=
  pointwiseDiv_comp_doubleWellPotential_smul_rotField
    ((differentiable_id.neg.div_const (σ ^ 2 / 2)).exp) p
/-- Classical and weak divergence-freeness of `doubleWellGibbs 0 σ • rotField` wrt Haar measure.
-/
theorem isClassicalAndWeakDivergenceFreeOn_doubleWellGibbs_smul_rotField (σ : ℝ)
    {μ : Measure E2} [μ.IsAddHaarMeasure] : TauCeti.PDE.IsClassicalDivergenceFreeOn Set.univ
        (fun q => doubleWellGibbs 0 σ q • rotField q) ∧
      TauCeti.PDE.IsWeakDivergenceFreeOn μ (⊤ : TopologicalSpace.Opens E2)
        (fun q => doubleWellGibbs 0 σ q • rotField q) :=
  have hc : TauCeti.PDE.IsClassicalDivergenceFreeOn Set.univ
      (fun q => doubleWellGibbs 0 σ q • rotField q) :=
    ⟨(((contDiff_doubleWellGibbs 0 σ).smul contDiff_rotField).differentiable
      (by simp)).differentiableOn, fun p _ => pointwiseDiv_doubleWellGibbs_smul_rotField σ p⟩
  ⟨hc, hc.isWeakDivergenceFreeOn (((contDiff_doubleWellGibbs 0 σ).smul contDiff_rotField).of_le
    (by simp)).contDiffOn⟩
/-- Stationary Fokker–Planck equilibrium flux vanishes and adding `rotField` keeps `∇ · J = 0`. -/
theorem doubleWell_equilibrium_flux_eq_zero (α : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (p : E2) :
    doubleWellGibbs α σ p • doubleWellDrift α p - (σ ^ 2 / 2) • ∇ (doubleWellGibbs α σ) p =
      0 := by
  have hV := (contDiff_doubleWellPotential α).differentiable (by simp) p
  have hg := ((Real.hasDerivAt_exp _).comp _ ((hasDerivAt_id
    (doubleWellPotential α p)).neg.div_const (σ ^ 2 / 2))).comp_hasGradientAt hV.hasGradientAt
  have hg' : HasGradientAt (doubleWellGibbs α σ) ((Real.exp (-doubleWellPotential α p /
      (σ ^ 2 / 2)) * (-1 / (σ ^ 2 / 2))) • ∇ (doubleWellPotential α) p) p := by
    change HasGradientAt (doubleWellGibbs α σ) _ p at hg; simpa using hg
  rw [doubleWellDrift_eq_neg_gradient, hg'.gradient, smul_smul, smul_neg, ← neg_smul]
  have hne : σ ^ 2 / 2 ≠ 0 := by positivity
  ext i; simp [doubleWellGibbs_apply]; field_simp [hne]; ring
/-- At `α = 0` and `σ ≠ 0`, the full Fokker–Planck flux with `rotField` has zero divergence. -/
theorem pointwiseDiv_doubleWell_perturbed_flux_eq_zero {σ : ℝ} (hσ : σ ≠ 0) (p : E2) :
    TauCeti.PDE.pointwiseDiv (fun q => doubleWellGibbs 0 σ q • (doubleWellDrift 0 q +
      rotField q) - (σ ^ 2 / 2) • ∇ (doubleWellGibbs 0 σ) q) p = 0 := by
  have hflux : (fun q => doubleWellGibbs 0 σ q • (doubleWellDrift 0 q + rotField q) -
      (σ ^ 2 / 2) • ∇ (doubleWellGibbs 0 σ) q) = fun q => doubleWellGibbs 0 σ q • rotField q := by
    ext q i; have h0 := congr_arg (fun v : E2 => v i) (doubleWell_equilibrium_flux_eq_zero 0 hσ q)
    simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, PiLp.zero_apply, smul_eq_mul]
      at h0 ⊢; linarith
  rw [hflux]; exact pointwiseDiv_doubleWellGibbs_smul_rotField σ p
/-- Equilibrium Gibbs density `doubleWellGibbs α σ` solves `langevinFokkerPlanck` with `v = σ ^ 2`.
-/
theorem langevinFokkerPlanck_doubleWellGibbs_eq_zero (α : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (p : E2) :
    ProbabilityTheory.langevinFokkerPlanck (doubleWellPotential α) (σ ^ 2)
      (doubleWellGibbs α σ) p = 0 := by
  have hgibbs : (fun y : E2 => (1 : ℝ) * Real.exp (-2 * doubleWellPotential α y / σ ^ 2)) =
      doubleWellGibbs α σ := by
    ext y; simp only [one_mul, doubleWellGibbs_apply]; congr 1; ring
  rw [← hgibbs]
  exact ProbabilityTheory.langevinFokkerPlanck_gibbs_eq_zero (pow_ne_zero 2 hσ)
    ((contDiff_doubleWellPotential α).of_le (by simp)) 1 p
private lemma differentiable_doubleWellDrift (α : ℝ) : Differentiable ℝ (doubleWellDrift α) := by
  have heq : doubleWellDrift α = fun q : E2 =>
      (q 0 - q 0 ^ 3 + α) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      (-q 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext q i; fin_cases i <;> simp
  rw [heq]
  have h0 := (eproj (0 : Fin 2)).differentiable
  have h1 := (eproj (1 : Fin 2)).differentiable
  exact (((h0.sub (h0.pow 3)).add_const α).smul_const _).add (h1.neg.smul_const _)
private lemma fokkerPlanckRhsMat_constScalar_eq_neg_pointwiseDiv {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (σ : ℝ) (hρ_pos : ∀ y, 0 < ρ y)
    (hρ_cd : ContDiff ℝ ∞ ρ) {p : EuclideanSpace ℝ (Fin n)} (hF : DifferentiableAt ℝ F p)
    (t : ℝ) :
    InformationTheory.fokkerPlanckRhsMat (fun y _ => F y)
      (fun _ _ => σ • (1 : Matrix (Fin n) (Fin n) ℝ)) (fun y _ => ρ y) p t =
      -TauCeti.PDE.pointwiseDiv (fun y => ρ y • F y - (σ ^ 2 / 2) • ∇ ρ y) p := by
  open scoped Matrix.Norms.L2Operator in
  have hcont := InformationTheory.fokkerPlanckRhsMat_eq_neg_divVec_probFlowVelocityMat
    (f := fun y _ => F y) (G := fun _ _ => σ • (1 : Matrix (Fin n) (Fin n) ℝ))
    (p := fun y _ => ρ y) (t := t) (hρ_pos p) ((hρ_cd.of_le (by simp)).contDiffAt (x := p))
    (contDiff_const.contDiffAt (x := p)) hF
  have hvf : (fun y : EuclideanSpace ℝ (Fin n) => ρ y • InformationTheory.probFlowVelocityMat
      (InformationTheory.driftCorrectedMat (fun z _ => F z)
        (fun _ _ => σ • (1 : Matrix (Fin n) (Fin n) ℝ)))
      (fun _ _ => σ • (1 : Matrix (Fin n) (Fin n) ℝ))
      (fun z _ => InformationTheory.densityScore ρ z) y t) =
      fun y : EuclideanSpace ℝ (Fin n) => ρ y • F y - (σ ^ 2 / 2) • ∇ ρ y := by
    ext y i
    rw [PiLp.smul_apply, smul_eq_mul, InformationTheory.probFlowVelocityMat_apply,
      InformationTheory.driftCorrectedMat_const_diffusion]
    have hmat : (σ • (1 : Matrix (Fin n) (Fin n) ℝ)) *
        (σ • (1 : Matrix (Fin n) (Fin n) ℝ))ᵀ =
        (σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      rw [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, smul_smul, sq]
    have hsum : ∑ j : Fin n, ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) i j *
        InformationTheory.densityScore ρ y j =
        σ ^ 2 * InformationTheory.densityScore ρ y i := by
      simp [Matrix.one_apply]
    have hgrad : ρ y * InformationTheory.densityScore ρ y i = ∇ ρ y i := by
      have hs := InformationTheory.smul_densityScore_eq_gradient
        ((hρ_cd.differentiable (by simp)) y) (hρ_pos y).ne'
      simpa [PiLp.smul_apply, smul_eq_mul] using
        congrArg (fun v : EuclideanSpace ℝ (Fin n) => v i) hs
    rw [hmat, hsum]; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    rw [← hgrad]; ring
  rw [hcont, hvf, InformationTheory.divVec_apply, TauCeti.PDE.pointwiseDiv_apply]
/-- Stationary Fokker–Planck PDE `fokkerPlanckRhsMat` vanishes for the 2D double-well system. -/
theorem fokkerPlanckRhsMat_doubleWell_eq_zero (α : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (p : E2) (t : ℝ) :
    InformationTheory.fokkerPlanckRhsMat (fun y _ => doubleWellDrift α y)
      (fun _ _ => σ • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (fun y _ => doubleWellGibbs α σ y) p t = 0 := by
  rw [fokkerPlanckRhsMat_constScalar_eq_neg_pointwiseDiv (F := doubleWellDrift α)
    (ρ := doubleWellGibbs α σ) σ (fun y => Real.exp_pos _) (contDiff_doubleWellGibbs α σ)
    ((differentiable_doubleWellDrift α) p) t]
  have hzero : (fun y : E2 => doubleWellGibbs α σ y • doubleWellDrift α y -
      (σ ^ 2 / 2) • ∇ (doubleWellGibbs α σ) y) = fun _ => 0 :=
    funext (doubleWell_equilibrium_flux_eq_zero α hσ)
  rw [hzero, TauCeti.PDE.pointwiseDiv_apply, fderiv_fun_const]; simp
/-- Adding the divergence-free rotation `rotField` at `α = 0` preserves `fokkerPlanckRhsMat = 0`.
-/
theorem fokkerPlanckRhsMat_doubleWell_rot_eq_zero {σ : ℝ} (hσ : σ ≠ 0) (p : E2) (t : ℝ) :
    InformationTheory.fokkerPlanckRhsMat (fun y _ => doubleWellDrift 0 y + rotField y)
      (fun _ _ => σ • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (fun y _ => doubleWellGibbs 0 σ y) p t = 0 := by
  rw [fokkerPlanckRhsMat_constScalar_eq_neg_pointwiseDiv
    (F := fun y => doubleWellDrift 0 y + rotField y) (ρ := doubleWellGibbs 0 σ) σ
    (fun y => Real.exp_pos _) (contDiff_doubleWellGibbs 0 σ)
    (((differentiable_doubleWellDrift 0) p).add (contDiff_rotField.differentiable (by simp) p)) t,
    pointwiseDiv_doubleWell_perturbed_flux_eq_zero hσ p, neg_zero]
/-- Concrete non-vacuity witness for the 2D double-well and rotational Fokker–Planck equations at
`σ = 2 / 5` and `α = 0`. -/
theorem doubleWellPaperWitness :
    let σ : ℝ := 2 / 5
    (∀ p : E2, 0 < doubleWellGibbs 0 σ p) ∧
      (∀ p : E2, ProbabilityTheory.langevinFokkerPlanck (doubleWellPotential 0) (σ ^ 2)
        (doubleWellGibbs 0 σ) p = 0) ∧
      (∀ p : E2, ∀ t : ℝ, InformationTheory.fokkerPlanckRhsMat (fun y _ => doubleWellDrift 0 y)
        (fun _ _ => σ • (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (fun y _ => doubleWellGibbs 0 σ y) p t = 0) ∧
      (∀ p : E2, ∀ t : ℝ, InformationTheory.fokkerPlanckRhsMat
        (fun y _ => doubleWellDrift 0 y + rotField y)
        (fun _ _ => σ • (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (fun y _ => doubleWellGibbs 0 σ y) p t = 0) ∧
      rotField (WithLp.toLp 2 ![0, 2]) ≠ 0 := by
  have hσ : (2 / 5 : ℝ) ≠ 0 := by norm_num
  refine ⟨fun p => Real.exp_pos _,
    fun p => langevinFokkerPlanck_doubleWellGibbs_eq_zero 0 hσ p,
    fun p t => fokkerPlanckRhsMat_doubleWell_eq_zero 0 hσ p t,
    fun p t => fokkerPlanckRhsMat_doubleWell_rot_eq_zero hσ p t,
    fun h => by have h0 := congrArg (fun v : E2 => v 0) h; simp [rotField_apply_zero] at h0⟩
end DoubleWellRotation
section KolmogorovAndUPO
open IncompressibleNavierStokes
/-- Kolmogorov sinusoidal body forcing `(Ω * sin (2 * π * y / Ly), 0, 0)`. -/
@[expose] noncomputable def kolmogorovForcing (Ω Ly : ℝ) (q : Vec3) : Vec3 :=
  WithLp.toLp 2 ![Ω * Real.sin (2 * Real.pi * q 1 / Ly), 0, 0]
@[simp, grind =] theorem kolmogorovForcing_apply_zero (Ω Ly : ℝ) (q : Vec3) :
    kolmogorovForcing Ω Ly q 0 = Ω * Real.sin (2 * Real.pi * q 1 / Ly) := rfl
@[simp, grind =] theorem kolmogorovForcing_apply_one (Ω Ly : ℝ) (q : Vec3) :
    kolmogorovForcing Ω Ly q 1 = 0 := rfl
@[simp, grind =] theorem kolmogorovForcing_apply_two (Ω Ly : ℝ) (q : Vec3) :
    kolmogorovForcing Ω Ly q 2 = 0 := rfl
/-- Steady laminar velocity field solving forced 3D Kolmogorov Navier–Stokes flow. -/
@[expose] noncomputable def kolmogorovLaminarVel (ν Ω Ly : ℝ) (q : Vec3) : Vec3 :=
  WithLp.toLp 2 ![Ω * ν⁻¹ * (Ly / (2 * Real.pi)) ^ 2 * Real.sin (2 * Real.pi * q 1 / Ly), 0, 0]
@[simp, grind =] theorem kolmogorovLaminarVel_apply_zero (ν Ω Ly : ℝ) (q : Vec3) :
    kolmogorovLaminarVel ν Ω Ly q 0 =
      Ω * ν⁻¹ * (Ly / (2 * Real.pi)) ^ 2 * Real.sin (2 * Real.pi * q 1 / Ly) := rfl
@[simp, grind =] theorem kolmogorovLaminarVel_apply_one (ν Ω Ly : ℝ) (q : Vec3) :
    kolmogorovLaminarVel ν Ω Ly q 1 = 0 := rfl
@[simp, grind =] theorem kolmogorovLaminarVel_apply_two (ν Ω Ly : ℝ) (q : Vec3) :
    kolmogorovLaminarVel ν Ω Ly q 2 = 0 := rfl
private lemma kolmogorovLaminarVel_eq_smul (ν Ω Ly : ℝ) : kolmogorovLaminarVel ν Ω Ly = fun q :
    Vec3 => (Ω * ν⁻¹ * (Ly / (2 * Real.pi)) ^ 2 * Real.sin (2 * Real.pi * q 1 / Ly)) •
      EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by ext q i; fin_cases i <;> simp
/-- `kolmogorovLaminarVel ν Ω Ly` is smooth (`C^∞`) on `Vec3`. -/
theorem contDiff_kolmogorovLaminarVel (ν Ω Ly : ℝ) :
    ContDiff ℝ ∞ (kolmogorovLaminarVel ν Ω Ly) := by
  rw [kolmogorovLaminarVel_eq_smul]; have h1 := (eproj (1 : Fin 3)).contDiff (𝕜 := ℝ) (n := ∞)
  exact (contDiff_const.mul ((Real.contDiff_sin).comp
    ((contDiff_const.mul h1).div_const Ly))).smul contDiff_const
private lemma hasFDerivAt_kolmogorovLaminarVel (ν Ω Ly : ℝ) (q : Vec3) :
    HasFDerivAt (kolmogorovLaminarVel ν Ω Ly) (((Ω * ν⁻¹ * (Ly / (2 * Real.pi)) ^ 2 *
      (2 * Real.pi / Ly) * Real.cos (2 * Real.pi * q 1 / Ly)) • eproj (1 : Fin 3)).smulRight
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) q := by
  rw [kolmogorovLaminarVel_eq_smul]; have harg : HasFDerivAt (fun y : Vec3 => 2 * Real.pi * y 1 /
      Ly) ((2 * Real.pi / Ly) • eproj (1 : Fin 3)) q := (((eproj (1 : Fin 3)).hasFDerivAt
      (x := q)).const_mul (2 * Real.pi)).mul_const Ly⁻¹ |>.congr_fderiv (by ext v; simp; ring)
  exact ((((Real.hasDerivAt_sin _).comp_hasFDerivAt q harg).const_mul _).congr_fderiv
    (by ext v; simp; ring)).smul_const _
/-- `kolmogorovLaminarVel ν Ω Ly` is classically divergence-free on `Set.univ`. -/
theorem isClassicalDivergenceFreeOn_kolmogorovLaminarVel (ν Ω Ly : ℝ) :
    TauCeti.PDE.IsClassicalDivergenceFreeOn Set.univ (kolmogorovLaminarVel ν Ω Ly) :=
  ⟨((contDiff_kolmogorovLaminarVel ν Ω Ly).differentiable (by simp)).differentiableOn,
    fun q _ => by rw [TauCeti.PDE.pointwiseDiv_apply, (hasFDerivAt_kolmogorovLaminarVel ν Ω Ly
      q).fderiv]; simp [LinearMap.trace_smulRight]⟩
/-- Self-convection `(v · ∇) v` of `kolmogorovLaminarVel` vanishes identically. -/
theorem directionalConvection_kolmogorovLaminarVel_self (ν Ω Ly : ℝ) (q : Vec3) :
    TauCeti.PDE.directionalConvection (kolmogorovLaminarVel ν Ω Ly)
      (kolmogorovLaminarVel ν Ω Ly) q = 0 := by
  rw [TauCeti.PDE.directionalConvection_apply, (hasFDerivAt_kolmogorovLaminarVel ν Ω Ly q).fderiv]
  simp [ContinuousLinearMap.smulRight_apply]
/-- Vector Laplacian `Δ (kolmogorovLaminarVel ν Ω Ly) q = -(ν⁻¹ • kolmogorovForcing Ω Ly q)`. -/
theorem laplacian_kolmogorovLaminarVel {ν Ω Ly : ℝ} (hν : ν ≠ 0) (hLy : Ly ≠ 0) (q : Vec3) :
    Δ (kolmogorovLaminarVel ν Ω Ly) q = -(ν⁻¹ • kolmogorovForcing Ω Ly q) := by
  let c := Ω * ν⁻¹ * (Ly / (2 * Real.pi)) ^ 2; let k := 2 * Real.pi / Ly
  let φ : Vec3 → ℝ := fun y => c * Real.sin (k * y 1); let p1 := eproj (1 : Fin 3)
  have hcomp : kolmogorovLaminarVel ν Ω Ly = (ContinuousLinearMap.toSpanSingleton ℝ
      (EuclideanSpace.single (0 : Fin 3) 1)) ∘ φ := by
    rw [kolmogorovLaminarVel_eq_smul]; ext y i; simp [φ, c, k, mul_div_right_comm]
  have hφ : ContDiff ℝ ∞ φ := contDiff_const.mul ((Real.contDiff_sin).comp
    (contDiff_const.mul p1.contDiff))
  rw [hcomp, ((hφ.contDiffAt (x := q)).of_le (by simp)).laplacian_CLM_comp_left]
  change (Δ φ q) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) = _
  have hfd (y : Vec3) : HasFDerivAt φ ((c * k * Real.cos (k * y 1)) • eproj (1 : Fin 3)) y :=
    ((((Real.hasDerivAt_sin (k * y 1)).comp_hasFDerivAt y ((p1.hasFDerivAt
      (x := y)).const_mul k)).const_mul c).congr_fderiv
      (by ext w; simp [p1, smul_eq_mul]; ring)).congr_of_eventuallyEq EventuallyEq.rfl
  have hf1 : fderiv ℝ φ = fun y => (c * k * Real.cos (k * y 1)) • eproj (1 : Fin 3) :=
    funext fun y => (hfd y).fderiv
  have hf2 : fderiv ℝ (fderiv ℝ φ) q = (-(c * k ^ 2 * Real.sin (k * q 1)) •
      eproj (1 : Fin 3)).smulRight (eproj (1 : Fin 3)) := by
    rw [hf1]; exact (((((Real.hasDerivAt_cos (k * q 1)).comp_hasFDerivAt q ((p1.hasFDerivAt
      (x := q)).const_mul k)).const_mul (c * k)).congr_fderiv
      (by ext w; simp [p1, smul_eq_mul]; ring)).smul_const _).fderiv
  have hpi : (2 : ℝ) * Real.pi ≠ 0 := by positivity [Real.pi_pos]
  have hck : c * k ^ 2 = Ω * ν⁻¹ := by dsimp [c, k]; field_simp [hν, hLy, hpi]
  have hsum : (∑ x, ((stdOrthonormalBasis ℝ Vec3) x).ofLp 1 *
      ((stdOrthonormalBasis ℝ Vec3) x).ofLp 1) = 1 := by
    simpa [PiLp.inner_apply, real_inner_comm] using
      (stdOrthonormalBasis ℝ Vec3).sum_inner_mul_inner
        (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
  rw [TauCeti.laplacian_eq_traceL, hf2, TauCeti.traceL_apply]; simp only [← Finset.mul_sum,
    ContinuousLinearMap.smulRight_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul,
    neg_mul, Finset.sum_neg_distrib, mul_assoc, hsum, mul_one, hck]
  ext i; fin_cases i <;> simp [kolmogorovForcing_apply_zero, k, mul_div_right_comm]; ring
/-- `kolmogorovLaminarVel` is a global classical steady Navier–Stokes solution with `p = 0`. -/
theorem isClassicalNavierStokesOn_kolmogorovLaminarVel {ν : ℝ} (hν : ν ≠ 0) (Ω : ℝ)
    {Ly : ℝ} (hLy : Ly ≠ 0) : TauCeti.PDE.IsClassicalNavierStokesOn ν
      (fun z : ℝ × Vec3 => kolmogorovForcing Ω Ly z.2) Set.univ Set.univ
      (fun z : ℝ × Vec3 => kolmogorovLaminarVel ν Ω Ly z.2) 0 := by
  intro t _; refine ⟨((contDiff_kolmogorovLaminarVel ν Ω Ly).of_le (by simp)).contDiffOn,
    isClassicalDivergenceFreeOn_kolmogorovLaminarVel ν Ω Ly, differentiableOn_const 0,
    fun q _ => ⟨differentiableAt_const (kolmogorovLaminarVel ν Ω Ly q), ?_⟩⟩
  change deriv (fun _ : ℝ => kolmogorovLaminarVel ν Ω Ly q) t + TauCeti.PDE.directionalConvection
    (kolmogorovLaminarVel ν Ω Ly) (kolmogorovLaminarVel ν Ω Ly) q -
    ν • Δ (kolmogorovLaminarVel ν Ω Ly) q + ∇ (fun _ : Vec3 => (0 : ℝ)) q =
    kolmogorovForcing Ω Ly q
  rw [deriv_const, directionalConvection_kolmogorovLaminarVel_self, laplacian_kolmogorovLaminarVel
    (ν := ν) (Ω := Ω) hν hLy q, show ∇ (fun _ : Vec3 => (0 : ℝ)) q = 0 by simp [gradient], smul_neg,
    smul_smul, mul_inv_cancel₀ hν, one_smul]; simp
/-- Spatial `(Lx, Ly, Lz)`-periodicity of `kolmogorovLaminarVel`. -/
theorem kolmogorovLaminarVel_periodic (ν Ω Lx Ly Lz : ℝ) (q : Vec3) :
    kolmogorovLaminarVel ν Ω Ly (q + Lx • EuclideanSpace.single 0 1) =
        kolmogorovLaminarVel ν Ω Ly q ∧
      kolmogorovLaminarVel ν Ω Ly (q + Ly • EuclideanSpace.single 1 1) =
        kolmogorovLaminarVel ν Ω Ly q ∧
      kolmogorovLaminarVel ν Ω Ly (q + Lz • EuclideanSpace.single 2 1) =
        kolmogorovLaminarVel ν Ω Ly q := by
  refine ⟨by ext i; fin_cases i <;> simp, ?_, by ext i; fin_cases i <;> simp⟩; ext i
  fin_cases i <;> try rfl
  change kolmogorovLaminarVel ν Ω Ly (q + Ly • EuclideanSpace.single 1 1) 0 =
    kolmogorovLaminarVel ν Ω Ly q 0
  rw [kolmogorovLaminarVel_apply_zero, kolmogorovLaminarVel_apply_zero, PiLp.add_apply,
    PiLp.smul_apply, PiLp.single_apply, ite_eq_left_iff.mpr (fun h => absurd rfl h), smul_eq_mul,
    mul_one]; by_cases hLy : Ly = 0
  · subst hLy; simp
  · rw [show 2 * Real.pi * (q 1 + Ly) / Ly = 2 * Real.pi * q 1 / Ly + 2 * Real.pi by
      field_simp [hLy], Real.sin_add_two_pi]
/-- Exact vorticity `vecCurl (kolmogorovLaminarVel ν Ω Ly) q` along the third coordinate axis. -/
theorem vecCurl_kolmogorovLaminarVel {ν Ω Ly : ℝ} (hν : ν ≠ 0) (hLy : Ly ≠ 0) (q : Vec3) :
    vecCurl (kolmogorovLaminarVel ν Ω Ly) q = EuclideanSpace.single (2 : Fin 3)
      (-(Ω * ν⁻¹ * (Ly / (2 * Real.pi)) * Real.cos (2 * Real.pi * q 1 / Ly))) := by
  have h1 : HasFDerivAt (fun y : Vec3 => kolmogorovLaminarVel ν Ω Ly y 0) ((Ω * ν⁻¹ *
      (Ly / (2 * Real.pi)) ^ 2 * (2 * Real.pi / Ly) * Real.cos (2 * Real.pi * q 1 / Ly)) •
      eproj (1 : Fin 3)) q := ((eproj (0 : Fin 3)).hasFDerivAt.comp q
    (hasFDerivAt_kolmogorovLaminarVel ν Ω Ly q)).congr_fderiv
    (by ext v; simp [ContinuousLinearMap.smulRight_apply])
  have hpi : (2 : ℝ) * Real.pi ≠ 0 := by positivity [Real.pi_pos]
  ext m; rw [vecCurl_apply]; fin_cases m
  · simp [curlIndexPair_zero]
  · simp only [Fin.reduceFinMk, curlIndexPair_one, kolmogorovLaminarVel_apply_two,
      fderiv_fun_const, Pi.zero_apply, zero_apply, PiLp.single_apply, Fin.reduceEq, ↓reduceIte,
      sub_zero]; change fderiv ℝ (fun y : Vec3 => kolmogorovLaminarVel ν Ω Ly y 0) q
      (EuclideanSpace.single 2 1) = 0; rw [h1.fderiv]; simp
  · simp only [Fin.reduceFinMk, curlIndexPair_two, kolmogorovLaminarVel_apply_one,
      fderiv_fun_const, Pi.zero_apply, zero_apply, zero_sub, PiLp.single_apply, ↓reduceIte]
    change -fderiv ℝ (fun y : Vec3 => kolmogorovLaminarVel ν Ω Ly y 0) q
      (EuclideanSpace.single 1 1) = _; rw [h1.fderiv]; simp only [smul_apply,
      EuclideanSpace.coe_proj, PiLp.single_apply, ↓reduceIte, smul_eq_mul, mul_one]
    field_simp [hν, hLy, hpi]
/-- Non-vacuity witness with exact Kolmogorov params (`ν=0.05`, `Ω=1`, `Lx=Ly=2π`, `Lz=π`). -/
theorem kolmogorovPaperWitness : let ν : ℝ := 1 / 20; let Ω : ℝ := 1
    let Lx : ℝ := 2 * Real.pi; let Ly : ℝ := 2 * Real.pi; let Lz : ℝ := Real.pi
    TauCeti.PDE.IsClassicalNavierStokesOn ν (fun z : ℝ × Vec3 => kolmogorovForcing Ω Ly z.2)
        Set.univ Set.univ (fun z : ℝ × Vec3 => kolmogorovLaminarVel ν Ω Ly z.2) 0 ∧
      kolmogorovLaminarVel ν Ω Ly (WithLp.toLp 2 ![0, Real.pi / 2, 0]) 0 = 20 ∧
      (∀ q : Vec3, kolmogorovLaminarVel ν Ω Ly (q + Lx • EuclideanSpace.single 0 1) =
          kolmogorovLaminarVel ν Ω Ly q ∧
        kolmogorovLaminarVel ν Ω Ly (q + Ly • EuclideanSpace.single 1 1) =
          kolmogorovLaminarVel ν Ω Ly q ∧
        kolmogorovLaminarVel ν Ω Ly (q + Lz • EuclideanSpace.single 2 1) =
          kolmogorovLaminarVel ν Ω Ly q) := by
  have hpi : (2 : ℝ) * Real.pi ≠ 0 := by positivity [Real.pi_pos]
  refine ⟨isClassicalNavierStokesOn_kolmogorovLaminarVel (by norm_num) 1 hpi, ?_,
    kolmogorovLaminarVel_periodic (1 / 20) 1 (2 * Real.pi) (2 * Real.pi) Real.pi⟩
  simp only [kolmogorovLaminarVel_apply_zero]; rw [show (2 * Real.pi * (WithLp.toLp 2 ![0,
    Real.pi / 2, 0] : Vec3) 1) / (2 * Real.pi) = Real.pi / 2 by simp, Real.sin_pi_div_two]
  norm_num
/-- Periodic-orbit time average `T⁻¹ ∫₀ᵀ h(γ(s)) ds`. -/
@[expose] noncomputable def upoOrbitalAvg {E : Type*} (γ : ℝ → E) (T : ℝ) (h : E → ℝ) : ℝ :=
  T⁻¹ * ∫ s in (0 : ℝ)..T, h (γ s)
@[simp, grind =] theorem upoOrbitalAvg_apply {E : Type*} (γ : ℝ → E) (T : ℝ) (h : E → ℝ) :
    upoOrbitalAvg γ T h = T⁻¹ * ∫ s in (0 : ℝ)..T, h (γ s) := rfl
/-- Kinetic energy density `‖v x‖ ^ 2 / 2`. -/
@[expose] noncomputable def upoKineticEnergy (v : Vec3 → Vec3) (x : Vec3) : ℝ := ‖v x‖ ^ 2 / 2
@[simp, grind =] theorem upoKineticEnergy_apply (v : Vec3 → Vec3) (x : Vec3) :
    upoKineticEnergy v x = ‖v x‖ ^ 2 / 2 := rfl
/-- Enstrophy-based viscous dissipation density `ν * ‖∇ × v‖ ^ 2`. -/
@[expose] noncomputable def upoDissipation (ν : ℝ) (v : Vec3 → Vec3) (x : Vec3) : ℝ :=
  ν * ‖vecCurl v x‖ ^ 2
@[simp, grind =] theorem upoDissipation_apply (ν : ℝ) (v : Vec3 → Vec3) (x : Vec3) :
    upoDissipation ν v x = ν * ‖vecCurl v x‖ ^ 2 := rfl
/-- Shift-invariance of `upoOrbitalAvg` over any period `[a, a + T]` for `T`-periodic `γ`. -/
theorem upoOrbitalAvg_shift_of_periodic {E : Type*} {γ : ℝ → E} {T : ℝ}
    (hper : Function.Periodic γ T) (h : E → ℝ) (a : ℝ) :
    T⁻¹ * ∫ s in a..(a + T), h (γ s) = upoOrbitalAvg γ T h := by
  have hp : Function.Periodic (h ∘ γ) T := fun s => congrArg h (hper s)
  rw [upoOrbitalAvg_apply]; change T⁻¹ * ∫ s in a..(a + T), (h ∘ γ) s = _
  rw [hp.intervalIntegral_add_eq a 0, zero_add]; rfl
section UPOWeights
variable {ι : Type*} [Fintype ι]
/-- Residence-time UPO weight `w_i = (u_i * T_i) / ∑_j (u_j * T_j)`. -/
@[expose] noncomputable def upoWeight (u T : ι → ℝ) (i : ι) : ℝ := (u i * T i) / ∑ j, u j * T j
@[simp, grind =] theorem upoWeight_apply (u T : ι → ℝ) (i : ι) :
    upoWeight u T i = (u i * T i) / ∑ j : ι, u j * T j := rfl
/-- UPO-weighted observable expectation `∑_i w_i * h_i`. -/
@[expose] noncomputable def upoExpect (u T h : ι → ℝ) : ℝ := ∑ i : ι, upoWeight u T i * h i
@[simp, grind =] theorem upoExpect_apply (u T h : ι → ℝ) :
    upoExpect u T h = ∑ i : ι, upoWeight u T i * h i := rfl
/-- Jacobian matrix `∂w_i / ∂u_j` of residence-time UPO weights. -/
@[expose] noncomputable def upoWeightJacobian [DecidableEq ι] (u T : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j =>
    (if i = j then T i / ∑ k, u k * T k else 0) - upoWeight u T i * T j / ∑ k, u k * T k
@[simp, grind =] theorem upoWeightJacobian_apply [DecidableEq ι] (u T : ι → ℝ) (i j : ι) :
    upoWeightJacobian u T i j = (if i = j then T i / ∑ k : ι, u k * T k else 0) -
      upoWeight u T i * T j / ∑ k : ι, u k * T k := rfl
/-- Gradient vector `∇_u upoExpect` for UPO-weighted expectation response. -/
@[expose] noncomputable def upoExpectGrad (u T h : ι → ℝ) (j : ι) : ℝ :=
  (T j / ∑ k : ι, u k * T k) * (h j - upoExpect u T h)
@[simp, grind =] theorem upoExpectGrad_apply (u T h : ι → ℝ) (j : ι) :
    upoExpectGrad u T h j = (T j / ∑ k : ι, u k * T k) * (h j - upoExpect u T h) := rfl
/-- Nonnegativity of `upoWeight u T i` when `0 ≤ u` and `0 ≤ T`. -/
theorem upoWeight_nonneg {u T : ι → ℝ} (hu : ∀ j : ι, 0 ≤ u j) (hT : ∀ j : ι, 0 ≤ T j) (i : ι) :
    0 ≤ upoWeight u T i :=
  div_nonneg (mul_nonneg (hu i) (hT i)) (Finset.sum_nonneg fun j _ => mul_nonneg (hu j) (hT j))
/-- Weights `upoWeight u T i` sum to `1` whenever `∑ j, u j * T j ≠ 0`. -/
theorem sum_upoWeight_eq_one {u T : ι → ℝ} (hS : ∑ j : ι, u j * T j ≠ 0) :
    ∑ i : ι, upoWeight u T i = 1 := by
  simp_rw [upoWeight_apply, ← Finset.sum_div]; exact div_self hS
/-- Quotient representation `(∑ i, u i * T i * h i) / ∑ j, u j * T j` of `upoExpect`. -/
theorem upoExpect_eq_div (u T h : ι → ℝ) : upoExpect u T h =
    (∑ i : ι, u i * T i * h i) / ∑ j : ι, u j * T j := by
  simp_rw [upoExpect_apply, upoWeight_apply, div_mul_eq_mul_div, ← Finset.sum_div]
/-- First-order derivative of residence-time UPO weight `w_i` along `u + ε • v₁` at `ε = 0`. -/
theorem hasDerivAt_upoWeight {u T : ι → ℝ} (hS : ∑ j : ι, u j * T j ≠ 0) (v₁ : ι → ℝ) (i : ι) :
    HasDerivAt (fun ε : ℝ => upoWeight (u + ε • v₁) T i) (T i * v₁ i / (∑ j : ι, u j * T j) -
      upoWeight u T i * (∑ j : ι, T j * v₁ j) / (∑ j : ι, u j * T j)) 0 := by
  set S : ℝ := ∑ j : ι, u j * T j
  have hnum (k : ι) : HasDerivAt (fun ε : ℝ => (u k + ε * v₁ k) * T k) (v₁ k * T k) 0 := by
    simpa [one_mul] using (((hasDerivAt_id 0).mul_const (v₁ k)).const_add (u k)).mul_const (T k)
  have hdiv := (hnum i).div (HasDerivAt.fun_sum (u := Finset.univ) fun j _ => hnum j)
    (by simpa [S] using hS)
  rw [show (fun ε => upoWeight (u + ε • v₁) T i) = (fun ε => (u i + ε * v₁ i) * T i) / fun ε =>
      ∑ j : ι, (u j + ε * v₁ j) * T j by ext ε; simp [upoWeight_apply]]
  refine hdiv.congr_deriv ?_; simp only [zero_mul, add_zero, upoWeight_apply]
  change (v₁ i * T i * S - u i * T i * ∑ j : ι, v₁ j * T j) / S ^ 2 =
    T i * v₁ i / S - (u i * T i / S) * (∑ j : ι, T j * v₁ j) / S
  rw [Finset.sum_congr rfl fun j _ => mul_comm (v₁ j) (T j)]; field_simp [hS]
/-- First-order perturbations of `upoWeight` sum to `0` across all orbits. -/
theorem sum_upoWeight_deriv_eq_zero {u T : ι → ℝ} (hS : ∑ j : ι, u j * T j ≠ 0) (v₁ : ι → ℝ) :
    ∑ i : ι, (T i * v₁ i / (∑ j : ι, u j * T j) - upoWeight u T i * (∑ j : ι, T j * v₁ j) /
      (∑ j : ι, u j * T j)) = 0 := by simp_rw [Finset.sum_sub_distrib, ← Finset.sum_div,
  ← Finset.sum_mul, sum_upoWeight_eq_one hS, one_mul, sub_self]
/-- Directional derivative of `ε ↦ upoExpect (u + ε • v₁) T h` at `ε = 0`. -/
theorem hasDerivAt_upoExpect {u T : ι → ℝ} (hS : ∑ j : ι, u j * T j ≠ 0) (v₁ h : ι → ℝ) :
    HasDerivAt (fun ε : ℝ => upoExpect (u + ε • v₁) T h) (∑ i : ι, h i * (T i * v₁ i /
      (∑ j : ι, u j * T j) - upoWeight u T i * (∑ j : ι, T j * v₁ j) / (∑ j : ι, u j * T j)))
      0 := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (hasDerivAt_upoWeight hS v₁ i).mul_const (h i)).congr_deriv
      (Finset.sum_congr rfl fun _ _ => mul_comm _ _)
/-- Action `(upoWeightJacobian u T *ᵥ v₁) i` matches the weight perturbation formula. -/
theorem upoWeightJacobian_mulVec [DecidableEq ι] (u T v₁ : ι → ℝ) (i : ι) :
    (upoWeightJacobian u T *ᵥ v₁) i = T i * v₁ i / (∑ j : ι, u j * T j) -
      upoWeight u T i * (∑ j : ι, T j * v₁ j) / (∑ j : ι, u j * T j) := by
  simp only [Matrix.mulVec, dotProduct, upoWeightJacobian_apply, sub_mul, Finset.sum_sub_distrib,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  congr 1 <;> [ring; simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, mul_assoc, ← Finset.mul_sum]]
/-- Transpose relation `(upoWeightJacobian u T)ᵀ *ᵥ h = upoExpectGrad u T h`. -/
theorem upoWeightJacobian_transpose_mulVec [DecidableEq ι] (u T h : ι → ℝ) :
    (upoWeightJacobian u T)ᵀ *ᵥ h = upoExpectGrad u T h := by
  ext j; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, upoWeightJacobian_apply,
    sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, upoExpectGrad_apply, upoExpect_apply]
  rw [show (∑ x : ι, upoWeight u T x * T j / (∑ k : ι, u k * T k) * h x) = (T j / ∑ k : ι,
      u k * T k) * ∑ x : ι, upoWeight u T x * h x from by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring]; ring
/-- Gradient inner-product form `upoExpectGrad u T h ⬝ᵥ v₁` of the UPO expectation derivative. -/
theorem hasDerivAt_upoExpect_eq_dotProduct {u T : ι → ℝ} (hS : ∑ j : ι, u j * T j ≠ 0)
    (v₁ h : ι → ℝ) : HasDerivAt (fun ε : ℝ => upoExpect (u + ε • v₁) T h)
      (upoExpectGrad u T h ⬝ᵥ v₁) 0 := by classical
  refine (hasDerivAt_upoExpect hS v₁ h).congr_deriv ?_
  rw [show (∑ i : ι, h i * (T i * v₁ i / (∑ j : ι, u j * T j) - upoWeight u T i * (∑ j : ι, T j *
    v₁ j) / (∑ j : ι, u j * T j))) = ∑ i : ι, h i * (upoWeightJacobian u T *ᵥ v₁) i from
      Finset.sum_congr rfl fun i _ => by rw [upoWeightJacobian_mulVec]]
  change h ⬝ᵥ (upoWeightJacobian u T *ᵥ v₁) = _
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, upoWeightJacobian_transpose_mulVec]
/-- End-to-end linear response of UPO expectation along `perturbedStationary M P u ε`. -/
theorem hasDerivAt_upoExpect_perturbedStationary [DecidableEq ι] {M P : Matrix ι ι ℝ}
    {u T : ι → ℝ} (hMT : Mᵀ.IsUnichain) (hM_col : ∀ j : ι, ∑ i : ι, M i j = 1)
    (hMu : M *ᵥ u = u) (hu_sum : ∑ i : ι, u i = 1) (hP_col : ∀ j : ι, ∑ i : ι, P i j = 0)
    (hS : ∑ j : ι, u j * T j ≠ 0) (h : ι → ℝ) :
    HasDerivAt (fun ε : ℝ => upoExpect (perturbedStationary M P u ε) T h)
      (upoExpectGrad u T h ⬝ᵥ (genInv M u *ᵥ (P *ᵥ u))) 0 := by
  have hv0 : perturbedStationary M P u 0 = u := perturbedStationary_zero hMT hMu hu_sum
  have hcoord := hasDerivAt_pi.mp (hasDerivAt_perturbedStationary_at_zero hMT hM_col hMu hu_sum
    hP_col); have hdiv := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => ((hcoord i).mul_const
    (T i)).mul_const (h i)).div (HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
    (hcoord j).mul_const (T j)) (by simpa [hv0] using hS)
  rw [show (fun ε => upoExpect (perturbedStationary M P u ε) T h) = (fun ε => ∑ i : ι,
      perturbedStationary M P u ε i * T i * h i) / fun ε => ∑ j : ι, perturbedStationary M P u
      ε j * T j by ext ε; exact upoExpect_eq_div _ T h]
  refine hdiv.congr_deriv ?_; set v₁ := genInv M u *ᵥ (P *ᵥ u); set S := ∑ j : ι, u j * T j
  rw [show ∑ i : ι, perturbedStationary M P u 0 i * T i * h i = ∑ i : ι, u i * T i * h i by
      simp [hv0], show ∑ j : ι, perturbedStationary M P u 0 j * T j = S by simp [hv0, S],
    dotProduct]; have hgrad (j : ι) : upoExpectGrad u T h j * v₁ j = v₁ j * T j * h j / S -
      (upoExpect u T h * (v₁ j * T j)) / S := by rw [upoExpectGrad_apply]; ring
  simp_rw [hgrad, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum, upoExpect_eq_div]
  change ((∑ x, v₁ x * T x * h x) * S - (∑ x, u x * T x * h x) * ∑ x, v₁ x * T x) / S ^ 2 =
    (∑ x, v₁ x * T x * h x) / S - ((∑ i, u i * T i * h i) / S) * (∑ x, v₁ x * T x) / S
  field_simp [hS]
/-- Concrete joint-satisfiability witness for UPO orbital averages, Kolmogorov kinetic energy and
dissipation, residence-time weights, and linear response on `Fin 2`. -/
theorem upoPaperWitness :
    let γ : ℝ → Vec3 := fun s => WithLp.toLp 2 ![Real.cos s, Real.sin s, 0]
    let obs : Vec3 → ℝ := fun x => x 0 ^ 2 + x 1 ^ 2
    let v : Vec3 → Vec3 := kolmogorovLaminarVel (1 / 20) 1 (2 * Real.pi)
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(3 / 4 : ℝ), 1 / 2], ![1 / 4, 1 / 2]]
    let u : Fin 2 → ℝ := ![(2 / 3 : ℝ), 1 / 3]
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(-1 / 8 : ℝ), 1 / 8], ![1 / 8, -1 / 8]]
    let T : Fin 2 → ℝ := ![(1 : ℝ), 2]
    let h : Fin 2 → ℝ := ![(1 : ℝ), 4]
    (∀ a : ℝ, (2 * Real.pi)⁻¹ * ∫ s in a..(a + 2 * Real.pi), obs (γ s) =
        upoOrbitalAvg γ (2 * Real.pi) obs) ∧
      upoOrbitalAvg γ (2 * Real.pi) obs = 1 ∧
      upoKineticEnergy v (WithLp.toLp 2 ![0, Real.pi / 2, 0]) = 200 ∧
      upoDissipation (1 / 20) v (WithLp.toLp 2 ![0, 0, 0]) = 20 ∧
      (∀ i : Fin 2, 0 ≤ upoWeight u T i) ∧
      ∑ i : Fin 2, upoWeight u T i = 1 ∧
      HasDerivAt (fun ε : ℝ => upoExpect (perturbedStationary M P u ε) T h) (3 / 16) 0 := by
  dsimp only
  set γ : ℝ → Vec3 := fun s => WithLp.toLp 2 ![Real.cos s, Real.sin s, 0]
  set obs : Vec3 → ℝ := fun x => x 0 ^ 2 + x 1 ^ 2
  set v : Vec3 → Vec3 := kolmogorovLaminarVel (1 / 20) 1 (2 * Real.pi)
  set M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(3 / 4 : ℝ), 1 / 2], ![1 / 4, 1 / 2]]
  set u : Fin 2 → ℝ := ![(2 / 3 : ℝ), 1 / 3]
  set P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(-1 / 8 : ℝ), 1 / 8], ![1 / 8, -1 / 8]]
  set T : Fin 2 → ℝ := ![(1 : ℝ), 2]
  set h : Fin 2 → ℝ := ![(1 : ℝ), 4]
  have hpi : (2 : ℝ) * Real.pi ≠ 0 := by positivity [Real.pi_pos]
  have hper : Function.Periodic γ (2 * Real.pi) := fun s => by
    ext i; fin_cases i <;> simp [γ, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have havg : upoOrbitalAvg γ (2 * Real.pi) obs = 1 := by
    rw [upoOrbitalAvg_apply, show (fun s => obs (γ s)) = fun _ => (1 : ℝ) from funext fun s => by
      simp [obs, γ, Real.cos_sq_add_sin_sq], intervalIntegral.integral_const, sub_zero,
      smul_eq_mul, mul_one, inv_mul_cancel₀ hpi]
  have hkin : upoKineticEnergy v (WithLp.toLp 2 ![0, Real.pi / 2, 0]) = 200 := by
    rw [upoKineticEnergy_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [v]; norm_num
  have hdiss : upoDissipation (1 / 20) v (WithLp.toLp 2 ![0, 0, 0]) = 20 := by
    rw [upoDissipation_apply, vecCurl_kolmogorovLaminarVel (by norm_num) hpi, PiLp.norm_single]
    simp; norm_num
  have hS : ∑ j : Fin 2, u j * T j ≠ 0 := by simp [u, T, Fin.sum_univ_two]; norm_num
  obtain ⟨hM_col, hMP_col, hu_prob, hMu, -, -, herg, -, -, hgen, -⟩ :=
    finTwoRevMixingWitness
  have hMT : Mᵀ.IsUnichain :=
    (existsUnique_stationary_of_ergCoeff_lt_one hM_col (by linarith [herg])).2.2.choose
  have hderiv :
      HasDerivAt (fun ε : ℝ => upoExpect (perturbedStationary M P u ε) T h) (3 / 16) 0 := by
    have hd := hasDerivAt_upoExpect_perturbedStationary hMT
      (Matrix.sum_col_of_mem_colStochastic hM_col) hMu hu_prob.sum_eq_one
      (sum_col_eq_zero_of_mem_colStochastic_add hM_col hMP_col) hS h
    have hval : upoExpectGrad u T h ⬝ᵥ (genInv M u *ᵥ (P *ᵥ u)) = 3 / 16 := by
      rw [hgen]; simp [upoExpectGrad_apply, upoExpect_apply, upoWeight_apply, u, T, h, dotProduct,
        Fin.sum_univ_two]; norm_num
    rwa [hval] at hd
  exact ⟨upoOrbitalAvg_shift_of_periodic hper obs, havg, hkin, hdiss,
    fun i => upoWeight_nonneg (fun j => by fin_cases j <;> norm_num [u])
      (fun j => by fin_cases j <;> norm_num [T]) i,
    sum_upoWeight_eq_one hS, hderiv⟩
end UPOWeights
end KolmogorovAndUPO
end Papers.arxiv_2507_14040
