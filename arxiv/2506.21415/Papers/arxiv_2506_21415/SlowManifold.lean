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

public import Papers.arxiv_2506_21415.PhaseMoments
public import Papers.arxiv_2506_21415.TorusElliptic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Fast-Slow Quasineutral Reduction, Slow Manifold Expansion, and QNVP System

This module formalizes the reformulated Vlasov-Poisson equations on $(n, \bm{P}, \varrho)$-space,
the regular $\delta \to 0$ quasineutral limit, the Hodge-blown-up fast-slow system, fast Langmuir
oscillations, the leading-order formal slow manifold expansion, and Definition 1 of the magnetized
planar quasineutral Vlasov-Poisson (QNVP) system from `arXiv:2506.21415v2`, under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2506.21415».fluidStressTensor`,
  `Papers.«arxiv-2506.21415».IsSmoothTorus.fluidVorticity`: fluid stress tensor
  $n^{-1}\bm{P}\bm{P} + n\langle\bm{\xi}\bm{\xi}\rangle$ and differential-operator identities.
* `Papers.«arxiv-2506.21415».reformVPDensityRes`,
  `Papers.«arxiv-2506.21415».reformVPMomentumRes`,
  `Papers.«arxiv-2506.21415».reformVPKineticRes`,
  `Papers.«arxiv-2506.21415».IsReformulatedVPSolution`: reformulated Vlasov-Poisson equations.
* `Papers.«arxiv-2506.21415».regular_quasineutral_limit_const_and_divFree`: regular
  $\delta \to 0$ limit yielding spatial constancy of $n_0$ and $\partial_{\bm{q}} \cdot \bm{P}_0
  = 0$.
* `Papers.«arxiv-2506.21415».density_decomp_unique`,
  `Papers.«arxiv-2506.21415».fastSlow_decomp_unique`,
  `Papers.«arxiv-2506.21415».fsMeanDensityRes`, `Papers.«arxiv-2506.21415».fsContinuityRes`,
  `Papers.«arxiv-2506.21415».fsPotentialRes`, `Papers.«arxiv-2506.21415».fsVorticityRes`,
  `Papers.«arxiv-2506.21415».reformVPFluid_iff_fastSlow`,
  `Papers.«arxiv-2506.21415».fs_potential_literal_counterexample`: fast-slow fluid equivalence
  and counterexample to the omitted $+\epsilon\widetilde{n}^2$ term.
* `Papers.«arxiv-2506.21415».IsFastLangmuirSystem`, `Papers.«arxiv-2506.21415».langmuirFreq`,
  `Papers.«arxiv-2506.21415».langmuir_second_deriv_eq`,
  `Papers.«arxiv-2506.21415».langmuir_explicit_solution`: fast Langmuir oscillations.
* `Papers.«arxiv-2506.21415».IsLeadingSlowManifold`,
  `Papers.«arxiv-2506.21415».slowManifoldDensity1`,
  `Papers.«arxiv-2506.21415».slowManifold_unique_leading_order`,
  `Papers.«arxiv-2506.21415».integral_slowManifoldDensity1_eq_zero`,
  `Papers.«arxiv-2506.21415».qn_n1_literal_counterexample`: leading-order slow manifold and
  counterexample to the omitted $n_0^{-1}$ factor.
* `Papers.«arxiv-2506.21415».qnContResidual`, `Papers.«arxiv-2506.21415».qnVorticityResidual`,
  `Papers.«arxiv-2506.21415».qnKineticResidual`, `Papers.«arxiv-2506.21415».IsQNVPSolution`,
  `Papers.«arxiv-2506.21415».isQNVPSolution_of_fastSlow_on_slowManifold`: Definition 1 (QNVP) and
  its $\delta = 0$ slow-manifold derivation.

## Source correspondence

* `manuscript.tex:279-321, 122-130` (`fs_kinetic`, `fs_mean_density`–`fs_vorticity`,
  `nearly-periodic`, `qn_n1`, `def1`, `qn_cont`, `qn_vorticity`, `qn_kinetic`).

## Formalization Notes

* `manuscript.tex:304` (`fs_potential`): $\partial_{\bm{q}}\cdot(\epsilon\widetilde{n}
  \partial_{\bm{q}}\mathcal{G}[\widetilde{n}]) = \epsilon\partial_{\bm{q}}\widetilde{n}\cdot
  \partial_{\bm{q}}\mathcal{G}[\widetilde{n}] + \epsilon\widetilde{n}^2$; the $+\epsilon
  \widetilde{n}^2$ term is missing in the literal display (`fs_potential_literal_counterexample`).
* `manuscript.tex:317` (`qn_n1`): dividing the $O(\delta)$ invariance equation by $\epsilon n_0$
  places a leading $n_0^{-1}$ on $\partial_{\bm{q}}\partial_{\bm{q}}:(n_0^{-1}\bm{\pi}\bm{\pi}
  + n_0\langle\bm{\xi}\bm{\xi}\rangle)$, absent in the literal display
  (`qn_n1_literal_counterexample`).
-/

public section

noncomputable section

namespace Papers.arxiv_2506_21415

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace Papers.arxiv_2506_21415

/-! ### 1. Fluid Vorticity, Stress Tensor, and Tensor Divergence Helpers -/

private lemma torusLaplacian_eq_torusDiv_torusGrad (u : Torus2 → ℝ) (z : Torus2) :
    torusLaplacian u z = torusDiv (torusGrad u) z := by
  simp [torusLaplacian_def, torusDiv_def]

/-- Smoothness of fluid vorticity $\Omega = -\partial_{\bm{q}} \cdot (\mathbb{J} n^{-1}\bm{P})$. -/
theorem IsSmoothTorus.fluidVorticity {n : Torus2 → ℝ} {P : Torus2 → Vec2}
    (hn : IsSmoothTorus n) (hne : ∀ z, n z ≠ 0) (hP : IsSmoothTorusVec P) :
    IsSmoothTorus (Papers.arxiv_2506_21415.fluidVorticity n P) := by
  rw [show Papers.arxiv_2506_21415.fluidVorticity n P =
      torusVorticity (fun w ↦ (n w)⁻¹ • P w) from funext (fluidVorticity_def n P)]
  exact (IsSmoothTorusVec.smul_fun (hn.inv hne) hP).torusVorticity

/-- Pointwise smoothness of a dyadic product $\bm{a}\bm{b}$ of smooth vector fields. -/
theorem IsSmoothTorusVec.dyad {a b : Torus2 → Vec2}
    (ha : IsSmoothTorusVec a) (hb : IsSmoothTorusVec b) :
    IsSmoothTorusMat (fun z ↦ Papers.arxiv_2506_21415.dyad (a z) (b z)) := by
  rw [isSmoothTorusVec_iff] at ha hb
  exact (isSmoothTorusMat_iff _).mpr fun i j ↦ by
    simpa only [dyad_apply] using (ha i).mul_fun (hb j)

/-- Pointwise addition preserves `IsSmoothTorusMat`. -/
theorem IsSmoothTorusMat.add {T₁ T₂ : Torus2 → Matrix (Fin 2) (Fin 2) ℝ}
    (hT₁ : IsSmoothTorusMat T₁) (hT₂ : IsSmoothTorusMat T₂) :
    IsSmoothTorusMat (fun z ↦ T₁ z + T₂ z) := by
  rw [isSmoothTorusMat_iff] at *
  exact fun i j ↦ by simpa only [Matrix.add_apply] using (hT₁ i j).add_fun (hT₂ i j)

/-- Scalar-field multiplication preserves `IsSmoothTorusMat`. -/
theorem IsSmoothTorusMat.smul_fun {u : Torus2 → ℝ} {T : Torus2 → Matrix (Fin 2) (Fin 2) ℝ}
    (hu : IsSmoothTorus u) (hT : IsSmoothTorusMat T) :
    IsSmoothTorusMat (fun z ↦ u z • T z) := by
  rw [isSmoothTorusMat_iff] at *
  exact fun i j ↦ by simpa only [Matrix.smul_apply, smul_eq_mul] using hu.mul_fun (hT i j)

/-- Additivity of the left tensor divergence $\partial_{\bm{q}} \cdot (T_1 + T_2)$. -/
theorem torusTensorDiv_add {T₁ T₂ : Torus2 → Matrix (Fin 2) (Fin 2) ℝ}
    (hT₁ : IsSmoothTorusMat T₁) (hT₂ : IsSmoothTorusMat T₂) (z : Torus2) :
    torusTensorDiv (fun w ↦ T₁ w + T₂ w) z = torusTensorDiv T₁ z + torusTensorDiv T₂ z := by
  rw [isSmoothTorusMat_iff] at hT₁ hT₂
  ext j
  simp only [torusTensorDiv_apply, Matrix.add_apply, PiLp.add_apply,
    torusPartial_add (hT₁ 0 j) (hT₂ 0 j), torusPartial_add (hT₁ 1 j) (hT₂ 1 j)]
  ring

/-- Constant scalar homogeneity of the left tensor divergence $\partial_{\bm{q}} \cdot (c\,T)$. -/
theorem torusTensorDiv_const_smul (c : ℝ) (T : Torus2 → Matrix (Fin 2) (Fin 2) ℝ) (z : Torus2) :
    torusTensorDiv (fun w ↦ c • T w) z = c • torusTensorDiv T z := by
  ext j
  simp only [torusTensorDiv_apply, Matrix.smul_apply, PiLp.smul_apply, smul_eq_mul,
    torusPartial_const_mul]
  ring

/-- The left tensor divergence of a spatially constant $2 \times 2$ matrix vanishes. -/
@[simp]
theorem torusTensorDiv_const (M : Matrix (Fin 2) (Fin 2) ℝ) (z : Torus2) :
    torusTensorDiv (fun _ ↦ M) z = 0 := by ext j; simp [torusTensorDiv_apply]

/-- Additivity of the double tensor contraction $\partial_{\bm{q}}\partial_{\bm{q}} : (T_1 + T_2)$.
-/
theorem torusDoubleDiv_add {T₁ T₂ : Torus2 → Matrix (Fin 2) (Fin 2) ℝ}
    (hT₁ : IsSmoothTorusMat T₁) (hT₂ : IsSmoothTorusMat T₂) (z : Torus2) :
    torusDoubleDiv (fun w ↦ T₁ w + T₂ w) z = torusDoubleDiv T₁ z + torusDoubleDiv T₂ z := by
  rw [torusDoubleDiv_def,
    show torusTensorDiv (fun w ↦ T₁ w + T₂ w) = fun w ↦ torusTensorDiv T₁ w + torusTensorDiv T₂ w
      from funext (torusTensorDiv_add hT₁ hT₂),
    torusDiv_add hT₁.torusTensorDiv hT₂.torusTensorDiv z, torusDoubleDiv_def, torusDoubleDiv_def]

/-- Constant scalar homogeneity of the double tensor contraction. -/
theorem torusDoubleDiv_const_smul (c : ℝ) (T : Torus2 → Matrix (Fin 2) (Fin 2) ℝ) (z : Torus2) :
    torusDoubleDiv (fun w ↦ c • T w) z = c * torusDoubleDiv T z := by
  rw [torusDoubleDiv_def,
    show torusTensorDiv (fun w ↦ c • T w) = fun w ↦ c • torusTensorDiv T w from
      funext (torusTensorDiv_const_smul c T),
    torusDiv_const_smul, torusDoubleDiv_def]

/-- The double tensor contraction of a spatially constant $2 \times 2$ matrix vanishes. -/
@[simp]
theorem torusDoubleDiv_const (M : Matrix (Fin 2) (Fin 2) ℝ) (z : Torus2) :
    torusDoubleDiv (fun _ ↦ M) z = 0 := by
  rw [torusDoubleDiv_def, show torusTensorDiv (fun _ : Torus2 ↦ M) = 0 from
      funext (torusTensorDiv_const M), torusDiv_zero]; rfl

/-- The integral of $\partial_{\bm{q}}\partial_{\bm{q}} : T$ over $\mathbb{T}^2$ vanishes. -/
theorem integral_torusDoubleDiv_eq_zero {T : Torus2 → Matrix (Fin 2) (Fin 2) ℝ}
    (hT : IsSmoothTorusMat T) : ∫ z, torusDoubleDiv T z ∂torusMeasure = 0 := by
  rw [show torusDoubleDiv T = torusDiv (torusTensorDiv T) from funext (torusDoubleDiv_def T)]
  exact integral_torusDiv_eq_zero hT.torusTensorDiv

/-- Combined fluid momentum-flux and kinetic-stress tensor
$n^{-1}\bm{P}\bm{P} + n\langle\bm{\xi}\bm{\xi}\rangle$. -/
def fluidStressTensor (n : Torus2 → ℝ) (P : Torus2 → Vec2) (ϱ : PhaseFn) (z : Torus2) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  (n z)⁻¹ • dyad (P z) (P z) + n z • velSecondMoment ϱ z

theorem fluidStressTensor_def (n : Torus2 → ℝ) (P : Torus2 → Vec2) (ϱ : PhaseFn) (z : Torus2) :
    fluidStressTensor n P ϱ z = (n z)⁻¹ • dyad (P z) (P z) + n z • velSecondMoment ϱ z := by rfl

@[simp]
theorem fluidStressTensor_apply (n : Torus2 → ℝ) (P : Torus2 → Vec2) (ϱ : PhaseFn) (z : Torus2)
    (i j : Fin 2) :
    fluidStressTensor n P ϱ z i j =
      (n z)⁻¹ * (P z i * P z j) + n z * velSecondMoment ϱ z i j := by
  simp [fluidStressTensor_def]

/-- Smoothness of `fluidStressTensor`. -/
theorem isSmoothTorusMat_fluidStressTensor {n : Torus2 → ℝ} {P : Torus2 → Vec2} {ϱ : PhaseFn}
    (hn : IsSmoothTorus n) (hne : ∀ z, n z ≠ 0) (hP : IsSmoothTorusVec P)
    (hϱ : IsSchwartzPhase ϱ) : IsSmoothTorusMat (fluidStressTensor n P ϱ) := by
  rw [show fluidStressTensor n P ϱ = fun z ↦ (n z)⁻¹ • dyad (P z) (P z) +
      n z • velSecondMoment ϱ z from funext (fluidStressTensor_def n P ϱ)]
  exact (IsSmoothTorusMat.smul_fun (hn.inv hne) (hP.dyad hP)).add
    (IsSmoothTorusMat.smul_fun hn hϱ.isSmoothTorusMat_velSecondMoment)

/-- Left divergence of `fluidStressTensor` splits into momentum-flux and kinetic-stress terms. -/
theorem torusTensorDiv_fluidStressTensor {n : Torus2 → ℝ} {P : Torus2 → Vec2} {ϱ : PhaseFn}
    (hn : IsSmoothTorus n) (hne : ∀ z, n z ≠ 0) (hP : IsSmoothTorusVec P)
    (hϱ : IsSchwartzPhase ϱ) (z : Torus2) :
    torusTensorDiv (fluidStressTensor n P ϱ) z =
      torusTensorDiv (fun w ↦ (n w)⁻¹ • dyad (P w) (P w)) z +
        torusTensorDiv (fun w ↦ n w • velSecondMoment ϱ w) z := by
  rw [show fluidStressTensor n P ϱ = fun w ↦ (n w)⁻¹ • dyad (P w) (P w) +
      n w • velSecondMoment ϱ w from funext (fluidStressTensor_def n P ϱ)]
  exact torusTensorDiv_add (IsSmoothTorusMat.smul_fun (hn.inv hne) (hP.dyad hP))
    (IsSmoothTorusMat.smul_fun hn hϱ.isSmoothTorusMat_velSecondMoment) z

/-- Scalar homogeneity of the spatial Laplacian on $\mathbb{T}^2$. -/
theorem torusLaplacian_const_mul (c : ℝ) (u : Torus2 → ℝ) (z : Torus2) :
    torusLaplacian (fun w ↦ c * u w) z = c * torusLaplacian u z := by
  rw [torusLaplacian_def, torusLaplacian_def,
    show torusPartial 0 (fun w ↦ c * u w) = fun w ↦ c * torusPartial 0 u w from
      funext (torusPartial_const_mul 0 c u),
    show torusPartial 1 (fun w ↦ c * u w) = fun w ↦ c * torusPartial 1 u w from
      funext (torusPartial_const_mul 1 c u),
    torusPartial_const_mul, torusPartial_const_mul]; ring

/-- Additivity of the spatial Laplacian on smooth periodic scalar fields. -/
theorem torusLaplacian_add {u v : Torus2 → ℝ} (hu : IsSmoothTorus u) (hv : IsSmoothTorus v)
    (z : Torus2) :
    torusLaplacian (fun w ↦ u w + v w) z = torusLaplacian u z + torusLaplacian v z := by
  rw [torusLaplacian_def, torusLaplacian_def, torusLaplacian_def,
    show torusPartial 0 (fun w ↦ u w + v w) = fun w ↦ torusPartial 0 u w + torusPartial 0 v w from
      funext (torusPartial_add hu hv 0),
    show torusPartial 1 (fun w ↦ u w + v w) = fun w ↦ torusPartial 1 u w + torusPartial 1 v w from
      funext (torusPartial_add hu hv 1),
    torusPartial_add (hu.torusPartial 0) (hv.torusPartial 0),
    torusPartial_add (hu.torusPartial 1) (hv.torusPartial 1)]; ring

/-- Subtraction linearity of the spatial Laplacian on smooth periodic scalar fields. -/
theorem torusLaplacian_sub {u v : Torus2 → ℝ} (hu : IsSmoothTorus u) (hv : IsSmoothTorus v)
    (z : Torus2) :
    torusLaplacian (fun w ↦ u w - v w) z = torusLaplacian u z - torusLaplacian v z := by
  rw [show (fun w ↦ u w - v w) = fun w ↦ u w + (-1 : ℝ) * v w from funext fun _ ↦ by ring,
    torusLaplacian_add hu (hv.const_mul (-1)) z, torusLaplacian_const_mul]; ring

/-! ### 2. Reformulated Vlasov-Poisson Equations on $(n, \bm{P}, \varrho)$-Space -/

/-- Residual of the reformulated continuity equation
$\partial_t n + \epsilon \partial_{\bm{q}} \cdot \bm{P} = 0$. -/
def reformVPDensityRes (ε : ℝ) (n : ℝ → Torus2 → ℝ) (P : ℝ → Torus2 → Vec2) (t : ℝ)
    (z : Torus2) : ℝ :=
  deriv (fun s ↦ n s z) t + ε * torusDiv (P t) z

theorem reformVPDensityRes_def (ε : ℝ) (n : ℝ → Torus2 → ℝ) (P : ℝ → Torus2 → Vec2) (t : ℝ)
    (z : Torus2) :
    reformVPDensityRes ε n P t z = deriv (fun s ↦ n s z) t + ε * torusDiv (P t) z := by rfl

/-- Residual of the reformulated momentum equation
$\partial_t \bm{P} + \epsilon \partial_{\bm{q}} \cdot (n^{-1}\bm{P}\bm{P}) +
\epsilon \partial_{\bm{q}} \cdot (n\langle\bm{\xi}\bm{\xi}\rangle) -
\epsilon \Lambda n \partial_{\bm{q}}\widehat{\varphi}(n) - B\mathbb{J}\bm{P} = 0$. -/
def reformVPMomentumRes (ε Λ δ : ℝ) (B : Torus2 → ℝ) (n : ℝ → Torus2 → ℝ) (P : ℝ → Torus2 → Vec2)
    (ϱ : ℝ → PhaseFn) (t : ℝ) (z : Torus2) : Vec2 :=
  deriv (fun s ↦ P s z) t +
    ε • torusTensorDiv (fun w ↦ (n t w)⁻¹ • dyad (P t w) (P t w)) z +
    ε • torusTensorDiv (fun w ↦ n t w • velSecondMoment (ϱ t) w) z -
    (ε * Λ * n t z) • torusGrad (poissonPotential δ Λ (n t)) z - B z • rotJ (P t z)

theorem reformVPMomentumRes_def (ε Λ δ : ℝ) (B : Torus2 → ℝ) (n : ℝ → Torus2 → ℝ)
    (P : ℝ → Torus2 → Vec2) (ϱ : ℝ → PhaseFn) (t : ℝ) (z : Torus2) :
    reformVPMomentumRes ε Λ δ B n P ϱ t z =
      deriv (fun s ↦ P s z) t +
        ε • torusTensorDiv (fun w ↦ (n t w)⁻¹ • dyad (P t w) (P t w)) z +
        ε • torusTensorDiv (fun w ↦ n t w • velSecondMoment (ϱ t) w) z -
        (ε * Λ * n t z) • torusGrad (poissonPotential δ Λ (n t)) z - B z • rotJ (P t z) := by rfl

/-- Spatial phase-space flux $\epsilon [n^{-1}\bm{P} + \bm{\xi} - \langle\bm{\xi}\rangle]
n\varrho$ in the reformulated kinetic equation. -/
def reformVPKineticSpatialFlux (ε : ℝ) (n : Torus2 → ℝ) (P : Torus2 → Vec2) (ϱ : PhaseFn)
    (z : Torus2) (ξ : Vec2) : Vec2 :=
  (ε * (n z * ϱ z ξ)) • ((n z)⁻¹ • P z + ξ - velMeanVec ϱ z)

theorem reformVPKineticSpatialFlux_def (ε : ℝ) (n : Torus2 → ℝ) (P : Torus2 → Vec2) (ϱ : PhaseFn)
    (z : Torus2) (ξ : Vec2) :
    reformVPKineticSpatialFlux ε n P ϱ z ξ =
      (ε * (n z * ϱ z ξ)) • ((n z)⁻¹ • P z + ξ - velMeanVec ϱ z) := by rfl

/-- Velocity-space flux in the reformulated kinetic equation on $(n, \bm{P}, \varrho)$-space. -/
def reformVPKineticVelFlux (ε : ℝ) (B : Torus2 → ℝ) (n : Torus2 → ℝ) (P : Torus2 → Vec2)
    (ϱ : PhaseFn) (z : Torus2) (ξ : Vec2) : Vec2 :=
  (n z * ϱ z ξ) •
    ((ε * (n z)⁻¹) • torusTensorDiv (fun w ↦ n w • velSecondMoment ϱ w) z -
      ε • vecAdvect (fun _ ↦ ξ) (fun w ↦ (n w)⁻¹ • P w) z + B z • rotJ ξ +
      ε • torusGrad (fun w ↦ ⟪ξ, velMeanVec ϱ w⟫_ℝ) z -
      (B z - ε * fluidVorticity n P z) • rotJ (velMeanVec ϱ z))

theorem reformVPKineticVelFlux_def (ε : ℝ) (B : Torus2 → ℝ) (n : Torus2 → ℝ) (P : Torus2 → Vec2)
    (ϱ : PhaseFn) (z : Torus2) (ξ : Vec2) :
    reformVPKineticVelFlux ε B n P ϱ z ξ =
      (n z * ϱ z ξ) •
        ((ε * (n z)⁻¹) • torusTensorDiv (fun w ↦ n w • velSecondMoment ϱ w) z -
          ε • vecAdvect (fun _ ↦ ξ) (fun w ↦ (n w)⁻¹ • P w) z + B z • rotJ ξ +
          ε • torusGrad (fun w ↦ ⟪ξ, velMeanVec ϱ w⟫_ℝ) z -
          (B z - ε * fluidVorticity n P z) • rotJ (velMeanVec ϱ z)) := by rfl

/-- Residual of the reformulated kinetic equation on $(n, \bm{P}, \varrho)$-space. -/
def reformVPKineticRes (ε : ℝ) (B : Torus2 → ℝ) (n : ℝ → Torus2 → ℝ) (P : ℝ → Torus2 → Vec2)
    (ϱ : ℝ → PhaseFn) (t : ℝ) (z : Torus2) (ξ : Vec2) : ℝ :=
  deriv (fun s ↦ n s z * ϱ s z ξ) t +
    phaseSpatialDiv (reformVPKineticSpatialFlux ε (n t) (P t) (ϱ t)) z ξ +
    velDiv (reformVPKineticVelFlux ε B (n t) (P t) (ϱ t)) z ξ

theorem reformVPKineticRes_def (ε : ℝ) (B : Torus2 → ℝ) (n : ℝ → Torus2 → ℝ)
    (P : ℝ → Torus2 → Vec2) (ϱ : ℝ → PhaseFn) (t : ℝ) (z : Torus2) (ξ : Vec2) :
    reformVPKineticRes ε B n P ϱ t z ξ =
      deriv (fun s ↦ n s z * ϱ s z ξ) t +
        phaseSpatialDiv (reformVPKineticSpatialFlux ε (n t) (P t) (ϱ t)) z ξ +
        velDiv (reformVPKineticVelFlux ε B (n t) (P t) (ϱ t)) z ξ := by rfl

/-- Solution predicate for the reformulated Vlasov-Poisson system on $(n, \bm{P}, \varrho)$-space.
-/
def IsReformulatedVPSolution (ε Λ δ : ℝ) (B : Torus2 → ℝ) (n : ℝ → Torus2 → ℝ)
    (P : ℝ → Torus2 → Vec2) (ϱ : ℝ → PhaseFn) : Prop :=
  (∀ t z, reformVPDensityRes ε n P t z = 0) ∧
    (∀ t z, reformVPMomentumRes ε Λ δ B n P ϱ t z = 0) ∧
    (∀ t z ξ, reformVPKineticRes ε B n P ϱ t z ξ = 0)

theorem isReformulatedVPSolution_iff (ε Λ δ : ℝ) (B : Torus2 → ℝ) (n : ℝ → Torus2 → ℝ)
    (P : ℝ → Torus2 → Vec2) (ϱ : ℝ → PhaseFn) :
    IsReformulatedVPSolution ε Λ δ B n P ϱ ↔
      (∀ t z, reformVPDensityRes ε n P t z = 0) ∧
        (∀ t z, reformVPMomentumRes ε Λ δ B n P ϱ t z = 0) ∧
        (∀ t z ξ, reformVPKineticRes ε B n P ϱ t z ξ = 0) := by rfl

/-! ### 3. Regular $\delta \to 0$ Quasineutral Limit -/

/-- Non-electrostatic (order-one) part of the reformulated momentum equation. -/
def momentumNonElectrostatic (ε : ℝ) (B : Torus2 → ℝ) (n : ℝ → Torus2 → ℝ)
    (P : ℝ → Torus2 → Vec2) (ϱ : ℝ → PhaseFn) (t : ℝ) (z : Torus2) : Vec2 :=
  deriv (fun s ↦ P s z) t +
    ε • torusTensorDiv (fun w ↦ (n t w)⁻¹ • dyad (P t w) (P t w)) z +
    ε • torusTensorDiv (fun w ↦ n t w • velSecondMoment (ϱ t) w) z - B z • rotJ (P t z)

theorem momentumNonElectrostatic_def (ε : ℝ) (B : Torus2 → ℝ) (n : ℝ → Torus2 → ℝ)
    (P : ℝ → Torus2 → Vec2) (ϱ : ℝ → PhaseFn) (t : ℝ) (z : Torus2) :
    momentumNonElectrostatic ε B n P ϱ t z =
      deriv (fun s ↦ P s z) t +
        ε • torusTensorDiv (fun w ↦ (n t w)⁻¹ • dyad (P t w) (P t w)) z +
        ε • torusTensorDiv (fun w ↦ n t w • velSecondMoment (ϱ t) w) z -
        B z • rotJ (P t z) := by rfl

/-- Isolating the $O(\delta^{-2})$ electrostatic force in the reformulated momentum equation:
$\delta^2 (\text{order-one terms}) = \epsilon n \partial_{\bm{q}}\mathcal{G}[n]$. -/
theorem sq_delta_smul_momentumNonElectrostatic_eq {ε Λ δ : ℝ} (hδ : δ ≠ 0) (hΛ : Λ ≠ 0)
    {B : Torus2 → ℝ} {n : ℝ → Torus2 → ℝ} {P : ℝ → Torus2 → Vec2} {ϱ : ℝ → PhaseFn}
    {t : ℝ} (hmom : ∀ z, reformVPMomentumRes ε Λ δ B n P ϱ t z = 0) (z : Torus2) :
    δ ^ 2 • momentumNonElectrostatic ε B n P ϱ t z =
      (ε * n t z) • torusGrad (invLaplacian (n t)) z := by
  have hres := hmom z
  rw [reformVPMomentumRes_def] at hres
  have hgrad : torusGrad (poissonPotential δ Λ (n t)) z =
      (δ ^ 2 * Λ)⁻¹ • torusGrad (invLaplacian (n t)) z := by
    rw [show poissonPotential δ Λ (n t) = fun w ↦ (δ ^ 2 * Λ)⁻¹ * invLaplacian (n t) w from
      funext (poissonPotential_def δ Λ (n t)), torusGrad_const_mul]
  have hbal : momentumNonElectrostatic ε B n P ϱ t z =
      (ε * Λ * n t z) • torusGrad (poissonPotential δ Λ (n t)) z := by
    rw [momentumNonElectrostatic_def]
    exact sub_eq_zero.mp (by simpa [sub_sub, add_comm, add_left_comm, add_assoc] using hres)
  rw [hbal, hgrad, smul_smul, smul_smul]; congr 1; field_simp [hδ, hΛ]

/-- Multiplying the spatial divergence of the reformulated momentum equation by $\delta^2$ yields
$\delta^2 \partial_{\bm{q}} \cdot (\text{order-one terms}) =
\epsilon \partial_{\bm{q}} \cdot (n \partial_{\bm{q}}\mathcal{G}[n])$. -/
theorem sq_delta_mul_torusDiv_momentum_eq {ε Λ δ : ℝ} (hδ : δ ≠ 0) (hΛ : Λ ≠ 0)
    {B : Torus2 → ℝ} {n : ℝ → Torus2 → ℝ} {P : ℝ → Torus2 → Vec2} {ϱ : ℝ → PhaseFn}
    {t : ℝ} (hmom : ∀ z, reformVPMomentumRes ε Λ δ B n P ϱ t z = 0) (z : Torus2) :
    δ ^ 2 * torusDiv (momentumNonElectrostatic ε B n P ϱ t) z =
      ε * torusDiv (fun w ↦ n t w • torusGrad (invLaplacian (n t)) w) z := by
  have hfun : (fun w ↦ δ ^ 2 • momentumNonElectrostatic ε B n P ϱ t w) =
      fun w ↦ ε • (n t w • torusGrad (invLaplacian (n t)) w) :=
    funext fun w ↦ by rw [sq_delta_smul_momentumNonElectrostatic_eq hδ hΛ hmom w, smul_smul]
  simpa only [torusDiv_const_smul] using congrArg (fun F ↦ torusDiv F z) hfun

/-- Elliptic energy identity on $\mathbb{T}^2$: if smooth strictly positive $n_0$ satisfies
$\partial_{\bm{q}} \cdot (n_0 \partial_{\bm{q}}\mathcal{G}[n_0]) = 0$, then $n_0$ is spatially
constant and equals its mean $(2\pi)^{-2} \int_{\mathbb{T}^2} n_0\,d\bm{q}$. -/
theorem eq_torusMean_of_torusDiv_mul_grad_invLaplacian_eq_zero {n₀ : Torus2 → ℝ}
    (hn₀ : IsSmoothTorus n₀) (hpos : ∀ z, 0 < n₀ z)
    (hdiv : ∀ z, torusDiv (fun w ↦ n₀ w • torusGrad (invLaplacian n₀) w) z = 0)
    (z : Torus2) : n₀ z = torusMean n₀ := by
  have hG : IsSmoothTorus (invLaplacian n₀) := hn₀.invLaplacian
  have hfield := IsSmoothTorusVec.smul_fun hn₀ hG.torusGrad
  have hibp := integral_torusGrad_inner hG hfield
  simp only [hdiv, mul_zero, integral_zero, neg_zero] at hibp
  have heq : (fun w ↦ ⟪torusGrad (invLaplacian n₀) w, n₀ w • torusGrad (invLaplacian n₀) w⟫_ℝ) =
      fun w ↦ n₀ w * ‖torusGrad (invLaplacian n₀) w‖ ^ 2 :=
    funext fun w ↦ by rw [inner_smul_right, real_inner_self_eq_norm_sq]
  rw [heq] at hibp
  have hsm : IsSmoothTorus (fun w ↦ n₀ w * ‖torusGrad (invLaplacian n₀) w‖ ^ 2) :=
    heq ▸ hG.torusGrad.inner_fun hfield
  have hae : (fun w ↦ n₀ w * ‖torusGrad (invLaplacian n₀) w‖ ^ 2) =ᵐ[torusMeasure] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun w ↦ mul_nonneg (hpos w).le (sq_nonneg _)) hsm.integrable).mp hibp
  have hzero := (hsm.continuous.ae_eq_iff_eq torusMeasure continuous_const).mp hae
  have hgrad0 : ∀ w, torusGrad (invLaplacian n₀) w = 0 := fun w ↦
    norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp (congr_fun hzero w)).resolve_left (hpos w).ne'))
  obtain ⟨c, hc⟩ := (torusGrad_eq_zero_iff_const hG).mp hgrad0
  have hlap : torusLaplacian (invLaplacian n₀) z = 0 := by
    rw [show invLaplacian n₀ = fun _ ↦ c from funext hc, torusLaplacian_const]; rfl
  rw [torusLaplacian_invLaplacian hn₀ z] at hlap; linarith

/-- Regular $\delta \to 0$ quasineutral limit: multiplying the divergence of the momentum equation
by $\delta^2$ and sending $\delta \to 0$ implies spatial constancy of $n_0$, $\partial_t n_0 = 0$,
and limiting incompressibility $\partial_{\bm{q}} \cdot \bm{P}_0 = 0$. -/
theorem regular_quasineutral_limit_const_and_divFree {ε Λ : ℝ} (hε : ε ≠ 0) (hΛ : Λ ≠ 0)
    {B : Torus2 → ℝ} {n : ℝ → ℝ → Torus2 → ℝ} {P : ℝ → ℝ → Torus2 → Vec2}
    {ϱ : ℝ → ℝ → PhaseFn} {n₀ : ℝ → Torus2 → ℝ} {P₀ : ℝ → Torus2 → Vec2}
    {divMomLim : ℝ → Torus2 → ℝ}
    (hsol_cont : ∀ δ > 0, ∀ t z, reformVPDensityRes ε (n δ) (P δ) t z = 0)
    (hsol_mom : ∀ δ > 0, ∀ t z, reformVPMomentumRes ε Λ δ B (n δ) (P δ) (ϱ δ) t z = 0)
    (hn₀_smooth : ∀ t, IsSmoothTorus (n₀ t)) (hn₀_pos : ∀ t z, 0 < n₀ t z)
    (hP₀_smooth : ∀ t, IsSmoothTorusVec (P₀ t))
    (hlim_mom : ∀ t z,
      Tendsto (fun δ ↦ torusDiv (momentumNonElectrostatic ε B (n δ) (P δ) (ϱ δ) t) z)
        (𝓝[>] 0) (𝓝 (divMomLim t z)))
    (hlim_elec : ∀ t z,
      Tendsto (fun δ ↦ torusDiv (fun w ↦ n δ t w • torusGrad (invLaplacian (n δ t)) w) z)
        (𝓝[>] 0) (𝓝 (torusDiv (fun w ↦ n₀ t w • torusGrad (invLaplacian (n₀ t)) w) z)))
    (hlim_cont : ∀ t z,
      Tendsto (fun δ ↦ reformVPDensityRes ε (n δ) (P δ) t z)
        (𝓝[>] 0) (𝓝 (reformVPDensityRes ε n₀ P₀ t z))) :
    (∀ t z, n₀ t z = torusMean (n₀ t)) ∧ (∀ t z, deriv (fun s ↦ n₀ s z) t = 0) ∧
      (∀ t z, torusDiv (P₀ t) z = 0) := by
  have hconst : ∀ t z, n₀ t z = torusMean (n₀ t) := fun t z ↦
    eq_torusMean_of_torusDiv_mul_grad_invLaplacian_eq_zero (hn₀_smooth t) (hn₀_pos t) (fun w ↦ by
      have hsq0 : Tendsto (fun δ : ℝ ↦ δ ^ 2) (𝓝[>] 0) (𝓝 0) := by
        simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      have hlhs : Tendsto
          (fun δ ↦ δ ^ 2 * torusDiv (momentumNonElectrostatic ε B (n δ) (P δ) (ϱ δ) t) w)
          (𝓝[>] 0) (𝓝 0) := by simpa using hsq0.mul (hlim_mom t w)
      have hev : (fun δ ↦ δ ^ 2 * torusDiv (momentumNonElectrostatic ε B (n δ) (P δ) (ϱ δ) t) w)
          =ᶠ[𝓝[>] 0]
          fun δ ↦ ε * torusDiv (fun y ↦ n δ t y • torusGrad (invLaplacian (n δ t)) y) w := by
        filter_upwards [self_mem_nhdsWithin] with δ hδ
        exact sq_delta_mul_torusDiv_momentum_eq hδ.ne' hΛ (hsol_mom δ hδ t) w
      have h0 := tendsto_nhds_unique ((hlim_elec t w).const_mul ε) (hlhs.congr' hev)
      exact (mul_eq_zero.mp h0).resolve_left hε) z
  have hcont0 : ∀ t z, reformVPDensityRes ε n₀ P₀ t z = 0 := fun t z ↦
    tendsto_nhds_unique (hlim_cont t z) <| tendsto_const_nhds.congr' <| by
      filter_upwards [self_mem_nhdsWithin] with δ hδ; exact (hsol_cont δ hδ t z).symm
  have hdt0 : ∀ t z, deriv (fun s ↦ n₀ s z) t = 0 := fun t z ↦ by
    have hdt_c : ∀ w, deriv (fun s ↦ n₀ s w) t = deriv (fun s ↦ torusMean (n₀ s)) t := fun w ↦ by
      rw [show (fun s ↦ n₀ s w) = fun s ↦ torusMean (n₀ s) from funext fun s ↦ hconst s w]
    have hint : ∫ w, (deriv (fun s ↦ torusMean (n₀ s)) t + ε * torusDiv (P₀ t) w)
        ∂torusMeasure = 0 := by
      have : (fun w ↦ deriv (fun s ↦ torusMean (n₀ s)) t + ε * torusDiv (P₀ t) w) = 0 :=
        funext fun w ↦ by rw [← hdt_c w]; exact hcont0 t w
      simp [this]
    rw [integral_add (isSmoothTorus_const _).integrable
        ((hP₀_smooth t).torusDiv.const_mul ε).integrable,
      integral_torusMeasure_const, integral_const_mul, integral_torusDiv_eq_zero (hP₀_smooth t),
      mul_zero, add_zero] at hint
    rw [hdt_c z]
    exact (mul_eq_zero.mp hint).resolve_left (by positivity)
  refine ⟨hconst, hdt0, fun t z ↦ ?_⟩
  have hc := hcont0 t z; rw [reformVPDensityRes_def, hdt0 t z, zero_add] at hc
  exact (mul_eq_zero.mp hc).resolve_left hε

/-! ### 4. Hodge-Blown-Up Fast-Slow Variables and System -/

/-- Unique density decomposition $n = n_0 + \delta \widetilde{n}$ into a spatially constant mean
$n_0 \in \mathbb{R}$ and a smooth zero-mean fluctuation $\widetilde{n}$ for $\delta \neq 0$. -/
theorem density_decomp_unique {δ : ℝ} (hδ : δ ≠ 0) {n : Torus2 → ℝ} (hn : IsSmoothTorus n) :
    (IsSmoothTorus (fun z ↦ δ⁻¹ * (n z - torusMean n)) ∧
      ∫ z, δ⁻¹ * (n z - torusMean n) ∂torusMeasure = 0 ∧
      ∀ z, n z = torusMean n + δ * (δ⁻¹ * (n z - torusMean n))) ∧
    ∀ (n₀ : ℝ) (nTilde : Torus2 → ℝ), IsSmoothTorus nTilde →
      ∫ z, nTilde z ∂torusMeasure = 0 → (∀ z, n z = n₀ + δ * nTilde z) →
      n₀ = torusMean n ∧ nTilde = fun z ↦ δ⁻¹ * (n z - torusMean n) := by
  refine ⟨⟨(hn.sub_fun (isSmoothTorus_const _)).const_mul δ⁻¹,
    by rw [integral_const_mul, integral_sub_torusMean_eq_zero hn, mul_zero],
    fun z ↦ by rw [mul_inv_cancel_left₀ hδ]; ring⟩, fun n₀ nTilde hnT hmean hdecomp ↦ ?_⟩
  have hint : ∫ z, n z ∂torusMeasure = (2 * Real.pi) ^ 2 * n₀ := by
    rw [show n = fun z ↦ n₀ + δ * nTilde z from funext hdecomp,
      integral_add (isSmoothTorus_const _).integrable (hnT.const_mul δ).integrable,
      integral_torusMeasure_const, integral_const_mul, hmean, mul_zero, add_zero]
  have hn₀ : n₀ = torusMean n := by
    rw [torusMean_def, hint, inv_mul_cancel_left₀ (by positivity)]
  refine ⟨hn₀, funext fun z ↦ ?_⟩
  have hz := hdecomp z; rw [hn₀] at hz
  calc nTilde z = δ⁻¹ * (δ * nTilde z) := (inv_mul_cancel_left₀ hδ _).symm
    _ = δ⁻¹ * (n z - torusMean n) := by rw [show δ * nTilde z = n z - torusMean n by linarith]

/-- Combined uniqueness of the Hodge-blown-up fast-slow decomposition
$(n, \bm{P}) \leftrightarrow (n_0, \widetilde{n}, \Phi, \bm{\pi})$ on $\mathbb{T}^2$. -/
theorem fastSlow_decomp_unique {δ : ℝ} (hδ : δ ≠ 0) {n : Torus2 → ℝ} (hn : IsSmoothTorus n)
    {P : Torus2 → Vec2} {n₀ : ℝ} {nTilde Φ : Torus2 → ℝ} {vField : Torus2 → Vec2}
    (hnT : IsSmoothTorus nTilde) (hnT_mean : ∫ z, nTilde z ∂torusMeasure = 0)
    (hΦ : IsSmoothTorus Φ) (hΦ_mean : ∫ z, Φ z ∂torusMeasure = 0)
    (hv : IsSmoothTorusVec vField) (hdiv : ∀ z, torusDiv vField z = 0)
    (hn_eq : ∀ z, n z = n₀ + δ * nTilde z) (hP_eq : ∀ z, P z = torusGrad Φ z + vField z) :
    n₀ = torusMean n ∧ nTilde = (fun z ↦ δ⁻¹ * (n z - torusMean n)) ∧
      Φ = hodgePotential P ∧ vField = lerayProj P := by
  obtain ⟨h1, h2⟩ := (density_decomp_unique hδ hn).2 n₀ nTilde hnT hnT_mean hn_eq
  obtain ⟨h3, h4⟩ := hodge_decomp_unique hΦ hΦ_mean hv hdiv hP_eq
  exact ⟨h1, h2, h3, h4⟩

private lemma elecForce_decomp {ε Λ δ : ℝ} (hδ : δ ≠ 0) (hΛ : Λ ≠ 0) (n₀ : ℝ)
    {nTilde : Torus2 → ℝ} (hnT : IsSmoothTorus nTilde) (z : Torus2) :
    (ε * Λ * (n₀ + δ * nTilde z)) •
        torusGrad (poissonPotential δ Λ (fun w ↦ n₀ + δ * nTilde w)) z =
      ((ε / δ) * n₀) • torusGrad (invLaplacian nTilde) z +
        ε • (nTilde z • torusGrad (invLaplacian nTilde) z) := by
  have hp : poissonPotential δ Λ (fun w ↦ n₀ + δ * nTilde w) =
      fun w ↦ (δ * Λ)⁻¹ * invLaplacian nTilde w := funext fun w ↦ by
    rw [poissonPotential_def, invLaplacian_add (isSmoothTorus_const n₀) (hnT.const_mul δ) w,
      invLaplacian_const, zero_add, invLaplacian_const_mul]; field_simp [hδ, hΛ]
  rw [hp, torusGrad_const_mul, smul_smul, smul_smul, ← add_smul]; congr 1; field_simp [hδ, hΛ]

private lemma torusDiv_elecForce_decomp {ε Λ δ : ℝ} (hδ : δ ≠ 0) (hΛ : Λ ≠ 0) (n₀ : ℝ)
    {nTilde : Torus2 → ℝ} (hnT : IsSmoothTorus nTilde)
    (hmean : ∫ w, nTilde w ∂torusMeasure = 0) (z : Torus2) :
    torusDiv (fun w ↦ (ε * Λ * (n₀ + δ * nTilde w)) •
        torusGrad (poissonPotential δ Λ (fun y ↦ n₀ + δ * nTilde y)) w) z =
      (ε / δ) * n₀ * nTilde z + ε * ⟪torusGrad nTilde z, torusGrad (invLaplacian nTilde) z⟫_ℝ +
        ε * nTilde z ^ 2 := by
  have hG := hnT.invLaplacian
  rw [show (fun w ↦ (ε * Λ * (n₀ + δ * nTilde w)) •
        torusGrad (poissonPotential δ Λ (fun y ↦ n₀ + δ * nTilde y)) w) = _ from
      funext (elecForce_decomp hδ hΛ n₀ hnT),
    torusDiv_add (hG.torusGrad.const_smul _)
      ((IsSmoothTorusVec.smul_fun hnT hG.torusGrad).const_smul ε) z,
    torusDiv_const_smul, torusDiv_const_smul, torusDiv_smul hnT hG.torusGrad z,
    ← torusLaplacian_eq_torusDiv_torusGrad,
    torusLaplacian_invLaplacian_of_integral_eq_zero hnT hmean z]; ring

private lemma lerayProj_elecForce_decomp {ε Λ δ : ℝ} (hδ : δ ≠ 0) (hΛ : Λ ≠ 0) (n₀ : ℝ)
    {nTilde : Torus2 → ℝ} (hnT : IsSmoothTorus nTilde) (z : Torus2) :
    lerayProj (fun w ↦ (ε * Λ * (n₀ + δ * nTilde w)) •
        torusGrad (poissonPotential δ Λ (fun y ↦ n₀ + δ * nTilde y)) w) z =
      ε • lerayProj (fun w ↦ nTilde w • torusGrad (invLaplacian nTilde) w) z := by
  have hG := hnT.invLaplacian
  rw [show (fun w ↦ (ε * Λ * (n₀ + δ * nTilde w)) •
        torusGrad (poissonPotential δ Λ (fun y ↦ n₀ + δ * nTilde y)) w) = _ from
      funext (elecForce_decomp hδ hΛ n₀ hnT),
    lerayProj_add (hG.torusGrad.const_smul _)
      ((IsSmoothTorusVec.smul_fun hnT hG.torusGrad).const_smul ε) z,
    lerayProj_const_smul, lerayProj_torusGrad_eq_zero hG z, smul_zero, zero_add,
    lerayProj_const_smul]

/-- Hodge vanishing criterion on $\mathbb{T}^2$: a vector field $\bm{V}$ vanishes identically
if and only if both $\partial_{\bm{q}} \cdot \bm{V} = 0$ and $\Pi(\bm{V}) = 0$. -/
theorem eq_zero_iff_torusDiv_and_lerayProj_eq_zero {V : Torus2 → Vec2} :
    (∀ z, V z = 0) ↔ (∀ z, torusDiv V z = 0) ∧ (∀ z, lerayProj V z = 0) := by
  constructor
  · intro hV
    have hV0 : V = fun _ ↦ 0 := funext hV
    rw [hV0]
    exact ⟨fun _ ↦ by simp, fun z ↦ by rw [lerayProj_eq_self_of_divFree (fun _ ↦ by simp) z]⟩
  · rintro ⟨hdiv, hleray⟩ z
    have hpot : hodgePotential V = fun _ ↦ 0 := funext fun w ↦ by
      rw [hodgePotential_def, show torusDiv V = fun _ ↦ 0 from funext hdiv, invLaplacian_const]
    rw [hodge_decomp_eq V z, hpot, torusGrad_const, hleray z]; simp

/-- Residual of the fast-slow mean-density equation $\partial_t n_0 = 0$. -/
def fsMeanDensityRes (n₀ : ℝ → ℝ) (t : ℝ) : ℝ := deriv n₀ t

theorem fsMeanDensityRes_def (n₀ : ℝ → ℝ) (t : ℝ) : fsMeanDensityRes n₀ t = deriv n₀ t := by rfl

/-- Residual of the fast-slow continuity equation
$\partial_t \widetilde{n} + \frac{\epsilon}{\delta} \Delta\Phi = 0$. -/
def fsContinuityRes (ε δ : ℝ) (nTilde Φ : ℝ → Torus2 → ℝ) (t : ℝ) (z : Torus2) : ℝ :=
  deriv (fun s ↦ nTilde s z) t + (ε / δ) * torusLaplacian (Φ t) z

theorem fsContinuityRes_def (ε δ : ℝ) (nTilde Φ : ℝ → Torus2 → ℝ) (t : ℝ) (z : Torus2) :
    fsContinuityRes ε δ nTilde Φ t z =
      deriv (fun s ↦ nTilde s z) t + (ε / δ) * torusLaplacian (Φ t) z := by rfl

/-- Residual of the repaired fast-slow potential equation including the $+\epsilon\widetilde{n}^2$
term from
$\partial_{\bm{q}}\cdot(\epsilon\widetilde{n}\partial_{\bm{q}}\mathcal{G}[\widetilde{n}])$. -/
def fsPotentialRes (ε δ : ℝ) (B : Torus2 → ℝ) (n₀ : ℝ → ℝ) (nTilde Φ : ℝ → Torus2 → ℝ)
    (vField : ℝ → Torus2 → Vec2) (ϱ : ℝ → PhaseFn) (t : ℝ) (z : Torus2) : ℝ :=
  deriv (fun s ↦ torusLaplacian (Φ s) z) t +
    ε * torusDoubleDiv (fluidStressTensor (fun w ↦ n₀ t + δ * nTilde t w)
      (fun w ↦ torusGrad (Φ t) w + vField t w) (ϱ t)) z -
    (ε / δ) * n₀ t * nTilde t z -
    ε * ⟪torusGrad (nTilde t) z, torusGrad (invLaplacian (nTilde t)) z⟫_ℝ -
    ε * (nTilde t z) ^ 2 - torusDiv (fun w ↦ B w • rotJ (torusGrad (Φ t) w + vField t w)) z

theorem fsPotentialRes_def (ε δ : ℝ) (B : Torus2 → ℝ) (n₀ : ℝ → ℝ) (nTilde Φ : ℝ → Torus2 → ℝ)
    (vField : ℝ → Torus2 → Vec2) (ϱ : ℝ → PhaseFn) (t : ℝ) (z : Torus2) :
    fsPotentialRes ε δ B n₀ nTilde Φ vField ϱ t z = deriv (fun s ↦ torusLaplacian (Φ s) z) t +
      ε * torusDoubleDiv (fluidStressTensor (fun w ↦ n₀ t + δ * nTilde t w)
        (fun w ↦ torusGrad (Φ t) w + vField t w) (ϱ t)) z - (ε / δ) * n₀ t * nTilde t z -
      ε * ⟪torusGrad (nTilde t) z, torusGrad (invLaplacian (nTilde t)) z⟫_ℝ -
      ε * (nTilde t z) ^ 2 - torusDiv (fun w ↦ B w • rotJ (torusGrad (Φ t) w + vField t w)) z := by
  rfl

/-- Residual of the fast-slow divergence-free momentum equation. -/
def fsVorticityRes (ε δ : ℝ) (B : Torus2 → ℝ) (n₀ : ℝ → ℝ) (nTilde Φ : ℝ → Torus2 → ℝ)
    (vField : ℝ → Torus2 → Vec2) (ϱ : ℝ → PhaseFn) (t : ℝ) (z : Torus2) : Vec2 :=
  deriv (fun s ↦ vField s z) t +
    ε • lerayProj (torusTensorDiv (fluidStressTensor (fun w ↦ n₀ t + δ * nTilde t w)
      (fun w ↦ torusGrad (Φ t) w + vField t w) (ϱ t))) z -
    ε • lerayProj (fun w ↦ nTilde t w • torusGrad (invLaplacian (nTilde t)) w) z -
    lerayProj (fun w ↦ B w • rotJ (torusGrad (Φ t) w + vField t w)) z

theorem fsVorticityRes_def (ε δ : ℝ) (B : Torus2 → ℝ) (n₀ : ℝ → ℝ) (nTilde Φ : ℝ → Torus2 → ℝ)
    (vField : ℝ → Torus2 → Vec2) (ϱ : ℝ → PhaseFn) (t : ℝ) (z : Torus2) :
    fsVorticityRes ε δ B n₀ nTilde Φ vField ϱ t z = deriv (fun s ↦ vField s z) t +
      ε • lerayProj (torusTensorDiv (fluidStressTensor (fun w ↦ n₀ t + δ * nTilde t w)
        (fun w ↦ torusGrad (Φ t) w + vField t w) (ϱ t))) z -
      ε • lerayProj (fun w ↦ nTilde t w • torusGrad (invLaplacian (nTilde t)) w) z -
      lerayProj (fun w ↦ B w • rotJ (torusGrad (Φ t) w + vField t w)) z := by rfl

/-- Exact equivalence at time $t$ between the reformulated fluid moment equations
(`reformVPDensityRes = 0`, `reformVPMomentumRes = 0`) and the four Hodge-blown-up fast-slow
equations (`fsMeanDensityRes`, `fsContinuityRes`, `fsPotentialRes`, `fsVorticityRes`). -/
theorem reformVPFluid_iff_fastSlow {ε Λ δ : ℝ} (hδ : δ ≠ 0) (hΛ : Λ ≠ 0)
    {B : Torus2 → ℝ} (hB : IsSmoothTorus B)
    {n : ℝ → Torus2 → ℝ} {P : ℝ → Torus2 → Vec2} {ϱ : ℝ → PhaseFn}
    {n₀ : ℝ → ℝ} {nTilde Φ : ℝ → Torus2 → ℝ} {vField : ℝ → Torus2 → Vec2} {t : ℝ}
    (hnT : IsSmoothTorus (nTilde t)) (hnT_mean : ∫ z, nTilde t z ∂torusMeasure = 0)
    (hΦ : IsSmoothTorus (Φ t)) (hv : IsSmoothTorusVec (vField t))
    (hv_div : ∀ z, torusDiv (vField t) z = 0) (hϱ : IsSchwartzPhase (ϱ t))
    (hn_eq : ∀ z, n t z = n₀ t + δ * nTilde t z) (hn_ne : ∀ z, n t z ≠ 0)
    (hP_eq : ∀ z, P t z = torusGrad (Φ t) z + vField t z)
    (hdt_n : ∀ z, deriv (fun s ↦ n s z) t = deriv n₀ t + δ * deriv (fun s ↦ nTilde s z) t)
    (hdt_nT_smooth : IsSmoothTorus (fun z ↦ deriv (fun s ↦ nTilde s z) t))
    (hdt_nT_mean : ∫ z, deriv (fun s ↦ nTilde s z) t ∂torusMeasure = 0)
    (hdt_P : ∀ z, deriv (fun s ↦ P s z) t =
      torusGrad (fun w ↦ deriv (fun s ↦ Φ s w) t) z + deriv (fun s ↦ vField s z) t)
    (hdt_Φ_smooth : IsSmoothTorus (fun z ↦ deriv (fun s ↦ Φ s z) t))
    (hdt_v_smooth : IsSmoothTorusVec (fun z ↦ deriv (fun s ↦ vField s z) t))
    (hdt_v_div : ∀ z, torusDiv (fun w ↦ deriv (fun s ↦ vField s w) t) z = 0)
    (hdt_lapΦ : ∀ z, deriv (fun s ↦ torusLaplacian (Φ s) z) t =
      torusLaplacian (fun w ↦ deriv (fun s ↦ Φ s w) t) z) :
    ((∀ z, reformVPDensityRes ε n P t z = 0) ∧
      (∀ z, reformVPMomentumRes ε Λ δ B n P ϱ t z = 0)) ↔
    (fsMeanDensityRes n₀ t = 0 ∧ (∀ z, fsContinuityRes ε δ nTilde Φ t z = 0) ∧
      (∀ z, fsPotentialRes ε δ B n₀ nTilde Φ vField ϱ t z = 0) ∧
      (∀ z, fsVorticityRes ε δ B n₀ nTilde Φ vField ϱ t z = 0)) := by
  have hn_fun : n t = fun w ↦ n₀ t + δ * nTilde t w := funext hn_eq
  have hP_fun : P t = fun w ↦ torusGrad (Φ t) w + vField t w := funext hP_eq
  have hn_sm : IsSmoothTorus (n t) := hn_fun ▸ (isSmoothTorus_const _).add_fun (hnT.const_mul δ)
  have hP_sm : IsSmoothTorusVec (P t) := hP_fun ▸ hΦ.torusGrad.add hv
  have hdivP : ∀ z, torusDiv (P t) z = torusLaplacian (Φ t) z := fun z ↦ by
    rw [hP_fun, torusDiv_add hΦ.torusGrad hv z, hv_div z, add_zero,
      ← torusLaplacian_eq_torusDiv_torusGrad]
  have hstress := isSmoothTorusMat_fluidStressTensor hn_sm hn_ne hP_sm hϱ
  have hdtP_fun : (fun w ↦ deriv (fun s ↦ P s w) t) =
      fun w ↦ torusGrad (fun y ↦ deriv (fun s ↦ Φ s y) t) w + deriv (fun s ↦ vField s w) t :=
    funext hdt_P
  have hdtP_sm : IsSmoothTorusVec (fun w ↦ deriv (fun s ↦ P s w) t) :=
    hdtP_fun ▸ hdt_Φ_smooth.torusGrad.add hdt_v_smooth
  have helec_sm := IsSmoothTorusVec.smul_fun (hn_sm.const_mul (ε * Λ))
    (hn_sm.poissonPotential δ Λ).torusGrad
  have hmag_sm := IsSmoothTorusVec.smul_fun hB hP_sm.rotJ
  have hmom_eq : (fun w ↦ reformVPMomentumRes ε Λ δ B n P ϱ t w) = fun w ↦
      deriv (fun s ↦ P s w) t + ε • torusTensorDiv (fluidStressTensor (n t) (P t) (ϱ t)) w -
        (ε * Λ * n t w) • torusGrad (poissonPotential δ Λ (n t)) w - B w • rotJ (P t w) :=
    funext fun w ↦ by
      rw [reformVPMomentumRes_def, torusTensorDiv_fluidStressTensor hn_sm hn_ne hP_sm hϱ w,
        smul_add, add_assoc]
  have hdiv_mom : ∀ z, torusDiv (fun w ↦ reformVPMomentumRes ε Λ δ B n P ϱ t w) z =
      fsPotentialRes ε δ B n₀ nTilde Φ vField ϱ t z := fun z ↦ by
    rw [hmom_eq, torusDiv_sub ((hdtP_sm.add (hstress.torusTensorDiv.const_smul ε)).sub helec_sm)
        hmag_sm z, torusDiv_sub (hdtP_sm.add (hstress.torusTensorDiv.const_smul ε)) helec_sm z,
      torusDiv_add hdtP_sm (hstress.torusTensorDiv.const_smul ε) z, torusDiv_const_smul,
      hdtP_fun, torusDiv_add hdt_Φ_smooth.torusGrad hdt_v_smooth z, hdt_v_div z, add_zero,
      ← torusLaplacian_eq_torusDiv_torusGrad, ← hdt_lapΦ z, hn_fun,
      torusDiv_elecForce_decomp hδ hΛ (n₀ t) hnT hnT_mean z, fsPotentialRes_def,
      torusDoubleDiv_def, hP_fun]; ring
  have hleray_mom : ∀ z, lerayProj (fun w ↦ reformVPMomentumRes ε Λ δ B n P ϱ t w) z =
      fsVorticityRes ε δ B n₀ nTilde Φ vField ϱ t z := fun z ↦ by
    rw [hmom_eq, lerayProj_sub ((hdtP_sm.add (hstress.torusTensorDiv.const_smul ε)).sub helec_sm)
        hmag_sm z, lerayProj_sub (hdtP_sm.add (hstress.torusTensorDiv.const_smul ε)) helec_sm z,
      lerayProj_add hdtP_sm (hstress.torusTensorDiv.const_smul ε) z, lerayProj_const_smul,
      hdtP_fun, lerayProj_add hdt_Φ_smooth.torusGrad hdt_v_smooth z,
      lerayProj_torusGrad_eq_zero hdt_Φ_smooth z, zero_add,
      lerayProj_eq_self_of_divFree hdt_v_div z, hn_fun,
      lerayProj_elecForce_decomp hδ hΛ (n₀ t) hnT z, fsVorticityRes_def, hP_fun]
  have hdens_iff : (∀ z, reformVPDensityRes ε n P t z = 0) ↔
      (fsMeanDensityRes n₀ t = 0 ∧ ∀ z, fsContinuityRes ε δ nTilde Φ t z = 0) := by
    constructor
    · intro hd
      have hint : ∫ z, (deriv n₀ t + δ * deriv (fun s ↦ nTilde s z) t +
          ε * torusLaplacian (Φ t) z) ∂torusMeasure = 0 := by
        have h0 : (fun z ↦ deriv n₀ t + δ * deriv (fun s ↦ nTilde s z) t +
            ε * torusLaplacian (Φ t) z) = 0 := funext fun z ↦ by
          have hdz := hd z; rwa [reformVPDensityRes_def, hdt_n z, hdivP z] at hdz
        simp [h0]
      rw [integral_add ((isSmoothTorus_const _).add_fun (hdt_nT_smooth.const_mul δ)).integrable
          (hΦ.torusLaplacian.const_mul ε).integrable,
        integral_add (isSmoothTorus_const _).integrable (hdt_nT_smooth.const_mul δ).integrable,
        integral_torusMeasure_const, integral_const_mul, hdt_nT_mean, mul_zero, add_zero,
        integral_const_mul, integral_torusLaplacian_eq_zero hΦ, mul_zero, add_zero] at hint
      have hdn₀ : deriv n₀ t = 0 := (mul_eq_zero.mp hint).resolve_left (by positivity)
      refine ⟨hdn₀, fun z ↦ ?_⟩
      have hdz := hd z; rw [reformVPDensityRes_def, hdt_n z, hdivP z, hdn₀, zero_add] at hdz
      rw [fsContinuityRes_def]
      calc deriv (fun s ↦ nTilde s z) t + (ε / δ) * torusLaplacian (Φ t) z
          = δ⁻¹ * (δ * deriv (fun s ↦ nTilde s z) t + ε * torusLaplacian (Φ t) z) := by
            field_simp [hδ]
        _ = 0 := by rw [hdz, mul_zero]
    · rintro ⟨hdn₀, hcont⟩ z
      rw [reformVPDensityRes_def, hdt_n z, hdivP z, show deriv n₀ t = 0 from hdn₀, zero_add]
      have hcz := hcont z
      rw [fsContinuityRes_def] at hcz
      calc δ * deriv (fun s ↦ nTilde s z) t + ε * torusLaplacian (Φ t) z
          = δ * (deriv (fun s ↦ nTilde s z) t + (ε / δ) * torusLaplacian (Φ t) z) := by
            field_simp [hδ]
        _ = 0 := by rw [hcz, mul_zero]
  have hmom_iff : (∀ z, reformVPMomentumRes ε Λ δ B n P ϱ t z = 0) ↔
      ((∀ z, fsPotentialRes ε δ B n₀ nTilde Φ vField ϱ t z = 0) ∧
        (∀ z, fsVorticityRes ε δ B n₀ nTilde Φ vField ϱ t z = 0)) := by
    rw [eq_zero_iff_torusDiv_and_lerayProj_eq_zero]; simp only [hdiv_mom, hleray_mom]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨(hdens_iff.mp h1).1, (hdens_iff.mp h1).2, (hmom_iff.mp h2).1,
      (hmom_iff.mp h2).2⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨hdens_iff.mpr ⟨h1, h2⟩, hmom_iff.mpr ⟨h3, h4⟩⟩⟩

/-- Cosine mode $z \mapsto \cos(q_i)$ on $\mathbb{T}^2$ along coordinate $i \in \{0, 1\}$. -/
def cosCoord (i : Fin 2) (z : Torus2) : ℝ := (fourier (1 : ℤ) (z i)).re

theorem cosCoord_def (i : Fin 2) (z : Torus2) : cosCoord i z = (fourier (1 : ℤ) (z i)).re := by rfl

private lemma cosCoord_toTorus2 (i : Fin 2) (q : Vec2) :
    cosCoord i (toTorus2 q) = Real.cos (q i) := by
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast mul_ne_zero two_ne_zero Real.pi_ne_zero
  rw [cosCoord_def, toTorus2_apply, fourier_coe_apply,
    show 2 * ↑Real.pi * Complex.I * ↑(1 : ℤ) * ↑(q i / (2 * Real.pi)) / ↑(1 : ℝ) =
      (q i : ℂ) * Complex.I by push_cast; field_simp [hpi],
    Complex.exp_mul_I]; simp [Complex.cos_ofReal_re]

private lemma isSmoothTorus_cosCoord (i : Fin 2) : IsSmoothTorus (cosCoord i) := by
  rw [isSmoothTorus_iff, show torusLift (cosCoord i) = fun q : Vec2 ↦ Real.cos (q i) from
    funext fun q ↦ by rw [torusLift_apply]; exact cosCoord_toTorus2 i q]
  exact Real.contDiff_cos.comp (EuclideanSpace.proj i : Vec2 →L[ℝ] ℝ).contDiff

private lemma torusPartial_cosCoord (i j : Fin 2) (q : Vec2) :
    torusPartial j (cosCoord i) (toTorus2 q) = if j = i then -Real.sin (q i) else 0 := by
  have hcurve : (fun t : ℝ ↦ cosCoord i (toTorus2 q + toTorus2 (t • EuclideanSpace.single j 1))) =
      fun t : ℝ ↦ Real.cos (q i + t * (if j = i then 1 else 0)) := funext fun t ↦ by
    rw [← toTorus2_add, cosCoord_toTorus2]; congr 1; fin_cases i <;> fin_cases j <;> simp
  have h1 : HasDerivAt (fun t : ℝ ↦ q i + t * (if j = i then (1 : ℝ) else 0))
      (if j = i then (1 : ℝ) else 0) 0 := by
    have h0 := ((hasDerivAt_id (0 : ℝ)).mul_const (if j = i then (1 : ℝ) else 0)).const_add (q i)
    simpa using h0
  rw [torusPartial_def, hcurve, h1.cos.deriv]
  by_cases hji : j = i
  · subst hji; simp
  · simp [hji]

private lemma torusLaplacian_cosCoord (i : Fin 2) (z : Torus2) :
    torusLaplacian (cosCoord i) z = -cosCoord i z := by
  obtain ⟨q, rfl⟩ := toTorus2_surjective z
  have h01 : ∀ j : Fin 2, j ≠ i → torusPartial j (cosCoord i) = 0 := fun j hji ↦ funext fun w ↦ by
    obtain ⟨p, rfl⟩ := toTorus2_surjective w; simp [torusPartial_cosCoord, hji]
  have hsin : torusPartial i (torusPartial i (cosCoord i)) (toTorus2 q) = -Real.cos (q i) := by
    rw [torusPartial_def, show (fun t : ℝ ↦ torusPartial i (cosCoord i)
        (toTorus2 q + toTorus2 (t • EuclideanSpace.single i 1))) = fun t : ℝ ↦ -Real.sin (q i + t)
      from funext fun t ↦ by rw [← toTorus2_add, torusPartial_cosCoord]; simp]
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add (q i)).sin.fun_neg.deriv
  rw [torusLaplacian_def, cosCoord_toTorus2]
  fin_cases i
  · rw [h01 1 (by decide), torusPartial_zero, Pi.zero_apply, add_zero]; exact hsin
  · rw [h01 0 (by decide), torusPartial_zero, Pi.zero_apply, zero_add]; exact hsin

/-- Counterexample showing that omitting $+\epsilon \widetilde{n}^2$ from the fast-slow potential
equation disagrees with $\epsilon \partial_{\bm{q}} \cdot (\widetilde{n}
\partial_{\bm{q}}\mathcal{G}[\widetilde{n}])$ for $\widetilde{n}(\bm{q}) = \cos(q_0)$ at $0$. -/
theorem fs_potential_literal_counterexample {ε : ℝ} (hε : ε ≠ 0) :
    ∃ (nTilde : Torus2 → ℝ), IsSmoothTorus nTilde ∧ (∫ z, nTilde z ∂torusMeasure = 0) ∧
      ∃ z : Torus2,
        ε * torusDiv (fun w ↦ nTilde w • torusGrad (invLaplacian nTilde) w) z ≠
          ε * ⟪torusGrad nTilde z, torusGrad (invLaplacian nTilde) z⟫_ℝ := by
  have hmean : ∫ z, cosCoord 0 z ∂torusMeasure = 0 := by
    rw [show cosCoord 0 = fun z ↦ -torusLaplacian (cosCoord 0) z from
        funext fun z ↦ by rw [torusLaplacian_cosCoord, neg_neg],
      integral_neg, integral_torusLaplacian_eq_zero (isSmoothTorus_cosCoord 0), neg_zero]
  refine ⟨cosCoord 0, isSmoothTorus_cosCoord 0, hmean, 0, ?_⟩
  rw [torusDiv_smul (isSmoothTorus_cosCoord 0) (isSmoothTorus_cosCoord 0).invLaplacian.torusGrad 0,
    ← torusLaplacian_eq_torusDiv_torusGrad,
    torusLaplacian_invLaplacian_of_integral_eq_zero (isSmoothTorus_cosCoord 0) hmean 0,
    show cosCoord 0 0 = 1 by rw [← toTorus2_zero, cosCoord_toTorus2]; simp]
  intro heq; apply hε; linarith


/-! ### 5. Fast Langmuir Oscillations -/

/-- Langmuir oscillation frequency $\omega = \frac{\epsilon}{\delta}\sqrt{n_0}$. -/
def langmuirFreq (ε δ n₀ : ℝ) : ℝ := (ε / δ) * Real.sqrt n₀

theorem langmuirFreq_def (ε δ n₀ : ℝ) : langmuirFreq ε δ n₀ = (ε / δ) * Real.sqrt n₀ := by rfl

/-- The fast linear Langmuir oscillation subsystem:
$\partial_t \widetilde{n} = -\frac{\epsilon}{\delta}\Delta\Phi$ and
$\partial_t \Delta\Phi = \frac{\epsilon}{\delta} n_0 \widetilde{n}$. -/
def IsFastLangmuirSystem (ε δ n₀ : ℝ) (nTilde Φ : ℝ → Torus2 → ℝ) : Prop :=
  (∀ t z, deriv (fun s ↦ nTilde s z) t = -(ε / δ) * torusLaplacian (Φ t) z) ∧
    (∀ t z, deriv (fun s ↦ torusLaplacian (Φ s) z) t = (ε / δ) * n₀ * nTilde t z)

theorem isFastLangmuirSystem_iff (ε δ n₀ : ℝ) (nTilde Φ : ℝ → Torus2 → ℝ) :
    IsFastLangmuirSystem ε δ n₀ nTilde Φ ↔
      (∀ t z, deriv (fun s ↦ nTilde s z) t = -(ε / δ) * torusLaplacian (Φ t) z) ∧
        (∀ t z, deriv (fun s ↦ torusLaplacian (Φ s) z) t = (ε / δ) * n₀ * nTilde t z) := by rfl

/-- Solutions of the fast linear subsystem with $n_0 \ge 0$ obey the harmonic oscillator equation
$\partial_t^2 \widetilde{n} + (\frac{\epsilon}{\delta}\sqrt{n_0})^2 \widetilde{n} = 0$. -/
theorem langmuir_second_deriv_eq {ε δ n₀ : ℝ} (hn₀ : 0 ≤ n₀) {nTilde Φ : ℝ → Torus2 → ℝ}
    (hsys : IsFastLangmuirSystem ε δ n₀ nTilde Φ) (t : ℝ) (z : Torus2) :
    deriv (fun s ↦ deriv (fun r ↦ nTilde r z) s) t +
      (langmuirFreq ε δ n₀) ^ 2 * nTilde t z = 0 := by
  rw [show (fun s ↦ deriv (fun r ↦ nTilde r z) s) = fun s ↦ -(ε / δ) * torusLaplacian (Φ s) z
      from funext fun s ↦ hsys.1 s z,
    deriv_const_mul_field, hsys.2 t z, langmuirFreq_def, mul_pow, Real.sq_sqrt hn₀]; ring

/-- Explicit oscillatory density $\widetilde{n}(t, z) = \cos(\omega t)\,a(z) +
\sin(\omega t)\,b(z)$ for the fast Langmuir subsystem. -/
def langmuirDensity (ε δ n₀ : ℝ) (a b : Torus2 → ℝ) (t : ℝ) (z : Torus2) : ℝ :=
  Real.cos (langmuirFreq ε δ n₀ * t) * a z + Real.sin (langmuirFreq ε δ n₀ * t) * b z

theorem langmuirDensity_def (ε δ n₀ : ℝ) (a b : Torus2 → ℝ) (t : ℝ) (z : Torus2) :
    langmuirDensity ε δ n₀ a b t z =
      Real.cos (langmuirFreq ε δ n₀ * t) * a z + Real.sin (langmuirFreq ε δ n₀ * t) * b z := by rfl

/-- Explicit oscillatory potential $\Phi(t, z) = \sqrt{n_0}\,(\sin(\omega t)\,\mathcal{G}[a](z) -
\cos(\omega t)\,\mathcal{G}[b](z))$ for the fast Langmuir subsystem. -/
def langmuirPotential (ε δ n₀ : ℝ) (a b : Torus2 → ℝ) (t : ℝ) (z : Torus2) : ℝ :=
  Real.sqrt n₀ * (Real.sin (langmuirFreq ε δ n₀ * t) * invLaplacian a z -
    Real.cos (langmuirFreq ε δ n₀ * t) * invLaplacian b z)

theorem langmuirPotential_def (ε δ n₀ : ℝ) (a b : Torus2 → ℝ) (t : ℝ) (z : Torus2) :
    langmuirPotential ε δ n₀ a b t z = Real.sqrt n₀ *
      (Real.sin (langmuirFreq ε δ n₀ * t) * invLaplacian a z -
        Real.cos (langmuirFreq ε δ n₀ * t) * invLaplacian b z) := by rfl

/-- Explicit periodic oscillatory solutions of `IsFastLangmuirSystem` with frequency
$\omega = \frac{\epsilon}{\delta}\sqrt{n_0}$ and period $2\pi / \omega$ for $n_0 > 0$. -/
theorem langmuir_explicit_solution {ε δ n₀ : ℝ} (hε : ε ≠ 0) (hδ : δ ≠ 0) (hn₀ : 0 < n₀)
    {a b : Torus2 → ℝ} (ha : IsSmoothTorus a) (hb : IsSmoothTorus b)
    (ha_mean : ∫ z, a z ∂torusMeasure = 0) (hb_mean : ∫ z, b z ∂torusMeasure = 0) :
    IsFastLangmuirSystem ε δ n₀ (langmuirDensity ε δ n₀ a b) (langmuirPotential ε δ n₀ a b) ∧
      (∀ t, IsSmoothTorus (langmuirDensity ε δ n₀ a b t) ∧
        ∫ z, langmuirDensity ε δ n₀ a b t z ∂torusMeasure = 0) ∧
      (∀ t, IsSmoothTorus (langmuirPotential ε δ n₀ a b t) ∧
        ∫ z, langmuirPotential ε δ n₀ a b t z ∂torusMeasure = 0) ∧
      (∀ t z,
        langmuirDensity ε δ n₀ a b (t + 2 * Real.pi / langmuirFreq ε δ n₀) z =
          langmuirDensity ε δ n₀ a b t z ∧
        langmuirPotential ε δ n₀ a b (t + 2 * Real.pi / langmuirFreq ε δ n₀) z =
          langmuirPotential ε δ n₀ a b t z) := by
  have hω_ne : langmuirFreq ε δ n₀ ≠ 0 :=
    mul_ne_zero (div_ne_zero hε hδ) (Real.sqrt_pos.mpr hn₀).ne'
  have hd_eq : ∀ t, langmuirDensity ε δ n₀ a b t = fun w ↦
      Real.cos (langmuirFreq ε δ n₀ * t) * a w + Real.sin (langmuirFreq ε δ n₀ * t) * b w :=
    fun t ↦ funext (langmuirDensity_def ε δ n₀ a b t)
  have hp_eq : ∀ t, langmuirPotential ε δ n₀ a b t = fun w ↦ Real.sqrt n₀ *
      (Real.sin (langmuirFreq ε δ n₀ * t) * invLaplacian a w -
        Real.cos (langmuirFreq ε δ n₀ * t) * invLaplacian b w) :=
    fun t ↦ funext (langmuirPotential_def ε δ n₀ a b t)
  have hlapΦ : ∀ s z, torusLaplacian (langmuirPotential ε δ n₀ a b s) z = Real.sqrt n₀ *
      (Real.sin (langmuirFreq ε δ n₀ * s) * a z - Real.cos (langmuirFreq ε δ n₀ * s) * b z) :=
    fun s z ↦ by
      rw [hp_eq s, torusLaplacian_const_mul,
        torusLaplacian_sub (ha.invLaplacian.const_mul _) (hb.invLaplacian.const_mul _) z,
        torusLaplacian_const_mul, torusLaplacian_const_mul,
        torusLaplacian_invLaplacian_of_integral_eq_zero ha ha_mean z,
        torusLaplacian_invLaplacian_of_integral_eq_zero hb hb_mean z]
  have hlin : ∀ t : ℝ, HasDerivAt (fun s ↦ langmuirFreq ε δ n₀ * s) (langmuirFreq ε δ n₀) t :=
    fun t ↦ by simpa using (hasDerivAt_id t).const_mul (langmuirFreq ε δ n₀)
  have hang : ∀ t, langmuirFreq ε δ n₀ * (t + 2 * Real.pi / langmuirFreq ε δ n₀) =
      langmuirFreq ε δ n₀ * t + 2 * Real.pi := fun t ↦ by field_simp [hω_ne]
  refine ⟨⟨fun t z ↦ ?_, fun t z ↦ ?_⟩, fun t ↦ ⟨?_, ?_⟩, fun t ↦ ⟨?_, ?_⟩, fun t z ↦ ⟨?_, ?_⟩⟩
  · have h1 := ((hlin t).cos.mul_const (a z)).fun_add ((hlin t).sin.mul_const (b z))
    rw [show (fun s ↦ langmuirDensity ε δ n₀ a b s z) = _ from
        funext fun s ↦ langmuirDensity_def ε δ n₀ a b s z, h1.deriv, hlapΦ t z, langmuirFreq_def]
    ring
  · have h1 := (((hlin t).sin.mul_const (a z)).fun_sub ((hlin t).cos.mul_const (b z))).const_mul
      (Real.sqrt n₀)
    rw [show (fun s ↦ torusLaplacian (langmuirPotential ε δ n₀ a b s) z) = _ from
        funext fun s ↦ hlapΦ s z, h1.deriv, langmuirDensity_def, langmuirFreq_def]
    calc Real.sqrt n₀ * (Real.cos (ε / δ * Real.sqrt n₀ * t) * (ε / δ * Real.sqrt n₀) * a z -
            -Real.sin (ε / δ * Real.sqrt n₀ * t) * (ε / δ * Real.sqrt n₀) * b z)
        = (ε / δ) * (Real.sqrt n₀ * Real.sqrt n₀) * (Real.cos (ε / δ * Real.sqrt n₀ * t) * a z +
            Real.sin (ε / δ * Real.sqrt n₀ * t) * b z) := by ring
      _ = _ := by rw [Real.mul_self_sqrt hn₀.le]
  · rw [hd_eq t]; exact (ha.const_mul _).add_fun (hb.const_mul _)
  · rw [hd_eq t, integral_add (ha.const_mul _).integrable (hb.const_mul _).integrable,
      integral_const_mul, integral_const_mul, ha_mean, hb_mean]; ring
  · rw [hp_eq t]
    exact ((ha.invLaplacian.const_mul _).sub_fun (hb.invLaplacian.const_mul _)).const_mul _
  · rw [hp_eq t, integral_const_mul,
      integral_sub (ha.invLaplacian.const_mul _).integrable
        (hb.invLaplacian.const_mul _).integrable,
      integral_const_mul, integral_const_mul, integral_invLaplacian_eq_zero ha,
      integral_invLaplacian_eq_zero hb]; ring
  · rw [langmuirDensity_def, langmuirDensity_def, hang t, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · rw [langmuirPotential_def, langmuirPotential_def, hang t, Real.cos_add_two_pi,
      Real.sin_add_two_pi]


/-! ### 6. Formal Slow Manifold Expansion -/

/-- Leading-order ($O(1)$ and $O(\delta)$) slow manifold invariance equations in the smooth
zero-mean subspace for $(\widetilde{n}^*_\delta, \Phi^*_\delta) = (\widetilde{n}^*_0 +
\delta \widetilde{n}^*_1 + \dots, \Phi^*_0 + \delta \Phi^*_1 + \dots)$. -/
def IsLeadingSlowManifold (ε : ℝ) (B : Torus2 → ℝ) (n₀ : ℝ) (vField : Torus2 → Vec2)
    (ϱ : PhaseFn) (nTilde₀ nTilde₁ Φ₀ Φ₁ : Torus2 → ℝ) : Prop :=
  IsSmoothTorus nTilde₀ ∧ (∫ z, nTilde₀ z ∂torusMeasure = 0) ∧
    IsSmoothTorus nTilde₁ ∧ (∫ z, nTilde₁ z ∂torusMeasure = 0) ∧
    IsSmoothTorus Φ₀ ∧ (∫ z, Φ₀ z ∂torusMeasure = 0) ∧
    IsSmoothTorus Φ₁ ∧ (∫ z, Φ₁ z ∂torusMeasure = 0) ∧
    (∀ z, ε * torusLaplacian Φ₀ z = 0) ∧ (∀ z, ε * n₀ * nTilde₀ z = 0) ∧
    (∀ z, ε * torusLaplacian Φ₁ z = 0) ∧
    (∀ z, ε * torusDoubleDiv (fluidStressTensor (fun _ ↦ n₀) vField ϱ) z =
      ε * n₀ * nTilde₁ z + torusDiv (fun w ↦ B w • rotJ (vField w)) z)

theorem isLeadingSlowManifold_iff (ε : ℝ) (B : Torus2 → ℝ) (n₀ : ℝ) (vField : Torus2 → Vec2)
    (ϱ : PhaseFn) (nTilde₀ nTilde₁ Φ₀ Φ₁ : Torus2 → ℝ) :
    IsLeadingSlowManifold ε B n₀ vField ϱ nTilde₀ nTilde₁ Φ₀ Φ₁ ↔
      IsSmoothTorus nTilde₀ ∧ (∫ z, nTilde₀ z ∂torusMeasure = 0) ∧
        IsSmoothTorus nTilde₁ ∧ (∫ z, nTilde₁ z ∂torusMeasure = 0) ∧
        IsSmoothTorus Φ₀ ∧ (∫ z, Φ₀ z ∂torusMeasure = 0) ∧
        IsSmoothTorus Φ₁ ∧ (∫ z, Φ₁ z ∂torusMeasure = 0) ∧
        (∀ z, ε * torusLaplacian Φ₀ z = 0) ∧ (∀ z, ε * n₀ * nTilde₀ z = 0) ∧
        (∀ z, ε * torusLaplacian Φ₁ z = 0) ∧
        (∀ z, ε * torusDoubleDiv (fluidStressTensor (fun _ ↦ n₀) vField ϱ) z =
          ε * n₀ * nTilde₁ z + torusDiv (fun w ↦ B w • rotJ (vField w)) z) := by rfl

/-- Sharp repaired first-order slow manifold density correction:
$\widetilde{n}^*_1 = n_0^{-1}\partial_{\bm{q}}\partial_{\bm{q}}:(n_0^{-1}\bm{\pi}\bm{\pi} +
n_0\langle\bm{\xi}\bm{\xi}\rangle) - \epsilon^{-1}\partial_{\bm{q}}\cdot(B\mathbb{J}
(n_0^{-1}\bm{\pi}))$. -/
def slowManifoldDensity1 (ε : ℝ) (B : Torus2 → ℝ) (n₀ : ℝ) (vField : Torus2 → Vec2)
    (ϱ : PhaseFn) (z : Torus2) : ℝ :=
  n₀⁻¹ * torusDoubleDiv (fluidStressTensor (fun _ ↦ n₀) vField ϱ) z -
    ε⁻¹ * torusDiv (fun w ↦ B w • rotJ (n₀⁻¹ • vField w)) z

theorem slowManifoldDensity1_def (ε : ℝ) (B : Torus2 → ℝ) (n₀ : ℝ) (vField : Torus2 → Vec2)
    (ϱ : PhaseFn) (z : Torus2) : slowManifoldDensity1 ε B n₀ vField ϱ z =
      n₀⁻¹ * torusDoubleDiv (fluidStressTensor (fun _ ↦ n₀) vField ϱ) z -
        ε⁻¹ * torusDiv (fun w ↦ B w • rotJ (n₀⁻¹ • vField w)) z := by rfl

/-- Smoothness of `slowManifoldDensity1`. -/
theorem isSmoothTorus_slowManifoldDensity1 (ε : ℝ) {B : Torus2 → ℝ} (hB : IsSmoothTorus B)
    {n₀ : ℝ} (hn₀ : n₀ ≠ 0) {vField : Torus2 → Vec2} (hv : IsSmoothTorusVec vField)
    {ϱ : PhaseFn} (hϱ : IsSchwartzPhase ϱ) :
    IsSmoothTorus (slowManifoldDensity1 ε B n₀ vField ϱ) := by
  have hstress := isSmoothTorusMat_fluidStressTensor (isSmoothTorus_const n₀) (fun _ ↦ hn₀) hv hϱ
  rw [show slowManifoldDensity1 ε B n₀ vField ϱ = _ from
    funext (slowManifoldDensity1_def ε B n₀ vField ϱ)]
  exact (hstress.torusDoubleDiv.const_mul n₀⁻¹).sub_fun
    ((IsSmoothTorusVec.smul_fun hB (hv.const_smul n₀⁻¹).rotJ).torusDiv.const_mul ε⁻¹)

/-- Zero-mean property $\int_{\mathbb{T}^2} \widetilde{n}^*_1\,d\bm{q} = 0$ of the first-order
slow manifold density correction. -/
theorem integral_slowManifoldDensity1_eq_zero (ε : ℝ) {B : Torus2 → ℝ} (hB : IsSmoothTorus B)
    {n₀ : ℝ} (hn₀ : n₀ ≠ 0) {vField : Torus2 → Vec2} (hv : IsSmoothTorusVec vField)
    {ϱ : PhaseFn} (hϱ : IsSchwartzPhase ϱ) :
    ∫ z, slowManifoldDensity1 ε B n₀ vField ϱ z ∂torusMeasure = 0 := by
  have hstress := isSmoothTorusMat_fluidStressTensor (isSmoothTorus_const n₀) (fun _ ↦ hn₀) hv hϱ
  have hmag := IsSmoothTorusVec.smul_fun hB (hv.const_smul n₀⁻¹).rotJ
  rw [show slowManifoldDensity1 ε B n₀ vField ϱ = _ from
      funext (slowManifoldDensity1_def ε B n₀ vField ϱ),
    integral_sub (hstress.torusDoubleDiv.const_mul n₀⁻¹).integrable
      (hmag.torusDiv.const_mul ε⁻¹).integrable,
    integral_const_mul, integral_const_mul, integral_torusDoubleDiv_eq_zero hstress,
    integral_torusDiv_eq_zero hmag]; ring

/-- Unique determination of the leading-order slow manifold coefficients:
for $\epsilon \neq 0$ and $n_0 \neq 0$, the leading-order invariance equations hold if and only if
$\Phi^*_0 = 0$, $\widetilde{n}^*_0 = 0$, $\Phi^*_1 = 0$, and
$\widetilde{n}^*_1 = \mathrm{slowManifoldDensity1}$. -/
theorem slowManifold_unique_leading_order {ε n₀ : ℝ} (hε : ε ≠ 0) (hn₀ : n₀ ≠ 0)
    {B : Torus2 → ℝ} (hB : IsSmoothTorus B) {vField : Torus2 → Vec2} (hv : IsSmoothTorusVec vField)
    {ϱ : PhaseFn} (hϱ : IsSchwartzPhase ϱ) {nTilde₀ nTilde₁ Φ₀ Φ₁ : Torus2 → ℝ} :
    IsLeadingSlowManifold ε B n₀ vField ϱ nTilde₀ nTilde₁ Φ₀ Φ₁ ↔
      Φ₀ = 0 ∧ nTilde₀ = 0 ∧ Φ₁ = 0 ∧ nTilde₁ = slowManifoldDensity1 ε B n₀ vField ϱ := by
  have hmag_scale : ∀ z, torusDiv (fun w ↦ B w • rotJ (n₀⁻¹ • vField w)) z =
      n₀⁻¹ * torusDiv (fun w ↦ B w • rotJ (vField w)) z := fun z ↦ by
    rw [show (fun w ↦ B w • rotJ (n₀⁻¹ • vField w)) = fun w ↦ n₀⁻¹ • (B w • rotJ (vField w)) from
        by ext w i; simp [map_smul]; ring,
      torusDiv_const_smul]
  constructor
  · rintro ⟨_, _, _, _, hΦ₀, hΦ₀m, hΦ₁, hΦ₁m, hL0, hN0, hL1, hN1⟩
    refine ⟨funext fun z ↦ eq_zero_of_torusLaplacian_eq_zero hΦ₀ hΦ₀m
        (fun w ↦ (mul_eq_zero.mp (hL0 w)).resolve_left hε) z,
      funext fun z ↦ (mul_eq_zero.mp (hN0 z)).resolve_left (mul_ne_zero hε hn₀),
      funext fun z ↦ eq_zero_of_torusLaplacian_eq_zero hΦ₁ hΦ₁m
        (fun w ↦ (mul_eq_zero.mp (hL1 w)).resolve_left hε) z,
      funext fun z ↦ ?_⟩
    rw [slowManifoldDensity1_def, hmag_scale z]
    have hmul := congrArg (fun x ↦ (ε * n₀)⁻¹ * x)
      (show ε * n₀ * nTilde₁ z = ε * torusDoubleDiv (fluidStressTensor (fun _ ↦ n₀) vField ϱ) z -
        torusDiv (fun w ↦ B w • rotJ (vField w)) z by linarith [hN1 z])
    rw [inv_mul_cancel_left₀ (mul_ne_zero hε hn₀)] at hmul; rw [hmul]; field_simp [hε, hn₀]
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨isSmoothTorus_const 0, by simp, isSmoothTorus_slowManifoldDensity1 ε hB hn₀ hv hϱ,
      integral_slowManifoldDensity1_eq_zero ε hB hn₀ hv hϱ, isSmoothTorus_const 0, by simp,
      isSmoothTorus_const 0, by simp,
      fun z ↦ by rw [show (0 : Torus2 → ℝ) = fun _ ↦ 0 from rfl, torusLaplacian_const]; simp,
      fun _ ↦ by simp,
      fun z ↦ by rw [show (0 : Torus2 → ℝ) = fun _ ↦ 0 from rfl, torusLaplacian_const]; simp,
      fun z ↦ by rw [slowManifoldDensity1_def, hmag_scale z]; field_simp [hε, hn₀]; ring⟩

/-- Literal first-order density expression without the leading $n_0^{-1}$ factor on the
double-divergence stress term. -/
def slowManifoldDensity1Literal (ε : ℝ) (B : Torus2 → ℝ) (n₀ : ℝ) (vField : Torus2 → Vec2)
    (ϱ : PhaseFn) (z : Torus2) : ℝ :=
  torusDoubleDiv (fluidStressTensor (fun _ ↦ n₀) vField ϱ) z -
    ε⁻¹ * torusDiv (fun w ↦ B w • rotJ (n₀⁻¹ • vField w)) z

theorem slowManifoldDensity1Literal_def (ε : ℝ) (B : Torus2 → ℝ) (n₀ : ℝ) (vField : Torus2 → Vec2)
    (ϱ : PhaseFn) (z : Torus2) : slowManifoldDensity1Literal ε B n₀ vField ϱ z =
      torusDoubleDiv (fluidStressTensor (fun _ ↦ n₀) vField ϱ) z -
        ε⁻¹ * torusDiv (fun w ↦ B w • rotJ (n₀⁻¹ • vField w)) z := by rfl

/-- Counterexample showing that for every $n_0 > 0$ with $n_0 \neq 1$ and $\epsilon \neq 0$, the
literal first-order density expression without the leading $n_0^{-1}$ violates the $O(\delta)$
slow-manifold invariance equation under the standing nowhere-vanishing magnetic field hypothesis
($\forall z, B(z) \neq 0$, witnessed by $B \equiv 1$) on the smooth divergence-free flow
$\bm{\pi}(\bm{q}) = (\cos q_1, \cos q_0)$ with centered unit Maxwellian $\varrho$. -/
theorem qn_n1_literal_counterexample {n₀ ε : ℝ} (hn₀_pos : 0 < n₀) (hn₀_ne1 : n₀ ≠ 1)
    (hε : ε ≠ 0) :
    ∃ (B : Torus2 → ℝ) (vField : Torus2 → Vec2) (ϱ : PhaseFn),
      IsSmoothTorus B ∧ (∀ z, B z ≠ 0) ∧ IsSmoothTorusVec vField ∧
      (∀ z, torusDiv vField z = 0) ∧ IsSchwartzPhase ϱ ∧ (∀ z ξ, 0 < ϱ z ξ) ∧
      (∀ z, velDensity ϱ z = 1) ∧ (∀ z, velMeanVec ϱ z = 0) ∧
      ∃ z : Torus2,
        ε * torusDoubleDiv (fluidStressTensor (fun _ ↦ n₀) vField ϱ) z ≠
          ε * n₀ * slowManifoldDensity1Literal ε B n₀ vField ϱ z +
            torusDiv (fun w ↦ B w • rotJ (vField w)) z := by
  let vField : Torus2 → Vec2 := fun z ↦ vec2Mk (cosCoord 1 z) (cosCoord 0 z)
  have hv_smooth : IsSmoothTorusVec vField := (isSmoothTorusVec_iff _).mpr fun i ↦ by
    fin_cases i
    · simpa [vField] using isSmoothTorus_cosCoord 1
    · simpa [vField] using isSmoothTorus_cosCoord 0
  have hv_div : ∀ z, torusDiv vField z = 0 := fun z ↦ by
    obtain ⟨q, rfl⟩ := toTorus2_surjective z
    rw [torusDiv_def, show (fun w ↦ vField w 0) = cosCoord 1 from funext fun w ↦ by simp [vField],
      show (fun w ↦ vField w 1) = cosCoord 0 from funext fun w ↦ by simp [vField],
      torusPartial_cosCoord, torusPartial_cosCoord]; simp
  refine ⟨fun _ ↦ (1 : ℝ), vField, unitMaxwellian, isSmoothTorus_const 1, fun _ ↦ one_ne_zero,
    hv_smooth, hv_div, isSchwartzPhase_unitMaxwellian, unitMaxwellian_pos,
    velDensity_unitMaxwellian, velMeanVec_unitMaxwellian,
    toTorus2 (vec2Mk (Real.pi / 2) (Real.pi / 2)), ?_⟩
  have hstress_dd : torusDoubleDiv (fluidStressTensor (fun _ ↦ n₀) vField unitMaxwellian)
      (toTorus2 (vec2Mk (Real.pi / 2) (Real.pi / 2))) = n₀⁻¹ * 2 := by
    rw [show fluidStressTensor (fun _ ↦ n₀) vField unitMaxwellian = _ from
        funext (fluidStressTensor_def _ _ _),
      torusDoubleDiv_add
        (IsSmoothTorusMat.smul_fun (isSmoothTorus_const _) (hv_smooth.dyad hv_smooth))
        (IsSmoothTorusMat.smul_fun (isSmoothTorus_const _)
          isSchwartzPhase_unitMaxwellian.isSmoothTorusMat_velSecondMoment),
      torusDoubleDiv_const_smul,
      show (fun w ↦ n₀ • velSecondMoment unitMaxwellian w) =
        fun _ ↦ n₀ • velSecondMoment unitMaxwellian 0 from by
        ext w i j; simp [velSecondMoment_apply, unitMaxwellian_def, localMaxwellian_apply],
      torusDoubleDiv_const, add_zero]
    congr 1
    have htd : torusTensorDiv (fun w ↦ dyad (vField w) (vField w)) = fun w ↦
        vec2Mk (cosCoord 0 w * torusPartial 1 (cosCoord 1) w)
          (cosCoord 1 w * torusPartial 0 (cosCoord 0) w) := by
      ext w j; obtain ⟨q, rfl⟩ := toTorus2_surjective w; fin_cases j
      · simp only [torusTensorDiv_apply, dyad_apply, Fin.zero_eta, vField, vec2Mk_zero_apply,
          vec2Mk_one_apply, torusPartial_mul (isSmoothTorus_cosCoord 1) (isSmoothTorus_cosCoord 1),
          torusPartial_mul (isSmoothTorus_cosCoord 0) (isSmoothTorus_cosCoord 1),
          torusPartial_cosCoord]; simp
      · simp only [torusTensorDiv_apply, dyad_apply, Fin.mk_one, vField, vec2Mk_zero_apply,
          vec2Mk_one_apply, torusPartial_mul (isSmoothTorus_cosCoord 1) (isSmoothTorus_cosCoord 0),
          torusPartial_mul (isSmoothTorus_cosCoord 0) (isSmoothTorus_cosCoord 0),
          torusPartial_cosCoord]; simp
    rw [torusDoubleDiv_def, htd, torusDiv_def]
    simp only [vec2Mk_zero_apply, vec2Mk_one_apply]
    rw [torusPartial_mul (isSmoothTorus_cosCoord 0) ((isSmoothTorus_cosCoord 1).torusPartial 1),
      torusPartial_mul (isSmoothTorus_cosCoord 1) ((isSmoothTorus_cosCoord 0).torusPartial 0),
      cosCoord_toTorus2, cosCoord_toTorus2, torusPartial_cosCoord, torusPartial_cosCoord]
    simp [Real.cos_pi_div_two, Real.sin_pi_div_two]; norm_num
  have hBscale :
      torusDiv (fun w ↦ (1 : ℝ) • rotJ (n₀⁻¹ • vField w))
          (toTorus2 (vec2Mk (Real.pi / 2) (Real.pi / 2))) =
        n₀⁻¹ * torusDiv (fun w ↦ (1 : ℝ) • rotJ (vField w))
          (toTorus2 (vec2Mk (Real.pi / 2) (Real.pi / 2))) := by
    rw [show (fun w ↦ (1 : ℝ) • rotJ (n₀⁻¹ • vField w)) =
        fun w ↦ n₀⁻¹ • ((1 : ℝ) • rotJ (vField w)) from by ext w i; simp [map_smul],
      torusDiv_const_smul]
  rw [slowManifoldDensity1Literal_def]
  dsimp only
  rw [hBscale, hstress_dd]
  intro heq
  have hmul : ε * (n₀⁻¹ * 2) = ε * 2 := by
    calc ε * (n₀⁻¹ * 2)
        = ε * n₀ * (n₀⁻¹ * 2 - ε⁻¹ * (n₀⁻¹ * torusDiv (fun w ↦ (1 : ℝ) • rotJ (vField w))
            (toTorus2 (vec2Mk (Real.pi / 2) (Real.pi / 2))))) +
            torusDiv (fun w ↦ (1 : ℝ) • rotJ (vField w))
              (toTorus2 (vec2Mk (Real.pi / 2) (Real.pi / 2))) := heq
      _ = ε * (n₀ * n₀⁻¹) * 2 - (ε * ε⁻¹) * (n₀ * n₀⁻¹) *
            torusDiv (fun w ↦ (1 : ℝ) • rotJ (vField w))
              (toTorus2 (vec2Mk (Real.pi / 2) (Real.pi / 2))) +
            torusDiv (fun w ↦ (1 : ℝ) • rotJ (vField w))
              (toTorus2 (vec2Mk (Real.pi / 2) (Real.pi / 2))) := by ring
      _ = ε * 2 := by rw [mul_inv_cancel₀ hn₀_pos.ne', mul_inv_cancel₀ hε]; ring
  have hinv : n₀⁻¹ = 1 := by
    have h3 : (n₀⁻¹ - 1) * (ε * 2) = 0 := by linarith
    linarith [(mul_eq_zero.mp h3).resolve_right (mul_ne_zero hε two_ne_zero)]
  exact hn₀_ne1 (by simpa using congrArg Inv.inv hinv)


/-! ### 7. Magnetized Planar QNVP System (Definition 1) and Slow Manifold Reduction -/

/-- Residual of the QNVP density equation $\partial_t n_0 = 0$. -/
def qnContResidual (n₀ : ℝ → ℝ) (t : ℝ) : ℝ := deriv n₀ t

theorem qnContResidual_def (n₀ : ℝ → ℝ) (t : ℝ) : qnContResidual n₀ t = deriv n₀ t := by rfl

/-- Residual of the QNVP divergence-free momentum equation:
$\partial_t \bm{\pi} + \epsilon \Pi(\partial_{\bm{q}} \cdot (n_0^{-1}\bm{\pi}\bm{\pi} +
n_0 \langle\bm{\xi}\bm{\xi}\rangle)) - \Pi(B\mathbb{J}\bm{\pi}) = 0$. -/
def qnVorticityResidual (ε : ℝ) (B : Torus2 → ℝ) (n₀ : ℝ → ℝ) (vField : ℝ → Torus2 → Vec2)
    (ϱ : ℝ → PhaseFn) (t : ℝ) (z : Torus2) : Vec2 :=
  deriv (fun s ↦ vField s z) t +
    ε • lerayProj (torusTensorDiv (fluidStressTensor (fun _ ↦ n₀ t) (vField t) (ϱ t))) z -
    lerayProj (fun w ↦ B w • rotJ (vField t w)) z

theorem qnVorticityResidual_def (ε : ℝ) (B : Torus2 → ℝ) (n₀ : ℝ → ℝ) (vField : ℝ → Torus2 → Vec2)
    (ϱ : ℝ → PhaseFn) (t : ℝ) (z : Torus2) :
    qnVorticityResidual ε B n₀ vField ϱ t z = deriv (fun s ↦ vField s z) t +
      ε • lerayProj (torusTensorDiv (fluidStressTensor (fun _ ↦ n₀ t) (vField t) (ϱ t))) z -
      lerayProj (fun w ↦ B w • rotJ (vField t w)) z := by rfl

/-- Spatial phase-space flux $\epsilon [n_0^{-1}\bm{\pi} + \bm{\xi} - \langle\bm{\xi}\rangle]
\varrho$ in the QNVP kinetic equation. -/
def qnKineticSpatialFlux (ε n₀ : ℝ) (vField : Torus2 → Vec2) (ϱ : PhaseFn) (z : Torus2)
    (ξ : Vec2) : Vec2 :=
  (ε * ϱ z ξ) • (n₀⁻¹ • vField z + ξ - velMeanVec ϱ z)

theorem qnKineticSpatialFlux_def (ε n₀ : ℝ) (vField : Torus2 → Vec2) (ϱ : PhaseFn) (z : Torus2)
    (ξ : Vec2) : qnKineticSpatialFlux ε n₀ vField ϱ z ξ =
      (ε * ϱ z ξ) • (n₀⁻¹ • vField z + ξ - velMeanVec ϱ z) := by rfl

/-- Velocity-space flux in the QNVP kinetic equation:
$[\epsilon \partial_{\bm{q}}\cdot\langle\bm{\xi}\bm{\xi}\rangle -
\epsilon \bm{\xi}\cdot\partial_{\bm{q}}(n_0^{-1}\bm{\pi}) + B\mathbb{J}\bm{\xi} +
\epsilon (\partial_{\bm{q}}\langle\bm{\xi}\rangle)\cdot\bm{\xi} -
(B - \epsilon\Omega)\mathbb{J}\langle\bm{\xi}\rangle]\,\varrho$. -/
def qnKineticVelFlux (ε : ℝ) (B : Torus2 → ℝ) (n₀ : ℝ) (vField : Torus2 → Vec2) (ϱ : PhaseFn)
    (z : Torus2) (ξ : Vec2) : Vec2 :=
  ϱ z ξ • (ε • torusTensorDiv (velSecondMoment ϱ) z -
    ε • vecAdvect (fun _ ↦ ξ) (fun w ↦ n₀⁻¹ • vField w) z + B z • rotJ ξ +
    ε • torusGrad (fun w ↦ ⟪ξ, velMeanVec ϱ w⟫_ℝ) z -
    (B z - ε * fluidVorticity (fun _ ↦ n₀) vField z) • rotJ (velMeanVec ϱ z))

theorem qnKineticVelFlux_def (ε : ℝ) (B : Torus2 → ℝ) (n₀ : ℝ) (vField : Torus2 → Vec2)
    (ϱ : PhaseFn) (z : Torus2) (ξ : Vec2) :
    qnKineticVelFlux ε B n₀ vField ϱ z ξ = ϱ z ξ •
      (ε • torusTensorDiv (velSecondMoment ϱ) z -
        ε • vecAdvect (fun _ ↦ ξ) (fun w ↦ n₀⁻¹ • vField w) z + B z • rotJ ξ +
        ε • torusGrad (fun w ↦ ⟪ξ, velMeanVec ϱ w⟫_ℝ) z -
        (B z - ε * fluidVorticity (fun _ ↦ n₀) vField z) • rotJ (velMeanVec ϱ z)) := by rfl

/-- Residual of the QNVP kinetic equation for $\varrho$. -/
def qnKineticResidual (ε : ℝ) (B : Torus2 → ℝ) (n₀ : ℝ → ℝ) (vField : ℝ → Torus2 → Vec2)
    (ϱ : ℝ → PhaseFn) (t : ℝ) (z : Torus2) (ξ : Vec2) : ℝ :=
  deriv (fun s ↦ ϱ s z ξ) t +
    phaseSpatialDiv (qnKineticSpatialFlux ε (n₀ t) (vField t) (ϱ t)) z ξ +
    velDiv (qnKineticVelFlux ε B (n₀ t) (vField t) (ϱ t)) z ξ

theorem qnKineticResidual_def (ε : ℝ) (B : Torus2 → ℝ) (n₀ : ℝ → ℝ) (vField : ℝ → Torus2 → Vec2)
    (ϱ : ℝ → PhaseFn) (t : ℝ) (z : Torus2) (ξ : Vec2) :
    qnKineticResidual ε B n₀ vField ϱ t z ξ = deriv (fun s ↦ ϱ s z ξ) t +
      phaseSpatialDiv (qnKineticSpatialFlux ε (n₀ t) (vField t) (ϱ t)) z ξ +
      velDiv (qnKineticVelFlux ε B (n₀ t) (vField t) (ϱ t)) z ξ := by rfl

/-- Magnetized planar quasineutral Vlasov-Poisson (QNVP) system: spatially constant density
$n_0(t)$, divergence-free momentum density $\bm{\pi}(t, \bm{q})$, and conditional phase-space
probability density $\varrho(t, \bm{q}, \bm{\xi})$ satisfying the continuity, vorticity, and
kinetic equations. -/
def IsQNVPSolution (ε : ℝ) (B : Torus2 → ℝ) (n₀ : ℝ → ℝ) (vField : ℝ → Torus2 → Vec2)
    (ϱ : ℝ → PhaseFn) : Prop :=
  (∀ t, qnContResidual n₀ t = 0) ∧ (∀ t z, torusDiv (vField t) z = 0) ∧
    (∀ t z, qnVorticityResidual ε B n₀ vField ϱ t z = 0) ∧
    (∀ t z ξ, qnKineticResidual ε B n₀ vField ϱ t z ξ = 0)

theorem isQNVPSolution_iff (ε : ℝ) (B : Torus2 → ℝ) (n₀ : ℝ → ℝ) (vField : ℝ → Torus2 → Vec2)
    (ϱ : ℝ → PhaseFn) :
    IsQNVPSolution ε B n₀ vField ϱ ↔
      (∀ t, qnContResidual n₀ t = 0) ∧ (∀ t z, torusDiv (vField t) z = 0) ∧
        (∀ t z, qnVorticityResidual ε B n₀ vField ϱ t z = 0) ∧
        (∀ t z ξ, qnKineticResidual ε B n₀ vField ϱ t z ξ = 0) := by rfl

/-- Evaluating the fast-slow system (`fsMeanDensityRes`, `fsVorticityRes`, `reformVPKineticRes`)
on the $\delta = 0$ slow manifold ($\widetilde{n} = 0$, $\Phi = 0$, spatially constant
$n(t, \bm{q}) = n_0(t) \neq 0$, divergence-free $\bm{\pi}$) yields a solution of the magnetized
planar QNVP system (`IsQNVPSolution`). -/
theorem isQNVPSolution_of_fastSlow_on_slowManifold {ε δ : ℝ} {B : Torus2 → ℝ} {n₀ : ℝ → ℝ}
    {vField : ℝ → Torus2 → Vec2} {ϱ : ℝ → PhaseFn}
    (hn₀_ne : ∀ t, n₀ t ≠ 0) (hn₀_diff : Differentiable ℝ n₀)
    (hϱ_diff : ∀ z ξ, Differentiable ℝ (fun s ↦ ϱ s z ξ))
    (hdiv : ∀ t z, torusDiv (vField t) z = 0) (hmean : ∀ t, fsMeanDensityRes n₀ t = 0)
    (hvort : ∀ t z, fsVorticityRes ε δ B n₀ 0 0 vField ϱ t z = 0)
    (hkin : ∀ t z ξ, reformVPKineticRes ε B (fun s _ ↦ n₀ s) vField ϱ t z ξ = 0) :
    IsQNVPSolution ε B n₀ vField ϱ := by
  refine ⟨hmean, hdiv, fun t z ↦ ?_, fun t z ξ ↦ ?_⟩
  · have hv := hvort t z; rw [fsVorticityRes_def] at hv
    have h0leray : lerayProj (fun _ : Torus2 ↦ (0 : Vec2)) z = 0 :=
      lerayProj_eq_self_of_divFree (fun _ ↦ by simp) z
    have hfun1 : (fun w ↦ torusGrad ((0 : ℝ → Torus2 → ℝ) t) w + vField t w) = vField t := by
      ext w i
      change (torusGrad (fun _ ↦ (0 : ℝ)) w + vField t w) i = _
      simp [torusGrad_const]
    have hfun2 : (fun w ↦ B w • rotJ (torusGrad ((0 : ℝ → Torus2 → ℝ) t) w + vField t w)) =
        fun w ↦ B w • rotJ (vField t w) := funext fun w ↦ by
      rw [congr_fun hfun1 w]
    have hfun3 :
        (fun w ↦ (0 : ℝ → Torus2 → ℝ) t w •
          torusGrad (invLaplacian ((0 : ℝ → Torus2 → ℝ) t)) w) =
        fun _ : Torus2 ↦ (0 : Vec2) := by ext w i; simp
    have hfun4 : (fun w ↦ n₀ t + δ * (0 : ℝ → Torus2 → ℝ) t w) = fun _ ↦ n₀ t := by
      ext w; change n₀ t + δ * 0 = n₀ t; ring
    rw [hfun1, hfun2, hfun3, hfun4, h0leray, smul_zero, sub_zero] at hv
    simpa [qnVorticityResidual_def] using hv
  · have hk := hkin t z ξ; rw [reformVPKineticRes_def] at hk
    have hdt : deriv (fun s ↦ n₀ s * ϱ s z ξ) t = n₀ t * deriv (fun s ↦ ϱ s z ξ) t := by
      rw [((hn₀_diff t).hasDerivAt.fun_mul (hϱ_diff z ξ t).hasDerivAt).deriv,
        show deriv n₀ t = 0 from hmean t, zero_mul, zero_add]
    have hsp : phaseSpatialDiv (reformVPKineticSpatialFlux ε (fun _ ↦ n₀ t) (vField t) (ϱ t)) z ξ =
        n₀ t * phaseSpatialDiv (qnKineticSpatialFlux ε (n₀ t) (vField t) (ϱ t)) z ξ := by
      rw [phaseSpatialDiv_def, phaseSpatialDiv_def,
        show (fun w ↦ reformVPKineticSpatialFlux ε (fun _ ↦ n₀ t) (vField t) (ϱ t) w ξ) =
            fun w ↦ n₀ t • qnKineticSpatialFlux ε (n₀ t) (vField t) (ϱ t) w ξ from by
          ext w i
          simp only [reformVPKineticSpatialFlux_def, qnKineticSpatialFlux_def, PiLp.smul_apply,
            smul_eq_mul]; ring,
        torusDiv_const_smul]
    have hvl : velDiv (reformVPKineticVelFlux ε B (fun _ ↦ n₀ t) (vField t) (ϱ t)) z ξ =
        n₀ t * velDiv (qnKineticVelFlux ε B (n₀ t) (vField t) (ϱ t)) z ξ := by
      have hfun : ∀ w v, reformVPKineticVelFlux ε B (fun _ ↦ n₀ t) (vField t) (ϱ t) w v =
          n₀ t • qnKineticVelFlux ε B (n₀ t) (vField t) (ϱ t) w v := fun w v ↦ by
        simp only [reformVPKineticVelFlux_def, qnKineticVelFlux_def, torusTensorDiv_const_smul,
          smul_smul, mul_assoc, inv_mul_cancel₀ (hn₀_ne t), mul_one]
      simp only [velDiv_def, hfun, PiLp.smul_apply, smul_eq_mul,
        velPartial_spatial_mul (u := fun _ ↦ n₀ t)]; ring
    rw [hdt, hsp, hvl, ← mul_add, ← mul_add] at hk
    exact (mul_eq_zero.mp hk).resolve_left (hn₀_ne t)

/-- Non-vacuity of `IsQNVPSolution`: for any $\epsilon \in \mathbb{R}$ and magnetic field $B$,
the static homogeneous equilibrium $(n_0, \bm{\pi}, \varrho) = (1, \bm{0}, M_{1,\bm{0},1})$
solves the magnetized planar QNVP system. -/
theorem isQNVPSolution_unitMaxwellian_equilibrium (ε : ℝ) (B : Torus2 → ℝ) :
    IsQNVPSolution ε B (fun _ ↦ 1) (fun _ _ ↦ 0) (fun _ ↦ unitMaxwellian) := by
  refine ⟨fun _ ↦ by simp [qnContResidual_def], fun _ _ ↦ by simp, fun t z ↦ ?_, fun t z ξ ↦ ?_⟩
  · have hstress : fluidStressTensor (fun _ ↦ 1) (fun _ ↦ 0) unitMaxwellian =
        fun _ ↦ velSecondMoment unitMaxwellian 0 := by
      ext w i j
      simp [fluidStressTensor_apply, velSecondMoment_apply, unitMaxwellian_def,
        localMaxwellian_apply]
    have h0leray : lerayProj (fun _ : Torus2 ↦ (0 : Vec2)) z = 0 :=
      lerayProj_eq_self_of_divFree (fun _ ↦ by simp) z
    have htd0 : torusTensorDiv (fluidStressTensor (fun _ ↦ 1) (fun _ ↦ 0) unitMaxwellian) =
        fun _ ↦ 0 := by rw [hstress]; ext w i; simp
    simp [qnVorticityResidual_def, htd0, h0leray]
  · have hsp : phaseSpatialDiv (qnKineticSpatialFlux ε 1 (fun _ ↦ 0) unitMaxwellian) z ξ = 0 := by
      rw [phaseSpatialDiv_def,
        show (fun w ↦ qnKineticSpatialFlux ε 1 (fun _ ↦ 0) unitMaxwellian w ξ) =
            fun _ ↦ (ε * unitMaxwellian 0 ξ) • ξ from by
          ext w i; rw [qnKineticSpatialFlux_def, velMeanVec_unitMaxwellian]
          simp [unitMaxwellian_def, localMaxwellian_apply],
        torusDiv_const]; rfl
    have htd : ∀ w, torusTensorDiv (velSecondMoment unitMaxwellian) w = 0 := fun w ↦ by
      rw [show velSecondMoment unitMaxwellian = fun _ ↦ velSecondMoment unitMaxwellian 0 from by
          ext y i j; simp [velSecondMoment_apply, unitMaxwellian_def, localMaxwellian_apply],
        torusTensorDiv_const]
    have hflux : qnKineticVelFlux ε B 1 (fun _ ↦ 0) unitMaxwellian =
        fun w v ↦ (B w * unitMaxwellian w v) • rotJ v := by
      ext w v i
      have hadv : vecAdvect (fun _ ↦ v) (fun _ ↦ (0 : Vec2)) w = 0 := by
        ext j; simp [vecAdvect_apply]
      rw [qnKineticVelFlux_def, htd w]
      simp only [velMeanVec_unitMaxwellian, smul_zero, hadv, sub_zero, zero_add,
        inner_zero_right, torusGrad_const, Pi.zero_apply, add_zero, map_zero,
        PiLp.smul_apply, smul_eq_mul]; ring
    have hrot_sm : ∀ i : Fin 2, IsSmoothPhase (fun _ (v : Vec2) ↦ rotJ v i) := fun i ↦ by
      fin_cases i
      · simpa [rotJ_apply_zero] using (isPolyGrowthPhase_velCoord 1).isSmoothPhase.neg
      · simpa [rotJ_apply_one] using (isPolyGrowthPhase_velCoord 0).isSmoothPhase
    have hdiv_rot : velDiv (fun _ v ↦ rotJ v) z ξ = 0 := by
      simp only [velDiv_def, rotJ_apply_zero, rotJ_apply_one, velPartial_def,
        show (fun t : ℝ ↦ -(ξ + t • (EuclideanSpace.single 0 (1 : ℝ) : Vec2)) 1) =
          fun _ ↦ -ξ 1 from funext fun _ ↦ by simp,
        show (fun t : ℝ ↦ (ξ + t • (EuclideanSpace.single 1 (1 : ℝ) : Vec2)) 0) =
          fun _ ↦ ξ 0 from funext fun _ ↦ by simp,
        deriv_const, add_zero]
    have hgrad_max : velGrad unitMaxwellian z ξ = (-unitMaxwellian z ξ) • ξ := by
      ext i; rw [velGrad_apply, velPartial_def, PiLp.smul_apply, smul_eq_mul]
      have hcurve : (fun t : ℝ ↦ unitMaxwellian z (ξ + t • EuclideanSpace.single i 1)) =
          fun t : ℝ ↦ (2 * Real.pi)⁻¹ * Real.exp (-(‖ξ‖ ^ 2 + 2 * ξ i * t + t * t) / 2) := by
        ext t
        rw [unitMaxwellian_def, localMaxwellian_apply, Pi.zero_apply, sub_zero, one_mul, mul_one,
          norm_sq_vec2_eq, norm_sq_vec2_eq]
        congr 2
        fin_cases i <;> simp <;> ring
      have hpoly : HasDerivAt (fun t : ℝ ↦ -(‖ξ‖ ^ 2 + 2 * ξ i * t + t * t) / 2) (-ξ i) 0 := by
        have h1 : HasDerivAt (fun t : ℝ ↦ 2 * ξ i * t) (2 * ξ i) 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * ξ i)
        have h2 : HasDerivAt (fun t : ℝ ↦ t * t) (0 : ℝ) 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).fun_mul (hasDerivAt_id (0 : ℝ))
        have hp := ((h1.const_add (‖ξ‖ ^ 2)).fun_add h2).fun_neg.div_const 2
        rwa [show -(2 * ξ i + 0) / 2 = -ξ i by ring] at hp
      rw [hcurve, (hpoly.exp.const_mul (2 * Real.pi)⁻¹).deriv, unitMaxwellian_def,
        localMaxwellian_apply, Pi.zero_apply, sub_zero, one_mul, mul_one]
      have hexp : -(‖ξ‖ ^ 2 + 2 * ξ i * 0 + 0 * 0) / 2 = -‖ξ‖ ^ 2 / 2 := by ring
      rw [hexp]; ring_nf
    have hvel0 : velDiv (fun w v ↦ (B w * unitMaxwellian w v) • rotJ v) z ξ = 0 := by
      have hfactor : velDiv (fun w v ↦ (B w * unitMaxwellian w v) • rotJ v) z ξ =
          B z * velDiv (fun w v ↦ unitMaxwellian w v • rotJ v) z ξ := by
        simp only [velDiv_def, PiLp.smul_apply, smul_eq_mul, mul_assoc,
          velPartial_spatial_mul (u := B)]; ring
      rw [hfactor, velDiv_smul isSchwartzPhase_unitMaxwellian.isSmoothPhase hrot_sm z ξ,
        hgrad_max, hdiv_rot, inner_smul_left, inner_rotJ_self]; ring
    rw [qnKineticResidual_def, deriv_const, zero_add, hsp, zero_add, hflux, hvel0]

end Papers.arxiv_2506_21415



