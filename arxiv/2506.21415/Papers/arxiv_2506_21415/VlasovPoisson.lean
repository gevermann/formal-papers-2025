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

public import Papers.arxiv_2506_21415.TorusElliptic
public import Papers.arxiv_2506_21415.PhaseMoments

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Vlasov-Poisson Scaling, Single-Particle Bracket, and Hamiltonian Formulation

This module formalizes Section II (`manuscript.tex:136-183`) of `arXiv:2506.21415v2`:

1. **MKS-to-dimensionless Vlasov-Poisson scaling** (`manuscript.tex:136-168`): dimensionless
   parameters $(\epsilon, \Lambda, \delta^2)$, the dimensionless Vlasov-Poisson system on
   $\mathbb{T}^2 \times \mathbb{R}^2$, uniqueness of the zero-mean electrostatic potential, and
   equivalence with the physical MKS Vlasov-Poisson equations on $(2\pi L_0)$-periodic lifts.
2. **Single-particle bracket and Vlasov-Poisson bracket** (`manuscript.tex:170-183`): the
   magnetized planar single-particle bracket $\{h, k\}_0$, closure, Leibniz rule, full Jacobi
   identity, Liouville integration by parts, Vlasov-Poisson functional derivatives and
   Hamiltonian $\mathcal{H}_{\mathrm{VP}}$, the Morrison-Marsden-Weinstein bracket
   $\{\cdot, \cdot\}_{\mathrm{VP}}$, and equivalence of Hamilton's equations with the
   Vlasov-Poisson PDE.

## Main declarations

* `Papers.«arxiv-2506.21415».vpGyroRatio`, `Papers.«arxiv-2506.21415».vpEnergyRatio`,
  `Papers.«arxiv-2506.21415».vpDebyeRatioSq`, `Papers.«arxiv-2506.21415».vpVlasovResidual`,
  `Papers.«arxiv-2506.21415».IsVPSolution`: dimensionless Vlasov-Poisson parameters and PDE
  system (`VP_vlasov`, `VP_poisson`).
* `Papers.«arxiv-2506.21415».singleParticleBracket`,
  `Papers.«arxiv-2506.21415».singleParticleBracket_jacobi`,
  `Papers.«arxiv-2506.21415».HasVPFuncDeriv`, `Papers.«arxiv-2506.21415».vpFuncDeriv`,
  `Papers.«arxiv-2506.21415».vpHamiltonian`, `Papers.«arxiv-2506.21415».vpBracketCovec`,
  `Papers.«arxiv-2506.21415».vpBracket`: single-particle Poisson bracket, Vlasov-Poisson
  Hamiltonian (`VP_hamiltonian`), and Vlasov-Poisson bracket.

## Source correspondence

* `manuscript.tex:136-168` (`VP_vlasov`, `VP_poisson`): MKS and dimensionless Vlasov-Poisson
  equations and dimensionless parameters $(\epsilon, \Lambda, \delta^2)$.
* `manuscript.tex:170-183` (`VP_hamiltonian`): Vlasov-Poisson Hamiltonian, single-particle
  bracket $\{\cdot, \cdot\}_0$, and Vlasov-Poisson bracket $\{\cdot, \cdot\}_{\mathrm{VP}}$.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_21415

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace

/-! ### 1. MKS-to-Dimensionless Vlasov-Poisson System -/

/-- Dimensionless gyroradius-to-scale-length ratio $\epsilon = m_e v_0 / (e B_0 L_0)$. -/
def vpGyroRatio (m_e v₀ e_charge B₀ L₀ : ℝ) : ℝ :=
  m_e * v₀ / (e_charge * B₀ * L₀)

theorem vpGyroRatio_def (m_e v₀ e_charge B₀ L₀ : ℝ) :
    vpGyroRatio m_e v₀ e_charge B₀ L₀ = m_e * v₀ / (e_charge * B₀ * L₀) := by rfl

/-- Dimensionless electrostatic-to-kinetic energy ratio $\Lambda = e \varphi_0 / (m_e v_0^2)$. -/
def vpEnergyRatio (e_charge φ₀ m_e v₀ : ℝ) : ℝ :=
  e_charge * φ₀ / (m_e * v₀ ^ 2)

theorem vpEnergyRatio_def (e_charge φ₀ m_e v₀ : ℝ) :
    vpEnergyRatio e_charge φ₀ m_e v₀ = e_charge * φ₀ / (m_e * v₀ ^ 2) := by rfl

/-- Squared dimensionless Debye-to-scale-length ratio
$\delta^2 = \epsilon_0 m_e v_0^2 / (e^2 n_0 L_0^2)$. -/
def vpDebyeRatioSq (ε₀ m_e v₀ e_charge n_scale L₀ : ℝ) : ℝ :=
  ε₀ * m_e * v₀ ^ 2 / (e_charge ^ 2 * n_scale * L₀ ^ 2)

theorem vpDebyeRatioSq_def (ε₀ m_e v₀ e_charge n_scale L₀ : ℝ) :
    vpDebyeRatioSq ε₀ m_e v₀ e_charge n_scale L₀ =
      ε₀ * m_e * v₀ ^ 2 / (e_charge ^ 2 * n_scale * L₀ ^ 2) := by rfl

/-- Pointwise residual of the dimensionless magnetized planar Vlasov equation
$\partial_t f + \epsilon \bm{v} \cdot \partial_{\bm{q}} f +
(\epsilon \Lambda \partial_{\bm{q}}\varphi + B \mathbb{J}\bm{v}) \cdot \partial_{\bm{v}} f$. -/
def vpVlasovResidual (ε Λ : ℝ) (B : Torus2 → ℝ) (f : ℝ → PhaseFn) (φ : ℝ → Torus2 → ℝ)
    (t : ℝ) (z : Torus2) (v : Vec2) : ℝ :=
  deriv (fun s ↦ f s z v) t + ε * ⟪v, phaseSpatialGrad (f t) z v⟫_ℝ +
    ⟪(ε * Λ) • torusGrad (φ t) z + B z • rotJ v, velGrad (f t) z v⟫_ℝ

theorem vpVlasovResidual_def (ε Λ : ℝ) (B : Torus2 → ℝ) (f : ℝ → PhaseFn)
    (φ : ℝ → Torus2 → ℝ) (t : ℝ) (z : Torus2) (v : Vec2) :
    vpVlasovResidual ε Λ B f φ t z v =
      deriv (fun s ↦ f s z v) t + ε * ⟪v, phaseSpatialGrad (f t) z v⟫_ℝ +
        ⟪(ε * Λ) • torusGrad (φ t) z + B z • rotJ v, velGrad (f t) z v⟫_ℝ := by rfl

/-- Smooth, zero-mean-potential solution predicate for the dimensionless Vlasov-Poisson system
(`VP_vlasov`, `VP_poisson`) on $\mathbb{T}^2 \times \mathbb{R}^2$. -/
def IsVPSolution (ε Λ δ : ℝ) (B : Torus2 → ℝ) (f : ℝ → PhaseFn)
    (φ : ℝ → Torus2 → ℝ) : Prop :=
  (∀ t, IsSchwartzPhase (f t)) ∧
    (∀ t, IsSmoothTorus (φ t)) ∧
    (∀ t z v, DifferentiableAt ℝ (fun s ↦ f s z v) t) ∧
    (∀ t, ∫ z, φ t z ∂torusMeasure = 0) ∧
    (∀ t z v, vpVlasovResidual ε Λ B f φ t z v = 0) ∧
    (∀ t z, δ ^ 2 * Λ * torusLaplacian (φ t) z =
      velDensity (f t) z - ((2 * Real.pi) ^ 2)⁻¹ * ∫ w, velDensity (f t) w ∂torusMeasure)

theorem isVPSolution_def (ε Λ δ : ℝ) (B : Torus2 → ℝ) (f : ℝ → PhaseFn)
    (φ : ℝ → Torus2 → ℝ) :
    IsVPSolution ε Λ δ B f φ =
      ((∀ t, IsSchwartzPhase (f t)) ∧
        (∀ t, IsSmoothTorus (φ t)) ∧
        (∀ t z v, DifferentiableAt ℝ (fun s ↦ f s z v) t) ∧
        (∀ t, ∫ z, φ t z ∂torusMeasure = 0) ∧
        (∀ t z v, vpVlasovResidual ε Λ B f φ t z v = 0) ∧
        (∀ t z, δ ^ 2 * Λ * torusLaplacian (φ t) z =
          velDensity (f t) z -
            ((2 * Real.pi) ^ 2)⁻¹ * ∫ w, velDensity (f t) w ∂torusMeasure)) := by rfl

theorem isVPSolution_iff (ε Λ δ : ℝ) (B : Torus2 → ℝ) (f : ℝ → PhaseFn)
    (φ : ℝ → Torus2 → ℝ) :
    IsVPSolution ε Λ δ B f φ ↔
      (∀ t, IsSchwartzPhase (f t)) ∧
        (∀ t, IsSmoothTorus (φ t)) ∧
        (∀ t z v, DifferentiableAt ℝ (fun s ↦ f s z v) t) ∧
        (∀ t, ∫ z, φ t z ∂torusMeasure = 0) ∧
        (∀ t z v, vpVlasovResidual ε Λ B f φ t z v = 0) ∧
        (∀ t z, δ ^ 2 * Λ * torusLaplacian (φ t) z =
          velDensity (f t) z -
            ((2 * Real.pi) ^ 2)⁻¹ * ∫ w, velDensity (f t) w ∂torusMeasure) := by rfl

/-- Uniqueness of the electrostatic potential in `IsVPSolution` when $\delta \neq 0$ and
$\Lambda \neq 0$. -/
theorem IsVPSolution.φ_eq_poissonPotential {ε Λ δ : ℝ} {B : Torus2 → ℝ}
    {f : ℝ → PhaseFn} {φ : ℝ → Torus2 → ℝ} (hsol : IsVPSolution ε Λ δ B f φ)
    (hδ : δ ≠ 0) (hΛ : Λ ≠ 0) (t : ℝ) (z : Torus2) :
    φ t z = poissonPotential δ Λ (velDensity (f t)) z :=
  eq_poissonPotential_of_vp_poisson hδ hΛ (hsol.2.1 t) (hsol.2.2.2.1 t)
    (hsol.2.2.2.2.2 t) z

/-- Reconstructing `IsVPSolution` from $f(t)$ solving `vpVlasovResidual = 0` with self-consistent
potential $\widehat{\varphi}(\int f\,d\bm{v})$. -/
theorem isVPSolution_of_vlasovResidual {ε Λ δ : ℝ} (hδ : δ ≠ 0) (hΛ : Λ ≠ 0)
    (B : Torus2 → ℝ) {f : ℝ → PhaseFn}
    (hf : ∀ t, IsSchwartzPhase (f t))
    (hdiff : ∀ t z v, DifferentiableAt ℝ (fun s ↦ f s z v) t)
    (hvlasov : ∀ t z v,
      vpVlasovResidual ε Λ B f (fun s ↦ poissonPotential δ Λ (velDensity (f s))) t z v = 0) :
    IsVPSolution ε Λ δ B f (fun s ↦ poissonPotential δ Λ (velDensity (f s))) :=
  ⟨hf, fun t ↦ (hf t).isSmoothTorus_velDensity.poissonPotential δ Λ, hdiff,
    fun t ↦ integral_poissonPotential_eq_zero δ Λ (hf t).isSmoothTorus_velDensity,
    hvlasov, fun t z ↦ poissonPotential_solves_vp_poisson hδ hΛ
      (hf t).isSmoothTorus_velDensity z⟩

/-- Physical MKS phase-space distribution lift $(t_{\mathrm{phys}}, \bm{q}_{\mathrm{phys}},
\bm{v}_{\mathrm{phys}}) \mapsto (n_0 / v_0^2)\,f(t_{\mathrm{phys}} / T_0,
\mathrm{toTorus2}(L_0^{-1}\bm{q}_{\mathrm{phys}}), v_0^{-1}\bm{v}_{\mathrm{phys}})$. -/
def physDistLift (v₀ L₀ T₀ n_scale : ℝ) (f : ℝ → PhaseFn) (t_phys : ℝ)
    (q_phys v_phys : Vec2) : ℝ :=
  (n_scale / v₀ ^ 2) * f (t_phys / T₀) (toTorus2 (L₀⁻¹ • q_phys)) (v₀⁻¹ • v_phys)

theorem physDistLift_def (v₀ L₀ T₀ n_scale : ℝ) (f : ℝ → PhaseFn) (t_phys : ℝ)
    (q_phys v_phys : Vec2) :
    physDistLift v₀ L₀ T₀ n_scale f t_phys q_phys v_phys =
      (n_scale / v₀ ^ 2) *
        f (t_phys / T₀) (toTorus2 (L₀⁻¹ • q_phys)) (v₀⁻¹ • v_phys) := by rfl

/-- Physical MKS electrostatic potential lift $(t_{\mathrm{phys}}, \bm{q}_{\mathrm{phys}}) \mapsto
\varphi_0\,\varphi(t_{\mathrm{phys}} / T_0, \mathrm{toTorus2}(L_0^{-1}\bm{q}_{\mathrm{phys}}))$. -/
def physPotLift (L₀ T₀ φ₀ : ℝ) (φ : ℝ → Torus2 → ℝ) (t_phys : ℝ) (q_phys : Vec2) : ℝ :=
  φ₀ * φ (t_phys / T₀) (toTorus2 (L₀⁻¹ • q_phys))

theorem physPotLift_def (L₀ T₀ φ₀ : ℝ) (φ : ℝ → Torus2 → ℝ) (t_phys : ℝ)
    (q_phys : Vec2) :
    physPotLift L₀ T₀ φ₀ φ t_phys q_phys =
      φ₀ * φ (t_phys / T₀) (toTorus2 (L₀⁻¹ • q_phys)) := by rfl

/-- Physical MKS magnetic field lift $\bm{q}_{\mathrm{phys}} \mapsto
B_0\,B(\mathrm{toTorus2}(L_0^{-1}\bm{q}_{\mathrm{phys}}))$. -/
def physMagLift (L₀ B₀ : ℝ) (B : Torus2 → ℝ) (q_phys : Vec2) : ℝ :=
  B₀ * B (toTorus2 (L₀⁻¹ • q_phys))

theorem physMagLift_def (L₀ B₀ : ℝ) (B : Torus2 → ℝ) (q_phys : Vec2) :
    physMagLift L₀ B₀ B q_phys = B₀ * B (toTorus2 (L₀⁻¹ • q_phys)) := by rfl

/-- Spatial $(2\pi L_0)$-periodicity of `physDistLift` in each planar coordinate direction. -/
theorem physDistLift_periodic {L₀ : ℝ} (hL₀ : L₀ ≠ 0) (v₀ T₀ n_scale : ℝ)
    (f : ℝ → PhaseFn) (t_phys : ℝ) (q_phys v_phys : Vec2) (i : Fin 2) :
    physDistLift v₀ L₀ T₀ n_scale f t_phys
        (q_phys + (2 * Real.pi * L₀) • EuclideanSpace.single i 1) v_phys =
      physDistLift v₀ L₀ T₀ n_scale f t_phys q_phys v_phys := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hscale : L₀⁻¹ * (2 * Real.pi * L₀) = 2 * Real.pi := by
    rw [mul_comm (2 * Real.pi) L₀, inv_mul_cancel_left₀ hL₀]
  have hper : toTorus2 (L₀⁻¹ • ((2 * Real.pi * L₀) • EuclideanSpace.single i (1 : ℝ))) = 0 := by
    ext j
    rw [smul_smul, hscale]
    fin_cases i <;> fin_cases j <;> simp [toTorus2_apply]
  simp only [physDistLift_def, smul_add, toTorus2_add, hper, add_zero]

/-- Coordinate partial derivative on Euclidean plane `Vec2`. -/
def euclidPartial (i : Fin 2) (u : Vec2 → ℝ) (x : Vec2) : ℝ :=
  deriv (fun s : ℝ ↦ u (x + s • EuclideanSpace.single i 1)) 0

theorem euclidPartial_def (i : Fin 2) (u : Vec2 → ℝ) (x : Vec2) :
    euclidPartial i u x =
      deriv (fun s : ℝ ↦ u (x + s • EuclideanSpace.single i 1)) 0 := by rfl

/-- Planar gradient on `Vec2`. -/
def euclidGrad (u : Vec2 → ℝ) (x : Vec2) : Vec2 :=
  vec2Mk (euclidPartial 0 u x) (euclidPartial 1 u x)

theorem euclidGrad_def (u : Vec2 → ℝ) (x : Vec2) :
    euclidGrad u x = vec2Mk (euclidPartial 0 u x) (euclidPartial 1 u x) := by rfl

/-- Planar Laplacian $\Delta = \partial_0^2 + \partial_1^2$ on `Vec2`. -/
def euclidLaplacian (u : Vec2 → ℝ) (x : Vec2) : ℝ :=
  euclidPartial 0 (euclidPartial 0 u) x + euclidPartial 1 (euclidPartial 1 u) x

theorem euclidLaplacian_def (u : Vec2 → ℝ) (x : Vec2) :
    euclidLaplacian u x =
      euclidPartial 0 (euclidPartial 0 u) x + euclidPartial 1 (euclidPartial 1 u) x := by rfl

/-- Pointwise residual of the physical MKS Vlasov equation (`manuscript.tex:138`). -/
def mksVlasovResidual (q_e m_e : ℝ) (B_phys : Vec2 → ℝ)
    (f_phys : ℝ → Vec2 → Vec2 → ℝ) (φ_phys : ℝ → Vec2 → ℝ)
    (t_phys : ℝ) (q_phys v_phys : Vec2) : ℝ :=
  deriv (fun s ↦ f_phys s q_phys v_phys) t_phys +
    ⟪v_phys, euclidGrad (fun y ↦ f_phys t_phys y v_phys) q_phys⟫_ℝ -
    q_e * m_e⁻¹ *
      ⟪euclidGrad (φ_phys t_phys) q_phys + B_phys q_phys • rotJ v_phys,
        euclidGrad (f_phys t_phys q_phys) v_phys⟫_ℝ

theorem mksVlasovResidual_def (q_e m_e : ℝ) (B_phys : Vec2 → ℝ)
    (f_phys : ℝ → Vec2 → Vec2 → ℝ) (φ_phys : ℝ → Vec2 → ℝ)
    (t_phys : ℝ) (q_phys v_phys : Vec2) :
    mksVlasovResidual q_e m_e B_phys f_phys φ_phys t_phys q_phys v_phys =
      deriv (fun s ↦ f_phys s q_phys v_phys) t_phys +
        ⟪v_phys, euclidGrad (fun y ↦ f_phys t_phys y v_phys) q_phys⟫_ℝ -
        q_e * m_e⁻¹ *
          ⟪euclidGrad (φ_phys t_phys) q_phys + B_phys q_phys • rotJ v_phys,
            euclidGrad (f_phys t_phys q_phys) v_phys⟫_ℝ := by rfl

/-- Uniform neutralizing background ion charge density (`manuscript.tex:143`)
$\rho_0 = -q_e ((2\pi)^2 L_0^2)^{-1} \int_Q \int_{\mathbb{R}^2} f_{\mathrm{phys}}\,
d\bm{v}_{\mathrm{phys}}\,d\bm{q}_{\mathrm{phys}}$. -/
def mksIonChargeDensity (q_e L₀ : ℝ) (f_box : Torus2 → Vec2 → ℝ) : ℝ :=
  -(q_e * (∫ z, (∫ v_phys, f_box z v_phys)
      ∂UnitAddTorus.periodicBoxMeasure 2 (2 * Real.pi * L₀)) /
    ((2 * Real.pi) ^ 2 * L₀ ^ 2))

theorem mksIonChargeDensity_def (q_e L₀ : ℝ) (f_box : Torus2 → Vec2 → ℝ) :
    mksIonChargeDensity q_e L₀ f_box =
      -(q_e * (∫ z, (∫ v_phys, f_box z v_phys)
          ∂UnitAddTorus.periodicBoxMeasure 2 (2 * Real.pi * L₀)) /
        ((2 * Real.pi) ^ 2 * L₀ ^ 2)) := by rfl

private lemma euclidPartial_torusLift_scale (L₀ c : ℝ) {u : Torus2 → ℝ}
    (hu : IsSmoothTorus u) (i : Fin 2) (q_phys : Vec2) :
    euclidPartial i (fun y ↦ c * u (toTorus2 (L₀⁻¹ • y))) q_phys =
      c * L₀⁻¹ * torusPartial i u (toTorus2 (L₀⁻¹ • q_phys)) := by
  rw [euclidPartial_def]
  have hlin : HasDerivAt (fun s : ℝ ↦ s * L₀⁻¹) L₀⁻¹ 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const L₀⁻¹
  have htor : HasDerivAt
      (fun r : ℝ ↦ u (toTorus2 (L₀⁻¹ • q_phys) + toTorus2 (r • EuclideanSpace.single i 1)))
      (torusPartial i u (toTorus2 (L₀⁻¹ • q_phys))) (0 * L₀⁻¹) := by
    simpa using hu.hasDerivAt i (toTorus2 (L₀⁻¹ • q_phys))
  have hcomp := (htor.scomp (0 : ℝ) hlin).const_mul c
  have hfun : (fun s : ℝ ↦ c * u (toTorus2 (L₀⁻¹ • (q_phys + s • EuclideanSpace.single i 1)))) =
      fun s : ℝ ↦ c * u (toTorus2 (L₀⁻¹ • q_phys) +
        toTorus2 ((s * L₀⁻¹) • EuclideanSpace.single i 1)) := by
    ext s; rw [smul_add, toTorus2_add, smul_smul, mul_comm L₀⁻¹ s]
  rw [hfun]
  simpa [mul_assoc, mul_comm L₀⁻¹] using hcomp.deriv

private lemma euclidGrad_torusLift_scale (L₀ c : ℝ) {u : Torus2 → ℝ}
    (hu : IsSmoothTorus u) (q_phys : Vec2) :
    euclidGrad (fun y ↦ c * u (toTorus2 (L₀⁻¹ • y))) q_phys =
      (c * L₀⁻¹) • torusGrad u (toTorus2 (L₀⁻¹ • q_phys)) := by
  ext i
  fin_cases i <;>
    simp [euclidGrad_def, euclidPartial_torusLift_scale L₀ c hu, torusGrad_apply]

private lemma euclidLaplacian_torusLift_scale {L₀ : ℝ} (hL₀ : L₀ ≠ 0) (c : ℝ)
    {u : Torus2 → ℝ} (hu : IsSmoothTorus u) (q_phys : Vec2) :
    euclidLaplacian (fun y ↦ c * u (toTorus2 (L₀⁻¹ • y))) q_phys =
      c * (L₀ ^ 2)⁻¹ * torusLaplacian u (toTorus2 (L₀⁻¹ • q_phys)) := by
  have h0 := funext (euclidPartial_torusLift_scale L₀ c hu 0)
  have h1 := funext (euclidPartial_torusLift_scale L₀ c hu 1)
  rw [euclidLaplacian_def, h0, h1,
    euclidPartial_torusLift_scale L₀ (c * L₀⁻¹) (hu.torusPartial 0) 0,
    euclidPartial_torusLift_scale L₀ (c * L₀⁻¹) (hu.torusPartial 1) 1,
    torusLaplacian_def]
  field_simp [hL₀]

private lemma euclidGrad_vel_scale (v₀ c : ℝ) {g : PhaseFn} (hg : IsSmoothPhase g)
    (z : Torus2) (v_phys : Vec2) :
    euclidGrad (fun w ↦ c * g z (v₀⁻¹ • w)) v_phys =
      (c * v₀⁻¹) • velGrad g z (v₀⁻¹ • v_phys) := by
  have hpart : ∀ i : Fin 2,
      euclidPartial i (fun w ↦ c * g z (v₀⁻¹ • w)) v_phys =
        c * v₀⁻¹ * velPartial i g z (v₀⁻¹ • v_phys) := fun i ↦ by
    rw [euclidPartial_def]
    have hlin : HasDerivAt (fun s : ℝ ↦ s * v₀⁻¹) v₀⁻¹ 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const v₀⁻¹
    have hvel : HasDerivAt
        (fun r : ℝ ↦ g z (v₀⁻¹ • v_phys + r • EuclideanSpace.single i 1))
        (velPartial i g z (v₀⁻¹ • v_phys)) (0 * v₀⁻¹) := by
      simpa using hg.hasDerivAt_velPartial i z (v₀⁻¹ • v_phys)
    have hcomp := (hvel.scomp (0 : ℝ) hlin).const_mul c
    have hfun : (fun s : ℝ ↦ c * g z (v₀⁻¹ • (v_phys + s • EuclideanSpace.single i 1))) =
        fun s : ℝ ↦ c * g z (v₀⁻¹ • v_phys + (s * v₀⁻¹) • EuclideanSpace.single i 1) := by
      ext s; rw [smul_add, smul_smul, mul_comm v₀⁻¹ s]
    rw [hfun]
    simpa [mul_assoc, mul_comm v₀⁻¹] using hcomp.deriv
  ext i
  fin_cases i <;> simp [euclidGrad_def, hpart, velGrad_apply]

/-- MKS-to-dimensionless Vlasov scaling identity (`manuscript.tex:138, 150-164`): with
$q_e = -e$ and cyclotron timescale $T_0 = m_e / (e B_0)$, the MKS Vlasov residual equals
$(n_0 / (v_0^2 T_0))$ times `vpVlasovResidual`. -/
theorem mksVlasovResidual_eq_scaled {m_e e_charge v₀ L₀ B₀ n_scale φ₀ : ℝ}
    (hm_e : m_e ≠ 0) (he : e_charge ≠ 0) (hv₀ : v₀ ≠ 0) (hL₀ : L₀ ≠ 0) (hB₀ : B₀ ≠ 0)
    (B : Torus2 → ℝ) {f : ℝ → PhaseFn} {φ : ℝ → Torus2 → ℝ}
    (hf : ∀ t, IsSmoothPhase (f t)) (hφ : ∀ t, IsSmoothTorus (φ t))
    (hdiff : ∀ t z v, DifferentiableAt ℝ (fun s ↦ f s z v) t)
    (t : ℝ) (q v : Vec2) :
    let T₀ := m_e / (e_charge * B₀)
    mksVlasovResidual (-e_charge) m_e (physMagLift L₀ B₀ B)
        (physDistLift v₀ L₀ T₀ n_scale f) (physPotLift L₀ T₀ φ₀ φ)
        (T₀ * t) (L₀ • q) (v₀ • v) =
      (n_scale / (v₀ ^ 2 * T₀)) *
        vpVlasovResidual (vpGyroRatio m_e v₀ e_charge B₀ L₀)
          (vpEnergyRatio e_charge φ₀ m_e v₀) B f φ t (toTorus2 q) v := by
  intro T₀
  have hT₀ : T₀ ≠ 0 := div_ne_zero hm_e (mul_ne_zero he hB₀)
  have ht : T₀ * t / T₀ = t := mul_div_cancel_left₀ t hT₀
  have hq : L₀⁻¹ • (L₀ • q) = q := inv_smul_smul₀ hL₀ q
  have hv : v₀⁻¹ • (v₀ • v) = v := inv_smul_smul₀ hv₀ v
  have htime : deriv (fun s ↦ physDistLift v₀ L₀ T₀ n_scale f s (L₀ • q) (v₀ • v)) (T₀ * t) =
      (n_scale / v₀ ^ 2) * T₀⁻¹ * deriv (fun τ ↦ f τ (toTorus2 q) v) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ s / T₀) T₀⁻¹ (T₀ * t) := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id (T₀ * t)).mul_const T₀⁻¹
    have hdf : HasDerivAt (fun τ ↦ f τ (toTorus2 q) v)
        (deriv (fun τ ↦ f τ (toTorus2 q) v) t) (T₀ * t / T₀) := by
      rw [ht]; exact (hdiff t (toTorus2 q) v).hasDerivAt
    have hcomp := (hdf.scomp (T₀ * t) hlin).const_mul (n_scale / v₀ ^ 2)
    have hfun : (fun s ↦ physDistLift v₀ L₀ T₀ n_scale f s (L₀ • q) (v₀ • v)) =
        fun s ↦ (n_scale / v₀ ^ 2) * f (s / T₀) (toTorus2 q) v := by
      ext s; simp [physDistLift_def, hq, hv]
    rw [hfun]
    simpa [mul_assoc, mul_comm T₀⁻¹] using hcomp.deriv
  have hqgrad : euclidGrad
      (fun y ↦ physDistLift v₀ L₀ T₀ n_scale f (T₀ * t) y (v₀ • v)) (L₀ • q) =
      ((n_scale / v₀ ^ 2) * L₀⁻¹) • phaseSpatialGrad (f t) (toTorus2 q) v := by
    have hfun : (fun y ↦ physDistLift v₀ L₀ T₀ n_scale f (T₀ * t) y (v₀ • v)) =
        fun y ↦ (n_scale / v₀ ^ 2) * f t (toTorus2 (L₀⁻¹ • y)) v := by
      ext y; simp [physDistLift_def, ht, hv]
    rw [hfun, euclidGrad_torusLift_scale L₀ (n_scale / v₀ ^ 2) ((hf t).smooth_spatial v),
      hq, phaseSpatialGrad_def]
  have hvgrad : euclidGrad (physDistLift v₀ L₀ T₀ n_scale f (T₀ * t) (L₀ • q)) (v₀ • v) =
      ((n_scale / v₀ ^ 2) * v₀⁻¹) • velGrad (f t) (toTorus2 q) v := by
    have hfun : physDistLift v₀ L₀ T₀ n_scale f (T₀ * t) (L₀ • q) =
        fun w ↦ (n_scale / v₀ ^ 2) * f t (toTorus2 q) (v₀⁻¹ • w) := by
      ext w; simp [physDistLift_def, ht, hq]
    rw [hfun, euclidGrad_vel_scale v₀ (n_scale / v₀ ^ 2) (hf t) (toTorus2 q) (v₀ • v), hv]
  have hφgrad : euclidGrad (physPotLift L₀ T₀ φ₀ φ (T₀ * t)) (L₀ • q) =
      (φ₀ * L₀⁻¹) • torusGrad (φ t) (toTorus2 q) := by
    have hfun : physPotLift L₀ T₀ φ₀ φ (T₀ * t) =
        fun y ↦ φ₀ * φ t (toTorus2 (L₀⁻¹ • y)) := by
      ext y; simp [physPotLift_def, ht]
    rw [hfun, euclidGrad_torusLift_scale L₀ φ₀ (hφ t) (L₀ • q), hq]
  rw [mksVlasovResidual_def, htime, hqgrad, hvgrad, hφgrad, physMagLift_def, hq,
    vpVlasovResidual_def, vpGyroRatio_def, vpEnergyRatio_def]
  simp only [map_smul, inner_add_left, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  dsimp only [T₀]
  field_simp [hm_e, he, hv₀, hL₀, hB₀]
  ring

/-- MKS-to-dimensionless Poisson scaling identity (`manuscript.tex:139, 143, 159, 163`). -/
theorem mksPoisson_eq_scaled {ε₀ m_e e_charge v₀ L₀ B₀ n_scale φ₀ : ℝ}
    (hm_e : m_e ≠ 0) (he : e_charge ≠ 0) (hv₀ : 0 < v₀) (hL₀ : 0 < L₀)
    (hB₀ : B₀ ≠ 0) (hn_scale : n_scale ≠ 0)
    {f : ℝ → PhaseFn} {φ : ℝ → Torus2 → ℝ} (hφ : ∀ t, IsSmoothTorus (φ t))
    (t : ℝ) (q : Vec2) :
    let T₀ := m_e / (e_charge * B₀)
    let f_box : Torus2 → Vec2 → ℝ := fun z v_phys ↦
      (n_scale / v₀ ^ 2) * f t z (v₀⁻¹ • v_phys)
    (-ε₀ * euclidLaplacian (physPotLift L₀ T₀ φ₀ φ (T₀ * t)) (L₀ • q)) -
        ((-e_charge) * (∫ v_phys,
            physDistLift v₀ L₀ T₀ n_scale f (T₀ * t) (L₀ • q) v_phys) +
          mksIonChargeDensity (-e_charge) L₀ f_box) =
      (e_charge * n_scale) *
        (-vpDebyeRatioSq ε₀ m_e v₀ e_charge n_scale L₀ *
            vpEnergyRatio e_charge φ₀ m_e v₀ *
            torusLaplacian (φ t) (toTorus2 q) +
          (velDensity (f t) (toTorus2 q) -
            ((2 * Real.pi) ^ 2)⁻¹ * ∫ w, velDensity (f t) w ∂torusMeasure)) := by
  intro T₀ f_box
  have hT₀ : T₀ ≠ 0 := div_ne_zero hm_e (mul_ne_zero he hB₀)
  have ht : T₀ * t / T₀ = t := mul_div_cancel_left₀ t hT₀
  have hq : L₀⁻¹ • (L₀ • q) = q := inv_smul_smul₀ hL₀.ne' q
  have hvel_int : ∀ z : Torus2,
      (∫ v_phys : Vec2, f_box z v_phys) = n_scale * velDensity (f t) z := fun z ↦ by
    dsimp only [f_box]
    rw [integral_const_mul,
      (volume : Measure Vec2).integral_comp_smul_of_nonneg (f t z) v₀⁻¹
        (hR := inv_nonneg.mpr hv₀.le),
      finrank_euclideanSpace_fin]
    simp only [smul_eq_mul, velDensity_def]
    field_simp [hv₀.ne']
  have hlap : euclidLaplacian (physPotLift L₀ T₀ φ₀ φ (T₀ * t)) (L₀ • q) =
      φ₀ * (L₀ ^ 2)⁻¹ * torusLaplacian (φ t) (toTorus2 q) := by
    have hfun : physPotLift L₀ T₀ φ₀ φ (T₀ * t) =
        fun y ↦ φ₀ * φ t (toTorus2 (L₀⁻¹ • y)) := by
      ext y; simp [physPotLift_def, ht]
    rw [hfun, euclidLaplacian_torusLift_scale hL₀.ne' φ₀ (hφ t) (L₀ • q), hq]
  have hf_at : (fun v_phys ↦ physDistLift v₀ L₀ T₀ n_scale f (T₀ * t) (L₀ • q) v_phys) =
      f_box (toTorus2 q) := by
    ext v_phys; simp [physDistLift_def, ht, hq, f_box]
  have hbox_int : (∫ z, (∫ v_phys, f_box z v_phys)
      ∂UnitAddTorus.periodicBoxMeasure 2 (2 * Real.pi * L₀)) =
      n_scale * L₀ ^ 2 * ∫ w, velDensity (f t) w ∂torusMeasure := by
    simp only [hvel_int]
    rw [UnitAddTorus.integral_periodicBoxMeasure_real (by positivity),
      integral_const_mul, integral_torusMeasure_real]
    ring
  rw [hlap, hf_at, hvel_int (toTorus2 q), mksIonChargeDensity_def, hbox_int,
    vpDebyeRatioSq_def, vpEnergyRatio_def]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  field_simp [hm_e, he, hv₀.ne', hL₀.ne', hn_scale, hpi]
  ring

/-! ### 2. Single-Particle Bracket, VP Hamiltonian, and VP Bracket -/

/-- Single-particle Poisson bracket $\{h, k\}_0 = \epsilon(\partial_{\bm{q}} h \cdot
\partial_{\bm{v}} k - \partial_{\bm{q}} k \cdot \partial_{\bm{v}} h) + B\,\partial_{\bm{v}} h
\cdot \mathbb{J}\partial_{\bm{v}} k$ on $\mathbb{T}^2 \times \mathbb{R}^2$. -/
def singleParticleBracket (ε : ℝ) (B : Torus2 → ℝ) (h k : PhaseFn)
    (z : Torus2) (v : Vec2) : ℝ :=
  ε * (⟪phaseSpatialGrad h z v, velGrad k z v⟫_ℝ -
    ⟪phaseSpatialGrad k z v, velGrad h z v⟫_ℝ) +
    B z * ⟪velGrad h z v, rotJ (velGrad k z v)⟫_ℝ

theorem singleParticleBracket_def (ε : ℝ) (B : Torus2 → ℝ) (h k : PhaseFn)
    (z : Torus2) (v : Vec2) :
    singleParticleBracket ε B h k z v =
      ε * (⟪phaseSpatialGrad h z v, velGrad k z v⟫_ℝ -
        ⟪phaseSpatialGrad k z v, velGrad h z v⟫_ℝ) +
        B z * ⟪velGrad h z v, rotJ (velGrad k z v)⟫_ℝ := by rfl

theorem singleParticleBracket_apply (ε : ℝ) (B : Torus2 → ℝ) (h k : PhaseFn)
    (z : Torus2) (v : Vec2) :
    singleParticleBracket ε B h k z v =
      ε * (⟪phaseSpatialGrad h z v, velGrad k z v⟫_ℝ -
        ⟪phaseSpatialGrad k z v, velGrad h z v⟫_ℝ) +
        B z * ⟪velGrad h z v, rotJ (velGrad k z v)⟫_ℝ := by rfl

theorem singleParticleBracket_eq_partials (ε : ℝ) (B : Torus2 → ℝ) (h k : PhaseFn)
    (z : Torus2) (v : Vec2) :
    singleParticleBracket ε B h k z v =
      ε * (phaseSpatialPartial 0 h z v * velPartial 0 k z v +
        phaseSpatialPartial 1 h z v * velPartial 1 k z v -
        (phaseSpatialPartial 0 k z v * velPartial 0 h z v +
          phaseSpatialPartial 1 k z v * velPartial 1 h z v)) +
      B z * (-velPartial 0 h z v * velPartial 1 k z v +
        velPartial 1 h z v * velPartial 0 k z v) := by
  simp only [singleParticleBracket_def, inner_vec2_eq, phaseSpatialGrad_apply, velGrad_apply,
    rotJ_apply_zero, rotJ_apply_one]
  ring

theorem IsSmoothPhase.singleParticleBracket (ε : ℝ) {B : Torus2 → ℝ} (hB : IsSmoothTorus B)
    {h k : PhaseFn} (hh : IsSmoothPhase h) (hk : IsSmoothPhase k) :
    IsSmoothPhase (Papers.arxiv_2506_21415.singleParticleBracket ε B h k) := by
  rw [funext₂ (singleParticleBracket_eq_partials ε B h k)]
  exact (((((hh.phaseSpatialPartial 0).mul (hk.velPartial 0)).add
      ((hh.phaseSpatialPartial 1).mul (hk.velPartial 1))).sub
      (((hk.phaseSpatialPartial 0).mul (hh.velPartial 0)).add
        ((hk.phaseSpatialPartial 1).mul (hh.velPartial 1)))).const_mul ε).add
    (hB.isPolyGrowthPhase_spatial.isSmoothPhase.mul
      (((hh.velPartial 0).neg.mul (hk.velPartial 1)).add
        ((hh.velPartial 1).mul (hk.velPartial 0))))

theorem IsPolyGrowthPhase.singleParticleBracket (ε : ℝ) {B : Torus2 → ℝ} (hB : IsSmoothTorus B)
    {h k : PhaseFn} (hh : IsPolyGrowthPhase h) (hk : IsPolyGrowthPhase k) :
    IsPolyGrowthPhase (Papers.arxiv_2506_21415.singleParticleBracket ε B h k) := by
  rw [funext₂ (singleParticleBracket_eq_partials ε B h k)]
  exact (((((hh.phaseSpatialPartial 0).mul (hk.velPartial 0)).add
      ((hh.phaseSpatialPartial 1).mul (hk.velPartial 1))).sub
      (((hk.phaseSpatialPartial 0).mul (hh.velPartial 0)).add
        ((hk.phaseSpatialPartial 1).mul (hh.velPartial 1)))).const_mul ε).add
    (hB.isPolyGrowthPhase_spatial.mul
      (((hh.velPartial 0).neg.mul (hk.velPartial 1)).add
        ((hh.velPartial 1).mul (hk.velPartial 0))))

theorem IsPolyGrowthPhase.singleParticleBracket_schwartz_right (ε : ℝ) {B : Torus2 → ℝ}
    (hB : IsSmoothTorus B) {h f : PhaseFn} (hh : IsPolyGrowthPhase h)
    (hf : IsSchwartzPhase f) :
    IsSchwartzPhase (Papers.arxiv_2506_21415.singleParticleBracket ε B h f) := by
  rw [funext₂ (singleParticleBracket_eq_partials ε B h f)]
  exact (((((hh.phaseSpatialPartial 0).mul_isSchwartzPhase (hf.velPartial 0)).add
      ((hh.phaseSpatialPartial 1).mul_isSchwartzPhase (hf.velPartial 1))).sub
      (((hf.phaseSpatialPartial 0).mul_isPolyGrowthPhase (hh.velPartial 0)).add
        ((hf.phaseSpatialPartial 1).mul_isPolyGrowthPhase (hh.velPartial 1)))).const_mul ε).add
    (hB.mul_isSchwartzPhase
      (((hh.velPartial 0).neg.mul_isSchwartzPhase (hf.velPartial 1)).add
        ((hh.velPartial 1).mul_isSchwartzPhase (hf.velPartial 0))))

theorem singleParticleBracket_skew (ε : ℝ) (B : Torus2 → ℝ) (h k : PhaseFn)
    (z : Torus2) (v : Vec2) :
    singleParticleBracket ε B h k z v = -singleParticleBracket ε B k h z v := by
  simp only [singleParticleBracket_eq_partials]; ring

theorem singleParticleBracket_self (ε : ℝ) (B : Torus2 → ℝ) (h : PhaseFn)
    (z : Torus2) (v : Vec2) :
    singleParticleBracket ε B h h z v = 0 := by
  simp only [singleParticleBracket_eq_partials]; ring

private lemma phaseSpatialPartial_add {f g : PhaseFn} (hf : IsSmoothPhase f)
    (hg : IsSmoothPhase g) (i : Fin 2) (z : Torus2) (v : Vec2) :
    phaseSpatialPartial i (fun w ξ ↦ f w ξ + g w ξ) z v =
      phaseSpatialPartial i f z v + phaseSpatialPartial i g z v := by
  simpa only [phaseSpatialPartial_def] using
    torusPartial_add (hf.smooth_spatial v) (hg.smooth_spatial v) i z

private lemma phaseSpatialPartial_sub {f g : PhaseFn} (hf : IsSmoothPhase f)
    (hg : IsSmoothPhase g) (i : Fin 2) (z : Torus2) (v : Vec2) :
    phaseSpatialPartial i (fun w ξ ↦ f w ξ - g w ξ) z v =
      phaseSpatialPartial i f z v - phaseSpatialPartial i g z v := by
  simpa only [phaseSpatialPartial_def] using
    torusPartial_sub (hf.smooth_spatial v) (hg.smooth_spatial v) i z

private lemma phaseSpatialPartial_neg (i : Fin 2) (f : PhaseFn) (z : Torus2) (v : Vec2) :
    phaseSpatialPartial i (fun w ξ ↦ -f w ξ) z v = -phaseSpatialPartial i f z v := by
  simpa only [phaseSpatialPartial_def] using torusPartial_neg i (fun w ↦ f w v) z

private lemma phaseSpatialPartial_const_mul (i : Fin 2) (c : ℝ) (f : PhaseFn)
    (z : Torus2) (v : Vec2) :
    phaseSpatialPartial i (fun w ξ ↦ c * f w ξ) z v = c * phaseSpatialPartial i f z v := by
  simpa only [phaseSpatialPartial_def] using torusPartial_const_mul i c (fun w ↦ f w v) z

theorem singleParticleBracket_const_right (ε : ℝ) (B : Torus2 → ℝ) (h : PhaseFn) (c : ℝ)
    (z : Torus2) (v : Vec2) :
    singleParticleBracket ε B h (fun _ _ ↦ c) z v = 0 := by
  rw [singleParticleBracket_eq_partials]
  simp [phaseSpatialPartial_def]

theorem singleParticleBracket_const_left (ε : ℝ) (B : Torus2 → ℝ) (c : ℝ) (k : PhaseFn)
    (z : Torus2) (v : Vec2) :
    singleParticleBracket ε B (fun _ _ ↦ c) k z v = 0 := by
  rw [singleParticleBracket_skew, singleParticleBracket_const_right, neg_zero]

theorem singleParticleBracket_add_right (ε : ℝ) (B : Torus2 → ℝ) (h : PhaseFn)
    {k₁ k₂ : PhaseFn} (hk₁ : IsSmoothPhase k₁) (hk₂ : IsSmoothPhase k₂)
    (z : Torus2) (v : Vec2) :
    singleParticleBracket ε B h (fun w ξ ↦ k₁ w ξ + k₂ w ξ) z v =
      singleParticleBracket ε B h k₁ z v + singleParticleBracket ε B h k₂ z v := by
  simp only [singleParticleBracket_eq_partials, phaseSpatialPartial_add hk₁ hk₂,
    velPartial_add hk₁ hk₂]
  ring

theorem singleParticleBracket_add_left (ε : ℝ) (B : Torus2 → ℝ) {h₁ h₂ : PhaseFn}
    (hh₁ : IsSmoothPhase h₁) (hh₂ : IsSmoothPhase h₂) (k : PhaseFn)
    (z : Torus2) (v : Vec2) :
    singleParticleBracket ε B (fun w ξ ↦ h₁ w ξ + h₂ w ξ) k z v =
      singleParticleBracket ε B h₁ k z v + singleParticleBracket ε B h₂ k z v := by
  rw [singleParticleBracket_skew, singleParticleBracket_add_right ε B k hh₁ hh₂,
    singleParticleBracket_skew ε B k h₁, singleParticleBracket_skew ε B k h₂]
  ring

theorem singleParticleBracket_smul_right (ε : ℝ) (B : Torus2 → ℝ) (c : ℝ) (h k : PhaseFn)
    (z : Torus2) (v : Vec2) :
    singleParticleBracket ε B h (fun w ξ ↦ c * k w ξ) z v =
      c * singleParticleBracket ε B h k z v := by
  have hv : ∀ i : Fin 2, velPartial i (fun w ξ ↦ c * k w ξ) z v = c * velPartial i k z v :=
    fun i ↦ velPartial_spatial_mul i (fun _ ↦ c) k z v
  simp only [singleParticleBracket_eq_partials, phaseSpatialPartial_const_mul, hv]
  ring

theorem singleParticleBracket_smul_left (ε : ℝ) (B : Torus2 → ℝ) (c : ℝ) (h k : PhaseFn)
    (z : Torus2) (v : Vec2) :
    singleParticleBracket ε B (fun w ξ ↦ c * h w ξ) k z v =
      c * singleParticleBracket ε B h k z v := by
  rw [singleParticleBracket_skew, singleParticleBracket_smul_right,
    singleParticleBracket_skew]
  ring

theorem singleParticleBracket_sub_right (ε : ℝ) (B : Torus2 → ℝ) (h : PhaseFn)
    {k₁ k₂ : PhaseFn} (hk₁ : IsSmoothPhase k₁) (hk₂ : IsSmoothPhase k₂)
    (z : Torus2) (v : Vec2) :
    singleParticleBracket ε B h (fun w ξ ↦ k₁ w ξ - k₂ w ξ) z v =
      singleParticleBracket ε B h k₁ z v - singleParticleBracket ε B h k₂ z v := by
  simp only [singleParticleBracket_eq_partials, phaseSpatialPartial_sub hk₁ hk₂,
    velPartial_sub hk₁ hk₂]
  ring

theorem singleParticleBracket_sub_left (ε : ℝ) (B : Torus2 → ℝ) {h₁ h₂ : PhaseFn}
    (hh₁ : IsSmoothPhase h₁) (hh₂ : IsSmoothPhase h₂) (k : PhaseFn)
    (z : Torus2) (v : Vec2) :
    singleParticleBracket ε B (fun w ξ ↦ h₁ w ξ - h₂ w ξ) k z v =
      singleParticleBracket ε B h₁ k z v - singleParticleBracket ε B h₂ k z v := by
  rw [singleParticleBracket_skew, singleParticleBracket_sub_right ε B k hh₁ hh₂,
    singleParticleBracket_skew ε B k h₁, singleParticleBracket_skew ε B k h₂]
  ring

/-- Right Leibniz product rule $\{h, k\ell\}_0 = \{h, k\}_0\,\ell + k\,\{h, \ell\}_0$. -/
theorem singleParticleBracket_mul_right (ε : ℝ) (B : Torus2 → ℝ) (h : PhaseFn)
    {k ℓ : PhaseFn} (hk : IsSmoothPhase k) (hℓ : IsSmoothPhase ℓ)
    (z : Torus2) (v : Vec2) :
    singleParticleBracket ε B h (fun w ξ ↦ k w ξ * ℓ w ξ) z v =
      singleParticleBracket ε B h k z v * ℓ z v +
        k z v * singleParticleBracket ε B h ℓ z v := by
  simp only [singleParticleBracket_eq_partials, phaseSpatialPartial_mul hk hℓ,
    velPartial_mul hk hℓ]
  ring

/-- Left Leibniz product rule $\{hk, \ell\}_0 = \{h, \ell\}_0\,k + h\,\{k, \ell\}_0$. -/
theorem singleParticleBracket_mul_left (ε : ℝ) (B : Torus2 → ℝ) {h k : PhaseFn}
    (hh : IsSmoothPhase h) (hk : IsSmoothPhase k) (ℓ : PhaseFn)
    (z : Torus2) (v : Vec2) :
    singleParticleBracket ε B (fun w ξ ↦ h w ξ * k w ξ) ℓ z v =
      singleParticleBracket ε B h ℓ z v * k z v +
        h z v * singleParticleBracket ε B k ℓ z v := by
  rw [singleParticleBracket_skew, singleParticleBracket_mul_right ε B ℓ hh hk,
    singleParticleBracket_skew ε B ℓ h, singleParticleBracket_skew ε B ℓ k]
  ring

private lemma phaseSpatialPartial_singleParticleBracket (ε : ℝ) {B : Torus2 → ℝ}
    (hB : IsSmoothTorus B) {h k : PhaseFn} (hh : IsSmoothPhase h) (hk : IsSmoothPhase k)
    (i : Fin 2) (z : Torus2) (v : Vec2) :
    phaseSpatialPartial i (singleParticleBracket ε B h k) z v =
      ε * ((phaseSpatialPartial i (phaseSpatialPartial 0 h) z v * velPartial 0 k z v +
          phaseSpatialPartial 0 h z v * velPartial 0 (phaseSpatialPartial i k) z v +
          phaseSpatialPartial i (phaseSpatialPartial 1 h) z v * velPartial 1 k z v +
          phaseSpatialPartial 1 h z v * velPartial 1 (phaseSpatialPartial i k) z v) -
        (phaseSpatialPartial i (phaseSpatialPartial 0 k) z v * velPartial 0 h z v +
          phaseSpatialPartial 0 k z v * velPartial 0 (phaseSpatialPartial i h) z v +
          phaseSpatialPartial i (phaseSpatialPartial 1 k) z v * velPartial 1 h z v +
          phaseSpatialPartial 1 k z v * velPartial 1 (phaseSpatialPartial i h) z v)) +
      torusPartial i B z * (-velPartial 0 h z v * velPartial 1 k z v +
        velPartial 1 h z v * velPartial 0 k z v) +
      B z * (-velPartial 0 (phaseSpatialPartial i h) z v * velPartial 1 k z v -
        velPartial 0 h z v * velPartial 1 (phaseSpatialPartial i k) z v +
        velPartial 1 (phaseSpatialPartial i h) z v * velPartial 0 k z v +
        velPartial 1 h z v * velPartial 0 (phaseSpatialPartial i k) z v) := by
  have hBph : IsSmoothPhase (fun w _ ↦ B w) := hB.isPolyGrowthPhase_spatial.isSmoothPhase
  have heq : singleParticleBracket ε B h k = fun w ξ ↦
      ε * ((phaseSpatialPartial 0 h w ξ * velPartial 0 k w ξ +
          phaseSpatialPartial 1 h w ξ * velPartial 1 k w ξ) -
        (phaseSpatialPartial 0 k w ξ * velPartial 0 h w ξ +
          phaseSpatialPartial 1 k w ξ * velPartial 1 h w ξ)) +
      (fun y _ ↦ B y) w ξ *
        (-(velPartial 0 h w ξ * velPartial 1 k w ξ) +
          velPartial 1 h w ξ * velPartial 0 k w ξ) := by
    ext w ξ; rw [singleParticleBracket_eq_partials]; ring
  rw [heq, phaseSpatialPartial_add
    ((((hh.phaseSpatialPartial 0).mul (hk.velPartial 0)).add
      ((hh.phaseSpatialPartial 1).mul (hk.velPartial 1))).sub
      (((hk.phaseSpatialPartial 0).mul (hh.velPartial 0)).add
        ((hk.phaseSpatialPartial 1).mul (hh.velPartial 1))) |>.const_mul ε)
    (hBph.mul (((hh.velPartial 0).mul (hk.velPartial 1)).neg.add
      ((hh.velPartial 1).mul (hk.velPartial 0)))),
    phaseSpatialPartial_const_mul,
    phaseSpatialPartial_sub
      (((hh.phaseSpatialPartial 0).mul (hk.velPartial 0)).add
        ((hh.phaseSpatialPartial 1).mul (hk.velPartial 1)))
      (((hk.phaseSpatialPartial 0).mul (hh.velPartial 0)).add
        ((hk.phaseSpatialPartial 1).mul (hh.velPartial 1))),
    phaseSpatialPartial_add ((hh.phaseSpatialPartial 0).mul (hk.velPartial 0))
      ((hh.phaseSpatialPartial 1).mul (hk.velPartial 1)),
    phaseSpatialPartial_add ((hk.phaseSpatialPartial 0).mul (hh.velPartial 0))
      ((hk.phaseSpatialPartial 1).mul (hh.velPartial 1)),
    phaseSpatialPartial_mul hBph (((hh.velPartial 0).mul (hk.velPartial 1)).neg.add
      ((hh.velPartial 1).mul (hk.velPartial 0))),
    phaseSpatialPartial_add ((hh.velPartial 0).mul (hk.velPartial 1)).neg
      ((hh.velPartial 1).mul (hk.velPartial 0)),
    phaseSpatialPartial_neg]
  simp only [phaseSpatialPartial_mul (hh.phaseSpatialPartial 0) (hk.velPartial 0),
    phaseSpatialPartial_mul (hh.phaseSpatialPartial 1) (hk.velPartial 1),
    phaseSpatialPartial_mul (hk.phaseSpatialPartial 0) (hh.velPartial 0),
    phaseSpatialPartial_mul (hk.phaseSpatialPartial 1) (hh.velPartial 1),
    phaseSpatialPartial_mul (hh.velPartial 0) (hk.velPartial 1),
    phaseSpatialPartial_mul (hh.velPartial 1) (hk.velPartial 0),
    phaseSpatialPartial_velPartial_comm hh, phaseSpatialPartial_velPartial_comm hk]
  rw [phaseSpatialPartial_def (f := fun y _ ↦ B y)]
  ring

private lemma velPartial_singleParticleBracket (ε : ℝ) {B : Torus2 → ℝ} (hB : IsSmoothTorus B)
    {h k : PhaseFn} (hh : IsSmoothPhase h) (hk : IsSmoothPhase k)
    (i : Fin 2) (z : Torus2) (v : Vec2) :
    velPartial i (singleParticleBracket ε B h k) z v =
      ε * ((velPartial i (phaseSpatialPartial 0 h) z v * velPartial 0 k z v +
          phaseSpatialPartial 0 h z v * velPartial i (velPartial 0 k) z v +
          velPartial i (phaseSpatialPartial 1 h) z v * velPartial 1 k z v +
          phaseSpatialPartial 1 h z v * velPartial i (velPartial 1 k) z v) -
        (velPartial i (phaseSpatialPartial 0 k) z v * velPartial 0 h z v +
          phaseSpatialPartial 0 k z v * velPartial i (velPartial 0 h) z v +
          velPartial i (phaseSpatialPartial 1 k) z v * velPartial 1 h z v +
          phaseSpatialPartial 1 k z v * velPartial i (velPartial 1 h) z v)) +
      B z * (-velPartial i (velPartial 0 h) z v * velPartial 1 k z v -
        velPartial 0 h z v * velPartial i (velPartial 1 k) z v +
        velPartial i (velPartial 1 h) z v * velPartial 0 k z v +
        velPartial 1 h z v * velPartial i (velPartial 0 k) z v) := by
  have hBph : IsSmoothPhase (fun w _ ↦ B w) := hB.isPolyGrowthPhase_spatial.isSmoothPhase
  have heq : singleParticleBracket ε B h k = fun w ξ ↦
      (fun _ ↦ ε) w * ((phaseSpatialPartial 0 h w ξ * velPartial 0 k w ξ +
          phaseSpatialPartial 1 h w ξ * velPartial 1 k w ξ) -
        (phaseSpatialPartial 0 k w ξ * velPartial 0 h w ξ +
          phaseSpatialPartial 1 k w ξ * velPartial 1 h w ξ)) +
      B w * (-(velPartial 0 h w ξ * velPartial 1 k w ξ) +
        velPartial 1 h w ξ * velPartial 0 k w ξ) := by
    ext w ξ; rw [singleParticleBracket_eq_partials]; ring
  rw [heq, velPartial_add
    ((((hh.phaseSpatialPartial 0).mul (hk.velPartial 0)).add
      ((hh.phaseSpatialPartial 1).mul (hk.velPartial 1))).sub
      (((hk.phaseSpatialPartial 0).mul (hh.velPartial 0)).add
        ((hk.phaseSpatialPartial 1).mul (hh.velPartial 1))) |>.const_mul ε)
    (hBph.mul (((hh.velPartial 0).mul (hk.velPartial 1)).neg.add
      ((hh.velPartial 1).mul (hk.velPartial 0)))),
    velPartial_spatial_mul, velPartial_spatial_mul,
    velPartial_sub
      (((hh.phaseSpatialPartial 0).mul (hk.velPartial 0)).add
        ((hh.phaseSpatialPartial 1).mul (hk.velPartial 1)))
      (((hk.phaseSpatialPartial 0).mul (hh.velPartial 0)).add
        ((hk.phaseSpatialPartial 1).mul (hh.velPartial 1))),
    velPartial_add ((hh.phaseSpatialPartial 0).mul (hk.velPartial 0))
      ((hh.phaseSpatialPartial 1).mul (hk.velPartial 1)),
    velPartial_add ((hk.phaseSpatialPartial 0).mul (hh.velPartial 0))
      ((hk.phaseSpatialPartial 1).mul (hh.velPartial 1)),
    velPartial_add ((hh.velPartial 0).mul (hk.velPartial 1)).neg
      ((hh.velPartial 1).mul (hk.velPartial 0)),
    velPartial_neg]
  simp only [velPartial_mul (hh.phaseSpatialPartial 0) (hk.velPartial 0),
    velPartial_mul (hh.phaseSpatialPartial 1) (hk.velPartial 1),
    velPartial_mul (hk.phaseSpatialPartial 0) (hh.velPartial 0),
    velPartial_mul (hk.phaseSpatialPartial 1) (hh.velPartial 1),
    velPartial_mul (hh.velPartial 0) (hk.velPartial 1),
    velPartial_mul (hh.velPartial 1) (hk.velPartial 0)]
  ring

/-- Jacobi identity $\{\{h, k\}_0, \ell\}_0 + \{\{k, \ell\}_0, h\}_0 + \{\{\ell, h\}_0, k\}_0 = 0$
for the magnetized planar single-particle Poisson bracket on $\mathbb{T}^2 \times \mathbb{R}^2$. -/
theorem singleParticleBracket_jacobi (ε : ℝ) {B : Torus2 → ℝ} (hB : IsSmoothTorus B)
    {h k ℓ : PhaseFn} (hh : IsSmoothPhase h) (hk : IsSmoothPhase k) (hℓ : IsSmoothPhase ℓ)
    (z : Torus2) (v : Vec2) :
    singleParticleBracket ε B (singleParticleBracket ε B h k) ℓ z v +
      singleParticleBracket ε B (singleParticleBracket ε B k ℓ) h z v +
      singleParticleBracket ε B (singleParticleBracket ε B ℓ h) k z v = 0 := by
  rw [singleParticleBracket_eq_partials ε B (singleParticleBracket ε B h k) ℓ,
    singleParticleBracket_eq_partials ε B (singleParticleBracket ε B k ℓ) h,
    singleParticleBracket_eq_partials ε B (singleParticleBracket ε B ℓ h) k]
  simp only [phaseSpatialPartial_singleParticleBracket ε hB hh hk,
    phaseSpatialPartial_singleParticleBracket ε hB hk hℓ,
    phaseSpatialPartial_singleParticleBracket ε hB hℓ hh,
    velPartial_singleParticleBracket ε hB hh hk,
    velPartial_singleParticleBracket ε hB hk hℓ,
    velPartial_singleParticleBracket ε hB hℓ hh,
    phaseSpatialPartial_comm hh 1 0, phaseSpatialPartial_comm hk 1 0,
    phaseSpatialPartial_comm hℓ 1 0,
    velPartial_comm hh 1 0, velPartial_comm hk 1 0, velPartial_comm hℓ 1 0]
  ring

/-- Liouville integral invariance: $\int_{\mathbb{T}^2} \int_{\mathbb{R}^2} \{h, g\}_0\,
d\bm{v}\,d\bm{q} = 0$ for polynomial-growth $h$ and Schwartz-in-velocity $g$. -/
theorem integral_singleParticleBracket_eq_zero (ε : ℝ) {B : Torus2 → ℝ} (hB : IsSmoothTorus B)
    {h g : PhaseFn} (hh : IsPolyGrowthPhase h) (hg : IsSchwartzPhase g) :
    (∫ z, ∫ v, singleParticleBracket ε B h g z v ∂volume ∂torusMeasure) = 0 := by
  have hcoord : ∀ (i : Fin 2) (z : Torus2),
      (∫ v, (phaseSpatialPartial i h z v * velPartial i g z v -
          phaseSpatialPartial i g z v * velPartial i h z v)) =
        -torusPartial i (velMoment (velPartial i h) g) z := fun i z ↦ by
    have h1 := integral_velPartial_mul (hh.phaseSpatialPartial i) hg i z
    have hcomm : (fun ξ ↦ velPartial i (phaseSpatialPartial i h) z ξ * g z ξ) =
        fun ξ ↦ phaseSpatialPartial i (velPartial i h) z ξ * g z ξ := by
      ext ξ; rw [phaseSpatialPartial_velPartial_comm hh.isSmoothPhase i i z ξ]
    rw [hcomm] at h1
    have hsub := integral_sub
      (((hh.phaseSpatialPartial i).mul_isSchwartzPhase (hg.velPartial i)).integrable_vel z)
      (((hg.phaseSpatialPartial i).mul_isPolyGrowthPhase (hh.velPartial i)).integrable_vel z)
    have hswap : (∫ v, phaseSpatialPartial i g z v * velPartial i h z v) =
        ∫ v, velPartial i h z v * phaseSpatialPartial i g z v := by
      congr 1; ext v; ring
    have hmom := torusPartial_velMoment (hh.velPartial i) hg i z
    rw [velMoment_def, velMoment_def] at hmom
    linarith
  have hmag : ∀ z : Torus2,
      (∫ v, B z * (-velPartial 0 h z v * velPartial 1 g z v +
          velPartial 1 h z v * velPartial 0 g z v)) = 0 := fun z ↦ by
    have heq : (fun v ↦ B z * (-velPartial 0 h z v * velPartial 1 g z v +
          velPartial 1 h z v * velPartial 0 g z v)) =
        fun v ↦ B z * (velPartial 1 h z v * velPartial 0 g z v -
          velPartial 0 h z v * velPartial 1 g z v) := by ext v; ring
    rw [heq, integral_const_mul, integral_sub
      (((hh.velPartial 1).mul_isSchwartzPhase (hg.velPartial 0)).integrable_vel z)
      (((hh.velPartial 0).mul_isSchwartzPhase (hg.velPartial 1)).integrable_vel z)]
    have hb0 := integral_velPartial_mul (hh.velPartial 1) hg 0 z
    have hb1 := integral_velPartial_mul (hh.velPartial 0) hg 1 z
    have hcomm : (∫ ξ, velPartial 0 (velPartial 1 h) z ξ * g z ξ) =
        ∫ ξ, velPartial 1 (velPartial 0 h) z ξ * g z ξ := by
      congr 1; ext ξ; rw [velPartial_comm hh.isSmoothPhase 0 1 z ξ]
    linarith [mul_eq_zero_of_right (B z) (by linarith :
      (∫ x, velPartial 1 h z x * velPartial 0 g z x) -
        (∫ x, velPartial 0 h z x * velPartial 1 g z x) = 0)]
  have hinner : ∀ z : Torus2,
      (∫ v, singleParticleBracket ε B h g z v) =
        -ε * torusPartial 0 (velMoment (velPartial 0 h) g) z +
          -ε * torusPartial 1 (velMoment (velPartial 1 h) g) z := fun z ↦ by
    let p0 : Vec2 → ℝ := fun v ↦
      phaseSpatialPartial 0 h z v * velPartial 0 g z v -
        phaseSpatialPartial 0 g z v * velPartial 0 h z v
    let p1 : Vec2 → ℝ := fun v ↦
      phaseSpatialPartial 1 h z v * velPartial 1 g z v -
        phaseSpatialPartial 1 g z v * velPartial 1 h z v
    let pm : Vec2 → ℝ := fun v ↦
      B z * (-velPartial 0 h z v * velPartial 1 g z v +
        velPartial 1 h z v * velPartial 0 g z v)
    have hp0 : Integrable p0 volume :=
      (((hh.phaseSpatialPartial 0).mul_isSchwartzPhase (hg.velPartial 0)).sub
        ((hg.phaseSpatialPartial 0).mul_isPolyGrowthPhase (hh.velPartial 0))).integrable_vel z
    have hp1 : Integrable p1 volume :=
      (((hh.phaseSpatialPartial 1).mul_isSchwartzPhase (hg.velPartial 1)).sub
        ((hg.phaseSpatialPartial 1).mul_isPolyGrowthPhase (hh.velPartial 1))).integrable_vel z
    have hpm : Integrable pm volume :=
      (hB.mul_isSchwartzPhase
        (((hh.velPartial 0).neg.mul_isSchwartzPhase (hg.velPartial 1)).add
          ((hh.velPartial 1).mul_isSchwartzPhase (hg.velPartial 0)))).integrable_vel z
    have hfun : (fun v ↦ singleParticleBracket ε B h g z v) =
        fun v ↦ ε * (p0 v + p1 v) + pm v := by
      ext v; rw [singleParticleBracket_eq_partials]; dsimp [p0, p1, pm]; ring
    have hp01 : Integrable (fun v ↦ ε * (p0 v + p1 v)) volume := (hp0.add hp1).const_mul ε
    rw [hfun, integral_add hp01 hpm, integral_const_mul,
      integral_add hp0 hp1, hcoord 0 z, hcoord 1 z, hmag z]
    ring
  simp only [hinner]
  have hs0 := (((hh.velPartial 0).isSmoothTorus_velMoment hg).torusPartial 0).const_mul (-ε)
  have hs1 := (((hh.velPartial 1).isSmoothTorus_velMoment hg).torusPartial 1).const_mul (-ε)
  rw [integral_add hs0.integrable hs1.integrable, integral_const_mul, integral_const_mul,
    integral_torusPartial_eq_zero ((hh.velPartial 0).isSmoothTorus_velMoment hg) 0,
    integral_torusPartial_eq_zero ((hh.velPartial 1).isSmoothTorus_velMoment hg) 1]
  ring

/-- Skew-adjointness of $\{h, k\}_0$ against a Schwartz distribution $f$:
$\int \{h, k\}_0 f\,d\bm{v}\,d\bm{q} = \int h\,\{k, f\}_0\,d\bm{v}\,d\bm{q}$. -/
theorem integral_singleParticleBracket_mul_eq (ε : ℝ) {B : Torus2 → ℝ} (hB : IsSmoothTorus B)
    {h k f : PhaseFn} (hh : IsPolyGrowthPhase h) (hk : IsPolyGrowthPhase k)
    (hf : IsSchwartzPhase f) :
    (∫ z, ∫ v, singleParticleBracket ε B h k z v * f z v ∂volume ∂torusMeasure) =
      ∫ z, ∫ v, h z v * singleParticleBracket ε B k f z v ∂volume ∂torusMeasure := by
  have h0 := integral_singleParticleBracket_eq_zero ε hB hk (hh.mul_isSchwartzPhase hf)
  have hleib : singleParticleBracket ε B k (fun w ξ ↦ h w ξ * f w ξ) =
      fun z v ↦ -singleParticleBracket ε B h k z v * f z v +
        h z v * singleParticleBracket ε B k f z v := by
    ext z v
    rw [singleParticleBracket_mul_right ε B k hh.isSmoothPhase hf.isSmoothPhase,
      singleParticleBracket_skew ε B k h]
  have hs1 : IsSchwartzPhase (fun z v ↦ -singleParticleBracket ε B h k z v * f z v) :=
    (hh.singleParticleBracket ε hB hk).neg.mul_isSchwartzPhase hf
  have hs1' : IsSchwartzPhase (fun z v ↦ singleParticleBracket ε B h k z v * f z v) :=
    (hh.singleParticleBracket ε hB hk).mul_isSchwartzPhase hf
  have hs2 : IsSchwartzPhase (fun z v ↦ h z v * singleParticleBracket ε B k f z v) :=
    hh.mul_isSchwartzPhase (hk.singleParticleBracket_schwartz_right ε hB hf)
  rw [hleib] at h0
  have hsplit : (fun z ↦ ∫ v, (-singleParticleBracket ε B h k z v * f z v +
        h z v * singleParticleBracket ε B k f z v)) =
      fun z ↦ -(∫ v, singleParticleBracket ε B h k z v * f z v) +
        ∫ v, h z v * singleParticleBracket ε B k f z v := by
    ext z
    rw [integral_add (hs1.integrable_vel z) (hs2.integrable_vel z)]
    have hneg : (∫ v, -singleParticleBracket ε B h k z v * f z v) =
        -(∫ v, singleParticleBracket ε B h k z v * f z v) := by
      simp only [neg_mul, integral_neg]
    rw [hneg]
  rw [hsplit, integral_add hs1'.isSmoothTorus_integral.neg_fun.integrable
    hs2.isSmoothTorus_integral.integrable, integral_neg] at h0
  linarith

/-- Gateaux functional derivative $\delta F / \delta f$ of $F : \mathcal{P}_{\mathrm{VP}} \to
\mathbb{R}$ at $f$ along all Schwartz-in-velocity perturbations $\delta f$. -/
def HasVPFuncDeriv (F : PhaseFn → ℝ) (f δF : PhaseFn) : Prop :=
  IsPolyGrowthPhase δF ∧ ∀ δf : PhaseFn, IsSchwartzPhase δf →
    HasDerivAt (fun s : ℝ ↦ F (f + s • δf))
      (∫ z, ∫ v, δF z v * δf z v ∂volume ∂torusMeasure) 0

theorem hasVPFuncDeriv_def (F : PhaseFn → ℝ) (f δF : PhaseFn) :
    HasVPFuncDeriv F f δF =
      (IsPolyGrowthPhase δF ∧ ∀ δf : PhaseFn, IsSchwartzPhase δf →
        HasDerivAt (fun s : ℝ ↦ F (f + s • δf))
          (∫ z, ∫ v, δF z v * δf z v ∂volume ∂torusMeasure) 0) := by rfl

/-- Uniqueness of the Vlasov-Poisson functional derivative `HasVPFuncDeriv`. -/
theorem HasVPFuncDeriv.unique {F : PhaseFn → ℝ} {f δF₁ δF₂ : PhaseFn}
    (h₁ : HasVPFuncDeriv F f δF₁) (h₂ : HasVPFuncDeriv F f δF₂) : δF₁ = δF₂ := by
  ext z v
  have horth : ∀ δf : PhaseFn, IsSchwartzPhase δf →
      (∫ w, ∫ ξ, (δF₁ w ξ - δF₂ w ξ) * δf w ξ ∂volume ∂torusMeasure) = 0 := fun δf hδf ↦ by
    have heq := (h₁.2 δf hδf).unique (h₂.2 δf hδf)
    have hs1 := h₁.1.mul_isSchwartzPhase hδf
    have hs2 := h₂.1.mul_isSchwartzPhase hδf
    have hsub_in : (fun w ↦ ∫ ξ, (δF₁ w ξ - δF₂ w ξ) * δf w ξ) =
        fun w ↦ (∫ ξ, δF₁ w ξ * δf w ξ) - ∫ ξ, δF₂ w ξ * δf w ξ := by
      ext w
      simpa only [sub_mul] using integral_sub (hs1.integrable_vel w) (hs2.integrable_vel w)
    rw [hsub_in, integral_sub hs1.isSmoothTorus_integral.integrable
      hs2.isSmoothTorus_integral.integrable, heq, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_phase_integral_mul_eq_zero (h₁.1.sub h₂.1) horth z v)

/-- Selected functional derivative $\delta F / \delta f$ on $\mathcal{P}_{\mathrm{VP}}$. -/
def vpFuncDeriv (F : PhaseFn → ℝ) (f : PhaseFn) : PhaseFn :=
  Classical.epsilon (HasVPFuncDeriv F f)

theorem HasVPFuncDeriv.vpFuncDeriv_eq {F : PhaseFn → ℝ} {f δF : PhaseFn}
    (h : HasVPFuncDeriv F f δF) : vpFuncDeriv F f = δF :=
  (Classical.epsilon_spec (p := HasVPFuncDeriv F f) ⟨δF, h⟩).unique h

theorem hasVPFuncDeriv_linear {h : PhaseFn} (hh : IsPolyGrowthPhase h)
    {f : PhaseFn} (hf : IsSchwartzPhase f) :
    HasVPFuncDeriv (fun g ↦ ∫ z, ∫ v, h z v * g z v ∂volume ∂torusMeasure) f h := by
  refine ⟨hh, fun δf hδf ↦ ?_⟩
  have hpoly : (fun s : ℝ ↦ ∫ z, ∫ v, h z v * (f + s • δf) z v ∂volume ∂torusMeasure) =
      fun s : ℝ ↦ (∫ z, ∫ v, h z v * f z v ∂volume ∂torusMeasure) +
        s * (∫ z, ∫ v, h z v * δf z v ∂volume ∂torusMeasure) := by
    ext s
    have hs1 := hh.mul_isSchwartzPhase hf
    have hs2 := hh.mul_isSchwartzPhase hδf
    have hin : (fun z ↦ ∫ v, h z v * (f + s • δf) z v) =
        fun z ↦ (∫ v, h z v * f z v) + s * (∫ v, h z v * δf z v) := by
      ext z
      have hmul : (fun v ↦ h z v * (f + s • δf) z v) =
          fun v ↦ h z v * f z v + s * (h z v * δf z v) := by
        ext v; simp [Pi.add_apply, Pi.smul_apply]; ring
      rw [hmul, integral_add (hs1.integrable_vel z) ((hs2.integrable_vel z).const_mul s),
        integral_const_mul]
    rw [hin, integral_add hs1.isSmoothTorus_integral.integrable
      (hs2.isSmoothTorus_integral.const_mul s).integrable, integral_const_mul]
  rw [hpoly]
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const
    (∫ z, ∫ v, h z v * δf z v ∂volume ∂torusMeasure)).const_add
    (∫ z, ∫ v, h z v * f z v ∂volume ∂torusMeasure)

/-- Dimensionless Vlasov-Poisson Hamiltonian (`VP_hamiltonian`, `manuscript.tex:172`):
$\mathcal{H}_{\mathrm{VP}}(f) = \frac{1}{2}\int |\bm{v}|^2 f\,d\bm{q}\,d\bm{v} +
\frac{1}{2}\delta^2 \Lambda^2 \int |\partial_{\bm{q}}\widehat{\varphi}(\int f\,d\bm{v})|^2\,
d\bm{q}$. -/
def vpHamiltonian (δ Λ : ℝ) (f : PhaseFn) : ℝ :=
  2⁻¹ * (∫ z, ∫ v, ‖v‖ ^ 2 * f z v ∂volume ∂torusMeasure) +
    δ ^ 2 * Λ ^ 2 * 2⁻¹ *
      ∫ z, ‖torusGrad (poissonPotential δ Λ (velDensity f)) z‖ ^ 2 ∂torusMeasure

theorem vpHamiltonian_def (δ Λ : ℝ) (f : PhaseFn) :
    vpHamiltonian δ Λ f =
      2⁻¹ * (∫ z, ∫ v, ‖v‖ ^ 2 * f z v ∂volume ∂torusMeasure) +
        δ ^ 2 * Λ ^ 2 * 2⁻¹ *
          ∫ z, ‖torusGrad (poissonPotential δ Λ (velDensity f)) z‖ ^ 2 ∂torusMeasure := by rfl

private lemma hasDerivAt_electrostaticEnergy {δ Λ : ℝ} (hδ : δ ≠ 0) (hΛ : Λ ≠ 0)
    {n dn : Torus2 → ℝ} (hn : IsSmoothTorus n) (hdn : IsSmoothTorus dn) :
    HasDerivAt
      (fun s : ℝ ↦ δ ^ 2 * Λ ^ 2 * 2⁻¹ *
        ∫ z, ‖torusGrad (poissonPotential δ Λ (fun w ↦ n w + s * dn w)) z‖ ^ 2 ∂torusMeasure)
      (-Λ * ∫ z, poissonPotential δ Λ n z * dn z ∂torusMeasure) 0 := by
  let φ := poissonPotential δ Λ n
  let dφ := poissonPotential δ Λ dn
  have hφ : IsSmoothTorus φ := hn.poissonPotential δ Λ
  have hdφ : IsSmoothTorus dφ := hdn.poissonPotential δ Λ
  have hpot : ∀ s z, poissonPotential δ Λ (fun w ↦ n w + s * dn w) z = φ z + s * dφ z := by
    intro s z
    simp only [φ, dφ, poissonPotential_def, invLaplacian_add hn (hdn.const_mul s) z,
      invLaplacian_const_mul]
    ring
  have hgrad : ∀ s z, torusGrad (poissonPotential δ Λ (fun w ↦ n w + s * dn w)) z =
      torusGrad φ z + s • torusGrad dφ z := fun s z ↦ by
    rw [funext (hpot s), torusGrad_add hφ (hdφ.const_mul s) z, torusGrad_const_mul]
  have hquad : ∀ s : ℝ,
      (∫ z, ‖torusGrad (poissonPotential δ Λ (fun w ↦ n w + s * dn w)) z‖ ^ 2 ∂torusMeasure) =
        (∫ z, ‖torusGrad φ z‖ ^ 2 ∂torusMeasure) +
          (2 * s) * (∫ z, ⟪torusGrad φ z, torusGrad dφ z⟫_ℝ ∂torusMeasure) +
          s ^ 2 * (∫ z, ‖torusGrad dφ z‖ ^ 2 ∂torusMeasure) := fun s ↦ by
    have hpt : (fun z ↦ ‖torusGrad (poissonPotential δ Λ (fun w ↦ n w + s * dn w)) z‖ ^ 2) =
        fun z ↦ ⟪torusGrad φ z, torusGrad φ z⟫_ℝ +
          (2 * s) * ⟪torusGrad φ z, torusGrad dφ z⟫_ℝ +
          s ^ 2 * ⟪torusGrad dφ z, torusGrad dφ z⟫_ℝ := by
      ext z
      rw [hgrad s z, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        inner_smul_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      ring
    have hi1 := (hφ.torusGrad.inner_fun hφ.torusGrad).integrable
    have hi2 := (hφ.torusGrad.inner_fun hdφ.torusGrad).integrable
    have hi3 := (hdφ.torusGrad.inner_fun hdφ.torusGrad).integrable
    have hi12 : Integrable (fun z ↦ ⟪torusGrad φ z, torusGrad φ z⟫_ℝ +
        2 * s * ⟪torusGrad φ z, torusGrad dφ z⟫_ℝ) torusMeasure :=
      hi1.add (hi2.const_mul (2 * s))
    rw [hpt, integral_add hi12 (hi3.const_mul (s ^ 2)),
      integral_add hi1 (hi2.const_mul (2 * s)), integral_const_mul, integral_const_mul]
    simp only [real_inner_self_eq_norm_sq]
  have hc1 : δ ^ 2 * Λ ^ 2 * (∫ z, ⟪torusGrad φ z, torusGrad dφ z⟫_ℝ ∂torusMeasure) =
      -Λ * ∫ z, φ z * dn z ∂torusMeasure := by
    rw [integral_torusGrad_inner hφ hdφ.torusGrad]
    have hlap : (fun z ↦ δ ^ 2 * Λ ^ 2 * (φ z * torusDiv (torusGrad dφ) z)) =
        fun z ↦ Λ * (φ z * dn z) -
          (Λ * (((2 * Real.pi) ^ 2)⁻¹ * ∫ w, dn w ∂torusMeasure)) * φ z := by
      ext z
      have hsol := poissonPotential_solves_vp_poisson hδ hΛ hdn z
      rw [torusLaplacian_def] at hsol
      rw [torusDiv_def]
      simp only [torusGrad_apply] at hsol ⊢
      dsimp only [dφ] at hsol ⊢
      linarith [congrArg (fun x ↦ Λ * φ z * x) hsol]
    calc δ ^ 2 * Λ ^ 2 * -(∫ z, φ z * torusDiv (torusGrad dφ) z ∂torusMeasure)
        = -(∫ z, δ ^ 2 * Λ ^ 2 * (φ z * torusDiv (torusGrad dφ) z) ∂torusMeasure) := by
          rw [integral_const_mul]; ring
      _ = -(∫ z, (Λ * (φ z * dn z) -
            (Λ * (((2 * Real.pi) ^ 2)⁻¹ * ∫ w, dn w ∂torusMeasure)) * φ z) ∂torusMeasure) := by
          rw [hlap]
      _ = -Λ * ∫ z, φ z * dn z ∂torusMeasure := by
          rw [integral_sub ((hφ.mul_fun hdn).const_mul Λ).integrable
            (hφ.const_mul _).integrable, integral_const_mul, integral_const_mul,
            integral_poissonPotential_eq_zero δ Λ hn]
          ring
  have hd_poly : HasDerivAt
      (fun s : ℝ ↦ δ ^ 2 * Λ ^ 2 * 2⁻¹ *
        ((∫ z, ‖torusGrad φ z‖ ^ 2 ∂torusMeasure) +
          (2 * s) * (∫ z, ⟪torusGrad φ z, torusGrad dφ z⟫_ℝ ∂torusMeasure) +
          s ^ 2 * (∫ z, ‖torusGrad dφ z‖ ^ 2 ∂torusMeasure)))
      (δ ^ 2 * Λ ^ 2 * (∫ z, ⟪torusGrad φ z, torusGrad dφ z⟫_ℝ ∂torusMeasure)) 0 := by
    have hd1 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul 2
    have hd2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) 0 0 := by
      simpa using hasDerivAt_pow 2 (0 : ℝ)
    have hsum := (((hasDerivAt_const (0 : ℝ) (∫ z, ‖torusGrad φ z‖ ^ 2 ∂torusMeasure)).add
      (hd1.mul_const (∫ z, ⟪torusGrad φ z, torusGrad dφ z⟫_ℝ ∂torusMeasure))).add
      (hd2.mul_const (∫ z, ‖torusGrad dφ z‖ ^ 2 ∂torusMeasure))).const_mul
      (δ ^ 2 * Λ ^ 2 * 2⁻¹)
    convert hsum using 1
    ring
  simp only [hquad]
  rwa [hc1] at hd_poly

/-- Functional derivative of `vpHamiltonian`: for $\delta \neq 0$, $\Lambda \neq 0$, and
Schwartz-in-velocity $f$, $\delta \mathcal{H}_{\mathrm{VP}} / \delta f =
\frac{1}{2}|\bm{v}|^2 - \Lambda \widehat{\varphi}(\int f\,d\bm{v})$. -/
theorem hasVPFuncDeriv_vpHamiltonian {δ Λ : ℝ} (hδ : δ ≠ 0) (hΛ : Λ ≠ 0)
    {f : PhaseFn} (hf : IsSchwartzPhase f) :
    HasVPFuncDeriv (vpHamiltonian δ Λ) f
      (fun z v ↦ 2⁻¹ * ‖v‖ ^ 2 - Λ * poissonPotential δ Λ (velDensity f) z) := by
  let φ := poissonPotential δ Λ (velDensity f)
  have hφ : IsSmoothTorus φ := hf.isSmoothTorus_velDensity.poissonPotential δ Λ
  refine ⟨(isPolyGrowthPhase_norm_sq.const_mul 2⁻¹).sub
    (hφ.const_mul Λ).isPolyGrowthPhase_spatial, fun δf hδf ↦ ?_⟩
  have hkin_lin := hasVPFuncDeriv_linear (isPolyGrowthPhase_norm_sq.const_mul 2⁻¹) hf |>.2 δf hδf
  have hkin_eq : (fun s : ℝ ↦ 2⁻¹ * ∫ z, ∫ v, ‖v‖ ^ 2 * (f + s • δf) z v ∂volume ∂torusMeasure) =
      fun s : ℝ ↦ ∫ z, ∫ v, (2⁻¹ * ‖v‖ ^ 2) * (f + s • δf) z v ∂volume ∂torusMeasure := by
    ext s
    rw [← integral_const_mul]
    congr 1; ext z
    rw [← integral_const_mul]
    congr 1; ext v; ring
  have hd_kin : HasDerivAt
      (fun s : ℝ ↦ 2⁻¹ * ∫ z, ∫ v, ‖v‖ ^ 2 * (f + s • δf) z v ∂volume ∂torusMeasure)
      (∫ z, ∫ v, (2⁻¹ * ‖v‖ ^ 2) * δf z v ∂volume ∂torusMeasure) 0 := by
    rwa [hkin_eq]
  have hdens : ∀ s : ℝ, velDensity (f + s • δf) =
      fun w ↦ velDensity f w + s * velDensity δf w := fun s ↦ by
    ext w
    simp only [velDensity_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [integral_add (hf.integrable_vel w) ((hδf.integrable_vel w).const_mul s),
      integral_const_mul]
  have hd_elec : HasDerivAt
      (fun s : ℝ ↦ δ ^ 2 * Λ ^ 2 * 2⁻¹ *
        ∫ z, ‖torusGrad (poissonPotential δ Λ (velDensity (f + s • δf))) z‖ ^ 2 ∂torusMeasure)
      (-Λ * ∫ z, φ z * velDensity δf z ∂torusMeasure) 0 := by
    simpa only [hdens] using
      hasDerivAt_electrostaticEnergy hδ hΛ hf.isSmoothTorus_velDensity
        hδf.isSmoothTorus_velDensity
  have hcomb := hd_kin.add hd_elec
  have hint_eq : (∫ z, ∫ v, (2⁻¹ * ‖v‖ ^ 2) * δf z v ∂volume ∂torusMeasure) +
      (-Λ * ∫ z, φ z * velDensity δf z ∂torusMeasure) =
      ∫ z, ∫ v, (2⁻¹ * ‖v‖ ^ 2 - Λ * φ z) * δf z v ∂volume ∂torusMeasure := by
    have hs1 := (isPolyGrowthPhase_norm_sq.const_mul 2⁻¹).mul_isSchwartzPhase hδf
    have hs2 := (hφ.const_mul Λ).mul_isSchwartzPhase hδf
    have helec_fub : -Λ * (∫ z, φ z * velDensity δf z ∂torusMeasure) =
        -(∫ z, ∫ v, (Λ * φ z) * δf z v ∂volume ∂torusMeasure) := by
      rw [neg_mul, ← integral_const_mul]
      congr 1; congr 1; ext z
      simp [velDensity_def, ← integral_const_mul, mul_assoc]
    rw [helec_fub, ← sub_eq_add_neg,
      ← integral_sub hs1.isSmoothTorus_integral.integrable hs2.isSmoothTorus_integral.integrable]
    congr 1; ext z
    rw [← integral_sub (hs1.integrable_vel z) (hs2.integrable_vel z)]
    congr 1; ext v; ring
  rw [hint_eq] at hcomb
  exact hcomb

theorem vpFuncDeriv_vpHamiltonian {δ Λ : ℝ} (hδ : δ ≠ 0) (hΛ : Λ ≠ 0)
    {f : PhaseFn} (hf : IsSchwartzPhase f) :
    vpFuncDeriv (vpHamiltonian δ Λ) f =
      fun z v ↦ 2⁻¹ * ‖v‖ ^ 2 - Λ * poissonPotential δ Λ (velDensity f) z :=
  (hasVPFuncDeriv_vpHamiltonian hδ hΛ hf).vpFuncDeriv_eq

/-- Covector form of the Vlasov-Poisson bracket (`manuscript.tex:177`)
$\int \{\delta F / \delta f, \delta G / \delta f\}_0\,f\,d\bm{v}\,d\bm{q}$. -/
def vpBracketCovec (ε : ℝ) (B : Torus2 → ℝ) (δF δG f : PhaseFn) : ℝ :=
  ∫ z, ∫ v, singleParticleBracket ε B δF δG z v * f z v ∂volume ∂torusMeasure

theorem vpBracketCovec_def (ε : ℝ) (B : Torus2 → ℝ) (δF δG f : PhaseFn) :
    vpBracketCovec ε B δF δG f =
      ∫ z, ∫ v, singleParticleBracket ε B δF δG z v * f z v ∂volume ∂torusMeasure := by rfl

/-- Functional Vlasov-Poisson Poisson bracket (`manuscript.tex:176-177`) on
$\mathcal{P}_{\mathrm{VP}}$. -/
def vpBracket (ε : ℝ) (B : Torus2 → ℝ) (F G : PhaseFn → ℝ) (f : PhaseFn) : ℝ :=
  vpBracketCovec ε B (vpFuncDeriv F f) (vpFuncDeriv G f) f

theorem vpBracket_def (ε : ℝ) (B : Torus2 → ℝ) (F G : PhaseFn → ℝ) (f : PhaseFn) :
    vpBracket ε B F G f =
      vpBracketCovec ε B (vpFuncDeriv F f) (vpFuncDeriv G f) f := by rfl

/-- Equivalence of `vpBracketCovec` with the expanded two-integral formula
(`manuscript.tex:176`). -/
theorem vpBracketCovec_eq_two_integrals (ε : ℝ) {B : Torus2 → ℝ} (hB : IsSmoothTorus B)
    {δF δG f : PhaseFn} (hδF : IsPolyGrowthPhase δF) (hδG : IsPolyGrowthPhase δG)
    (hf : IsSchwartzPhase f) :
    vpBracketCovec ε B δF δG f =
      ε * (∫ z, ∫ v, (⟪phaseSpatialGrad δF z v, velGrad δG z v⟫_ℝ -
          ⟪phaseSpatialGrad δG z v, velGrad δF z v⟫_ℝ) * f z v ∂volume ∂torusMeasure) +
        ∫ z, ∫ v, B z * ⟪velGrad δF z v, rotJ (velGrad δG z v)⟫_ℝ * f z v
          ∂volume ∂torusMeasure := by
  let p1 : PhaseFn := fun z v ↦
    (⟪phaseSpatialGrad δF z v, velGrad δG z v⟫_ℝ -
      ⟪phaseSpatialGrad δG z v, velGrad δF z v⟫_ℝ) * f z v
  let p2 : PhaseFn := fun z v ↦ B z * ⟪velGrad δF z v, rotJ (velGrad δG z v)⟫_ℝ * f z v
  have hp1 : IsSchwartzPhase p1 := by
    have heq : p1 = fun z v ↦
        ((phaseSpatialPartial 0 δF z v * velPartial 0 δG z v +
            phaseSpatialPartial 1 δF z v * velPartial 1 δG z v) -
          (phaseSpatialPartial 0 δG z v * velPartial 0 δF z v +
            phaseSpatialPartial 1 δG z v * velPartial 1 δF z v)) * f z v := by
      ext z v; simp [p1, inner_vec2_eq]
    rw [heq]
    exact (((((hδF.phaseSpatialPartial 0).mul (hδG.velPartial 0)).add
        ((hδF.phaseSpatialPartial 1).mul (hδG.velPartial 1))).sub
        (((hδG.phaseSpatialPartial 0).mul (hδF.velPartial 0)).add
          ((hδG.phaseSpatialPartial 1).mul (hδF.velPartial 1)))).mul_isSchwartzPhase hf)
  have hp2 : IsSchwartzPhase p2 := by
    have heq : p2 = fun z v ↦
        B z * ((-velPartial 0 δF z v * velPartial 1 δG z v +
          velPartial 1 δF z v * velPartial 0 δG z v) * f z v) := by
      ext z v; simp [p2, inner_vec2_eq]; ring
    rw [heq]
    exact hB.mul_isSchwartzPhase
      ((((hδF.velPartial 0).neg.mul (hδG.velPartial 1)).add
        ((hδF.velPartial 1).mul (hδG.velPartial 0))).mul_isSchwartzPhase hf)
  rw [vpBracketCovec_def]
  have hfun : (fun z ↦ ∫ v, singleParticleBracket ε B δF δG z v * f z v) =
      fun z ↦ ε * (∫ v, p1 z v) + ∫ v, p2 z v := by
    ext z
    have hpt : (fun v ↦ singleParticleBracket ε B δF δG z v * f z v) =
        fun v ↦ ε * p1 z v + p2 z v := by
      ext v; simp only [singleParticleBracket_apply, p1, p2]; ring
    rw [hpt, integral_add ((hp1.integrable_vel z).const_mul ε) (hp2.integrable_vel z),
      integral_const_mul]
  rw [hfun, integral_add (hp1.isSmoothTorus_integral.const_mul ε).integrable
    hp2.isSmoothTorus_integral.integrable, integral_const_mul]

theorem vpBracketCovec_skew (ε : ℝ) (B : Torus2 → ℝ) (δF δG f : PhaseFn) :
    vpBracketCovec ε B δF δG f = -vpBracketCovec ε B δG δF f := by
  simp only [vpBracketCovec_def, singleParticleBracket_skew ε B δF δG, neg_mul, integral_neg]

theorem vpBracket_skew (ε : ℝ) (B : Torus2 → ℝ) (F G : PhaseFn → ℝ) (f : PhaseFn) :
    vpBracket ε B F G f = -vpBracket ε B G F f :=
  vpBracketCovec_skew ε B (vpFuncDeriv F f) (vpFuncDeriv G f) f

private lemma singleParticleBracket_energy_pot (ε Λ : ℝ) (B : Torus2 → ℝ)
    {φ : Torus2 → ℝ} (hφ : IsSmoothTorus φ) (f : PhaseFn)
    (z : Torus2) (v : Vec2) :
    singleParticleBracket ε B (fun w ξ ↦ 2⁻¹ * ‖ξ‖ ^ 2 - Λ * φ w) f z v =
      -(ε * ⟪v, phaseSpatialGrad f z v⟫_ℝ +
        ⟪(ε * Λ) • torusGrad φ z + B z • rotJ v, velGrad f z v⟫_ℝ) := by
  let E : PhaseFn := fun w ξ ↦ 2⁻¹ * ‖ξ‖ ^ 2 - Λ * φ w
  have hvE : ∀ i : Fin 2, velPartial i E z v = v i := fun i ↦ by
    rw [velPartial_def]
    have hd : HasDerivAt (fun s : ℝ ↦ E z (v + s • EuclideanSpace.single i 1)) (v i) 0 := by
      fin_cases i
      · change HasDerivAt (fun s : ℝ ↦ E z (v + s • EuclideanSpace.single (0 : Fin 2) 1)) (v 0) 0
        have hpt : (fun s : ℝ ↦ E z (v + s • EuclideanSpace.single (0 : Fin 2) 1)) =
            fun s : ℝ ↦ 2⁻¹ * ((v 0 + s) ^ 2 + v 1 ^ 2) - Λ * φ z := by
          ext s; simp [E, norm_sq_vec2_eq]
        rw [hpt]
        have h1 : HasDerivAt (fun s : ℝ ↦ (v 0 + s) ^ 2) (2 * (v 0 + 0) * 1) 0 :=
          ((hasDerivAt_id (0 : ℝ)).const_add (v 0)).pow 2 |>.congr_deriv (by simp)
        simpa using ((h1.add_const (v 1 ^ 2)).const_mul 2⁻¹).sub_const (Λ * φ z)
      · change HasDerivAt (fun s : ℝ ↦ E z (v + s • EuclideanSpace.single (1 : Fin 2) 1)) (v 1) 0
        have hpt : (fun s : ℝ ↦ E z (v + s • EuclideanSpace.single (1 : Fin 2) 1)) =
            fun s : ℝ ↦ 2⁻¹ * (v 0 ^ 2 + (v 1 + s) ^ 2) - Λ * φ z := by
          ext s; simp [E, norm_sq_vec2_eq]
        rw [hpt]
        have h1 : HasDerivAt (fun s : ℝ ↦ (v 1 + s) ^ 2) (2 * (v 1 + 0) * 1) 0 :=
          ((hasDerivAt_id (0 : ℝ)).const_add (v 1)).pow 2 |>.congr_deriv (by simp)
        simpa using (((hasDerivAt_const (0 : ℝ) (v 0 ^ 2)).add h1).const_mul 2⁻¹).sub_const
          (Λ * φ z)
    exact hd.deriv
  have hpE : ∀ i : Fin 2, phaseSpatialPartial i E z v = -Λ * torusPartial i φ z := fun i ↦ by
    dsimp [E]
    rw [phaseSpatialPartial_def,
      torusPartial_sub (isSmoothTorus_const _) (hφ.const_mul Λ),
      torusPartial_const, torusPartial_const_mul]
    ring
  change singleParticleBracket ε B E f z v = _
  rw [singleParticleBracket_eq_partials, hvE 0, hvE 1, hpE 0, hpE 1]
  simp only [inner_vec2_eq, phaseSpatialGrad_apply, velGrad_apply, PiLp.add_apply,
    PiLp.smul_apply, torusGrad_apply, rotJ_apply_zero, rotJ_apply_one, smul_eq_mul]
  ring

/-- Equivalence of Hamilton's equations on $\mathcal{P}_{\mathrm{VP}}$ with the dimensionless
Vlasov-Poisson PDE (`VP_vlasov` + `VP_poisson`, `manuscript.tex:158-159, 172-178`). -/
theorem vp_hamilton_eq_iff_vpVlasovResidual_eq_zero {ε Λ δ : ℝ} (hδ : δ ≠ 0) (hΛ : Λ ≠ 0)
    {B : Torus2 → ℝ} (hB : IsSmoothTorus B) {f : ℝ → PhaseFn} (t : ℝ)
    (hf : IsSchwartzPhase (f t)) :
    (IsSchwartzPhase (fun z v ↦ deriv (fun s ↦ f s z v) t) ∧
      ∀ χ : PhaseFn, IsPolyGrowthPhase χ →
        vpBracketCovec ε B χ (vpFuncDeriv (vpHamiltonian δ Λ) (f t)) (f t) =
          ∫ z, ∫ v, χ z v * deriv (fun s ↦ f s z v) t ∂volume ∂torusMeasure) ↔
      ∀ z v, vpVlasovResidual ε Λ B f
        (fun s ↦ poissonPotential δ Λ (velDensity (f s))) t z v = 0 := by
  let φ := poissonPotential δ Λ (velDensity (f t))
  have hφ : IsSmoothTorus φ := hf.isSmoothTorus_velDensity.poissonPotential δ Λ
  let rhs : PhaseFn := fun z v ↦
    -(ε * ⟪v, phaseSpatialGrad (f t) z v⟫_ℝ +
      ⟪(ε * Λ) • torusGrad φ z + B z • rotJ v, velGrad (f t) z v⟫_ℝ)
  have hrhs_eq : singleParticleBracket ε B (vpFuncDeriv (vpHamiltonian δ Λ) (f t)) (f t) = rhs := by
    rw [vpFuncDeriv_vpHamiltonian hδ hΛ hf]
    exact funext₂ (singleParticleBracket_energy_pot ε Λ B hφ (f t))
  have hrhs_schwartz : IsSchwartzPhase rhs := by
    rw [← hrhs_eq]
    rw [vpFuncDeriv_vpHamiltonian hδ hΛ hf]
    exact ((isPolyGrowthPhase_norm_sq.const_mul 2⁻¹).sub
      (hφ.const_mul Λ).isPolyGrowthPhase_spatial).singleParticleBracket_schwartz_right ε hB hf
  have hibp : ∀ χ : PhaseFn, IsPolyGrowthPhase χ →
      vpBracketCovec ε B χ (vpFuncDeriv (vpHamiltonian δ Λ) (f t)) (f t) =
        ∫ z, ∫ v, χ z v * rhs z v ∂volume ∂torusMeasure := fun χ hχ ↦ by
    rw [vpBracketCovec_def,
      integral_singleParticleBracket_mul_eq ε hB hχ ?_ hf, hrhs_eq]
    rw [vpFuncDeriv_vpHamiltonian hδ hΛ hf]
    exact (isPolyGrowthPhase_norm_sq.const_mul 2⁻¹).sub
      (hφ.const_mul Λ).isPolyGrowthPhase_spatial
  constructor
  · rintro ⟨hdt, hham⟩ z v
    have horth : ∀ δϱ : PhaseFn, IsSchwartzPhase δϱ →
        (∫ w, ∫ ξ, (deriv (fun s ↦ f s w ξ) t - rhs w ξ) * δϱ w ξ ∂volume ∂torusMeasure) = 0 := by
      intro δϱ hδϱ
      have h1 := hham δϱ hδϱ.isPolyGrowthPhase
      rw [hibp δϱ hδϱ.isPolyGrowthPhase] at h1
      have hs1 := hδϱ.isPolyGrowthPhase.mul_isSchwartzPhase hdt
      have hs2 := hδϱ.isPolyGrowthPhase.mul_isSchwartzPhase hrhs_schwartz
      have hin : (fun w ↦ ∫ ξ, (deriv (fun s ↦ f s w ξ) t - rhs w ξ) * δϱ w ξ) =
          fun w ↦ (∫ ξ, δϱ w ξ * deriv (fun s ↦ f s w ξ) t) - ∫ ξ, δϱ w ξ * rhs w ξ := by
        ext w
        have hpt : (fun ξ ↦ (deriv (fun s ↦ f s w ξ) t - rhs w ξ) * δϱ w ξ) =
            fun ξ ↦ δϱ w ξ * deriv (fun s ↦ f s w ξ) t - δϱ w ξ * rhs w ξ := by ext ξ; ring
        rw [hpt, integral_sub (hs1.integrable_vel w) (hs2.integrable_vel w)]
      rw [hin, integral_sub hs1.isSmoothTorus_integral.integrable
        hs2.isSmoothTorus_integral.integrable, ← h1, sub_self]
    have hzero := eq_zero_of_phase_integral_mul_eq_zero
      ((hdt.sub hrhs_schwartz).isPolyGrowthPhase) horth z v
    rw [vpVlasovResidual_def]
    dsimp [rhs, φ] at hzero
    linarith
  · intro hres
    have hdt_eq : (fun z v ↦ deriv (fun s ↦ f s z v) t) = rhs := by
      ext z v
      have hz := hres z v
      rw [vpVlasovResidual_def] at hz
      dsimp [rhs, φ]
      linarith
    refine ⟨by rwa [hdt_eq], fun χ hχ ↦ ?_⟩
    rw [hibp χ hχ]
    congr 1; ext z; congr 1; ext v
    exact congrArg (fun x ↦ χ z v * x) (congr_fun (congr_fun hdt_eq z) v).symm

end Papers.arxiv_2506_21415
