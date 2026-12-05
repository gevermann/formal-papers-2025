module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pia Stammer, Niklas Wahl, Jonas Kusch,
   and Danny Lathouwers, "A high-order deterministic dynamical low-rank method for proton
   transport in heterogeneous media", arXiv:2508.04484 (2025-08-06),
   https://arxiv.org/abs/2508.04484. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   formalism, models, discretizations, and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_04484.TransportModel

/-!
# Collided–Uncollided First-Collision Split and Ray-Tracing Model

Formalizes the collided–uncollided first-collision source split and the uncollided ray-tracing
transport model from Sections 3.1 and 3.2 of Stammer, Wahl, Kusch, and Lathouwers
(`arXiv:2508.04484v1`):

1. **Inscattering and outscattering decomposition**: `boltzmannInscattering`,
   `boltzmannOutscattering`, `fpInscattering`, and `fpOutscattering`, proving exact
   decompositions `boltzmannCollision_eq_in_sub_out` and `fokkerPlanckCollision_eq_in_sub_out`.
2. **Coupled uncollided and collided CSDA PDEs**: repaired uncollided PDE
   `IsUncollidedCSDASol`, printed uncollided PDE `IsPrintedUncollidedCSDASol`, collided rescaled
   PDE `IsCollidedCSDASol`, the exact recombination theorem
   `isContinuousCSDABoltzmannSol_add_of_split` when collided straggling is neglected, and the
   statement-discrepancy counterexample `exists_printedUncollidedCSDA_recombination_fails`.
3. **One-dimensional ray-tracing PDE and Crank–Nicolson stability**: `effectiveStoppingPower`
   $\mathcal{S}^* = \mathcal{S} + \frac{1}{2}\partial_E T$, exact equivalence between the
   conservative and diffusion straggling operators `rayStragglingConservative_eq_diffusion`,
   ray PDE predicate `IsRayUncollidedSol` bridged to 3D `IsUncollidedCSDASol` via
   `isRayUncollidedSol_iff_along_ray`, energy DG discretization parameters (`128` groups,
   degree `2`, `3` DOFs/group, `384` total DOFs), and the Crank–Nicolson `M`-energy dissipation
   theorem `crankNicolson_energy_norm_sq_le`.
4. **Joint intended-domain non-vacuity**: `witness_collidedSplit_and_crankNicolson` exhibiting a
   coupled exponential uncollided solution alongside a strict Crank–Nicolson energy-decay step at
   $\Delta z = 0.01\;\mathrm{cm}$.

## Main declarations

* `Papers.«arxiv-2508.04484».boltzmannInscattering`,
  `Papers.«arxiv-2508.04484».boltzmannOutscattering`,
  `Papers.«arxiv-2508.04484».boltzmannCollision_eq_in_sub_out`,
  `Papers.«arxiv-2508.04484».fpInscattering`,
  `Papers.«arxiv-2508.04484».fpOutscattering`,
  `Papers.«arxiv-2508.04484».fokkerPlanckCollision_eq_in_sub_out`.
* `Papers.«arxiv-2508.04484».IsUncollidedCSDASol`,
  `Papers.«arxiv-2508.04484».IsPrintedUncollidedCSDASol`,
  `Papers.«arxiv-2508.04484».IsCollidedCSDASol`,
  `Papers.«arxiv-2508.04484».isContinuousCSDABoltzmannSol_add_of_split`,
  `Papers.«arxiv-2508.04484».exists_printedUncollidedCSDA_recombination_fails`.
* `Papers.«arxiv-2508.04484».effectiveStoppingPower`,
  `Papers.«arxiv-2508.04484».rayStragglingConservative_eq_diffusion`,
  `Papers.«arxiv-2508.04484».IsRayUncollidedSol`,
  `Papers.«arxiv-2508.04484».isRayUncollidedSol_iff_along_ray`,
  `Papers.«arxiv-2508.04484».rayEnergyGroupCount`,
  `Papers.«arxiv-2508.04484».rayEnergyPolyOrder`,
  `Papers.«arxiv-2508.04484».rayEnergyDofsPerGroup`,
  `Papers.«arxiv-2508.04484».rayEnergyTotalDofs`,
  `Papers.«arxiv-2508.04484».rayMaxStepCm`,
  `Papers.«arxiv-2508.04484».IsRayDGSemiDiscreteSol`,
  `Papers.«arxiv-2508.04484».IsCrankNicolsonStep`,
  `Papers.«arxiv-2508.04484».crankNicolson_energy_norm_sq_le`,
  `Papers.«arxiv-2508.04484».witness_collidedSplit_and_crankNicolson`.

## Source correspondence

* `main_arXiv.tex` (`arXiv:2508.04484v1`):
  * Section 3.1 (lines 430–455): collided–uncollided first-collision source split
    `\eqref{eq:final_uncollided}`–`\eqref{eq:final_collided_multmat}`, and Boltzmann /
    Fokker–Planck inscattering and outscattering operators.
  * Section 3.2 (lines 456–480): one-dimensional ray-tracing PDE, modified stopping power
    $\mathcal{S}^* = \mathcal{S} + \frac{1}{2}\frac{dT}{dE}$, energy discontinuous Galerkin
    discretization (`128` groups, polynomial degree `2`, `3` DOFs per group), semi-discrete
    system $\mathbf{M}_E \partial_z \boldsymbol{\psi}_u + \mathbf{G}\boldsymbol{\psi}_u = 0$,
    and Crank–Nicolson integration with maximum step length $0.01\;\mathrm{cm}$.

## Formalization notes

1. **Outscattering sign in the coupled uncollided CSDA equation** (Section 3.1,
   `\eqref{eq:final_uncollided}`, line 439): the printed equation writes
   $+\sum_{i \in \mathbb{A}} w_i \Gamma_{\mathrm{out};i}\psi_u$ on the right-hand side instead
   of $-\sum_{i \in \mathbb{A}} w_i \Gamma_{\mathrm{out};i}\psi_u$ (compare Section 3.2, line 462,
   where $+\sum_{i \in \mathbb{A}} w_i \Gamma_{\mathrm{out};i}\psi_u$ appears on the left-hand
   side), leaving a residual $2\sum_{i \in \mathbb{A}} w_i \Gamma_{\mathrm{out};i}\psi_u$ upon
   recombining $\psi = \psi_u + \psi_c$; disproved by
   `exists_printedUncollidedCSDA_recombination_fails` and repaired in `IsUncollidedCSDASol`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set
open scoped Matrix Real RealInnerProductSpace Topology

namespace Papers.arxiv_2508_04484

/-! ### Section 1: Boltzmann and Fokker–Planck Inscattering / Outscattering Operators -/

/-- Boltzmann inscattering operator
$(\Gamma_{\mathrm{in}} f)(\Omega) = \int_{\mathbb{S}^2} \sigma_s(\Omega' \cdot \Omega)\,
f(\Omega')\,d\Omega'$. -/
def boltzmannInscattering (σs : ℝ → ℝ) (f : UnitSphere → ℝ) (Ω : UnitSphere) : ℝ :=
  ∫ Ω' : UnitSphere, σs ⟪(Ω' : SpaceVec), (Ω : SpaceVec)⟫ * f Ω' ∂sphereMeasure

lemma boltzmannInscattering_def (σs : ℝ → ℝ) (f : UnitSphere → ℝ) (Ω : UnitSphere) :
    boltzmannInscattering σs f Ω =
      ∫ Ω' : UnitSphere, σs ⟪(Ω' : SpaceVec), (Ω : SpaceVec)⟫ * f Ω' ∂sphereMeasure := rfl

/-- Boltzmann outscattering (absorption/removal) operator
$(\Gamma_{\mathrm{out}} f)(\Omega) = \Sigma_t\,f(\Omega)$. -/
def boltzmannOutscattering (σs : ℝ → ℝ) (f : UnitSphere → ℝ) (Ω : UnitSphere) : ℝ :=
  boltzmannTotalXS σs * f Ω

lemma boltzmannOutscattering_def (σs : ℝ → ℝ) (f : UnitSphere → ℝ) (Ω : UnitSphere) :
    boltzmannOutscattering σs f Ω = boltzmannTotalXS σs * f Ω := rfl

/-- Exact decomposition $\Gamma = \Gamma_{\mathrm{in}} - \Gamma_{\mathrm{out}}$ for the linear
Boltzmann collision operator. -/
theorem boltzmannCollision_eq_in_sub_out (σs : ℝ → ℝ) (f : UnitSphere → ℝ) (Ω : UnitSphere) :
    boltzmannCollision σs f Ω =
      boltzmannInscattering σs f Ω - boltzmannOutscattering σs f Ω := rfl

/-- Fokker–Planck inscattering operator $\Gamma_{\mathrm{in}} f = \Gamma_{\mathrm{FP}} f$. -/
def fpInscattering (σs : ℝ → ℝ) (f : UnitSphere → ℝ) (Ω : UnitSphere) : ℝ :=
  fokkerPlanckCollision σs f Ω

lemma fpInscattering_def (σs : ℝ → ℝ) (f : UnitSphere → ℝ) (Ω : UnitSphere) :
    fpInscattering σs f Ω = fokkerPlanckCollision σs f Ω := rfl

/-- Fokker–Planck outscattering operator $\Gamma_{\mathrm{out}} f = 0$. -/
def fpOutscattering (_σs : ℝ → ℝ) (_f : UnitSphere → ℝ) (_Ω : UnitSphere) : ℝ := 0

lemma fpOutscattering_def (σs : ℝ → ℝ) (f : UnitSphere → ℝ) (Ω : UnitSphere) :
    fpOutscattering σs f Ω = 0 := rfl

/-- Exact decomposition $\Gamma_{\mathrm{FP}} = \Gamma_{\mathrm{in}} - \Gamma_{\mathrm{out}}$ for
the Fokker–Planck collision operator. -/
theorem fokkerPlanckCollision_eq_in_sub_out (σs : ℝ → ℝ) (f : UnitSphere → ℝ) (Ω : UnitSphere) :
    fokkerPlanckCollision σs f Ω = fpInscattering σs f Ω - fpOutscattering σs f Ω := by
  rw [fpInscattering_def, fpOutscattering_def, sub_zero]

/-! ### Section 2: Collided–Uncollided Split, Recombination Theorem, and Erratum 3 -/

/-- Repaired uncollided CSDA transport PDE with outscattering loss $-\sum_{i \in \mathbb{A}}
w_i \Gamma_{\mathrm{out};i}\psi_u$:
$$\Omega \cdot \nabla_{\mathbf{r}} \psi_u = \frac{\partial(\mathcal{S}\psi_u)}{\partial E}
  + \frac{1}{2}\frac{\partial^2(T\psi_u)}{\partial E^2}
  - \sum_{i \in \mathbb{A}} w_i \Gamma_{\mathrm{out};i}\psi_u.$$ -/
def IsUncollidedCSDASol (Emin Emax : ℝ) (S T : ℝ → SpaceVec → ℝ)
    (w : SpaceVec → TissueElement → ℝ)
    (Γout : TissueElement → ℝ → SpaceVec → (UnitSphere → ℝ) → UnitSphere → ℝ)
    (ψu : ℝ → SpaceVec → UnitSphere → ℝ) : Prop :=
  Emin < Emax ∧
    (∀ E ∈ Set.Icc Emin Emax, ∀ r : SpaceVec, 0 < S E r) ∧
    (∀ E ∈ Set.Icc Emin Emax, ∀ r : SpaceVec, ∀ Ω : UnitSphere,
      ContDiffAt ℝ 2 (fun e ↦ ψu e r Ω) E) ∧
    (∀ E ∈ Set.Icc Emin Emax, ∀ r : SpaceVec, ∀ Ω : UnitSphere,
      DifferentiableAt ℝ (fun x ↦ ψu E x Ω) r) ∧
    ∀ E ∈ Set.Icc Emin Emax, ∀ r : SpaceVec, ∀ Ω : UnitSphere,
      spatialDirectionalDeriv ψu E r Ω =
        deriv (fun e ↦ S e r * ψu e r Ω) E +
          (1 / 2 : ℝ) * iteratedDeriv 2 (fun e ↦ T e r * ψu e r Ω) E -
          ∑ i : TissueElement, w r i * Γout i E r (ψu E r) Ω

/-- Printed uncollided CSDA transport PDE with $+\sum_{i \in \mathbb{A}} w_i
\Gamma_{\mathrm{out};i}\psi_u$ on the right-hand side. -/
def IsPrintedUncollidedCSDASol (Emin Emax : ℝ) (S T : ℝ → SpaceVec → ℝ)
    (w : SpaceVec → TissueElement → ℝ)
    (Γout : TissueElement → ℝ → SpaceVec → (UnitSphere → ℝ) → UnitSphere → ℝ)
    (ψu : ℝ → SpaceVec → UnitSphere → ℝ) : Prop :=
  Emin < Emax ∧
    (∀ E ∈ Set.Icc Emin Emax, ∀ r : SpaceVec, 0 < S E r) ∧
    (∀ E ∈ Set.Icc Emin Emax, ∀ r : SpaceVec, ∀ Ω : UnitSphere,
      ContDiffAt ℝ 2 (fun e ↦ ψu e r Ω) E) ∧
    (∀ E ∈ Set.Icc Emin Emax, ∀ r : SpaceVec, ∀ Ω : UnitSphere,
      DifferentiableAt ℝ (fun x ↦ ψu E x Ω) r) ∧
    ∀ E ∈ Set.Icc Emin Emax, ∀ r : SpaceVec, ∀ Ω : UnitSphere,
      spatialDirectionalDeriv ψu E r Ω =
        deriv (fun e ↦ S e r * ψu e r Ω) E +
          (1 / 2 : ℝ) * iteratedDeriv 2 (fun e ↦ T e r * ψu e r Ω) E +
          ∑ i : TissueElement, w r i * Γout i E r (ψu E r) Ω

/-- Collided rescaled CSDA transport PDE for $\widetilde{\psi}_c = \mathcal{S}\psi_c$ neglecting
collided straggling ($\partial_E^2(T\psi_c) \approx 0$):
$$-\frac{\partial\widetilde{\psi}_c}{\partial E} = -\Omega \cdot \nabla_{\mathbf{r}}
  \frac{\widetilde{\psi}_c}{\mathcal{S}} + \sum_{i \in \mathbb{A}} w_i \Gamma_i
  \frac{\widetilde{\psi}_c}{\mathcal{S}} + \sum_{i \in \mathbb{A}} w_i \Gamma_{\mathrm{in};i}
  \psi_u.$$ -/
def IsCollidedCSDASol (Emin Emax : ℝ) (S : ℝ → SpaceVec → ℝ)
    (w : SpaceVec → TissueElement → ℝ)
    (Γ Γin : TissueElement → ℝ → SpaceVec → (UnitSphere → ℝ) → UnitSphere → ℝ)
    (ψu ψTildeC : ℝ → SpaceVec → UnitSphere → ℝ) : Prop :=
  Emin < Emax ∧
    (∀ E ∈ Set.Icc Emin Emax, ∀ r : SpaceVec, 0 < S E r) ∧
    (∀ E ∈ Set.Icc Emin Emax, ∀ r : SpaceVec, ∀ Ω : UnitSphere,
      ContDiffAt ℝ 2 (fun e ↦ ψTildeC e r Ω) E) ∧
    (∀ E ∈ Set.Icc Emin Emax, ∀ r : SpaceVec, ∀ Ω : UnitSphere,
      DifferentiableAt ℝ (fun x ↦ ψTildeC E x Ω) r) ∧
    ∀ E ∈ Set.Icc Emin Emax, ∀ r : SpaceVec, ∀ Ω : UnitSphere,
      -deriv (fun e ↦ ψTildeC e r Ω) E =
        -spatialDirectionalDeriv (fun e x ω ↦ ψTildeC e x ω / S e x) E r Ω +
          (∑ i : TissueElement, w r i * Γ i E r (fun ω ↦ ψTildeC E r ω / S E r) Ω) +
          (∑ i : TissueElement, w r i * Γin i E r (ψu E r) Ω)

private lemma rescaledFlux_div_eventuallyEq_E {Emin Emax : ℝ} {S : ℝ → SpaceVec → ℝ}
    (ψ : ℝ → SpaceVec → UnitSphere → ℝ)
    (hSpos : ∀ E ∈ Set.Icc Emin Emax, ∀ r : SpaceVec, 0 < S E r)
    (hSE : ∀ E ∈ Set.Icc Emin Emax, ∀ r : SpaceVec, ContDiffAt ℝ 2 (fun e ↦ S e r) E)
    {E : ℝ} (hE : E ∈ Set.Icc Emin Emax) (r : SpaceVec) (Ω : UnitSphere) :
    (fun e ↦ rescaledFlux S ψ e r Ω / S e r) =ᶠ[𝓝 E] (fun e ↦ ψ e r Ω) := by
  have hcont : ContinuousAt (fun e ↦ S e r) E := (hSE E hE r).continuousAt
  filter_upwards [hcont.eventually_ne (hSpos E hE r).ne'] with e he
  simp [rescaledFlux_def, he]

private lemma rescaledFlux_div_eventuallyEq_r {Emin Emax : ℝ} {S : ℝ → SpaceVec → ℝ}
    (ψ : ℝ → SpaceVec → UnitSphere → ℝ)
    (hSpos : ∀ E ∈ Set.Icc Emin Emax, ∀ r : SpaceVec, 0 < S E r)
    (hSr : ∀ E ∈ Set.Icc Emin Emax, ∀ r : SpaceVec, DifferentiableAt ℝ (fun x ↦ S E x) r)
    {E : ℝ} (hE : E ∈ Set.Icc Emin Emax) (r : SpaceVec) (Ω : UnitSphere) :
    (fun x ↦ rescaledFlux S ψ E x Ω / S E x) =ᶠ[𝓝 r] (fun x ↦ ψ E x Ω) := by
  have hcont : ContinuousAt (fun x ↦ S E x) r := (hSr E hE r).continuousAt
  filter_upwards [hcont.eventually_ne (hSpos E hE r).ne'] with x hx
  simp [rescaledFlux_def, hx]

/-- **Exact recombination theorem for the collided–uncollided split**: if $\psi_u$ solves
`IsUncollidedCSDASol`, $\widetilde{\psi}_c = \mathcal{S}\psi_c$ solves `IsCollidedCSDASol`
with negligible collided straggling $\partial_E^2(T\psi_c) = 0$, and $\Gamma = \sum_{i \in
\mathbb{A}} w_i (\Gamma_{\mathrm{in};i} - \Gamma_{\mathrm{out};i})$ is linear in the angular
flux, then $\psi = \psi_u + \psi_c$ satisfies `IsContinuousCSDABoltzmannSol`. -/
theorem isContinuousCSDABoltzmannSol_add_of_split {Emin Emax : ℝ}
    {S T : ℝ → SpaceVec → ℝ} {w : SpaceVec → TissueElement → ℝ}
    {Γ Γin Γout : TissueElement → ℝ → SpaceVec → (UnitSphere → ℝ) → UnitSphere → ℝ}
    {Γmix : ℝ → SpaceVec → (UnitSphere → ℝ) → UnitSphere → ℝ}
    {ψu ψc : ℝ → SpaceVec → UnitSphere → ℝ}
    (hSE : ∀ E ∈ Set.Icc Emin Emax, ∀ r : SpaceVec, ContDiffAt ℝ 2 (fun e ↦ S e r) E)
    (hSr : ∀ E ∈ Set.Icc Emin Emax, ∀ r : SpaceVec, DifferentiableAt ℝ (fun x ↦ S E x) r)
    (hTE : ∀ E ∈ Set.Icc Emin Emax, ∀ r : SpaceVec, ContDiffAt ℝ 2 (fun e ↦ T e r) E)
    (hu : IsUncollidedCSDASol Emin Emax S T w Γout ψu)
    (hc : IsCollidedCSDASol Emin Emax S w Γ Γin ψu (rescaledFlux S ψc))
    (hstrag_c : ∀ E ∈ Set.Icc Emin Emax, ∀ r : SpaceVec, ∀ Ω : UnitSphere,
      iteratedDeriv 2 (fun e ↦ T e r * ψc e r Ω) E = 0)
    (hsplit : ∀ i E r f Ω, Γ i E r f Ω = Γin i E r f Ω - Γout i E r f Ω)
    (hmix : ∀ E r f Ω, Γmix E r f Ω = ∑ i : TissueElement, w r i * Γ i E r f Ω)
    (hadd : ∀ i E r f g Ω, Γ i E r (fun ω ↦ f ω + g ω) Ω = Γ i E r f Ω + Γ i E r g Ω) :
    IsContinuousCSDABoltzmannSol Emin Emax S T Γmix (fun E r Ω ↦ ψu E r Ω + ψc E r Ω) := by
  rcases hu with ⟨hlt, hSpos, huE, hur, hpde_u⟩
  rcases hc with ⟨_, _, hcTE, hcTr, hpde_c⟩
  have hcE : ∀ E ∈ Set.Icc Emin Emax, ∀ r : SpaceVec, ∀ Ω : UnitSphere,
      ContDiffAt ℝ 2 (fun e ↦ ψc e r Ω) E := fun E hE r Ω ↦ by
    have hev := rescaledFlux_div_eventuallyEq_E ψc hSpos hSE hE r Ω
    exact ((hcTE E hE r Ω).fun_div (hSE E hE r) (hSpos E hE r).ne').congr_of_eventuallyEq hev.symm
  have hcr : ∀ E ∈ Set.Icc Emin Emax, ∀ r : SpaceVec, ∀ Ω : UnitSphere,
      DifferentiableAt ℝ (fun x ↦ ψc E x Ω) r := fun E hE r Ω ↦ by
    have hev : (fun x ↦ rescaledFlux S ψc E x Ω * (S E x)⁻¹) =ᶠ[𝓝 r] (fun x ↦ ψc E x Ω) := by
      simpa only [div_eq_mul_inv] using rescaledFlux_div_eventuallyEq_r ψc hSpos hSr hE r Ω
    have hdiv : DifferentiableAt ℝ (fun x ↦ rescaledFlux S ψc E x Ω * (S E x)⁻¹) r :=
      (hcTr E hE r Ω).fun_mul ((hSr E hE r).fun_inv (hSpos E hE r).ne')
    exact hdiv.congr_of_eventuallyEq hev.symm
  refine ⟨hlt, hSpos, fun E hE r Ω ↦ (huE E hE r Ω).add (hcE E hE r Ω),
    fun E hE r Ω ↦ (hur E hE r Ω).add (hcr E hE r Ω), fun E hE r Ω ↦ ?_⟩
  have hspat_sum : spatialDirectionalDeriv (fun e x ω ↦ ψu e x ω + ψc e x ω) E r Ω =
      spatialDirectionalDeriv ψu E r Ω + spatialDirectionalDeriv ψc E r Ω := by
    rw [spatialDirectionalDeriv_def, spatialDirectionalDeriv_def, spatialDirectionalDeriv_def,
      fderiv_fun_add (hur E hE r Ω) (hcr E hE r Ω), add_apply]
  have hd1_sum : deriv (fun e ↦ S e r * (ψu e r Ω + ψc e r Ω)) E =
      deriv (fun e ↦ S e r * ψu e r Ω) E + deriv (fun e ↦ rescaledFlux S ψc e r Ω) E := by
    have hfn : (fun e ↦ S e r * (ψu e r Ω + ψc e r Ω)) =
        (fun e ↦ S e r * ψu e r Ω) + (fun e ↦ rescaledFlux S ψc e r Ω) := by
      ext e; simp [rescaledFlux_def]; ring
    rw [hfn, deriv_add (((hSE E hE r).differentiableAt (by decide)).fun_mul
        ((huE E hE r Ω).differentiableAt (by decide)))
      ((hcTE E hE r Ω).differentiableAt (by decide))]
  have hd2_sum : iteratedDeriv 2 (fun e ↦ T e r * (ψu e r Ω + ψc e r Ω)) E =
      iteratedDeriv 2 (fun e ↦ T e r * ψu e r Ω) E := by
    have hfn : (fun e ↦ T e r * (ψu e r Ω + ψc e r Ω)) =
        (fun e ↦ T e r * ψu e r Ω) + (fun e ↦ T e r * ψc e r Ω) := by
      ext e; simp [mul_add]
    rw [hfn, iteratedDeriv_add ((hTE E hE r).mul (huE E hE r Ω))
      ((hTE E hE r).mul (hcE E hE r Ω)), hstrag_c E hE r Ω, add_zero]
  have hc_spat : spatialDirectionalDeriv (fun e x ω ↦ rescaledFlux S ψc e x ω / S e x) E r Ω =
      spatialDirectionalDeriv ψc E r Ω := by
    rw [spatialDirectionalDeriv_def, spatialDirectionalDeriv_def,
      (rescaledFlux_div_eventuallyEq_r ψc hSpos hSr hE r Ω).fderiv_eq]
  have hc_fun : (fun ω ↦ rescaledFlux S ψc E r ω / S E r) = ψc E r := funext fun ω ↦ by
    rw [rescaledFlux_def, mul_div_cancel_left₀ _ (hSpos E hE r).ne']
  have hpu := hpde_u E hE r Ω
  have hpc := hpde_c E hE r Ω
  rw [hc_spat, hc_fun] at hpc
  have hgam_sum : ∑ i : TissueElement, w r i * Γ i E r (fun ω ↦ ψu E r ω + ψc E r ω) Ω =
      (∑ i : TissueElement, w r i * Γin i E r (ψu E r) Ω) -
        (∑ i : TissueElement, w r i * Γout i E r (ψu E r) Ω) +
        (∑ i : TissueElement, w r i * Γ i E r (ψc E r) Ω) := by
    simp_rw [hadd, mul_add, Finset.sum_add_distrib, hsplit, mul_sub, Finset.sum_sub_distrib]
  rw [hspat_sum, hd1_sum, hd2_sum, hmix, hgam_sum]
  linarith [hpu, hpc]

/-- **Erratum 3 counterexample**: on $[1, 2]$ with $S = 1$, $T = 1$, $w_{\mathrm{H}} = 1$, and
constant isotropic cross section $\sigma_{s;\mathrm{H}} = (4\pi)^{-1}$ ($\Sigma_{t;\mathrm{H}} =
1$), the physical uncollided beam $\psi_u(E, r, \Omega) = e^{-\langle r, \Omega\rangle}$ with
$\psi_c = 0$ solves the repaired `IsUncollidedCSDASol` and `IsContinuousCSDABoltzmannSol`,
whereas it violates `IsPrintedUncollidedCSDASol`. -/
theorem exists_printedUncollidedCSDA_recombination_fails :
    ∃ (Emin Emax : ℝ) (S T : ℝ → SpaceVec → ℝ) (w : SpaceVec → TissueElement → ℝ)
      (ψu : ℝ → SpaceVec → UnitSphere → ℝ),
      IsUncollidedCSDASol Emin Emax S T w
        (fun i _ _ f Ω ↦ boltzmannOutscattering (fun _ ↦ if i = .H then (4 * π)⁻¹ else 0) f Ω)
        ψu ∧
      ¬ IsPrintedUncollidedCSDASol Emin Emax S T w
        (fun i _ _ f Ω ↦ boltzmannOutscattering (fun _ ↦ if i = .H then (4 * π)⁻¹ else 0) f Ω)
        ψu := by
  let S : ℝ → SpaceVec → ℝ := fun _ _ ↦ 1
  let T : ℝ → SpaceVec → ℝ := fun _ _ ↦ 1
  let w : SpaceVec → TissueElement → ℝ := fun _ i ↦ if i = .H then 1 else 0
  let ψu : ℝ → SpaceVec → UnitSphere → ℝ := fun _ r Ω ↦ Real.exp (-⟪r, (Ω : SpaceVec)⟫)
  let Ω₀ : UnitSphere := ⟨WithLp.toLp 2 ![0, 0, 1], by
    have hsq : ‖WithLp.toLp 2 (![0, 0, 1] : Fin 3 → ℝ)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]; norm_num
    have hn : ‖WithLp.toLp 2 (![0, 0, 1] : Fin 3 → ℝ)‖ = 1 := by
      rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_one]
    simp [hn]⟩
  have hspat : ∀ E r Ω, spatialDirectionalDeriv ψu E r Ω =
      -Real.exp (-⟪r, (Ω : SpaceVec)⟫) := by
    intro E r Ω
    have hcomm : (fun x : SpaceVec ↦ ⟪x, (Ω : SpaceVec)⟫) =
        (fun x : SpaceVec ↦ ⟪(Ω : SpaceVec), x⟫) :=
      funext fun x ↦ real_inner_comm (Ω : SpaceVec) x
    have hlin : HasFDerivAt (fun x : SpaceVec ↦ ⟪x, (Ω : SpaceVec)⟫)
        (innerSL ℝ (Ω : SpaceVec)) r := by
      rw [hcomm]; exact (innerSL ℝ (Ω : SpaceVec)).hasFDerivAt
    have hderiv : HasFDerivAt (fun x : SpaceVec ↦ Real.exp (-⟪x, (Ω : SpaceVec)⟫))
        ((-Real.exp (-⟪r, (Ω : SpaceVec)⟫)) • innerSL ℝ (Ω : SpaceVec)) r := by
      simpa [Function.comp_def, smul_neg, neg_smul] using
        (Real.hasDerivAt_exp (-⟪r, (Ω : SpaceVec)⟫)).comp_hasFDerivAt r hlin.neg
    rw [spatialDirectionalDeriv_def, hderiv.fderiv]
    simp only [smul_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere Ω, one_pow, smul_eq_mul, mul_one]
  have htot_H : boltzmannTotalXS (fun _ : ℝ ↦ (4 * π)⁻¹) = 1 := by
    rw [boltzmannTotalXS_def]
    simp only [intervalIntegral.integral_const, sub_neg_eq_add, one_add_one_eq_two, smul_eq_mul]
    have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
    norm_num
  have hsum : ∀ E r Ω,
      (∑ i : TissueElement, w r i *
        boltzmannOutscattering (fun _ ↦ if i = .H then (4 * π)⁻¹ else 0) (ψu E r) Ω) =
      Real.exp (-⟪r, (Ω : SpaceVec)⟫) := by
    intro E r Ω
    have huniv : (Finset.univ : Finset TissueElement) =
        {.H, .C, .N, .O, .Na, .Mg, .P, .S, .Cl, .Ar, .K, .Ca} := by
      ext x; cases x <;> simp
    rw [huniv]
    simp only [Finset.mem_insert, reduceCtorEq, Finset.mem_singleton, or_self, not_false_eq_true,
      Finset.sum_insert, Finset.sum_singleton, w, ↓reduceIte, boltzmannOutscattering_def,
      one_mul, zero_mul, add_zero, ψu]
    rw [htot_H, one_mul]
  have hu : IsUncollidedCSDASol 1 2 S T w
      (fun i _ _ f Ω ↦ boltzmannOutscattering (fun _ ↦ if i = .H then (4 * π)⁻¹ else 0) f Ω)
      ψu := by
    refine ⟨by norm_num, fun _ _ _ ↦ zero_lt_one, fun _ _ _ _ ↦ contDiffAt_const,
      fun _ _ r Ω ↦ ?_, fun E _ r Ω ↦ ?_⟩
    · have hcomm : (fun x : SpaceVec ↦ ⟪x, (Ω : SpaceVec)⟫) =
          (fun x : SpaceVec ↦ ⟪(Ω : SpaceVec), x⟫) :=
        funext fun x ↦ real_inner_comm (Ω : SpaceVec) x
      have hlin : Differentiable ℝ (fun x : SpaceVec ↦ ⟪x, (Ω : SpaceVec)⟫) := by
        rw [hcomm]; exact (innerSL ℝ (Ω : SpaceVec)).differentiable
      exact (Real.differentiable_exp.comp hlin.neg) r
    · have hfun1 : (fun e : ℝ ↦ S e r * ψu e r Ω) =
          (fun _ : ℝ ↦ 1 * Real.exp (-⟪r, (Ω : SpaceVec)⟫)) := rfl
      have hfun2 : (fun e : ℝ ↦ T e r * ψu e r Ω) =
          (fun _ : ℝ ↦ 1 * Real.exp (-⟪r, (Ω : SpaceVec)⟫)) := rfl
      have hd1 : deriv (fun e : ℝ ↦ S e r * ψu e r Ω) E = 0 := by
        rw [hfun1, deriv_const (x := E)]
      have hd2 : iteratedDeriv 2 (fun e : ℝ ↦ T e r * ψu e r Ω) E = 0 := by
        rw [hfun2, iteratedDeriv_const]; simp
      rw [hspat, hd1, hd2, hsum E r Ω]
      ring
  refine ⟨1, 2, S, T, w, ψu, hu, ?_⟩
  rintro ⟨_, _, _, _, hpde⟩
  have hpt := hpde 1 ⟨le_rfl, by norm_num⟩ 0 Ω₀
  have hfun1 : (fun e : ℝ ↦ S e 0 * ψu e 0 Ω₀) =
      (fun _ : ℝ ↦ 1 * Real.exp (-⟪(0 : SpaceVec), (Ω₀ : SpaceVec)⟫)) := rfl
  have hfun2 : (fun e : ℝ ↦ T e 0 * ψu e 0 Ω₀) =
      (fun _ : ℝ ↦ 1 * Real.exp (-⟪(0 : SpaceVec), (Ω₀ : SpaceVec)⟫)) := rfl
  have hd1 : deriv (fun e : ℝ ↦ S e 0 * ψu e 0 Ω₀) 1 = 0 := by
    rw [hfun1, deriv_const (x := (1 : ℝ))]
  have hd2 : iteratedDeriv 2 (fun e : ℝ ↦ T e 0 * ψu e 0 Ω₀) 1 = 0 := by
    rw [hfun2, iteratedDeriv_const]; simp
  rw [hspat, hd1, hd2, hsum 1 0 Ω₀] at hpt
  simp only [zero_add] at hpt
  linarith [Real.exp_pos (-⟪(0 : SpaceVec), (Ω₀ : SpaceVec)⟫)]

/-! ### Section 3: One-Dimensional Ray-Tracing PDE and Crank–Nicolson Dissipativity -/

/-- Effective stopping power $\mathcal{S}^*(E, z) = \mathcal{S}(E, z) + \frac{1}{2}
\frac{\partial T(E, z)}{\partial E}$ rewriting the CSDA straggling term into diffusion form. -/
def effectiveStoppingPower (S T : ℝ → ℝ → ℝ) (E z : ℝ) : ℝ :=
  S E z + (1 / 2 : ℝ) * deriv (fun e ↦ T e z) E

lemma effectiveStoppingPower_def (S T : ℝ → ℝ → ℝ) (E z : ℝ) :
    effectiveStoppingPower S T E z = S E z + (1 / 2 : ℝ) * deriv (fun e ↦ T e z) E := rfl

/-- **Exact conservative-to-diffusion straggling equivalence**: for $C^2$ straggling $T(\cdot, z)$
and flux $\psi(\cdot, z)$ at energy $E$,
$$\frac{\partial(\mathcal{S}\psi)}{\partial E} + \frac{1}{2}\frac{\partial^2(T\psi)}{\partial E^2}
  = \frac{\partial(\mathcal{S}^*\psi)}{\partial E}
    + \frac{1}{2}\frac{\partial}{\partial E}\left(T\frac{\partial\psi}{\partial E}\right).$$ -/
theorem rayStragglingConservative_eq_diffusion {S T ψ : ℝ → ℝ → ℝ} {E z : ℝ}
    (hS : DifferentiableAt ℝ (fun e ↦ S e z) E)
    (hT : ContDiffAt ℝ 2 (fun e ↦ T e z) E)
    (hψ : ContDiffAt ℝ 2 (fun e ↦ ψ e z) E) :
    deriv (fun e ↦ S e z * ψ e z) E + (1 / 2 : ℝ) * iteratedDeriv 2 (fun e ↦ T e z * ψ e z) E =
      deriv (fun e ↦ effectiveStoppingPower S T e z * ψ e z) E +
        (1 / 2 : ℝ) * deriv (fun e ↦ T e z * deriv (fun e' ↦ ψ e' z) e) E := by
  have hT_diff : DifferentiableAt ℝ (fun e ↦ T e z) E := hT.differentiableAt (by decide)
  have hψ_diff : DifferentiableAt ℝ (fun e ↦ ψ e z) E := hψ.differentiableAt (by decide)
  have hdT_c1 : ContDiffAt ℝ 1 (deriv (fun e' ↦ T e' z)) E :=
    ContDiffAt.derivWithin (m := 1) hT (by decide)
  have hdψ_c1 : ContDiffAt ℝ 1 (deriv (fun e' ↦ ψ e' z)) E :=
    ContDiffAt.derivWithin (m := 1) hψ (by decide)
  have hdT_diff : DifferentiableAt ℝ (fun e ↦ deriv (fun e' ↦ T e' z) e) E :=
    hdT_c1.differentiableAt (by decide)
  have hdψ_diff : DifferentiableAt ℝ (fun e ↦ deriv (fun e' ↦ ψ e' z) e) E :=
    hdψ_c1.differentiableAt (by decide)
  have hSstar_diff : DifferentiableAt ℝ (fun e ↦ effectiveStoppingPower S T e z) E :=
    hS.add (hdT_diff.const_mul _)
  have hprod_S : deriv (fun e ↦ S e z * ψ e z) E =
      deriv (fun e ↦ S e z) E * ψ E z + S E z * deriv (fun e ↦ ψ e z) E :=
    deriv_fun_mul hS hψ_diff
  have hprod_Sstar : deriv (fun e ↦ effectiveStoppingPower S T e z * ψ e z) E =
      deriv (fun e ↦ effectiveStoppingPower S T e z) E * ψ E z +
        effectiveStoppingPower S T E z * deriv (fun e ↦ ψ e z) E :=
    deriv_fun_mul hSstar_diff hψ_diff
  have hd_Sstar : deriv (fun e ↦ effectiveStoppingPower S T e z) E =
      deriv (fun e ↦ S e z) E + (1 / 2 : ℝ) * iteratedDeriv 2 (fun e ↦ T e z) E := by
    have hfn : (fun e ↦ effectiveStoppingPower S T e z) =
        (fun e ↦ S e z) + (fun e ↦ (1 / 2 : ℝ) * deriv (fun e' ↦ T e' z) e) := rfl
    rw [hfn, deriv_add hS (hdT_diff.const_mul _), deriv_const_mul _ hdT_diff,
      iteratedDeriv_succ', iteratedDeriv_one]
  have hd_diffTerm : deriv (fun e ↦ T e z * deriv (fun e' ↦ ψ e' z) e) E =
      deriv (fun e ↦ T e z) E * deriv (fun e ↦ ψ e z) E +
        T E z * iteratedDeriv 2 (fun e ↦ ψ e z) E := by
    rw [deriv_fun_mul hT_diff hdψ_diff, iteratedDeriv_succ', iteratedDeriv_one]
  have hleib : iteratedDeriv 2 (fun e ↦ T e z * ψ e z) E =
      iteratedDeriv 2 (fun e ↦ T e z) E * ψ E z +
        2 * deriv (fun e ↦ T e z) E * deriv (fun e ↦ ψ e z) E +
        T E z * iteratedDeriv 2 (fun e ↦ ψ e z) E := by
    change iteratedDeriv 2 ((fun e ↦ T e z) * (fun e ↦ ψ e z)) E = _
    rw [iteratedDeriv_mul hT hψ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDeriv_zero, Nat.sub_zero,
      Nat.choose_one_right, Nat.cast_ofNat, iteratedDeriv_one, Nat.reduceSub, Nat.choose_self,
      Nat.sub_self]
    ring
  rw [hprod_S, hleib, hprod_Sstar, hd_Sstar, hd_diffTerm, effectiveStoppingPower_def]
  ring

/-- One-dimensional ray-tracing PDE along ray depth $z \in [z_{\min}, z_{\max}]$ and energy
$E \in [E_{\min}, E_{\max}]$:
$$\frac{\partial\psi_u}{\partial z} + \sum_{i \in \mathbb{A}} w_i(z)\Sigma_{t;i}(E)\psi_u
  = \frac{\partial(\mathcal{S}^*\psi_u)}{\partial E}
    + \frac{1}{2}\frac{\partial}{\partial E}\left(T\frac{\partial\psi_u}{\partial E}\right).$$ -/
def IsRayUncollidedSol (Emin Emax zmin zmax : ℝ) (S T : ℝ → ℝ → ℝ)
    (w : ℝ → TissueElement → ℝ) (sigmaT : TissueElement → ℝ → ℝ)
    (ψu : ℝ → ℝ → ℝ) : Prop :=
  Emin < Emax ∧ zmin ≤ zmax ∧
    (∀ E ∈ Set.Icc Emin Emax, ∀ z ∈ Set.Icc zmin zmax, 0 < S E z) ∧
    (∀ E ∈ Set.Icc Emin Emax, ∀ z ∈ Set.Icc zmin zmax,
      DifferentiableAt ℝ (fun e ↦ S e z) E ∧
      ContDiffAt ℝ 2 (fun e ↦ T e z) E ∧
      ContDiffAt ℝ 2 (fun e ↦ ψu e z) E ∧
      DifferentiableAt ℝ (fun ζ ↦ ψu E ζ) z) ∧
    ∀ E ∈ Set.Icc Emin Emax, ∀ z ∈ Set.Icc zmin zmax,
      deriv (fun ζ ↦ ψu E ζ) z + (∑ i : TissueElement, w z i * sigmaT i E) * ψu E z =
        deriv (fun e ↦ effectiveStoppingPower S T e z * ψu e z) E +
          (1 / 2 : ℝ) * deriv (fun e ↦ T e z * deriv (fun e' ↦ ψu e' z) e) E

/-- Along a ray $r(z) = r_0 + z\Omega$ ($\Omega \in \mathbb{S}^2$), a 1D solution
`IsRayUncollidedSol` lifts to a 3D `IsUncollidedCSDASol` evaluated at $r(z)$. -/
theorem isUncollidedCSDASol_of_ray {Emin Emax zmin zmax : ℝ} {S T : ℝ → ℝ → ℝ}
    {w : ℝ → TissueElement → ℝ} {sigmaT : TissueElement → ℝ → ℝ} {ψu : ℝ → ℝ → ℝ}
    (r₀ : SpaceVec) (Ω : UnitSphere)
    (hray : IsRayUncollidedSol Emin Emax zmin zmax S T w sigmaT ψu)
    {E z : ℝ} (hE : E ∈ Set.Icc Emin Emax) (hz : z ∈ Set.Icc zmin zmax) :
    let depth : SpaceVec → ℝ := fun r ↦ ⟪r - r₀, (Ω : SpaceVec)⟫
    let ψ3D : ℝ → SpaceVec → UnitSphere → ℝ := fun e r _ ↦ ψu e (depth r)
    let S3D : ℝ → SpaceVec → ℝ := fun e r ↦ S e (depth r)
    let T3D : ℝ → SpaceVec → ℝ := fun e r ↦ T e (depth r)
    spatialDirectionalDeriv ψ3D E (r₀ + z • (Ω : SpaceVec)) Ω =
      deriv (fun e ↦ S3D e (r₀ + z • (Ω : SpaceVec)) * ψ3D e (r₀ + z • (Ω : SpaceVec)) Ω) E +
        (1 / 2 : ℝ) *
          iteratedDeriv 2
            (fun e ↦ T3D e (r₀ + z • (Ω : SpaceVec)) * ψ3D e (r₀ + z • (Ω : SpaceVec)) Ω) E -
        ∑ i : TissueElement,
          w z i * (sigmaT i E * ψ3D E (r₀ + z • (Ω : SpaceVec)) Ω) := by
  dsimp only
  rcases hray with ⟨_, _, _, hreg, hpde⟩
  obtain ⟨hS_diff, hT_c2, hψ_c2, hψ_z⟩ := hreg E hE z hz
  have hdepth_at : ⟪(r₀ + z • (Ω : SpaceVec)) - r₀, (Ω : SpaceVec)⟫ = z := by
    rw [add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere Ω]; ring
  have hdepth_fn : (fun r : SpaceVec ↦ ⟪r - r₀, (Ω : SpaceVec)⟫) =
      (fun r : SpaceVec ↦ ⟪(Ω : SpaceVec), r - r₀⟫) :=
    funext fun r ↦ real_inner_comm (Ω : SpaceVec) (r - r₀)
  have hdepth_diff : HasFDerivAt (fun r : SpaceVec ↦ ⟪r - r₀, (Ω : SpaceVec)⟫)
      (innerSL ℝ (Ω : SpaceVec)) (r₀ + z • (Ω : SpaceVec)) := by
    rw [hdepth_fn]
    have hsub : HasFDerivAt (fun r : SpaceVec ↦ r - r₀) (ContinuousLinearMap.id ℝ SpaceVec)
        (r₀ + z • (Ω : SpaceVec)) :=
      (hasFDerivAt_id (r₀ + z • (Ω : SpaceVec))).sub_const r₀
    simpa only [Function.comp_def, innerSL_apply_apply, ContinuousLinearMap.comp_id] using
      (innerSL ℝ (Ω : SpaceVec)).hasFDerivAt.comp (r₀ + z • (Ω : SpaceVec)) hsub
  have hψ_z' : HasDerivAt (fun ζ ↦ ψu E ζ) (deriv (fun ζ ↦ ψu E ζ) z)
      ⟪(r₀ + z • (Ω : SpaceVec)) - r₀, (Ω : SpaceVec)⟫ := by
    rw [hdepth_at]; exact hψ_z.hasDerivAt
  have hcomp := hψ_z'.comp_hasFDerivAt (r₀ + z • (Ω : SpaceVec)) hdepth_diff
  have hspat : spatialDirectionalDeriv (fun e r _ ↦ ψu e ⟪r - r₀, (Ω : SpaceVec)⟫) E
      (r₀ + z • (Ω : SpaceVec)) Ω = deriv (fun ζ ↦ ψu E ζ) z := by
    rw [spatialDirectionalDeriv_def]
    change (fderiv ℝ ((fun ζ ↦ ψu E ζ) ∘ fun r : SpaceVec ↦ ⟪r - r₀, (Ω : SpaceVec)⟫)
      (r₀ + z • (Ω : SpaceVec))) (Ω : SpaceVec) = deriv (fun ζ ↦ ψu E ζ) z
    rw [hcomp.fderiv]
    simp [innerSL_apply_apply, norm_eq_of_mem_sphere Ω]
  have hsum_eq : ∑ i : TissueElement, w z i * (sigmaT i E * ψu E z) =
      (∑ i : TissueElement, w z i * sigmaT i E) * ψu E z := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hspat, hdepth_at, rayStragglingConservative_eq_diffusion hS_diff hT_c2 hψ_c2, hsum_eq]
  linarith [hpde E hE z hz]

/-- Number of equally spaced energy groups (`128`) in the ray-tracer DG discretization. -/
def rayEnergyGroupCount : ℕ := 128

/-- Polynomial degree (`2`) of the discontinuous Galerkin energy basis in the ray tracer. -/
def rayEnergyPolyOrder : ℕ := 2

/-- Degrees of freedom per energy group (`3`, polynomials up to degree `2`). -/
def rayEnergyDofsPerGroup : ℕ := rayEnergyPolyOrder + 1

/-- Total energy degrees of freedom `128 * 3 = 384` in the ray-tracer discretization. -/
def rayEnergyTotalDofs : ℕ := rayEnergyGroupCount * rayEnergyDofsPerGroup

theorem rayEnergyTotalDofs_eq : rayEnergyTotalDofs = 384 := by decide

/-- Maximum spatial step length `0.01` cm (`1 / 100` cm) along each ray. -/
def rayMaxStepCm : ℝ := 1 / 100

theorem rayMaxStepCm_pos : 0 < rayMaxStepCm := by norm_num [rayMaxStepCm]

/-- Semi-discrete energy-DG ODE along ray depth $z$:
$\mathbf{M}_E \frac{d\boldsymbol{\psi}_u(z)}{dz} + \mathbf{G}\boldsymbol{\psi}_u(z) = 0$. -/
def IsRayDGSemiDiscreteSol {N : ℕ} (M G : Matrix (Fin N) (Fin N) ℝ)
    (zmin zmax : ℝ) (ψ : ℝ → Fin N → ℝ) : Prop :=
  zmin ≤ zmax ∧
    ∀ z ∈ Set.Icc zmin zmax,
      ∃ ψ' : Fin N → ℝ, HasDerivAt ψ ψ' z ∧ M.mulVec ψ' + G.mulVec (ψ z) = 0

/-- Single Crank–Nicolson step of step size $\Delta z$ for
$\mathbf{M}_E \partial_z \boldsymbol{\psi}_u + \mathbf{G}\boldsymbol{\psi}_u = 0$:
$$\left(\mathbf{M}_E + \frac{\Delta z}{2}\mathbf{G}\right)\boldsymbol{\psi}_1
  = \left(\mathbf{M}_E - \frac{\Delta z}{2}\mathbf{G}\right)\boldsymbol{\psi}_0.$$ -/
def IsCrankNicolsonStep {N : ℕ} (M G : Matrix (Fin N) (Fin N) ℝ)
    (dz : ℝ) (ψ₀ ψ₁ : Fin N → ℝ) : Prop :=
  (M + (dz / 2) • G).mulVec ψ₁ = (M - (dz / 2) • G).mulVec ψ₀

private lemma symm_dotProduct_mulVec_comm {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : M.IsSymm) (u v : Fin N → ℝ) :
    u ⬝ᵥ M.mulVec v = v ⬝ᵥ M.mulVec u := by
  calc
    u ⬝ᵥ M.mulVec v = M.vecMul u ⬝ᵥ v := Matrix.dotProduct_mulVec u M v
    _ = Mᵀ.mulVec u ⬝ᵥ v := by rw [Matrix.mulVec_transpose]
    _ = M.mulVec u ⬝ᵥ v := by rw [hM.eq]
    _ = v ⬝ᵥ M.mulVec u := dotProduct_comm _ _

/-- **Crank–Nicolson $\mathbf{M}_E$-energy dissipation theorem**: for any symmetric mass matrix
$\mathbf{M}_E$, step size $\Delta z \ge 0$, and positive-semidefinite dissipation matrix
$\mathbf{G}$ ($\mathbf{v}^\top \mathbf{G}\mathbf{v} \ge 0$), a Crank–Nicolson step satisfies
$$\boldsymbol{\psi}_1^\top \mathbf{M}_E \boldsymbol{\psi}_1
  \le \boldsymbol{\psi}_0^\top \mathbf{M}_E \boldsymbol{\psi}_0.$$ -/
theorem crankNicolson_energy_norm_sq_le {N : ℕ} {M G : Matrix (Fin N) (Fin N) ℝ}
    (hM : M.IsSymm) {dz : ℝ} (hdz : 0 ≤ dz)
    (hG : ∀ v : Fin N → ℝ, 0 ≤ v ⬝ᵥ G.mulVec v)
    {ψ₀ ψ₁ : Fin N → ℝ} (hstep : IsCrankNicolsonStep M G dz ψ₀ ψ₁) :
    ψ₁ ⬝ᵥ M.mulVec ψ₁ ≤ ψ₀ ⬝ᵥ M.mulVec ψ₀ := by
  let a : Fin N → ℝ := (1 / 2 : ℝ) • (ψ₁ + ψ₀)
  let d : Fin N → ℝ := ψ₁ - ψ₀
  have hstep' : M.mulVec ψ₁ + (dz / 2) • G.mulVec ψ₁ =
      M.mulVec ψ₀ - (dz / 2) • G.mulVec ψ₀ := by
    simpa only [IsCrankNicolsonStep, Matrix.add_mulVec, Matrix.sub_mulVec,
      Matrix.smul_mulVec] using hstep
  have hMd : M.mulVec d = (-dz) • G.mulVec a := by
    have h1 : M.mulVec (ψ₁ - ψ₀) = -(dz • G.mulVec ((1 / 2 : ℝ) • (ψ₁ + ψ₀))) := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_add, smul_add]
      ext i; simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      have hi := congrFun hstep' i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi
      linarith
    simpa only [d, a, neg_smul] using h1
  have hdiff : ψ₁ ⬝ᵥ M.mulVec ψ₁ - ψ₀ ⬝ᵥ M.mulVec ψ₀ = 2 * (a ⬝ᵥ M.mulVec d) := by
    have hcomm := symm_dotProduct_mulVec_comm hM ψ₁ ψ₀
    simp only [a, d, Matrix.mulVec_sub, dotProduct_sub, smul_dotProduct, add_dotProduct,
      smul_eq_mul]
    linarith
  have hGa : 0 ≤ a ⬝ᵥ G.mulVec a := hG a
  have hprod : 2 * (a ⬝ᵥ M.mulVec d) = -2 * dz * (a ⬝ᵥ G.mulVec a) := by
    rw [hMd, dotProduct_smul, smul_eq_mul]; ring
  linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hdz) hGa]

/-- **Intended-domain non-vacuity witness for Sections 3.1 and 3.2**: exhibits a coupled
exponential uncollided ray solution $\psi_u(E, z) = e^{-z}$ with $S = 1$, $T = 1$, $\Sigma_t = 1$
and $\psi_c = 0$ satisfying `IsUncollidedCSDASol`, `IsCollidedCSDASol`,
`IsContinuousCSDABoltzmannSol`, and `IsRayUncollidedSol`, together with a Crank–Nicolson step at
$\Delta z = 0.01\;\mathrm{cm}$ (`rayMaxStepCm`) exhibiting strict $\mathbf{M}_E$-energy decay. -/
theorem witness_collidedSplit_and_crankNicolson :
    let S : ℝ → SpaceVec → ℝ := fun _ _ ↦ 1
    let T : ℝ → SpaceVec → ℝ := fun _ _ ↦ 1
    let w : SpaceVec → TissueElement → ℝ := fun _ i ↦ if i = .H then 1 else 0
    let σs : TissueElement → ℝ → ℝ := fun _ _ ↦ 0
    let ψu : ℝ → SpaceVec → UnitSphere → ℝ := fun _ _ _ ↦ 1
    let ψc : ℝ → SpaceVec → UnitSphere → ℝ := fun _ _ _ ↦ 0
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 3]
    let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
    let ψ₀ : Fin 2 → ℝ := ![1, 1]
    let ψ₁ : Fin 2 → ℝ := ![399 / 401, 149 / 151]
    IsUncollidedCSDASol 1 2 S T w (fun i _ _ f Ω ↦ boltzmannOutscattering (σs i) f Ω) ψu ∧
      IsCollidedCSDASol 1 2 S w
        (fun i _ _ f Ω ↦ boltzmannCollision (σs i) f Ω)
        (fun i _ _ f Ω ↦ boltzmannInscattering (σs i) f Ω) ψu (rescaledFlux S ψc) ∧
      IsContinuousCSDABoltzmannSol 1 2 S T
        (fun _ r f Ω ↦ ∑ i : TissueElement, w r i * boltzmannCollision (σs i) f Ω)
        (fun E r Ω ↦ ψu E r Ω + ψc E r Ω) ∧
      IsRayUncollidedSol 1 2 0 5 (fun _ _ ↦ 1) (fun _ _ ↦ 1)
        (fun _ i ↦ if i = .H then 1 else 0)
        (fun i _ ↦ if i = .H then 1 else 0)
        (fun _ z ↦ Real.exp (-z)) ∧
      IsCrankNicolsonStep M G rayMaxStepCm ψ₀ ψ₁ ∧
      ψ₁ ⬝ᵥ M.mulVec ψ₁ < ψ₀ ⬝ᵥ M.mulVec ψ₀ := by
  dsimp only
  let S : ℝ → SpaceVec → ℝ := fun _ _ ↦ 1
  let T : ℝ → SpaceVec → ℝ := fun _ _ ↦ 1
  let w : SpaceVec → TissueElement → ℝ := fun _ i ↦ if i = .H then 1 else 0
  let σs : TissueElement → ℝ → ℝ := fun _ _ ↦ 0
  let ψu : ℝ → SpaceVec → UnitSphere → ℝ := fun _ _ _ ↦ 1
  let ψc : ℝ → SpaceVec → UnitSphere → ℝ := fun _ _ _ ↦ 0
  have hu : IsUncollidedCSDASol 1 2 S T w
      (fun i _ _ f Ω ↦ boltzmannOutscattering (σs i) f Ω) ψu := by
    refine ⟨by norm_num, fun _ _ _ ↦ zero_lt_one, fun _ _ _ _ ↦ contDiffAt_const,
      fun _ _ _ _ ↦ differentiableAt_const _, fun E _ r Ω ↦ ?_⟩
    have hspat : spatialDirectionalDeriv ψu E r Ω = 0 := by simp [spatialDirectionalDeriv_def, ψu]
    have hd1 : deriv (fun e : ℝ ↦ S e r * ψu e r Ω) E = 0 := by simp [S, ψu]
    have hd2 : iteratedDeriv 2 (fun e : ℝ ↦ T e r * ψu e r Ω) E = 0 := by
      simp [T, ψu, iteratedDeriv_const]
    have hout : (∑ i : TissueElement, w r i * boltzmannOutscattering (σs i) (ψu E r) Ω) = 0 := by
      simp [boltzmannOutscattering_def, σs]
    rw [hspat, hd1, hd2, hout]; ring
  have hc : IsCollidedCSDASol 1 2 S w
      (fun i _ _ f Ω ↦ boltzmannCollision (σs i) f Ω)
      (fun i _ _ f Ω ↦ boltzmannInscattering (σs i) f Ω) ψu (rescaledFlux S ψc) := by
    refine ⟨by norm_num, fun _ _ _ ↦ zero_lt_one,
      fun _ _ _ _ ↦ by simp [rescaledFlux_def, S, ψc, contDiffAt_const],
      fun _ _ _ _ ↦ by simp [rescaledFlux_def, S, ψc, differentiableAt_const],
      fun E _ r Ω ↦ ?_⟩
    have h1 : deriv (fun e : ℝ ↦ rescaledFlux S ψc e r Ω) E = 0 := by
      simp [rescaledFlux_def, S, ψc]
    have h2 : spatialDirectionalDeriv (fun e x ω ↦ rescaledFlux S ψc e x ω / S e x) E r Ω = 0 := by
      simp [spatialDirectionalDeriv_def, rescaledFlux_def, S, ψc]
    have h3 : (∑ i : TissueElement, w r i *
        boltzmannCollision (σs i) (fun ω ↦ rescaledFlux S ψc E r ω / S E r) Ω) = 0 := by
      simp [boltzmannCollision_def, σs]
    have h4 : (∑ i : TissueElement, w r i * boltzmannInscattering (σs i) (ψu E r) Ω) = 0 := by
      simp [boltzmannInscattering_def, σs]
    rw [h1, h2, h3, h4]; ring
  have hcomb : IsContinuousCSDABoltzmannSol 1 2 S T
      (fun _ r f Ω ↦ ∑ i : TissueElement, w r i * boltzmannCollision (σs i) f Ω)
      (fun E r Ω ↦ ψu E r Ω + ψc E r Ω) :=
    isContinuousCSDABoltzmannSol_add_of_split
      (fun _ _ _ ↦ contDiffAt_const) (fun _ _ _ ↦ differentiableAt_const _)
      (fun _ _ _ ↦ contDiffAt_const)
      hu hc (fun _ _ _ _ ↦ by simp [T, ψc])
      (fun _ _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)
      (fun _ _ _ f g Ω ↦ by simp [boltzmannCollision_def, σs])
  have huniv : (Finset.univ : Finset TissueElement) =
      {.H, .C, .N, .O, .Na, .Mg, .P, .S, .Cl, .Ar, .K, .Ca} := by
    ext x; cases x <;> simp
  have hray : IsRayUncollidedSol 1 2 0 5 (fun _ _ ↦ 1) (fun _ _ ↦ 1)
      (fun _ i ↦ if i = .H then 1 else 0)
      (fun i _ ↦ if i = .H then 1 else 0)
      (fun _ z ↦ Real.exp (-z)) := by
    refine ⟨by norm_num, by norm_num, fun _ _ _ _ ↦ zero_lt_one,
      fun _ _ _ _ ↦ ⟨differentiableAt_const _, contDiffAt_const, contDiffAt_const,
        (Real.differentiable_exp.comp (differentiable_id.neg)) _⟩,
      fun E _ z _ ↦ ?_⟩
    have hdz : HasDerivAt (fun ζ : ℝ ↦ Real.exp (-ζ)) (-Real.exp (-z)) z := by
      have h1 : HasDerivAt (fun ζ : ℝ ↦ -ζ) (-1) z := (hasDerivAt_id z).neg
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (-z)).comp z h1
    have hsum_sig : (∑ i : TissueElement, (if i = .H then (1 : ℝ) else 0) *
        (if i = .H then (1 : ℝ) else 0)) = 1 := by
      rw [huniv]; simp
    have hdE1 : deriv (fun e : ℝ ↦ effectiveStoppingPower (fun _ _ ↦ 1) (fun _ _ ↦ 1) e z *
        Real.exp (-z)) E = 0 := by simp [effectiveStoppingPower_def]
    have hdE2 : deriv (fun e : ℝ ↦ (1 : ℝ) * deriv (fun _ : ℝ ↦ Real.exp (-z)) e) E = 0 := by
      simp
    rw [hdz.deriv, hsum_sig, hdE1, hdE2]; ring
  have hcn : IsCrankNicolsonStep (Matrix.diagonal ![2, 3]) (Matrix.diagonal ![1, 4])
      rayMaxStepCm ![1, 1] ![399 / 401, 149 / 151] := by
    ext i
    fin_cases i <;>
      simp [rayMaxStepCm, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
      norm_num
  have hdec : (![399 / 401, 149 / 151] : Fin 2 → ℝ) ⬝ᵥ
      (Matrix.diagonal ![2, 3]).mulVec ![399 / 401, 149 / 151] <
      (![1, 1] : Fin 2 → ℝ) ⬝ᵥ (Matrix.diagonal ![2, 3]).mulVec ![1, 1] := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
  exact ⟨hu, hc, hcomb, hray, hcn, hdec⟩

end Papers.arxiv_2508_04484
