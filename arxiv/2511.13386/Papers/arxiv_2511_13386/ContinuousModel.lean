module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tino Laidin, "A space-time hybrid parareal
   method for kinetic equations in the diffusive scaling", arXiv:2511.13386,
   https://arxiv.org/abs/2511.13386. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.KineticTransport.MaxwellianBGK
public import PaperLib.Analysis.KineticTransport.VlasovPoisson
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Continuous Vlasov-Poisson-BGK System, Diffusive Limit, and Asymptotic-Preserving Diagram

This module formalizes the continuous kinetic and macroscopic equations from Section 1 of
Tino Laidin, *A space-time hybrid parareal method for kinetic equations in the diffusive scaling*
(`arXiv:2511.13386`):
1. The normalized unit-variance Maxwellian $\mathcal{M}(v) = (2\pi)^{-d_v/2} \exp(-|v|^2/2)$ and
   the linear BGK collision operator $\mathcal{Q}(f) = \langle f \rangle \mathcal{M} - f$,
   together with unit mass normalization and BGK mass conservation
   $\int_{\mathbb{R}^{d_v}} \mathcal{Q}(f)(v)\,dv = 0$. Note that `unitMaxwellian` uses the
   standard decaying Gaussian exponent $-|v|^2/2$ required for integrability and mass
   conservation (cf. `Errata.lean` for the un-negated expression printed in Equation (2)).
2. The continuous transport operator $\mathsf{T} f = v \cdot \nabla_x f + E \cdot \nabla_v f$,
   the Vlasov-Poisson-BGK system in the diffusive scaling ($\mathcal{P}^\varepsilon$), the periodic
   Poisson equation $\Delta \phi^\varepsilon = \rho^\varepsilon - \bar{\rho}$, and the limiting
   drift-diffusion system ($\mathcal{P}^0$).
3. The Asymptotic-Preserving (AP) commutative diagram connecting discrete schemes
   $\mathcal{S}^\varepsilon$, $\mathcal{S}^0$ and continuous models $\mathcal{P}^\varepsilon$,
   $\mathcal{P}^0$, together with positivity and periodicity of the benchmark initial profile.

## Main declarations

- `unitMaxwellian`, `integral_unitMaxwellian`: normalized Maxwellian and unit integral over
  $\mathbb{R}^d$.
- `linearBGKOp`, `linearBGKOp_unitMaxwellian`, `integral_linearBGKOp_eq_zero`: linear BGK
  collision operator, vanishing on local Maxwellians, and velocity mass conservation.
- `transportOpEval`, `IsDiffusiveVlasovBGK`, `IsPeriodicPoissonField`, `IsDriftDiffusionLimit`:
  diffusive Vlasov-Poisson-BGK system ($\mathcal{P}^\varepsilon$), periodic Poisson equation, and
  drift-diffusion limit ($\mathcal{P}^0$).
- `APDiagram`, `IsAsymptoticPreserving`, `IsAsymptoticPreserving.tendsto_diag`:
  Asymptotic-Preserving commutative limit diagram.
- `farFromEquilibriumInit`, `farFromEquilibriumInit_nonneg`, `periodic_farFromEquilibriumInit`:
  non-negativity and spatial periodicity of the benchmark initial datum.

## Source correspondence

- Section 1, Equation (1) ($\mathcal{P}^\varepsilon$, `SpaceTimeHybrid.tex`, lines 144–149):
  `IsDiffusiveVlasovBGK`, `transportOpEval`.
- Section 1, Equations (2) and (4) (`SpaceTimeHybrid.tex`, lines 152, 160): `unitMaxwellian`,
  `integral_unitMaxwellian`, `linearBGKOp`, `integral_linearBGKOp_eq_zero`.
- Section 1, Equation (3) (Poisson closure, `SpaceTimeHybrid.tex`, line 156):
  `IsPeriodicPoissonField`.
- Section 1, Equation (5) (drift-diffusion limit $\mathcal{P}^0$, `SpaceTimeHybrid.tex`,
  lines 165–171): `IsDriftDiffusionLimit`.
- Section 1, Figure 1 (Asymptotic-Preserving diagram, `SpaceTimeHybrid.tex`, lines 175–195):
  `APDiagram`, `IsAsymptoticPreserving`.
- Section 5 initial condition (`SpaceTimeHybrid.tex`, line 542): `farFromEquilibriumInit`.
-/

@[expose] public section

namespace Papers.arxiv_2511_13386

open MeasureTheory Filter Topology

section MaxwellianAndBGK

/-- Normalized centered unit-variance Maxwellian
$\mathcal{M}(v) = (2\pi)^{-d/2} \exp(-|v|^2 / 2)$ on $\mathbb{R}^d$. -/
noncomputable def unitMaxwellian (d : ℕ) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  KineticTransport.maxwellian d 1 0 1 v

/-- Function-level unfolding of `unitMaxwellian`. -/
lemma unitMaxwellian_def (d : ℕ) :
    unitMaxwellian d = KineticTransport.maxwellian d 1 0 1 := rfl

/-- Pointwise formula for `unitMaxwellian`. -/
lemma unitMaxwellian_apply (d : ℕ) (v : EuclideanSpace ℝ (Fin d)) :
    unitMaxwellian d v =
      (1 : ℝ) / (2 * Real.pi) ^ ((d : ℝ) / 2) * Real.exp (-‖v‖ ^ 2 / 2) := by
  simp [unitMaxwellian, KineticTransport.maxwellian_apply]

/-- Strict positivity of `unitMaxwellian` everywhere on $\mathbb{R}^d$. -/
lemma unitMaxwellian_pos (d : ℕ) (v : EuclideanSpace ℝ (Fin d)) :
    0 < unitMaxwellian d v :=
  KineticTransport.maxwellian_pos d zero_lt_one 0 zero_lt_one v

/-- Non-negativity of `unitMaxwellian` everywhere on $\mathbb{R}^d$. -/
lemma unitMaxwellian_nonneg (d : ℕ) (v : EuclideanSpace ℝ (Fin d)) :
    0 ≤ unitMaxwellian d v :=
  (unitMaxwellian_pos d v).le

/-- Lebesgue integrability of `unitMaxwellian` on $\mathbb{R}^d$. -/
lemma integrable_unitMaxwellian (d : ℕ) : Integrable (unitMaxwellian d) :=
  KineticTransport.integrable_maxwellian d 1 0 zero_lt_one

/-- Unit normalization $\int_{\mathbb{R}^d} \mathcal{M}(v)\,dv = 1$. -/
@[simp]
lemma integral_unitMaxwellian (d : ℕ) :
    ∫ v : EuclideanSpace ℝ (Fin d), unitMaxwellian d v = 1 :=
  KineticTransport.integral_maxwellian d 1 0 zero_lt_one

/-- Linear BGK relaxation operator $\mathcal{Q}(f)(v) = \langle f \rangle \mathcal{M}(v) - f(v)$,
where $\langle f \rangle = \int_{\mathbb{R}^d} f(w)\,dw$ is the macroscopic velocity density. -/
noncomputable def linearBGKOp (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  KineticTransport.velDensity f * unitMaxwellian d v - f v

/-- Function-level unfolding of `linearBGKOp`. -/
lemma linearBGKOp_def (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    linearBGKOp d f = fun v ↦ KineticTransport.velDensity f * unitMaxwellian d v - f v := rfl

/-- Pointwise evaluation of `linearBGKOp`. -/
@[simp]
lemma linearBGKOp_apply (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    linearBGKOp d f v = KineticTransport.velDensity f * unitMaxwellian d v - f v := rfl

/-- Local Maxwellian equilibria $\rho \mathcal{M}$ lie in the kernel of `linearBGKOp`. -/
@[simp]
lemma linearBGKOp_smul_unitMaxwellian (d : ℕ) (ρ : ℝ) :
    linearBGKOp d (fun v ↦ ρ * unitMaxwellian d v) = 0 := by
  ext v
  simp [linearBGKOp_apply, KineticTransport.velDensity_apply, integral_const_mul,
    integral_unitMaxwellian]

/-- Integrability of `linearBGKOp d f` whenever $f$ is Lebesgue integrable. -/
lemma integrable_linearBGKOp {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Integrable f) :
    Integrable (linearBGKOp d f) :=
  ((integrable_unitMaxwellian d).const_mul (KineticTransport.velDensity f)).sub hf

/-- Mass conservation of the linear BGK collision operator:
$\int_{\mathbb{R}^d} \mathcal{Q}(f)(v)\,dv = 0$ for every integrable $f$. -/
theorem integral_linearBGKOp_eq_zero {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Integrable f) :
    ∫ v : EuclideanSpace ℝ (Fin d), linearBGKOp d f v = 0 := by
  unfold linearBGKOp
  rw [integral_sub ((integrable_unitMaxwellian d).const_mul _) hf,
    integral_const_mul, integral_unitMaxwellian, mul_one,
    KineticTransport.velDensity_apply, sub_self]

end MaxwellianAndBGK

section ContinuousEquations

/-- Continuous Vlasov transport operator
$\mathsf{T} f(t, x, v) = (\pi_x v) \cdot \nabla_x f(t, x, v) + E(t, x) \cdot \nabla_v f(t, x, v)$
with velocity-to-space projection $\pi_x : \mathbb{R}^{d_v} \to_{\mathbb{R}} \mathbb{R}^{d_x}$. -/
noncomputable def transportOpEval {d_x d_v : ℕ}
    (proj : EuclideanSpace ℝ (Fin d_v) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_x))
    (E : ℝ → EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_v))
    (f : ℝ → EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_v) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d_x)) (v : EuclideanSpace ℝ (Fin d_v)) : ℝ :=
  fderiv ℝ (fun y ↦ f t y v) x (proj v) + fderiv ℝ (fun u ↦ f t x u) v (E t x)

/-- Unfolding of `transportOpEval`. -/
lemma transportOpEval_def {d_x d_v : ℕ}
    (proj : EuclideanSpace ℝ (Fin d_v) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_x))
    (E : ℝ → EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_v))
    (f : ℝ → EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_v) → ℝ) :
    transportOpEval proj E f = fun t x v ↦
      fderiv ℝ (fun y ↦ f t y v) x (proj v) + fderiv ℝ (fun u ↦ f t x u) v (E t x) := rfl

/-- Pointwise evaluation of `transportOpEval`. -/
lemma transportOpEval_apply {d_x d_v : ℕ}
    (proj : EuclideanSpace ℝ (Fin d_v) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_x))
    (E : ℝ → EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_v))
    (f : ℝ → EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_v) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d_x)) (v : EuclideanSpace ℝ (Fin d_v)) :
    transportOpEval proj E f t x v =
      fderiv ℝ (fun y ↦ f t y v) x (proj v) + fderiv ℝ (fun u ↦ f t x u) v (E t x) := rfl

/-- `transportOpEval` vanishes identically on the zero distribution. -/
@[simp]
lemma transportOpEval_zero {d_x d_v : ℕ}
    (proj : EuclideanSpace ℝ (Fin d_v) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_x))
    (E : ℝ → EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_v))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d_x)) (v : EuclideanSpace ℝ (Fin d_v)) :
    transportOpEval proj E (0 : ℝ → EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_v) → ℝ)
      t x v = 0 := by
  simp [transportOpEval_apply]

/-- Classical solution predicate for the Vlasov-Poisson-BGK system ($\mathcal{P}^\varepsilon$)
in the diffusive scaling on time interval $I \subseteq \mathbb{R}$:
$\varepsilon \partial_t f^\varepsilon + v \cdot \nabla_x f^\varepsilon
+ E^\varepsilon \cdot \nabla_v f^\varepsilon = \varepsilon^{-1} \mathcal{Q}(f^\varepsilon)$
with $f^\varepsilon(0, x, v) = f_{\mathrm{in}}(x, v)$ and $L_x$-periodic spatial dependence. -/
def IsDiffusiveVlasovBGK (d : ℕ) (L_x ε : ℝ)
    (E : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f_in : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (I : Set ℝ) : Prop :=
  0 ∈ I ∧
  (∀ x v, f 0 x v = f_in x v) ∧
  (∀ t ∈ I, ∀ x v (i : Fin d),
    f t (x + L_x • EuclideanSpace.single i 1) v = f t x v) ∧
  (∀ t ∈ I, ∀ x v,
    ε * deriv (fun s ↦ f s x v) t + transportOpEval LinearMap.id E f t x v =
      (1 / ε) * linearBGKOp d (f t x) v)

/-- Unfolding of `IsDiffusiveVlasovBGK`. -/
lemma isDiffusiveVlasovBGK_def (d : ℕ) (L_x ε : ℝ)
    (E : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f_in : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (I : Set ℝ) :
    IsDiffusiveVlasovBGK d L_x ε E f_in f I =
      (0 ∈ I ∧
        (∀ x v, f 0 x v = f_in x v) ∧
        (∀ t ∈ I, ∀ x v (i : Fin d),
          f t (x + L_x • EuclideanSpace.single i 1) v = f t x v) ∧
        (∀ t ∈ I, ∀ x v,
          ε * deriv (fun s ↦ f s x v) t + transportOpEval LinearMap.id E f t x v =
            (1 / ε) * linearBGKOp d (f t x) v)) := rfl

/-- Periodic Poisson closure $E = -\nabla_x \phi$, $\Delta \phi = \rho - \bar{\rho}$ on the
$d$-dimensional torus of period $L_x$. -/
def IsPeriodicPoissonField (d : ℕ) (L_x ρ_bar : ℝ)
    (ρ ϕ : EuclideanSpace ℝ (Fin d) → ℝ)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ x (i : Fin d), ϕ (x + L_x • EuclideanSpace.single i 1) = ϕ x) ∧
  (∀ x, E x = -(gradient ϕ x)) ∧
  (∀ x,
    ∑ i : Fin d,
      fderiv ℝ (fun y ↦ fderiv ℝ ϕ y (EuclideanSpace.single i 1)) x
        (EuclideanSpace.single i 1) = ρ x - ρ_bar)

/-- Unfolding of `IsPeriodicPoissonField`. -/
lemma isPeriodicPoissonField_def (d : ℕ) (L_x ρ_bar : ℝ)
    (ρ ϕ : EuclideanSpace ℝ (Fin d) → ℝ)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsPeriodicPoissonField d L_x ρ_bar ρ ϕ E =
      ((∀ x (i : Fin d), ϕ (x + L_x • EuclideanSpace.single i 1) = ϕ x) ∧
        (∀ x, E x = -(gradient ϕ x)) ∧
        (∀ x,
          ∑ i : Fin d,
            fderiv ℝ (fun y ↦ fderiv ℝ ϕ y (EuclideanSpace.single i 1)) x
              (EuclideanSpace.single i 1) = ρ x - ρ_bar)) := rfl

/-- Classical solution predicate for the asymptotic drift-diffusion system ($\mathcal{P}^0$):
$\partial_t \rho - \nabla_x \cdot J = 0$, $J = \nabla_x \rho - E \rho$, coupled to the periodic
Poisson field $E = -\nabla_x \phi$, $\Delta \phi = \rho - \bar{\rho}$. -/
def IsDriftDiffusionLimit (d : ℕ) (L_x ρ_bar : ℝ)
    (ρ_in : EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ ϕ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (E J : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (I : Set ℝ) : Prop :=
  0 ∈ I ∧
  (∀ x, ρ 0 x = ρ_in x) ∧
  (∀ t ∈ I, IsPeriodicPoissonField d L_x ρ_bar (ρ t) (ϕ t) (E t)) ∧
  (∀ t ∈ I, ∀ x, J t x = gradient (ρ t) x - ρ t x • E t x) ∧
  (∀ t ∈ I, ∀ x,
    deriv (fun s ↦ ρ s x) t -
      ∑ i : Fin d,
        fderiv ℝ (fun y ↦ inner ℝ (J t y) (EuclideanSpace.single i 1)) x
          (EuclideanSpace.single i 1) = 0)

/-- Unfolding of `IsDriftDiffusionLimit`. -/
lemma isDriftDiffusionLimit_def (d : ℕ) (L_x ρ_bar : ℝ)
    (ρ_in : EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ ϕ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (E J : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (I : Set ℝ) :
    IsDriftDiffusionLimit d L_x ρ_bar ρ_in ρ ϕ E J I =
      (0 ∈ I ∧
        (∀ x, ρ 0 x = ρ_in x) ∧
        (∀ t ∈ I, IsPeriodicPoissonField d L_x ρ_bar (ρ t) (ϕ t) (E t)) ∧
        (∀ t ∈ I, ∀ x, J t x = gradient (ρ t) x - ρ t x • E t x) ∧
        (∀ t ∈ I, ∀ x,
          deriv (fun s ↦ ρ s x) t -
            ∑ i : Fin d,
              fderiv ℝ (fun y ↦ inner ℝ (J t y) (EuclideanSpace.single i 1)) x
                (EuclideanSpace.single i 1) = 0)) := rfl

end ContinuousEquations

section AsymptoticPreservingDiagram

/-- Data of the Asymptotic-Preserving (AP) diagram (`fig:AP`): discrete kinetic states
$\mathcal{S}^\varepsilon_\Delta$, discrete limit states $\mathcal{S}^0_\Delta$, continuous
kinetic limit $\mathcal{P}^\varepsilon$, and continuous macroscopic limit $\mathcal{P}^0$ in a
seminormed space $X$. -/
structure APDiagram (X : Type*) where
  /-- Discrete kinetic state $\mathcal{S}^\varepsilon_\Delta$. -/
  discreteKinetic : ℝ → ℝ → X
  /-- Discrete asymptotic limit state $\mathcal{S}^0_\Delta$. -/
  discreteLimit : ℝ → X
  /-- Continuous kinetic solution $\mathcal{P}^\varepsilon$. -/
  continuousKinetic : ℝ → X
  /-- Continuous macroscopic limit solution $\mathcal{P}^0$. -/
  continuousLimit : X

/-- Commutative-limit predicate for `APDiagram`:
1. Top arrow ($\Delta \to 0^+$): $\mathcal{S}^\varepsilon_\Delta \to \mathcal{P}^\varepsilon$ for
   each fixed $\varepsilon > 0$.
2. Bottom arrow ($\Delta \to 0^+$): $\mathcal{S}^0_\Delta \to \mathcal{P}^0$.
3. Left arrow ($\varepsilon \to 0^+$ uniformly in $\Delta > 0$):
   $\|\mathcal{S}^\varepsilon_\Delta - \mathcal{S}^0_\Delta\| \to 0$ uniformly in $\Delta > 0$.
4. Right arrow ($\varepsilon \to 0^+$): $\mathcal{P}^\varepsilon \to \mathcal{P}^0$. -/
def IsAsymptoticPreserving {X : Type*} [SeminormedAddCommGroup X] (D : APDiagram X) : Prop :=
  (∀ ε > 0, Tendsto (fun Δ ↦ D.discreteKinetic ε Δ) (nhdsWithin 0 (Set.Ioi 0))
    (nhds (D.continuousKinetic ε))) ∧
  Tendsto D.discreteLimit (nhdsWithin 0 (Set.Ioi 0)) (nhds D.continuousLimit) ∧
  (∀ η > 0, ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → ∀ Δ > 0,
    ‖D.discreteKinetic ε Δ - D.discreteLimit Δ‖ < η) ∧
  Tendsto D.continuousKinetic (nhdsWithin 0 (Set.Ioi 0)) (nhds D.continuousLimit)

/-- Unfolding of `IsAsymptoticPreserving`. -/
lemma isAsymptoticPreserving_def {X : Type*} [SeminormedAddCommGroup X] (D : APDiagram X) :
    IsAsymptoticPreserving D =
      ((∀ ε > 0, Tendsto (fun Δ ↦ D.discreteKinetic ε Δ) (nhdsWithin 0 (Set.Ioi 0))
          (nhds (D.continuousKinetic ε))) ∧
        Tendsto D.discreteLimit (nhdsWithin 0 (Set.Ioi 0)) (nhds D.continuousLimit) ∧
        (∀ η > 0, ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → ∀ Δ > 0,
          ‖D.discreteKinetic ε Δ - D.discreteLimit Δ‖ < η) ∧
        Tendsto D.continuousKinetic (nhdsWithin 0 (Set.Ioi 0)) (nhds D.continuousLimit)) := rfl

/-- Uniform-in-$\Delta$ AP consistency implies that $\mathcal{S}^\varepsilon_\Delta$ approximates
the continuous macroscopic limit $\mathcal{P}^0$ arbitrarily well whenever both $\varepsilon > 0$
and $\Delta > 0$ are sufficiently small. -/
theorem IsAsymptoticPreserving.exists_norm_sub_continuousLimit_lt
    {X : Type*} [SeminormedAddCommGroup X] {D : APDiagram X}
    (hAP : IsAsymptoticPreserving D) {η : ℝ} (hη : 0 < η) :
    ∃ ε₀ > 0, ∃ Δ₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → ∀ Δ, 0 < Δ → Δ < Δ₀ →
      ‖D.discreteKinetic ε Δ - D.continuousLimit‖ < η := by
  rcases hAP with ⟨_, hBot, hUnif, _⟩
  rcases hUnif (η / 2) (half_pos hη) with ⟨ε₀, hε₀, hε_bound⟩
  rw [Metric.tendsto_nhdsWithin_nhds] at hBot
  rcases hBot (η / 2) (half_pos hη) with ⟨Δ₀, hΔ₀, hΔ_bound⟩
  refine ⟨ε₀, hε₀, Δ₀, hΔ₀, fun ε hε_pos hε_lt Δ hΔ_pos hΔ_lt ↦ ?_⟩
  have h1 : ‖D.discreteKinetic ε Δ - D.discreteLimit Δ‖ < η / 2 :=
    hε_bound ε hε_pos hε_lt Δ hΔ_pos
  have hdist : dist Δ 0 < Δ₀ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hΔ_pos]
    exact hΔ_lt
  have h2 : ‖D.discreteLimit Δ - D.continuousLimit‖ < η / 2 := by
    simpa [dist_eq_norm] using hΔ_bound hΔ_pos hdist
  calc
    ‖D.discreteKinetic ε Δ - D.continuousLimit‖
      = ‖(D.discreteKinetic ε Δ - D.discreteLimit Δ) +
          (D.discreteLimit Δ - D.continuousLimit)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖D.discreteKinetic ε Δ - D.discreteLimit Δ‖ +
          ‖D.discreteLimit Δ - D.continuousLimit‖ := norm_add_le _ _
    _ < η / 2 + η / 2 := add_lt_add h1 h2
    _ = η := add_halves η

end AsymptoticPreservingDiagram

section BenchmarkInitialCondition

/-- Far-from-equilibrium initial profile from Section 5:
$f(0, x, v) = \mathcal{M}(v_x, v_y, v_z) v_x^4 (1 + 0.9 \cos(2\pi x / x_\star))$. -/
noncomputable def farFromEquilibriumInit (x_star x : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  unitMaxwellian 3 v * (v 0) ^ 4 * (1 + (9 / 10 : ℝ) * Real.cos (2 * Real.pi * x / x_star))

/-- Pointwise evaluation of `farFromEquilibriumInit`. -/
lemma farFromEquilibriumInit_apply (x_star x : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    farFromEquilibriumInit x_star x v =
      unitMaxwellian 3 v * (v 0) ^ 4 * (1 + (9 / 10 : ℝ) * Real.cos (2 * Real.pi * x / x_star)) :=
  rfl

/-- Non-negativity of `farFromEquilibriumInit` for all $x_\star, x \in \mathbb{R}$ and
$v \in \mathbb{R}^3$. -/
theorem farFromEquilibriumInit_nonneg (x_star x : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ farFromEquilibriumInit x_star x v := by
  unfold farFromEquilibriumInit
  have hM : 0 ≤ unitMaxwellian 3 v := unitMaxwellian_nonneg 3 v
  have hv4 : 0 ≤ (v 0) ^ 4 := by positivity
  have hcos : -1 ≤ Real.cos (2 * Real.pi * x / x_star) := Real.neg_one_le_cos _
  have hfac : 0 ≤ 1 + (9 / 10 : ℝ) * Real.cos (2 * Real.pi * x / x_star) := by linarith
  exact mul_nonneg (mul_nonneg hM hv4) hfac

/-- Spatial periodicity of `farFromEquilibriumInit` with period $x_\star \neq 0$. -/
theorem periodic_farFromEquilibriumInit {x_star : ℝ} (hx : x_star ≠ 0)
    (v : EuclideanSpace ℝ (Fin 3)) :
    Function.Periodic (fun x ↦ farFromEquilibriumInit x_star x v) x_star := by
  intro x
  dsimp only [farFromEquilibriumInit]
  have harg : 2 * Real.pi * (x + x_star) / x_star = 2 * Real.pi * x / x_star + 2 * Real.pi := by
    field_simp [hx]
  rw [harg, Real.cos_add_two_pi]

end BenchmarkInitialCondition

end Papers.arxiv_2511_13386
