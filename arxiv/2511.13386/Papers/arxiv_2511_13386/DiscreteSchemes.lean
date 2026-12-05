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

public import PaperLib.NumericalAnalysis.FiniteVolume.KineticFlux
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite-Volume Micro-Macro, Drift-Diffusion Limit, and Hybrid Schemes

This module formalizes the finite-volume discretizations and dynamic domain adaptation rules
from Sections 2.2 and 2.3 of Tino Laidin, *A space-time hybrid parareal method for kinetic
equations in the diffusive scaling* (`arXiv:2511.13386`):
1. The periodic 1D-3V finite-volume grid (`ZMod N_x` in space and `Fin N_v × Fin N_v × Fin N_v` in
   velocity), discrete velocity quadrature $\langle \cdot \rangle_\Delta$, upwind interfacial
   transport fluxes expressed via `NumericalAnalysis.FiniteVolume.upwindInterfacialFlux`, and
   the discrete periodic Poisson solver.
2. The Asymptotic-Preserving micro-macro scheme $\mathcal{S}^{\mathrm{MM}}$, proving zero-mass
   preservation of the perturbation $g^{\varepsilon,n+1}$, unconditional discrete mass conservation
   $\sum_i \rho^{\varepsilon,n+1}_i \Delta x = \sum_i \rho^{\varepsilon,n}_i \Delta x$,
   and asymptotic convergence to the limit scheme as $\varepsilon \to 0^+$.
3. The limiting drift-diffusion scheme $\mathcal{S}^0$ and its unconditional discrete mass
   conservation.
4. The hybrid micro-macro scheme $\mathcal{S}^{\mathrm{HMM}}$, its dynamic domain adaptation
   indicator rules (using the Section 2.2 threshold assignment with $\delta_0$ on the macroscopic
   remainder and $\eta_0$ on the velocity perturbation norm; cf. `Errata.lean`), exact reduction
   to $\mathcal{S}^0$ and $\mathcal{S}^{\mathrm{MM}}$ on uniform regimes, and exact mass
   conservation under kinetic-fluid interface flux matching.

## Main declarations

- `VelIdx`, `velQuad`, `discreteSecondMoment`: 3D velocity cell index, discrete velocity
  quadrature $\langle \cdot \rangle_\Delta$, and 1D second moment $m_2^{\Delta v}$.
- `spatialUpwindFlux`, `velocityUpwindFlux`, `upwindInterfacialFlux_eq_abs_split`:
  finite-volume upwind transport fluxes and equivalence with $r^\pm = (|r| \pm r)/2$.
- `IsDiscretePoisson`, `IsDiscretePoisson.sum_rho_sub_eq_zero`, `discretePoissonField`: discrete
  periodic Poisson balance and canonical zero-mean potential gradient solver.
- `mmPerturbStep`, `mmDensityStep`, `quad_mmPerturbStep_eq_zero`, `mass_mmDensityStep_eq`,
  `tendsto_mmDensityStep_zero`: micro-macro scheme $\mathcal{S}^{\mathrm{MM}}$, zero-mass
  perturbation invariance, mass conservation, and $\varepsilon \to 0^+$ AP limit.
- `limitFlux`, `limitDensityStep`, `mass_limitDensityStep_eq`: drift-diffusion limit scheme
  $\mathcal{S}^0$ and discrete mass conservation.
- `DomainRegime`, `hybridPerturbStep`, `hybridMacroFlux`, `hybridDensityStep`,
  `updateDomainRegime`, `mass_hybridDensityStep_eq_of_fluxMatched`: hybrid micro-macro scheme
  $\mathcal{S}^{\mathrm{HMM}}$, dynamic domain update, and flux-matched mass conservation.

## Source correspondence

- Section 2.2–2.3 domain indicators (`SpaceTimeHybrid.tex`, lines 251–258 and 361–373):
  `DomainRegime`, `updateDomainRegime`.
- Section 2.3, Scheme $\mathcal{S}^{\mathrm{MM}}$ and upwind fluxes (`SpaceTimeHybrid.tex`,
  lines 290–308): `velQuad`, `spatialUpwindFlux`, `velocityUpwindFlux`, `mmPerturbStep`,
  `mmDensityStep`, `quad_mmPerturbStep_eq_zero`, `mass_mmDensityStep_eq`,
  `tendsto_mmDensityStep_zero`.
- Section 2.3, Limit scheme $\mathcal{S}^0$ (`SpaceTimeHybrid.tex`, lines 312–319):
  `discreteSecondMoment`, `limitFlux`, `limitDensityStep`, `mass_limitDensityStep_eq`.
- Section 2.3, Hybrid scheme $\mathcal{S}^{\mathrm{HMM}}$ and Remark 1 (`SpaceTimeHybrid.tex`,
  lines 323–359 and 494–496): `hybridPerturbStep`, `hybridMacroFlux`, `hybridDensityStep`,
  `mass_hybridDensityStep_eq_of_fluxMatched`.
-/

@[expose] public section

namespace Papers.arxiv_2511_13386

open Filter Topology

section QuadratureAndUpwindFluxes

/-- Three-dimensional discrete velocity index $j = (j_x, j_y, j_z) \in \mathcal{J}^3$ with
$\mathcal{J} = \{0, \dots, N_v - 1\}$. -/
abbrev VelIdx (N_v : ℕ) := Fin N_v × Fin N_v × Fin N_v

/-- First-order discrete velocity quadrature $\langle \psi \rangle_\Delta =
\sum_{j \in \mathcal{J}^3} \psi_j \, \Delta v^3$. -/
def velQuad {N_v : ℕ} (dv : ℝ) (ψ : VelIdx N_v → ℝ) : ℝ :=
  ∑ j : VelIdx N_v, ψ j * dv ^ 3

/-- Unfolding of `velQuad`. -/
lemma velQuad_def {N_v : ℕ} (dv : ℝ) (ψ : VelIdx N_v → ℝ) :
    velQuad dv ψ = ∑ j : VelIdx N_v, ψ j * dv ^ 3 := rfl

/-- Linearity of `velQuad` with respect to addition. -/
lemma velQuad_add {N_v : ℕ} (dv : ℝ) (ψ₁ ψ₂ : VelIdx N_v → ℝ) :
    velQuad dv (fun j ↦ ψ₁ j + ψ₂ j) = velQuad dv ψ₁ + velQuad dv ψ₂ := by
  simp [velQuad, add_mul, Finset.sum_add_distrib]

/-- Linearity of `velQuad` with respect to subtraction. -/
lemma velQuad_sub {N_v : ℕ} (dv : ℝ) (ψ₁ ψ₂ : VelIdx N_v → ℝ) :
    velQuad dv (fun j ↦ ψ₁ j - ψ₂ j) = velQuad dv ψ₁ - velQuad dv ψ₂ := by
  simp [velQuad, sub_mul, Finset.sum_sub_distrib]

/-- Homogeneity of `velQuad` with respect to scalar multiplication. -/
lemma velQuad_const_mul {N_v : ℕ} (dv c : ℝ) (ψ : VelIdx N_v → ℝ) :
    velQuad dv (fun j ↦ c * ψ j) = c * velQuad dv ψ := by
  simp [velQuad, mul_assoc, Finset.mul_sum]

/-- Discrete one-dimensional second Maxwellian moment
$m_2^{\Delta v} = \sum_{l \in \mathcal{J}} v_l^2 M_l \, \Delta v_l$. -/
def discreteSecondMoment {N_v : ℕ} (v₁ M₁ dv₁ : Fin N_v → ℝ) : ℝ :=
  ∑ l : Fin N_v, v₁ l ^ 2 * M₁ l * dv₁ l

/-- Equivalence between `NumericalAnalysis.FiniteVolume.upwindInterfacialFlux` and the paper's
positive/negative part splitting $r^\pm = (|r| \pm r)/2$:
$\mathrm{upwindInterfacialFlux}(r, f_L, f_R) = r^+ f_L - r^- f_R$. -/
theorem upwindInterfacialFlux_eq_abs_split (r fL fR : ℝ) :
    NumericalAnalysis.FiniteVolume.upwindInterfacialFlux r fL fR =
      ((|r| + r) / 2) * fL - ((|r| - r) / 2) * fR := by
  rw [NumericalAnalysis.FiniteVolume.upwindInterfacialFlux_def]
  split_ifs with hr
  · rw [abs_of_nonneg hr]
    ring
  · push Not at hr
    rw [abs_of_neg hr]
    ring

/-- Spatial finite-volume upwind flux $\mathcal{F}_{i+1/2, j} =
\Delta v \, \mathrm{upwindInterfacialFlux}(v_j, f_{i,j}, f_{i+1,j})$ (`Section 2.3`). -/
noncomputable def spatialUpwindFlux (dv vj fL fR : ℝ) : ℝ :=
  dv * NumericalAnalysis.FiniteVolume.upwindInterfacialFlux vj fL fR

/-- Velocity finite-volume upwind flux $\mathcal{G}_{i, j+1/2} =
\Delta x \, \mathrm{upwindInterfacialFlux}(E_i, f_{i,j}, f_{i,j+1})$ (`Section 2.3`). -/
noncomputable def velocityUpwindFlux (dx Ei fL fR : ℝ) : ℝ :=
  dx * NumericalAnalysis.FiniteVolume.upwindInterfacialFlux Ei fL fR

end QuadratureAndUpwindFluxes

section DiscretePoissonAndTelescoping

/-- Periodic telescoping sum identity on `ZMod N_x`:
$\sum_{i \in \mathrm{ZMod}\, N_x} (\Phi(i + 1) - \Phi(i)) = 0$. -/
theorem sum_zmod_diff_eq_zero {N_x : ℕ} [NeZero N_x] (Φ : ZMod N_x → ℝ) :
    ∑ i : ZMod N_x, (Φ (i + 1) - Φ i) = 0 := by
  rw [Finset.sum_sub_distrib]
  have hshift : ∑ i : ZMod N_x, Φ (i + 1) = ∑ i : ZMod N_x, Φ i :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod N_x)) Φ
  rw [hshift, sub_self]

/-- Discrete periodic Poisson balance $E_{i+1/2} - E_{i-1/2} = (\rho_i - \bar{\rho})\Delta x$
on `ZMod N_x` (`\label{eq:SMM}`, `\label{eq:LimitScheme}`, `\label{eq:SHMM}`). -/
def IsDiscretePoisson {N_x : ℕ} (dx ρ_bar : ℝ) (ρ E_half : ZMod N_x → ℝ) : Prop :=
  ∀ i : ZMod N_x, E_half (i + 1) - E_half i = (ρ i - ρ_bar) * dx

/-- Periodic discrete Poisson solvability condition: any solution `E_half` forces
$\sum_{i \in \mathrm{ZMod}\, N_x} (\rho_i - \bar{\rho})\Delta x = 0$. -/
theorem IsDiscretePoisson.sum_rho_sub_eq_zero {N_x : ℕ} [NeZero N_x] {dx ρ_bar : ℝ}
    {ρ E_half : ZMod N_x → ℝ} (hP : IsDiscretePoisson dx ρ_bar ρ E_half) :
    ∑ i : ZMod N_x, (ρ i - ρ_bar) * dx = 0 := by
  have hsum : ∑ i : ZMod N_x, (ρ i - ρ_bar) * dx = ∑ i : ZMod N_x, (E_half (i + 1) - E_half i) :=
    Finset.sum_congr rfl fun i _ ↦ (hP i).symm
  rw [hsum, sum_zmod_diff_eq_zero]

/-- Explicit periodic discrete Poisson field $E_{i+1/2}$ constructed by cumulative prefix sums
of $(\rho_k - \bar{\rho})\Delta x$ for $k.\mathrm{val} < i.\mathrm{val}$. -/
def discretePoissonField {N_x : ℕ} [NeZero N_x] (dx ρ_bar : ℝ) (ρ : ZMod N_x → ℝ)
    (i : ZMod N_x) : ℝ :=
  ∑ k ∈ Finset.univ.filter (fun k : ZMod N_x ↦ k.val < i.val), (ρ k - ρ_bar) * dx

private lemma zmod_val_add_one {N_x : ℕ} [NeZero N_x] (i : ZMod N_x) :
    (i + 1).val = (i.val + 1) % N_x := by
  have hcast : ((i.val + 1 : ℕ) : ZMod N_x) = i + 1 := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [← hcast, ZMod.val_natCast]

/-- Whenever $\sum_{i \in \mathrm{ZMod}\, N_x} (\rho_i - \bar{\rho})\Delta x = 0$,
`discretePoissonField` solves the periodic discrete Poisson equation at every cell. -/
theorem isDiscretePoisson_discretePoissonField {N_x : ℕ} [NeZero N_x] {dx ρ_bar : ℝ}
    {ρ : ZMod N_x → ℝ} (h_neutral : ∑ i : ZMod N_x, (ρ i - ρ_bar) * dx = 0) :
    IsDiscretePoisson dx ρ_bar ρ (discretePoissonField dx ρ_bar ρ) := by
  intro i
  unfold discretePoissonField
  by_cases hlast : i.val + 1 < N_x
  · have hval : (i + 1).val = i.val + 1 := by
      rw [zmod_val_add_one, Nat.mod_eq_of_lt hlast]
    have hset :
        Finset.univ.filter (fun k : ZMod N_x ↦ k.val < (i + 1).val) =
          insert i (Finset.univ.filter (fun k : ZMod N_x ↦ k.val < i.val)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hval]
      constructor
      · intro hk
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
        · exact Or.inr hlt
        · left
          exact ZMod.val_injective N_x heq
      · rintro (rfl | hlt)
        · exact Nat.lt_succ_self _
        · exact Nat.lt_succ_of_lt hlt
    have hnotmem : i ∉ Finset.univ.filter (fun k : ZMod N_x ↦ k.val < i.val) := by
      simp
    rw [hset, Finset.sum_insert hnotmem]
    ring
  · have hi_eq : i.val + 1 = N_x := by
      have hlt : i.val < N_x := ZMod.val_lt i
      omega
    have hval : (i + 1).val = 0 := by
      rw [zmod_val_add_one, hi_eq, Nat.mod_self]
    have hempty :
        Finset.univ.filter (fun k : ZMod N_x ↦ k.val < (i + 1).val) = ∅ := by
      ext k
      simp [hval]
    have huniv :
        insert i (Finset.univ.filter (fun k : ZMod N_x ↦ k.val < i.val)) = Finset.univ := by
      ext k
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have hklt : k.val < i.val + 1 := by
        rw [hi_eq]
        exact ZMod.val_lt k
      rcases Nat.lt_succ_iff_lt_or_eq.mp hklt with hlt | heq
      · exact Or.inr hlt
      · exact Or.inl (ZMod.val_injective N_x heq)
    have hnotmem : i ∉ Finset.univ.filter (fun k : ZMod N_x ↦ k.val < i.val) := by
      simp
    have htot :
        ∑ k ∈ insert i (Finset.univ.filter (fun k : ZMod N_x ↦ k.val < i.val)),
          (ρ k - ρ_bar) * dx = 0 := by
      rw [huniv, h_neutral]
    rw [Finset.sum_insert hnotmem] at htot
    rw [hempty, Finset.sum_empty]
    linarith

end DiscretePoissonAndTelescoping

section MicroMacroAndLimitSchemes

/-- Micro-macro perturbation update $g^{\varepsilon,n+1}_{i+1/2,j}$ in `\label{eq:SMM}`:
$$g^{\varepsilon,n+1}_{i+1/2,j} = g^{\varepsilon,n}_{i+1/2,j} e^{-\Delta t / \varepsilon^2}
  - \varepsilon (1 - e^{-\Delta t / \varepsilon^2})
    \left(\frac{T^{\varepsilon,n}_{i+1/2,j}}{\Delta x \, \Delta v^3}
      + \xi_j M_j J^{\varepsilon,n}_{i+1/2}\right).$$ -/
noncomputable def mmPerturbStep {N_x N_v : ℕ} (ε dt dx dv : ℝ)
    (ξ M : VelIdx N_v → ℝ)
    (g T : ZMod N_x → VelIdx N_v → ℝ)
    (J : ZMod N_x → ℝ)
    (i : ZMod N_x) (j : VelIdx N_v) : ℝ :=
  g i j * Real.exp (-dt / ε ^ 2) -
    ε * (1 - Real.exp (-dt / ε ^ 2)) *
      (T i j / (dx * dv ^ 3) + ξ j * M j * J i)

/-- Micro-macro macroscopic density update $\rho^{\varepsilon,n+1}_i$ in `\label{eq:SMM}`:
$$\rho^{\varepsilon,n+1}_i = \rho^{\varepsilon,n}_i
  - \frac{\Delta t}{\varepsilon \, \Delta x}
    \left(\langle \xi g^{\varepsilon,n+1}_{i+1/2} \rangle_\Delta
      - \langle \xi g^{\varepsilon,n+1}_{i-1/2} \rangle_\Delta\right).$$ -/
noncomputable def mmDensityStep {N_x N_v : ℕ} (ε dt dx dv : ℝ)
    (ξ : VelIdx N_v → ℝ)
    (ρ : ZMod N_x → ℝ)
    (g_next : ZMod N_x → VelIdx N_v → ℝ)
    (i : ZMod N_x) : ℝ :=
  ρ i - (dt / (ε * dx)) *
    (velQuad dv (fun j ↦ ξ j * g_next i j) -
      velQuad dv (fun j ↦ ξ j * g_next (i - 1) j))

/-- Zero-mass preservation of the perturbation under `mmPerturbStep` (Section 3.3, line 483):
if $\langle g^{\varepsilon,n}_{i+1/2} \rangle_\Delta = 0$,
$\langle T^{\varepsilon,n}_{i+1/2} \rangle_\Delta = 0$, and the discrete Maxwellian has zero
mean velocity $\langle \xi M \rangle_\Delta = 0$, then
$\langle g^{\varepsilon,n+1}_{i+1/2} \rangle_\Delta = 0$. -/
theorem quad_mmPerturbStep_eq_zero {N_x N_v : ℕ} (ε dt dx dv : ℝ)
    (ξ M : VelIdx N_v → ℝ)
    (g T : ZMod N_x → VelIdx N_v → ℝ)
    (J : ZMod N_x → ℝ)
    (hξM : velQuad dv (fun j ↦ ξ j * M j) = 0)
    (i : ZMod N_x)
    (hg : velQuad dv (g i) = 0)
    (hT : velQuad dv (T i) = 0) :
    velQuad dv (mmPerturbStep ε dt dx dv ξ M g T J i) = 0 := by
  have h1 : ∑ j : VelIdx N_v, g i j * Real.exp (-dt / ε ^ 2) * dv ^ 3 =
      Real.exp (-dt / ε ^ 2) * velQuad dv (g i) := by
    unfold velQuad
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : ∑ j : VelIdx N_v, T i j / (dx * dv ^ 3) * dv ^ 3 =
      velQuad dv (T i) / (dx * dv ^ 3) := by
    unfold velQuad
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have h3 : ∑ j : VelIdx N_v, ξ j * M j * J i * dv ^ 3 =
      J i * velQuad dv (fun j ↦ ξ j * M j) := by
    unfold velQuad
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hsplit :
      velQuad dv (mmPerturbStep ε dt dx dv ξ M g T J i) =
      (∑ j : VelIdx N_v, g i j * Real.exp (-dt / ε ^ 2) * dv ^ 3) -
        ε * (1 - Real.exp (-dt / ε ^ 2)) *
          ((∑ j : VelIdx N_v, T i j / (dx * dv ^ 3) * dv ^ 3) +
            (∑ j : VelIdx N_v, ξ j * M j * J i * dv ^ 3)) := by
    unfold velQuad mmPerturbStep
    simp only [sub_mul, mul_add, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.mul_sum]
    congr 1
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ by ring
    · refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsplit, h1, h2, h3, hg, hT, hξM]
  ring

/-- Exact discrete mass conservation of the micro-macro scheme `\label{eq:SMM}` on the periodic
grid `ZMod N_x`:
$\sum_{i \in \mathrm{ZMod}\, N_x} \rho^{\varepsilon,n+1}_i \, \Delta x =
\sum_{i \in \mathrm{ZMod}\, N_x} \rho^{\varepsilon,n}_i \, \Delta x$. -/
theorem mass_mmDensityStep_eq {N_x N_v : ℕ} [NeZero N_x] (ε dt dx dv : ℝ)
    (ξ : VelIdx N_v → ℝ)
    (ρ : ZMod N_x → ℝ)
    (g_next : ZMod N_x → VelIdx N_v → ℝ) :
    ∑ i : ZMod N_x, mmDensityStep ε dt dx dv ξ ρ g_next i * dx =
      ∑ i : ZMod N_x, ρ i * dx := by
  set Φ : ZMod N_x → ℝ := fun i ↦ velQuad dv (fun j ↦ ξ j * g_next (i - 1) j)
  have htel : ∑ i : ZMod N_x, (Φ (i + 1) - Φ i) = 0 := sum_zmod_diff_eq_zero Φ
  have h_expand :
      ∑ i : ZMod N_x, mmDensityStep ε dt dx dv ξ ρ g_next i * dx =
      (∑ i : ZMod N_x, ρ i * dx) -
        (dt / (ε * dx) * dx) * ∑ i : ZMod N_x, (Φ (i + 1) - Φ i) := by
    unfold mmDensityStep
    simp only [sub_mul]
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [Φ]
    rw [add_sub_cancel_right i (1 : ZMod N_x)]
    ring
  rw [h_expand, htel, mul_zero, sub_zero]

/-- Interfacial diffusive-advective flux $J^n_{i+1/2} =
\frac{\rho^n_{i+1} - \rho^n_i}{\Delta x} - E^n_{i+1/2} \frac{\rho^n_i + \rho^n_{i+1}}{2}$
in `\label{eq:LimitScheme}`. -/
noncomputable def limitFlux {N_x : ℕ} (dx : ℝ) (ρ E_half : ZMod N_x → ℝ)
    (i : ZMod N_x) : ℝ :=
  (ρ (i + 1) - ρ i) / dx - E_half i * ((ρ i + ρ (i + 1)) / 2)

/-- Limiting drift-diffusion scheme `\label{eq:LimitScheme}` ($\mathcal{S}^0$):
$\rho^{n+1}_i = \rho^n_i + m_2^{\Delta v} \frac{\Delta t}{\Delta x} (J^n_{i+1/2} - J^n_{i-1/2})$. -/
noncomputable def limitDensityStep {N_x : ℕ} (m2 dt dx : ℝ)
    (ρ J_half : ZMod N_x → ℝ) (i : ZMod N_x) : ℝ :=
  ρ i + m2 * (dt / dx) * (J_half i - J_half (i - 1))

/-- Exact discrete mass conservation of the limit drift-diffusion scheme `\label{eq:LimitScheme}`
on the periodic grid `ZMod N_x` (`\label{eq:schemeCons}`):
$\sum_{i \in \mathrm{ZMod}\, N_x} \rho^{n+1}_i \, \Delta x =
\sum_{i \in \mathrm{ZMod}\, N_x} \rho^n_i \, \Delta x$. -/
theorem mass_limitDensityStep_eq {N_x : ℕ} [NeZero N_x] (m2 dt dx : ℝ)
    (ρ J_half : ZMod N_x → ℝ) :
    ∑ i : ZMod N_x, limitDensityStep m2 dt dx ρ J_half i * dx =
      ∑ i : ZMod N_x, ρ i * dx := by
  set Φ : ZMod N_x → ℝ := fun i ↦ J_half (i - 1)
  have htel : ∑ i : ZMod N_x, (Φ (i + 1) - Φ i) = 0 := sum_zmod_diff_eq_zero Φ
  have h_expand :
      ∑ i : ZMod N_x, limitDensityStep m2 dt dx ρ J_half i * dx =
        (∑ i : ZMod N_x, ρ i * dx) +
          (m2 * (dt / dx) * dx) * ∑ i : ZMod N_x, (Φ (i + 1) - Φ i) := by
    unfold limitDensityStep
    simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [Φ]
    rw [add_sub_cancel_right i (1 : ZMod N_x)]
    ring
  rw [h_expand, htel, mul_zero, add_zero]

private lemma tendsto_finset_sum_nhds {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a : ι → ℝ} {l : Filter ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (nhds (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Asymptotic-Preserving ($\varepsilon \to 0^+$) limit of the scaled perturbation
$\varepsilon^{-1} g^{\varepsilon,n+1}_{i+1/2,j}$ for fixed $\Delta t > 0$: as $\varepsilon \to 0^+$,
$e^{-\Delta t / \varepsilon^2} \to 0$ and $\varepsilon^{-1} g^{\varepsilon,n+1}_{i+1/2,j} \to
-\left(\frac{T_{i+1/2,j}}{\Delta x \, \Delta v^3} + \xi_j M_j J_{i+1/2}\right)$. -/
theorem tendsto_inv_mul_mmPerturbStep_zero {N_x N_v : ℕ} {dt : ℝ} (hdt : 0 < dt)
    (dx dv : ℝ) (ξ M : VelIdx N_v → ℝ)
    (g T : ZMod N_x → VelIdx N_v → ℝ) (J : ZMod N_x → ℝ)
    (i : ZMod N_x) (j : VelIdx N_v) :
    Tendsto (fun ε : ℝ ↦ ε⁻¹ * mmPerturbStep ε dt dx dv ξ M g T J i j)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (-(T i j / (dx * dv ^ 3) + ξ j * M j * J i))) := by
  have h_inv_tendsto :
      Tendsto (fun ε : ℝ ↦ dt * (ε ^ 2)⁻¹) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    have hsq :
        Tendsto (fun ε : ℝ ↦ ε ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hcont : ContinuousAt (fun x : ℝ ↦ x ^ 2) 0 :=
          (continuous_pow 2 : Continuous fun x : ℝ ↦ x ^ 2).continuousAt
        simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        exact sq_pos_of_pos hε
    exact (tendsto_inv_nhdsGT_zero.comp hsq).const_mul_atTop hdt
  have h_exp_tendsto :
      Tendsto (fun ε : ℝ ↦ Real.exp (-dt / ε ^ 2)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have heq : (fun ε : ℝ ↦ Real.exp (-dt / ε ^ 2)) =
        fun ε : ℝ ↦ Real.exp (-(dt * (ε ^ 2)⁻¹)) := by
      ext ε; congr 1; ring
    rw [heq]
    exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h_inv_tendsto)
  have h_scale_exp :
      Tendsto (fun ε : ℝ ↦ ε⁻¹ * Real.exp (-dt / ε ^ 2))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h_u : Tendsto (fun u : ℝ ↦ Real.sqrt (u / dt) * Real.exp (-u)) atTop (nhds 0) := by
      have h_lin : Tendsto (fun u : ℝ ↦ dt⁻¹ * (u * Real.exp (-u))) atTop (nhds 0) := by
        simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul dt⁻¹
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (tendsto_const_nhds (x := (0 : ℝ))) h_lin ?_ ?_
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with u _
        positivity
      · filter_upwards [eventually_ge_atTop dt] with u hu
        have h1 : 1 ≤ u / dt := (one_le_div hdt).mpr hu
        have hsq_le : Real.sqrt (u / dt) ≤ u / dt := by
          calc
            Real.sqrt (u / dt) ≤ Real.sqrt ((u / dt) ^ 2) :=
              Real.sqrt_le_sqrt (by nlinarith)
            _ = u / dt := Real.sqrt_sq (by positivity)
        calc
          Real.sqrt (u / dt) * Real.exp (-u) ≤ (u / dt) * Real.exp (-u) :=
            mul_le_mul_of_nonneg_right hsq_le (Real.exp_nonneg _)
          _ = dt⁻¹ * (u * Real.exp (-u)) := by ring
    have h_comp := h_u.comp h_inv_tendsto
    refine h_comp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    dsimp only [Function.comp_def]
    have h1 : dt * (ε ^ 2)⁻¹ / dt = (ε ^ 2)⁻¹ := mul_div_cancel_left₀ _ hdt.ne'
    have h2 : Real.sqrt ((ε ^ 2)⁻¹) = ε⁻¹ := by
      rw [Real.sqrt_inv, Real.sqrt_sq hε.le]
    rw [h1, h2]
    congr 2
    ring
  set C : ℝ := T i j / (dx * dv ^ 3) + ξ j * M j * J i
  have h_main :
      Tendsto (fun ε : ℝ ↦ g i j * (ε⁻¹ * Real.exp (-dt / ε ^ 2)) -
        (1 - Real.exp (-dt / ε ^ 2)) * C)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (-C)) := by
    have h_term1 := h_scale_exp.const_mul (g i j)
    have h_term2 := ((tendsto_const_nhds (x := (1 : ℝ))).sub h_exp_tendsto).mul_const C
    simpa using h_term1.sub h_term2
  refine h_main.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  unfold mmPerturbStep
  dsimp only [C]
  field_simp [hε.ne']

/-- Asymptotic-Preserving convergence of `mmDensityStep` to `limitDensityStep` as
$\varepsilon \to 0^+$: when $\langle \xi T_{i+1/2} \rangle_\Delta = 0$ and
$\langle \xi^2 M \rangle_\Delta = m_2^{\Delta v}$, `mmDensityStep` converges to
`limitDensityStep` for every cell $i$. -/
theorem tendsto_mmDensityStep_zero {N_x N_v : ℕ} {dt dx dv m2 : ℝ}
    (hdt : 0 < dt) (hdx : dx ≠ 0) (hdv : dv ≠ 0)
    (ξ M : VelIdx N_v → ℝ)
    (g T : ZMod N_x → VelIdx N_v → ℝ)
    (ρ J_half : ZMod N_x → ℝ)
    (hξT : ∀ i : ZMod N_x, velQuad dv (fun j ↦ ξ j * T i j) = 0)
    (hξ2M : velQuad dv (fun j ↦ ξ j ^ 2 * M j) = m2)
    (i : ZMod N_x) :
    Tendsto (fun ε : ℝ ↦
        mmDensityStep ε dt dx dv ξ ρ (mmPerturbStep ε dt dx dv ξ M g T J_half) i)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (limitDensityStep m2 dt dx ρ J_half i)) := by
  have h_flux_lim (k : ZMod N_x) :
      Tendsto (fun ε : ℝ ↦
          ε⁻¹ * velQuad dv (fun j ↦ ξ j * mmPerturbStep ε dt dx dv ξ M g T J_half k j))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (-(m2 * J_half k))) := by
    have h_sum_lim :
        Tendsto (fun ε : ℝ ↦
            ∑ j : VelIdx N_v,
              (ξ j * dv ^ 3) * (ε⁻¹ * mmPerturbStep ε dt dx dv ξ M g T J_half k j))
          (nhdsWithin 0 (Set.Ioi 0))
          (nhds (∑ j : VelIdx N_v,
            (ξ j * dv ^ 3) * (-(T k j / (dx * dv ^ 3) + ξ j * M j * J_half k)))) :=
      tendsto_finset_sum_nhds Finset.univ fun j _ ↦
        (tendsto_inv_mul_mmPerturbStep_zero hdt dx dv ξ M g T J_half k j).const_mul _
    have h_val :
        ∑ j : VelIdx N_v,
          (ξ j * dv ^ 3) * (-(T k j / (dx * dv ^ 3) + ξ j * M j * J_half k)) =
        -(m2 * J_half k) := by
      have h_eq1 :
          ∑ j : VelIdx N_v,
            (ξ j * dv ^ 3) * (-(T k j / (dx * dv ^ 3) + ξ j * M j * J_half k)) =
          -(velQuad dv (fun j ↦ ξ j * T k j) / (dx * dv ^ 3) +
              J_half k * velQuad dv (fun j ↦ ξ j ^ 2 * M j)) := by
        unfold velQuad
        simp only [Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib,
          ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        field_simp [hdx, hdv]
      rw [h_eq1, hξT k, hξ2M]
      ring
    rw [h_val] at h_sum_lim
    refine h_sum_lim.congr fun ε ↦ ?_
    unfold velQuad
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  unfold mmDensityStep limitDensityStep
  have h_diff := (h_flux_lim i).sub (h_flux_lim (i - 1))
  have h_scaled := h_diff.const_mul (dt / dx)
  have h_const : Tendsto (fun _ : ℝ ↦ ρ i) (nhdsWithin 0 (Set.Ioi 0)) (nhds (ρ i)) :=
    tendsto_const_nhds
  have h_full := h_const.sub h_scaled
  have h_rhs :
      ρ i - (dt / dx) * (-(m2 * J_half i) - -(m2 * J_half (i - 1))) =
        ρ i + m2 * (dt / dx) * (J_half i - J_half (i - 1)) := by
    ring
  rw [h_rhs] at h_full
  refine h_full.congr fun ε ↦ ?_
  ring

end MicroMacroAndLimitSchemes

section HybridSchemeAndIndicators

/-- Local cell regime in the spatial domain partition
$\Omega^n_{\mathcal{F}} \sqcup \Omega^n_{\mathcal{K}}$ (`Section 2.3`). -/
inductive DomainRegime : Type
  | fluid
  | kinetic
  deriving DecidableEq, Repr

/-- Hybrid micro-macro perturbation update $g^{\varepsilon,n+1}_{i+1/2,j}$ (`\label{eq:SHMM}`):
evolves via `mmPerturbStep` in kinetic cells and resets to $0$ in fluid cells. -/
noncomputable def hybridPerturbStep {N_x N_v : ℕ} (ε dt dx dv : ℝ)
    (regime : ZMod N_x → DomainRegime)
    (ξ M : VelIdx N_v → ℝ)
    (g T : ZMod N_x → VelIdx N_v → ℝ)
    (J : ZMod N_x → ℝ)
    (i : ZMod N_x) (j : VelIdx N_v) : ℝ :=
  match regime i with
  | .kinetic => mmPerturbStep ε dt dx dv ξ M g T J i j
  | .fluid => 0

/-- Hybrid macroscopic flux divergence $\widetilde{J}^{\varepsilon,n}_i$ (`\label{eq:SHMM}`):
uses the kinetic flux difference
$-\frac{1}{\varepsilon}(\langle \xi g^{\varepsilon,n+1}_{i+1/2} \rangle_\Delta
- \langle \xi g^{\varepsilon,n+1}_{i-1/2} \rangle_\Delta)$ in kinetic cells and the diffusive
flux difference $m_2^{\Delta v}(J^n_{i+1/2} - J^n_{i-1/2})$ in fluid cells. -/
noncomputable def hybridMacroFlux {N_x N_v : ℕ} (ε m2 dv : ℝ)
    (regime : ZMod N_x → DomainRegime)
    (ξ : VelIdx N_v → ℝ)
    (g_next : ZMod N_x → VelIdx N_v → ℝ)
    (J_half : ZMod N_x → ℝ)
    (i : ZMod N_x) : ℝ :=
  match regime i with
  | .kinetic =>
    -(1 / ε) *
      (velQuad dv (fun j ↦ ξ j * g_next i j) -
        velQuad dv (fun j ↦ ξ j * g_next (i - 1) j))
  | .fluid =>
    m2 * (J_half i - J_half (i - 1))

/-- Hybrid micro-macro density update $\rho^{\varepsilon,n+1}_i =
\rho^{\varepsilon,n}_i + \frac{\Delta t}{\Delta x} \widetilde{J}^{\varepsilon,n}_i$
(`\label{eq:SHMM}`). -/
noncomputable def hybridDensityStep {N_x N_v : ℕ} (ε m2 dt dx dv : ℝ)
    (regime : ZMod N_x → DomainRegime)
    (ξ : VelIdx N_v → ℝ)
    (ρ : ZMod N_x → ℝ)
    (g_next : ZMod N_x → VelIdx N_v → ℝ)
    (J_half : ZMod N_x → ℝ)
    (i : ZMod N_x) : ℝ :=
  ρ i + (dt / dx) * hybridMacroFlux ε m2 dv regime ξ g_next J_half i

/-- When every cell is in the fluid regime, `hybridDensityStep` reduces identically to
`limitDensityStep` ($\mathcal{S}^0$). -/
theorem hybridDensityStep_all_fluid {N_x N_v : ℕ} (ε m2 dt dx dv : ℝ)
    (ξ : VelIdx N_v → ℝ)
    (ρ : ZMod N_x → ℝ)
    (g_next : ZMod N_x → VelIdx N_v → ℝ)
    (J_half : ZMod N_x → ℝ) :
    hybridDensityStep ε m2 dt dx dv (fun _ ↦ .fluid) ξ ρ g_next J_half =
      limitDensityStep m2 dt dx ρ J_half := by
  ext i
  simp [hybridDensityStep, hybridMacroFlux, limitDensityStep]
  ring

/-- When every cell is in the kinetic regime, `hybridDensityStep` reduces identically to
`mmDensityStep` ($\mathcal{S}^{\mathrm{MM}}$). -/
theorem hybridDensityStep_all_kinetic {N_x N_v : ℕ} (ε m2 dt dx dv : ℝ)
    (ξ : VelIdx N_v → ℝ)
    (ρ : ZMod N_x → ℝ)
    (g_next : ZMod N_x → VelIdx N_v → ℝ)
    (J_half : ZMod N_x → ℝ) :
    hybridDensityStep ε m2 dt dx dv (fun _ ↦ .kinetic) ξ ρ g_next J_half =
      mmDensityStep ε dt dx dv ξ ρ g_next := by
  ext i
  simp [hybridDensityStep, hybridMacroFlux, mmDensityStep]
  ring

/-- Interfacial numerical flux of `hybridDensityStep` at cell interface $i + 1/2$:
$-\frac{1}{\varepsilon} \langle \xi g^{\varepsilon,n+1}_{i+1/2} \rangle_\Delta$ when cell $i$
is kinetic, and $m_2^{\Delta v} J^n_{i+1/2}$ when cell $i$ is fluid. -/
noncomputable def hybridInterfaceFlux {N_x N_v : ℕ} (ε m2 dv : ℝ)
    (regime : ZMod N_x → DomainRegime)
    (ξ : VelIdx N_v → ℝ)
    (g_next : ZMod N_x → VelIdx N_v → ℝ)
    (J_half : ZMod N_x → ℝ)
    (i : ZMod N_x) : ℝ :=
  match regime i with
  | .kinetic => -(1 / ε) * velQuad dv (fun j ↦ ξ j * g_next i j)
  | .fluid => m2 * J_half i

/-- Exact discrete mass conservation of the hybrid scheme `\label{eq:SHMM}` whenever kinetic and
fluid interfacial fluxes match across every regime transition (`Remark 1`, lines 494-496):
if `hybridInterfaceFlux` at $i - 1/2$ agrees between cell $i - 1$ and cell $i$ for all $i$,
then $\sum_{i \in \mathrm{ZMod}\, N_x} \rho^{\varepsilon,n+1}_i \, \Delta x =
\sum_{i \in \mathrm{ZMod}\, N_x} \rho^{\varepsilon,n}_i \, \Delta x$. -/
theorem mass_hybridDensityStep_eq_of_fluxMatched {N_x N_v : ℕ} [NeZero N_x]
    (ε m2 dt dx dv : ℝ)
    (regime : ZMod N_x → DomainRegime)
    (ξ : VelIdx N_v → ℝ)
    (ρ : ZMod N_x → ℝ)
    (g_next : ZMod N_x → VelIdx N_v → ℝ)
    (J_half : ZMod N_x → ℝ)
    (hmatch : ∀ i : ZMod N_x,
      hybridInterfaceFlux ε m2 dv (fun _ ↦ regime i) ξ g_next J_half (i - 1) =
        hybridInterfaceFlux ε m2 dv regime ξ g_next J_half (i - 1)) :
    ∑ i : ZMod N_x, hybridDensityStep ε m2 dt dx dv regime ξ ρ g_next J_half i * dx =
      ∑ i : ZMod N_x, ρ i * dx := by
  set Φ : ZMod N_x → ℝ := fun i ↦ hybridInterfaceFlux ε m2 dv regime ξ g_next J_half (i - 1)
  have hflux_eq (i : ZMod N_x) :
      hybridMacroFlux ε m2 dv regime ξ g_next J_half i = Φ (i + 1) - Φ i := by
    have hm := hmatch i
    dsimp only [Φ, hybridInterfaceFlux] at hm ⊢
    rw [add_sub_cancel_right]
    cases hreg : regime i
    · simp only [hybridMacroFlux, hreg] at hm ⊢
      rw [← hm]
      ring
    · simp only [hybridMacroFlux, hreg] at hm ⊢
      rw [← hm]
      ring
  have htel : ∑ i : ZMod N_x, (Φ (i + 1) - Φ i) = 0 := sum_zmod_diff_eq_zero Φ
  have h_expand :
      ∑ i : ZMod N_x, hybridDensityStep ε m2 dt dx dv regime ξ ρ g_next J_half i * dx =
        (∑ i : ZMod N_x, ρ i * dx) +
          ((dt / dx) * dx) * ∑ i : ZMod N_x, (Φ (i + 1) - Φ i) := by
    unfold hybridDensityStep
    simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hflux_eq i]
    ring
  rw [h_expand, htel, mul_zero, add_zero]

/-- Without interface flux matching across kinetic-fluid boundaries, the hybrid scheme
`\label{eq:SHMM}` is not unconditionally mass-conservative (`Remark 1`, line 495): on a 2-cell
periodic grid with cell `0` fluid and cell `1` kinetic, unequal interfacial fluxes yield a nonzero
net mass change. -/
theorem not_mass_hybridDensityStep_eq_without_fluxMatch :
    let regime : ZMod 2 → DomainRegime := ![.fluid, .kinetic]
    let ξ : VelIdx 1 → ℝ := fun _ ↦ 1
    let ρ : ZMod 2 → ℝ := fun _ ↦ 1
    let g_next : ZMod 2 → VelIdx 1 → ℝ := fun _ _ ↦ 0
    let J_half : ZMod 2 → ℝ := ![1, 0]
    ∑ i : ZMod 2, hybridDensityStep 1 1 1 1 1 regime ξ ρ g_next J_half i * 1 ≠
      ∑ i : ZMod 2, ρ i * 1 := by
  intro regime ξ ρ g_next J_half
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
  simp [hybridDensityStep, hybridMacroFlux, regime, J_half, g_next, velQuad]

/-- Dynamic domain adaptation update rule (`Section 2.2` & `Section 2.3`, lines 254-255 and
361-373) using macroscopic remainder threshold $\delta_0$ and perturbation norm threshold $\eta_0$:
- A fluid cell switches to kinetic iff $|\mathcal{R}^n_i| > \delta_0$.
- A kinetic cell remains kinetic iff $\|g^{\varepsilon,n}_{i-1/2}\|_2 > \eta_0$ and
  $\|g^{\varepsilon,n}_{i+1/2}\|_2 > \eta_0$, or $|\mathcal{R}^{\varepsilon,n}_i| > \delta_0$. -/
noncomputable def updateDomainRegime (δ₀ η₀ : ℝ) (reg : DomainRegime)
    (absRem normGLeft normGRight : ℝ) : DomainRegime :=
  match reg with
  | .fluid =>
    if absRem > δ₀ then .kinetic else .fluid
  | .kinetic =>
    if (normGLeft > η₀ ∧ normGRight > η₀) ∨ absRem > δ₀ then .kinetic else .fluid

/-- Unfolding of `updateDomainRegime`. -/
lemma updateDomainRegime_def (δ₀ η₀ : ℝ) (reg : DomainRegime)
    (absRem normGLeft normGRight : ℝ) :
    updateDomainRegime δ₀ η₀ reg absRem normGLeft normGRight =
      match reg with
      | .fluid => if absRem > δ₀ then .kinetic else .fluid
      | .kinetic =>
        if (normGLeft > η₀ ∧ normGRight > η₀) ∨ absRem > δ₀ then .kinetic else .fluid := rfl

/-- Whenever both the macroscopic remainder and perturbation norms are below thresholds
($|\mathcal{R}| \le \delta_0$ and $\|g_\pm\|_2 \le \eta_0$), `updateDomainRegime` places the cell
in the fluid regime regardless of its prior state. -/
theorem updateDomainRegime_eq_fluid_of_le (δ₀ η₀ : ℝ) (reg : DomainRegime)
    {absRem normGLeft normGRight : ℝ}
    (hRem : absRem ≤ δ₀) (hL : normGLeft ≤ η₀) (hR : normGRight ≤ η₀) :
    updateDomainRegime δ₀ η₀ reg absRem normGLeft normGRight = .fluid := by
  cases reg <;> simp [updateDomainRegime, not_lt.mpr hRem, not_lt.mpr hL, not_lt.mpr hR]

end HybridSchemeAndIndicators

end Papers.arxiv_2511_13386
