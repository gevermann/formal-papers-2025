module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Pacheco-Pozo, Igor M. Sokolov, Ralf
   Metzler, Diego Krapf, "Heterogeneous diffusion in an harmonic potential: the role of the
   interpretation", arXiv:2505.13363 (v1), https://arxiv.org/abs/2505.13363. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# General Heterogeneous Ornstein–Uhlenbeck Fokker–Planck Equation and Flux Jump

Formalizes Section 3 (`adrian_ou.tex`, lines 179–277,
Eqs. (8)–(15)) and Appendix A (`adrian_ou.tex`, lines 691–770,
Eqs. (A.1)–(A.9)) of `arXiv:2505.13363v1`.

## Main declarations

- `heteroOUFlux`: diffusive probability flux
  $\mathcal{J}(x) = -(x/\tau)p(x) - D^\alpha(x)\partial_x[D^{1-\alpha}(x)p(x)]$ (Eq. (A.3)).
- `heteroOUFokkerPlanckRhs`, `heteroOUFokkerPlanckRhs_eq_neg_deriv_flux`: spatial Fokker–Planck
  operator (Eq. (9)) and continuity identity $\partial_t p = -\partial_x \mathcal{J}$ (Eq. (A.2)).
- `effectivePotential`, `effectivePotential_hanggiKlimontovich`,
  `heteroOUFlux_eq_of_differentiable`, `heteroOUFokkerPlanckRhs_eq_effectivePotential`,
  `heteroOUFokkerPlanckRhs_eq_expanded`, `heteroOUFlux_const_diffusivity`: effective potential
  $V_{\mathrm{eff}}(x) = x^2/(2\tau) + (1-\alpha)D(x)$ (Eq. (12)), reduction to the bare
  harmonic potential at $\alpha = 1$, expanded flux/Fokker–Planck form for differentiable $D$
  and $p$ (Eqs. (10)–(11)), and $\alpha$-independence for constant diffusivity.
- `generalHeteroStationaryPdf`, `generalHeteroStationaryPdf_zero_flux`,
  `heteroOUFlux_eq_const_of_fokkerPlanck_zero`, `eq_generalHeteroStationaryPdf_of_zero_flux`,
  `generalHeteroStationaryPdf_const_diffusivity`: general stationary density (Eq. (15)), zero-flux
  stationarity verification and derivation from Eqs. (13)–(14), and constant-$D$ reduction.
- `integral_mul_eq_mul_integral_of_continuous_nonneg`: weighted First Mean Value Theorem for
  integrals $\int_a^b f(x)g(x)\,dx = f(c)\int_a^b g(x)\,dx$ via compactness and IVT (Eq. (A.7)).
- `interface_integral_balance`, `tendsto_interface_balance_eps_zero`,
  `interface_jump_of_continuous_flux`, `interface_jump_eq`: flux-continuity integral balance
  across $[-\varepsilon, \varepsilon]$, $\varepsilon \to 0^+$ limit, continuity of
  $D^{1-\alpha}(x)p(x)$ at $x = 0$, and the interface jump condition
  $D_+^{1-\alpha} p(0_+) = D_-^{1-\alpha} p(0_-)$ (Eq. (A.9)).

## Source correspondence

- `adrian_ou.tex` Section 3 (lines 179–277), Eqs. (8)–(15):
  `\label{eq:OU_postion}`, `\label{eq:FP_alpha}`, `\label{eq:FP_alpha_derivatives}`,
  `\label{eq:PDF_eq_position}`.
- `adrian_ou.tex` Appendix A (lines 691–770), Eqs. (A.1)–(A.9):
  `\label{ap:flux}`, `\label{eq:flux}`, `\label{eq:integrals}`, `\label{eq:condi}`.
-/

@[expose] public section

namespace Papers.arxiv_2505_13363

open MeasureTheory Real Set Filter Topology

/-! ### Diffusive flux and Fokker–Planck continuity form (Eqs. (9), (A.1)–(A.3)) -/

/-- Diffusive probability flux $\mathcal{J}(x) = -(x/\tau) p(x) - D^\alpha(x) \partial_x
[D^{1-\alpha}(x) p(x)]$ for the general heterogeneous Ornstein–Uhlenbeck process (Eq. (A.3)). -/
noncomputable def heteroOUFlux (D : ℝ → ℝ) (τ α : ℝ) (p : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(x / τ) * p x - (D x) ^ α * deriv (fun y ↦ (D y) ^ (1 - α) * p y) x

lemma heteroOUFlux_def (D : ℝ → ℝ) (τ α : ℝ) (p : ℝ → ℝ) :
    heteroOUFlux D τ α p =
      fun x ↦ -(x / τ) * p x - (D x) ^ α * deriv (fun y ↦ (D y) ^ (1 - α) * p y) x := rfl

lemma heteroOUFlux_apply (D : ℝ → ℝ) (τ α : ℝ) (p : ℝ → ℝ) (x : ℝ) :
    heteroOUFlux D τ α p x =
      -(x / τ) * p x - (D x) ^ α * deriv (fun y ↦ (D y) ^ (1 - α) * p y) x := rfl

/-- Spatial right-hand side $\partial_x \{(x/\tau) p(x) + D^\alpha(x) \partial_x
[D^{1-\alpha}(x) p(x)]\}$ of the heterogeneous Ornstein–Uhlenbeck Fokker–Planck equation
(Eq. (9)). -/
noncomputable def heteroOUFokkerPlanckRhs (D : ℝ → ℝ) (τ α : ℝ) (p : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv (fun y ↦ (y / τ) * p y + (D y) ^ α * deriv (fun z ↦ (D z) ^ (1 - α) * p z) y) x

lemma heteroOUFokkerPlanckRhs_def (D : ℝ → ℝ) (τ α : ℝ) (p : ℝ → ℝ) :
    heteroOUFokkerPlanckRhs D τ α p =
      fun x ↦ deriv
        (fun y ↦ (y / τ) * p y + (D y) ^ α * deriv (fun z ↦ (D z) ^ (1 - α) * p z) y) x := rfl

lemma heteroOUFokkerPlanckRhs_apply (D : ℝ → ℝ) (τ α : ℝ) (p : ℝ → ℝ) (x : ℝ) :
    heteroOUFokkerPlanckRhs D τ α p x =
      deriv (fun y ↦ (y / τ) * p y + (D y) ^ α * deriv (fun z ↦ (D z) ^ (1 - α) * p z) y) x := rfl

/-- Conservation-law form of the heterogeneous Ornstein–Uhlenbeck Fokker–Planck equation
(Eq. (A.2)): the spatial operator equals $-\partial_x \mathcal{J}(x)$. -/
theorem heteroOUFokkerPlanckRhs_eq_neg_deriv_flux (D : ℝ → ℝ) (τ α : ℝ) (p : ℝ → ℝ) (x : ℝ) :
    heteroOUFokkerPlanckRhs D τ α p x = -deriv (heteroOUFlux D τ α p) x := by
  have hfun :
      (fun y ↦ (y / τ) * p y + (D y) ^ α * deriv (fun z ↦ (D z) ^ (1 - α) * p z) y) =
        -heteroOUFlux D τ α p := by
    ext y
    simp only [Pi.neg_apply, heteroOUFlux_apply]
    ring
  rw [heteroOUFokkerPlanckRhs_apply, hfun, deriv.neg]

/-! ### Effective potential and differentiable expansion (Eqs. (10)–(12)) -/

/-- Effective potential $V_{\mathrm{eff}}(x) = x^2/(2\tau) + (1 - \alpha) D(x)$ incorporating
the spurious drift $(1 - \alpha) D(x)$ (Eq. (12)). -/
noncomputable def effectivePotential (D : ℝ → ℝ) (τ α x : ℝ) : ℝ :=
  x ^ 2 / (2 * τ) + (1 - α) * D x

lemma effectivePotential_def (D : ℝ → ℝ) (τ α : ℝ) :
    effectivePotential D τ α = fun x ↦ x ^ 2 / (2 * τ) + (1 - α) * D x := rfl

lemma effectivePotential_apply (D : ℝ → ℝ) (τ α x : ℝ) :
    effectivePotential D τ α x = x ^ 2 / (2 * τ) + (1 - α) * D x := rfl

/-- In the Hänggi–Klimontovich interpretation ($\alpha = 1$), the spurious drift vanishes and
the effective potential reduces to the bare harmonic potential $x^2/(2\tau)$. -/
@[simp]
theorem effectivePotential_hanggiKlimontovich (D : ℝ → ℝ) (τ x : ℝ) :
    effectivePotential D τ 1 x = x ^ 2 / (2 * τ) := by
  simp [effectivePotential_apply]

/-- Derivative of the effective potential $V_{\mathrm{eff}}'(x) = x/\tau + (1 - \alpha) D'(x)$
when $D$ is differentiable at $x$. -/
theorem hasDerivAt_effectivePotential {D : ℝ → ℝ} {D' τ α x : ℝ} (hdD : HasDerivAt D D' x) :
    HasDerivAt (effectivePotential D τ α) (x / τ + (1 - α) * D') x := by
  have hquad : HasDerivAt (fun y ↦ y ^ 2 / (2 * τ)) (x / τ) x := by
    have h1 : HasDerivAt (fun y : ℝ ↦ y ^ 2) ((2 : ℕ) * x ^ (2 - 1)) x := hasDerivAt_pow 2 x
    convert h1.div_const (2 * τ) using 1
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  exact hquad.add (hdD.const_mul (1 - α))

/-- Expanded diffusive flux when $D(x) > 0$ and both $D$ and $p$ are differentiable at $x$
(Eqs. (10)–(11)): $\mathcal{J}(x) = -[(x/\tau + (1-\alpha)D'(x))p(x) + D(x)p'(x)]$. -/
theorem heteroOUFlux_eq_of_differentiable {D p : ℝ → ℝ} {D' p' τ α x : ℝ}
    (hD : 0 < D x) (hdD : HasDerivAt D D' x) (hdp : HasDerivAt p p' x) :
    heteroOUFlux D τ α p x = -((x / τ + (1 - α) * D') * p x + D x * p') := by
  have hrpow := hdD.rpow_const (p := 1 - α) (Or.inl hD.ne')
  have hprod : HasDerivAt (fun y ↦ (D y) ^ (1 - α) * p y)
      (D' * (1 - α) * (D x) ^ (1 - α - 1) * p x + (D x) ^ (1 - α) * p') x :=
    hrpow.mul hdp
  rw [heteroOUFlux_apply, hprod.deriv]
  have hpow1 : (D x) ^ α * (D x) ^ (1 - α - 1) = 1 := by
    rw [← Real.rpow_add hD]
    have hexp : α + (1 - α - 1) = 0 := by ring
    rw [hexp, Real.rpow_zero]
  have hpow2 : (D x) ^ α * (D x) ^ (1 - α) = D x := by
    rw [← Real.rpow_add hD]
    have hexp : α + (1 - α) = 1 := by ring
    rw [hexp, Real.rpow_one]
  calc
    -(x / τ) * p x -
        (D x) ^ α * (D' * (1 - α) * (D x) ^ (1 - α - 1) * p x + (D x) ^ (1 - α) * p')
      = -(x / τ) * p x -
          ((1 - α) * ((D x) ^ α * (D x) ^ (1 - α - 1)) * D' * p x +
            ((D x) ^ α * (D x) ^ (1 - α)) * p') := by ring
    _ = -((x / τ + (1 - α) * D') * p x + D x * p') := by
          rw [hpow1, hpow2]
          ring

/-- Expanded Fokker–Planck right-hand side in terms of the effective potential $V_{\mathrm{eff}}$
when $D > 0$ and both $D$ and $p$ are differentiable everywhere (Eqs. (11)–(12)). -/
theorem heteroOUFokkerPlanckRhs_eq_effectivePotential {D p : ℝ → ℝ} (τ α : ℝ)
    (hD_pos : ∀ x, 0 < D x) (hD_diff : Differentiable ℝ D) (hp_diff : Differentiable ℝ p)
    (x : ℝ) :
    heteroOUFokkerPlanckRhs D τ α p x =
      deriv (fun y ↦ deriv (effectivePotential D τ α) y * p y + D y * deriv p y) x := by
  have hfun :
      (fun y ↦ (y / τ) * p y + (D y) ^ α * deriv (fun z ↦ (D z) ^ (1 - α) * p z) y) =
        fun y ↦ deriv (effectivePotential D τ α) y * p y + D y * deriv p y := by
    ext y
    have h1 := heteroOUFlux_eq_of_differentiable (τ := τ) (α := α)
      (hD_pos y) (hD_diff y).hasDerivAt (hp_diff y).hasDerivAt
    rw [heteroOUFlux_apply] at h1
    have h2 : deriv (effectivePotential D τ α) y = y / τ + (1 - α) * deriv D y :=
      (hasDerivAt_effectivePotential (hD_diff y).hasDerivAt).deriv
    rw [h2]
    linarith
  rw [heteroOUFokkerPlanckRhs_apply, hfun]

/-- Derivative-expanded Fokker–Planck right-hand side for differentiable positive diffusivity $D$
and differentiable density $p$ (Eq. (10), `\label{eq:FP_alpha_derivatives}`):
$\partial_x [(x/\tau + (1 - \alpha) D'(x)) p(x) + D(x) p'(x)]$. -/
theorem heteroOUFokkerPlanckRhs_eq_expanded {D p : ℝ → ℝ} (τ α : ℝ)
    (hD_pos : ∀ x, 0 < D x) (hD_diff : Differentiable ℝ D) (hp_diff : Differentiable ℝ p)
    (x : ℝ) :
    heteroOUFokkerPlanckRhs D τ α p x =
      deriv (fun y ↦ (y / τ + (1 - α) * deriv D y) * p y + D y * deriv p y) x := by
  rw [heteroOUFokkerPlanckRhs_eq_effectivePotential τ α hD_pos hD_diff hp_diff x]
  have hfun :
      (fun y ↦ deriv (effectivePotential D τ α) y * p y + D y * deriv p y) =
        fun y ↦ (y / τ + (1 - α) * deriv D y) * p y + D y * deriv p y := by
    ext y
    rw [(hasDerivAt_effectivePotential (hD_diff y).hasDerivAt).deriv]
  rw [hfun]

/-- When the diffusion coefficient $D(x) \equiv c > 0$ is constant, the diffusive flux equals
$-(x/\tau)p(x) - c p'(x)$ and is independent of the interpretation parameter $\alpha$. -/
theorem heteroOUFlux_const_diffusivity_eq {c : ℝ} (hc : 0 < c) (τ α : ℝ) (p : ℝ → ℝ) (x : ℝ) :
    heteroOUFlux (fun _ ↦ c) τ α p x = -(x / τ) * p x - c * deriv p x := by
  rw [heteroOUFlux_apply, deriv_const_mul_field]
  have hpow : c ^ α * c ^ (1 - α) = c := by
    rw [← Real.rpow_add hc]
    have hexp : α + (1 - α) = 1 := by ring
    rw [hexp, Real.rpow_one]
  calc
    -(x / τ) * p x - c ^ α * (c ^ (1 - α) * deriv p x)
      = -(x / τ) * p x - (c ^ α * c ^ (1 - α)) * deriv p x := by ring
    _ = -(x / τ) * p x - c * deriv p x := by rw [hpow]

/-- Independence of the diffusive flux on the interpretation parameter $\alpha$ for any constant
diffusion coefficient $c > 0$. -/
theorem heteroOUFlux_const_diffusivity {c : ℝ} (hc : 0 < c) (τ α₁ α₂ : ℝ) (p : ℝ → ℝ) (x : ℝ) :
    heteroOUFlux (fun _ ↦ c) τ α₁ p x = heteroOUFlux (fun _ ↦ c) τ α₂ p x := by
  rw [heteroOUFlux_const_diffusivity_eq hc, heteroOUFlux_const_diffusivity_eq hc]

/-! ### General stationary distribution (Eqs. (13)–(15)) -/

/-- Stationary probability density $p_{\mathrm{st}}(x) = \mathcal{N} D^{\alpha - 1}(x)
\exp[-\tau^{-1} \int_0^x (u / D(u))\,du]$ for the general heterogeneous Ornstein–Uhlenbeck
process (Eq. (15)). -/
noncomputable def generalHeteroStationaryPdf (D : ℝ → ℝ) (τ α N x : ℝ) : ℝ :=
  N * (D x) ^ (α - 1) * Real.exp (-(1 / τ) * ∫ u in (0 : ℝ)..x, u / D u)

lemma generalHeteroStationaryPdf_def (D : ℝ → ℝ) (τ α N : ℝ) :
    generalHeteroStationaryPdf D τ α N =
      fun x ↦ N * (D x) ^ (α - 1) * Real.exp (-(1 / τ) * ∫ u in (0 : ℝ)..x, u / D u) := rfl

lemma generalHeteroStationaryPdf_apply (D : ℝ → ℝ) (τ α N x : ℝ) :
    generalHeteroStationaryPdf D τ α N x =
      N * (D x) ^ (α - 1) * Real.exp (-(1 / τ) * ∫ u in (0 : ℝ)..x, u / D u) := rfl

/-- Zero-flux stationarity of $p_{\mathrm{st}}(x)$ (Eqs. (14)–(15)): for any continuous strictly
positive diffusivity $D$, the diffusive flux of `generalHeteroStationaryPdf` vanishes identically
on $\mathbb{R}$. -/
theorem generalHeteroStationaryPdf_zero_flux {D : ℝ → ℝ} (hD_cont : Continuous D)
    (hD_pos : ∀ y, 0 < D y) (τ α N x : ℝ) :
    heteroOUFlux D τ α (generalHeteroStationaryPdf D τ α N) x = 0 := by
  have hprod :
      (fun y ↦ (D y) ^ (1 - α) * generalHeteroStationaryPdf D τ α N y) =
        fun y ↦ N * Real.exp (-(1 / τ) * ∫ u in (0 : ℝ)..y, u / D u) := by
    ext y
    rw [generalHeteroStationaryPdf_apply]
    have hpow : (D y) ^ (1 - α) * (D y) ^ (α - 1) = 1 := by
      rw [← Real.rpow_add (hD_pos y)]
      have hexp : (1 - α) + (α - 1) = 0 := by ring
      rw [hexp, Real.rpow_zero]
    calc
      (D y) ^ (1 - α) *
          (N * (D y) ^ (α - 1) * Real.exp (-(1 / τ) * ∫ u in (0 : ℝ)..y, u / D u))
        = N * ((D y) ^ (1 - α) * (D y) ^ (α - 1)) *
            Real.exp (-(1 / τ) * ∫ u in (0 : ℝ)..y, u / D u) := by ring
      _ = N * Real.exp (-(1 / τ) * ∫ u in (0 : ℝ)..y, u / D u) := by rw [hpow, mul_one]
  have hcont : Continuous (fun u ↦ u / D u) :=
    continuous_id.div hD_cont (fun u ↦ (hD_pos u).ne')
  have hint_deriv : HasDerivAt (fun y ↦ ∫ u in (0 : ℝ)..y, u / D u) (x / D x) x :=
    intervalIntegral.integral_hasDerivAt_right
      (hcont.intervalIntegrable 0 x)
      (hcont.stronglyMeasurableAtFilter volume (𝓝 x))
      hcont.continuousAt
  have hexp_arg : HasDerivAt (fun y ↦ -(1 / τ) * ∫ u in (0 : ℝ)..y, u / D u)
      (-(1 / τ) * (x / D x)) x :=
    hint_deriv.const_mul (-(1 / τ))
  have hg_deriv :
      HasDerivAt (fun y ↦ N * Real.exp (-(1 / τ) * ∫ u in (0 : ℝ)..y, u / D u))
        (N * (Real.exp (-(1 / τ) * ∫ u in (0 : ℝ)..x, u / D u) * (-(1 / τ) * (x / D x)))) x :=
    (hexp_arg.exp).const_mul N
  rw [heteroOUFlux_apply, hprod, hg_deriv.deriv, generalHeteroStationaryPdf_apply]
  have hpow2 : (D x) ^ α / D x = (D x) ^ (α - 1) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add (hD_pos x), sub_eq_add_neg]
  calc
    -(x / τ) * (N * (D x) ^ (α - 1) * Real.exp (-(1 / τ) * ∫ u in (0 : ℝ)..x, u / D u)) -
        (D x) ^ α *
          (N * (Real.exp (-(1 / τ) * ∫ u in (0 : ℝ)..x, u / D u) * (-(1 / τ) * (x / D x))))
      = -(x / τ) * (N * (D x) ^ (α - 1) * Real.exp (-(1 / τ) * ∫ u in (0 : ℝ)..x, u / D u)) +
          (x / τ) * (N * ((D x) ^ α / D x) *
            Real.exp (-(1 / τ) * ∫ u in (0 : ℝ)..x, u / D u)) := by ring
    _ = 0 := by rw [hpow2]; ring

/-- Stationary Fokker–Planck equation (Eq. (13)): `generalHeteroStationaryPdf` lies in the
kernel of `heteroOUFokkerPlanckRhs`. -/
theorem generalHeteroStationaryPdf_solves_fokkerPlanck {D : ℝ → ℝ} (hD_cont : Continuous D)
    (hD_pos : ∀ y, 0 < D y) (τ α N x : ℝ) :
    heteroOUFokkerPlanckRhs D τ α (generalHeteroStationaryPdf D τ α N) x = 0 := by
  rw [heteroOUFokkerPlanckRhs_eq_neg_deriv_flux]
  have hzero : heteroOUFlux D τ α (generalHeteroStationaryPdf D τ α N) = fun _ ↦ 0 := by
    ext y
    exact generalHeteroStationaryPdf_zero_flux hD_cont hD_pos τ α N y
  rw [hzero, deriv_const, neg_zero]

/-- Constant-flux step (Eq. (13) $\Rightarrow$ Eq. (14)): any stationary solution with
differentiable flux has spatially constant flux $\mathcal{J}(x) \equiv \mathcal{J}(0)$. -/
theorem heteroOUFlux_eq_const_of_fokkerPlanck_zero {D p : ℝ → ℝ} (τ α : ℝ)
    (hfp : ∀ y, heteroOUFokkerPlanckRhs D τ α p y = 0)
    (hJ_diff : Differentiable ℝ (heteroOUFlux D τ α p)) (x : ℝ) :
    heteroOUFlux D τ α p x = heteroOUFlux D τ α p 0 := by
  refine is_const_of_deriv_eq_zero hJ_diff (fun y ↦ ?_) x 0
  have h := hfp y
  rw [heteroOUFokkerPlanckRhs_eq_neg_deriv_flux] at h
  linarith

/-- Derivation of the general stationary density Eq. (15) from the zero-flux condition Eq. (14):
for any continuous strictly positive diffusivity $D$ and any density $p$ such that
$q(y) = D(y)^{1-\alpha} p(y)$ is differentiable and has zero flux everywhere, $p$ equals
`generalHeteroStationaryPdf D τ α (D(0)^{1-\alpha} p(0))`. -/
theorem eq_generalHeteroStationaryPdf_of_zero_flux {D p : ℝ → ℝ} (hD_cont : Continuous D)
    (hD_pos : ∀ y, 0 < D y) (τ α : ℝ)
    (hq_diff : Differentiable ℝ (fun y ↦ (D y) ^ (1 - α) * p y))
    (hJ_zero : ∀ y, heteroOUFlux D τ α p y = 0) (x : ℝ) :
    p x = generalHeteroStationaryPdf D τ α ((D 0) ^ (1 - α) * p 0) x := by
  let q : ℝ → ℝ := fun y ↦ (D y) ^ (1 - α) * p y
  let Φ : ℝ → ℝ := fun y ↦ (1 / τ) * ∫ u in (0 : ℝ)..y, u / D u
  let g : ℝ → ℝ := fun y ↦ q y * Real.exp (Φ y)
  have hcont : Continuous (fun u ↦ u / D u) :=
    continuous_id.div hD_cont (fun u ↦ (hD_pos u).ne')
  have hΦ_deriv : ∀ y, HasDerivAt Φ ((1 / τ) * (y / D y)) y := fun y ↦
    (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 y)
      (hcont.stronglyMeasurableAtFilter volume (𝓝 y)) hcont.continuousAt).const_mul (1 / τ)
  have hg_deriv : ∀ y, HasDerivAt g 0 y := by
    intro y
    have hJy := hJ_zero y
    rw [heteroOUFlux_apply] at hJy
    have hDa_ne : (D y) ^ α ≠ 0 := (Real.rpow_pos_of_pos (hD_pos y) α).ne'
    have hq_ode : deriv q y = -((1 / τ) * (y / D y)) * q y := by
      have hD_rel : (D y) ^ (1 - α) * (D y) ^ α = D y := by
        rw [← Real.rpow_add (hD_pos y)]
        have hexp : (1 - α) + α = 1 := by ring
        rw [hexp, Real.rpow_one]
      have hJy' : (D y) ^ α * deriv q y = -(y / τ) * p y := by linarith
      have hDa_pos : 0 < (D y) ^ α := Real.rpow_pos_of_pos (hD_pos y) α
      have hDy_pos : 0 < D y := hD_pos y
      have h1 : (D y) ^ (1 - α) * D y ^ α * (D y)⁻¹ = 1 := by
        rw [hD_rel, mul_inv_cancel₀ hDy_pos.ne']
      calc
        deriv q y = (deriv q y * (D y) ^ α) * ((D y) ^ α)⁻¹ := by
          rw [mul_inv_cancel_right₀ hDa_pos.ne']
        _ = ((-(y / τ) * p y) * ((D y) ^ α)⁻¹) * 1 := by
          rw [mul_comm (deriv q y), hJy', mul_one]
        _ = ((-(y / τ) * p y) * ((D y) ^ α)⁻¹) * ((D y) ^ (1 - α) * D y ^ α * (D y)⁻¹) := by
          rw [h1]
        _ = -((1 / τ) * (y / D y)) * q y := by
          dsimp [q]
          rw [div_eq_mul_inv]
          ring_nf
          rw [mul_inv_cancel_right₀ hDa_pos.ne']
    have hprod := (hq_diff y).hasDerivAt.mul (hΦ_deriv y).exp
    refine hprod.congr_deriv ?_
    rw [hq_ode]
    ring
  have hg_const : g x = g 0 :=
    is_const_of_deriv_eq_zero (fun y ↦ (hg_deriv y).differentiableAt)
      (fun y ↦ (hg_deriv y).deriv) x 0
  have hΦ0 : Φ 0 = 0 := by simp [Φ]
  have hq_eq : q x = q 0 * Real.exp (-Φ x) := by
    have heq : q x * Real.exp (Φ x) = q 0 := by
      simpa [g, hΦ0] using hg_const
    calc
      q x = (q x * Real.exp (Φ x)) * Real.exp (-Φ x) := by
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ = q 0 * Real.exp (-Φ x) := by rw [heq]
  have hpow : (D x) ^ (α - 1) * (D x) ^ (1 - α) = 1 := by
    rw [← Real.rpow_add (hD_pos x)]
    have hexp : (α - 1) + (1 - α) = 0 := by ring
    rw [hexp, Real.rpow_zero]
  rw [generalHeteroStationaryPdf_apply]
  calc
    p x = ((D x) ^ (α - 1) * (D x) ^ (1 - α)) * p x := by rw [hpow, one_mul]
    _ = (D x) ^ (α - 1) * q x := by dsimp [q]; ring
    _ = (D x) ^ (α - 1) * (q 0 * Real.exp (-Φ x)) := by rw [hq_eq]
    _ = ((D 0) ^ (1 - α) * p 0) * (D x) ^ (α - 1) *
          Real.exp (-(1 / τ) * ∫ u in (0 : ℝ)..x, u / D u) := by
      dsimp [q, Φ]
      rw [neg_mul]
      ring

/-- Reduction of `generalHeteroStationaryPdf` for constant diffusivity $D(x) \equiv c > 0$ to
the homogeneous Boltzmann–Gaussian density $(N c^{\alpha - 1}) \exp(-x^2/(2c\tau))$ (Eqs. (6),
(15)). -/
theorem generalHeteroStationaryPdf_const_diffusivity {c : ℝ} (hc : 0 < c) (τ α N x : ℝ) :
    generalHeteroStationaryPdf (fun _ ↦ c) τ α N x =
      (N * c ^ (α - 1)) * Real.exp (-(x ^ 2) / (2 * c * τ)) := by
  rw [generalHeteroStationaryPdf_apply]
  have hint : ∫ u in (0 : ℝ)..x, u / c = x ^ 2 / (2 * c) := by
    have hderiv : ∀ u ∈ uIcc (0 : ℝ) x, HasDerivAt (fun z : ℝ ↦ z ^ 2 / (2 * c)) (u / c) u := by
      intro u _
      have hd := (hasDerivAt_pow 2 u).div_const (2 * c)
      refine hd.congr_deriv ?_
      field_simp [hc.ne']
      ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_id.div_const c).intervalIntegrable 0 x)
    simpa [zero_pow, zero_div, sub_zero] using hftc
  rw [hint]
  congr 1
  congr 1
  have hc0 : c ≠ 0 := hc.ne'
  ring

/-! ### Appendix A: Weighted First Mean Value Theorem and interface jump (Eq. (A.9)) -/

/-- Weighted First Mean Value Theorem for integrals (Appendix A): if $a \le b$, $f$ is continuous
on $[a, b]$, and $g$ is interval integrable and non-negative on $[a, b]$, then there exists
$c \in [a, b]$ such that $\int_a^b f(x) g(x)\,dx = f(c) \int_a^b g(x)\,dx$. -/
theorem integral_mul_eq_mul_integral_of_continuous_nonneg {f g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (hg_int : IntervalIntegrable g volume a b)
    (hg_nonneg : ∀ x ∈ Icc a b, 0 ≤ g x) :
    ∃ c ∈ Icc a b, ∫ x in a..b, f x * g x = f c * ∫ x in a..b, g x := by
  have hne : (Icc a b).Nonempty := nonempty_Icc.mpr hab
  obtain ⟨c_min, hc_min_mem, hc_min⟩ := isCompact_Icc.exists_isMinOn hne hf
  obtain ⟨c_max, hc_max_mem, hc_max⟩ := isCompact_Icc.exists_isMaxOn hne hf
  have hfu : ContinuousOn f (uIcc a b) := by rwa [uIcc_of_le hab]
  have hfg_int : IntervalIntegrable (fun x ↦ f x * g x) volume a b :=
    hg_int.continuousOn_mul hfu
  have hlower : f c_min * ∫ x in a..b, g x ≤ ∫ x in a..b, f x * g x := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hab (hg_int.const_mul (f c_min)) hfg_int
      (fun x hx ↦ mul_le_mul_of_nonneg_right (hc_min hx) (hg_nonneg x hx))
  have hupper : ∫ x in a..b, f x * g x ≤ f c_max * ∫ x in a..b, g x := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hab hfg_int (hg_int.const_mul (f c_max))
      (fun x hx ↦ mul_le_mul_of_nonneg_right (hc_max hx) (hg_nonneg x hx))
  have hI_nonneg : 0 ≤ ∫ x in a..b, g x :=
    intervalIntegral.integral_nonneg hab hg_nonneg
  rcases eq_or_lt_of_le hI_nonneg with hI_zero | hI_pos
  · refine ⟨a, left_mem_Icc.mpr hab, ?_⟩
    rw [← hI_zero, mul_zero] at hlower hupper ⊢
    exact le_antisymm hupper hlower
  · set I := ∫ x in a..b, g x
    set μ := (∫ x in a..b, f x * g x) / I
    have hμ_ge : f c_min ≤ μ := (le_div_iff₀ hI_pos).mpr hlower
    have hμ_le : μ ≤ f c_max := (div_le_iff₀ hI_pos).mpr hupper
    rcases le_total c_min c_max with hcc | hcc
    · have hsub : Icc c_min c_max ⊆ Icc a b := Icc_subset_Icc hc_min_mem.1 hc_max_mem.2
      obtain ⟨c, hc_mem, hfc⟩ :=
        intermediate_value_Icc hcc (hf.mono hsub) ⟨hμ_ge, hμ_le⟩
      refine ⟨c, hsub hc_mem, ?_⟩
      rw [hfc]
      exact (div_mul_cancel₀ _ hI_pos.ne').symm
    · have hsub : Icc c_max c_min ⊆ Icc a b := Icc_subset_Icc hc_max_mem.1 hc_min_mem.2
      have hneg_cont : ContinuousOn (fun x ↦ -f x) (Icc c_max c_min) :=
        (hf.mono hsub).neg
      obtain ⟨c, hc_mem, hfc⟩ :=
        intermediate_value_Icc hcc hneg_cont ⟨neg_le_neg hμ_le, neg_le_neg hμ_ge⟩
      refine ⟨c, hsub hc_mem, ?_⟩
      have hfc' : f c = μ := neg_inj.mp hfc
      rw [hfc']
      exact (div_mul_cancel₀ _ hI_pos.ne').symm

private lemma ae_lt_zero_uIoc {a : ℝ} (ha : a ≤ 0) :
    ∀ᵐ x ∂volume, x ∈ uIoc a 0 → x < 0 := by
  rw [uIoc_of_le ha]
  have hnull : volume ({0} : Set ℝ) = 0 := measure_singleton 0
  filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx hmem
  exact lt_of_le_of_ne hmem.2 hx

private lemma ae_nonneg_uIoc {b : ℝ} (hb : 0 ≤ b) :
    ∀ᵐ x ∂volume, x ∈ uIoc 0 b → 0 ≤ x := by
  rw [uIoc_of_le hb]
  exact Filter.Eventually.of_forall (fun _ hx ↦ le_of_lt hx.1)

private lemma flux_div_integral_mvt {D : ℝ → ℝ} {DMinus DPlus τ α ε : ℝ} {p : ℝ → ℝ}
    (hD : ∀ x, D x = if 0 ≤ x then DPlus else DMinus)
    (hDMinus : 0 < DMinus) (hDPlus : 0 < DPlus)
    (hJ_cont : Continuous (heteroOUFlux D τ α p)) (hε_pos : 0 < ε) :
    ∃ x' ∈ Icc (-ε) ε,
      ∫ x in (-ε)..ε, heteroOUFlux D τ α p x / (D x) ^ α =
        heteroOUFlux D τ α p x' * (ε / DPlus ^ α + ε / DMinus ^ α) := by
  have hD_pos : ∀ x, 0 < D x := fun x ↦ by rw [hD]; split_ifs <;> assumption
  have hDinv_int : IntervalIntegrable (fun x ↦ (D x) ^ (-α)) volume (-ε) ε := by
    have hleft : IntervalIntegrable (fun x ↦ (D x) ^ (-α)) volume (-ε) 0 := by
      refine (intervalIntegrable_const (c := DMinus ^ (-α))).congr_ae ?_
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [ae_lt_zero_uIoc (neg_nonpos.mpr hε_pos.le)] with x hx hmem
      simp [hD x, not_le.mpr (hx hmem)]
    have hright : IntervalIntegrable (fun x ↦ (D x) ^ (-α)) volume 0 ε := by
      refine (intervalIntegrable_const (c := DPlus ^ (-α))).congr_ae ?_
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [ae_nonneg_uIoc hε_pos.le] with x hx hmem
      simp [hD x, hx hmem]
    exact hleft.trans hright
  obtain ⟨x', hx'_mem, hx'_eq⟩ :=
    integral_mul_eq_mul_integral_of_continuous_nonneg (by linarith)
      hJ_cont.continuousOn hDinv_int
      (fun x _ ↦ (Real.rpow_pos_of_pos (hD_pos x) (-α)).le)
  have hDinv_val : ∫ x in (-ε)..ε, (D x) ^ (-α) = ε / DPlus ^ α + ε / DMinus ^ α := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hDinv_int.mono_set (uIcc_subset_uIcc_left (by
        rw [uIcc_of_le (by linarith)]; exact ⟨by linarith, hε_pos.le⟩)))
      (hDinv_int.mono_set (uIcc_subset_uIcc_right (by
        rw [uIcc_of_le (by linarith)]; exact ⟨neg_nonpos.mpr hε_pos.le, by linarith⟩)))]
    have hL : ∫ x in (-ε)..0, (D x) ^ (-α) = ε / DMinus ^ α := by
      have hc : ∫ x in (-ε)..0, (D x) ^ (-α) = ∫ _ in (-ε)..0, DMinus ^ (-α) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [ae_lt_zero_uIoc (neg_nonpos.mpr hε_pos.le)] with x hx hmem
        simp [hD x, not_le.mpr (hx hmem)]
      rw [hc, intervalIntegral.integral_const, smul_eq_mul, Real.rpow_neg hDMinus.le]
      ring
    have hR : ∫ x in 0..ε, (D x) ^ (-α) = ε / DPlus ^ α := by
      have hc : ∫ x in 0..ε, (D x) ^ (-α) = ∫ _ in 0..ε, DPlus ^ (-α) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [ae_nonneg_uIoc hε_pos.le] with x hx hmem
        simp [hD x, hx hmem]
      rw [hc, intervalIntegral.integral_const, smul_eq_mul, Real.rpow_neg hDPlus.le]
      ring
    rw [hL, hR, add_comm]
  refine ⟨x', hx'_mem, ?_⟩
  have hcongr : (fun x ↦ heteroOUFlux D τ α p x / (D x) ^ α) =
      fun x ↦ heteroOUFlux D τ α p x * (D x) ^ (-α) := by
    ext x
    rw [div_eq_mul_inv, Real.rpow_neg (hD_pos x).le]
  rw [hcongr, hx'_eq, hDinv_val]

private lemma hpD_intervalIntegrable {D : ℝ → ℝ} {DMinus DPlus α a b : ℝ} {p : ℝ → ℝ}
    (hD : ∀ x, D x = if 0 ≤ x then DPlus else DMinus)
    (hp_int : IntervalIntegrable p volume (-1) 1)
    (ha : -1 ≤ a) (ha0 : a ≤ 0) (hb0 : 0 ≤ b) (hb : b ≤ 1) :
    IntervalIntegrable (fun x ↦ p x / (D x) ^ α) volume a b := by
  have hp_ab : IntervalIntegrable p volume a b :=
    hp_int.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le (by norm_num)]; exact ⟨ha, by linarith⟩)
      (by rw [uIcc_of_le (by norm_num)]; exact ⟨by linarith, hb⟩))
  have hleft : IntervalIntegrable (fun x ↦ p x / (D x) ^ α) volume a 0 := by
    have h0 : IntervalIntegrable (fun x ↦ p x / DMinus ^ α) volume a 0 :=
      (hp_ab.mono_set (uIcc_subset_uIcc_left (by
        rw [uIcc_of_le (by linarith)]; exact ⟨ha0, hb0⟩))).div_const _
    refine h0.congr_ae ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [ae_lt_zero_uIoc ha0] with x hx hmem
    simp [hD x, not_le.mpr (hx hmem)]
  have hright : IntervalIntegrable (fun x ↦ p x / (D x) ^ α) volume 0 b := by
    have h0 : IntervalIntegrable (fun x ↦ p x / DPlus ^ α) volume 0 b :=
      (hp_ab.mono_set (uIcc_subset_uIcc_right (by
        rw [uIcc_of_le (by linarith)]; exact ⟨ha0, hb0⟩))).div_const _
    refine h0.congr_ae ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [ae_nonneg_uIoc hb0] with x hx hmem
    simp [hD x, hx hmem]
  exact hleft.trans hright

private lemma drift_div_integral_mvt {D : ℝ → ℝ} {DMinus DPlus τ α ε : ℝ} {p : ℝ → ℝ}
    (hD : ∀ x, D x = if 0 ≤ x then DPlus else DMinus)
    (hDMinus : 0 < DMinus) (hDPlus : 0 < DPlus)
    (hp_nonneg : ∀ x, 0 ≤ p x) (hp_int : IntervalIntegrable p volume (-1) 1)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1) :
    ∃ x'' ∈ Icc (-ε) ε,
      ∫ x in (-ε)..ε, (x / τ) * (p x / (D x) ^ α) =
        (x'' / τ) * ∫ x in (-ε)..ε, p x / (D x) ^ α := by
  have hD_pos : ∀ x, 0 < D x := fun x ↦ by rw [hD]; split_ifs <;> assumption
  have hpD_int : IntervalIntegrable (fun x ↦ p x / (D x) ^ α) volume (-ε) ε :=
    hpD_intervalIntegrable hD hp_int (by linarith) (neg_nonpos.mpr hε_pos.le) hε_pos.le hε_le
  exact integral_mul_eq_mul_integral_of_continuous_nonneg (f := fun x : ℝ ↦ x / τ) (by linarith)
    (continuous_id.div_const τ).continuousOn hpD_int
    (fun x _ ↦ div_nonneg (hp_nonneg x) (Real.rpow_pos_of_pos (hD_pos x) α).le)

/-- Integral balance identity and mean-value form on $[-\varepsilon, \varepsilon]$ across a
step discontinuity of $D(x)$ at $x = 0$ (Appendix A, Eq. (A.6)–(A.8)). -/
theorem interface_integral_balance {D : ℝ → ℝ} {DMinus DPlus τ α ε : ℝ} {p q : ℝ → ℝ}
    (hD : ∀ x, D x = if 0 ≤ x then DPlus else DMinus)
    (hDMinus : 0 < DMinus) (hDPlus : 0 < DPlus)
    (hq_diff : Differentiable ℝ q) (hJ_cont : Continuous (heteroOUFlux D τ α p))
    (hp_nonneg : ∀ x, 0 ≤ p x) (hq_eq : ∀ x, q x = (D x) ^ (1 - α) * p x)
    (hp_int : IntervalIntegrable p volume (-1) 1)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1) :
    -(∫ x in (-ε)..ε, heteroOUFlux D τ α p x / (D x) ^ α) =
      (∫ x in (-ε)..ε, (x / τ) * (p x / (D x) ^ α)) + (q ε - q (-ε)) ∧
    ∃ x' ∈ Icc (-ε) ε, ∃ x'' ∈ Icc (-ε) ε,
      -heteroOUFlux D τ α p x' * (ε / DPlus ^ α + ε / DMinus ^ α) =
        (x'' / τ) * (∫ x in (-ε)..ε, p x / (D x) ^ α) + (q ε - q (-ε)) := by
  have hD_pos : ∀ x, 0 < D x := fun x ↦ by rw [hD]; split_ifs <;> assumption
  have hq_fun : (fun y ↦ (D y) ^ (1 - α) * p y) = q := funext (fun y ↦ (hq_eq y).symm)
  have hderiv_q : ∀ x, deriv q x =
      -heteroOUFlux D τ α p x / (D x) ^ α - (x / τ) * (p x / (D x) ^ α) := by
    intro x
    have hJ := heteroOUFlux_apply D τ α p x
    rw [hq_fun] at hJ
    have hDa_ne : (D x) ^ α ≠ 0 := (Real.rpow_pos_of_pos (hD_pos x) α).ne'
    field_simp [hDa_ne] at hJ ⊢
    linarith
  have hJ_div_int : IntervalIntegrable (fun x ↦ heteroOUFlux D τ α p x / (D x) ^ α)
      volume (-ε) ε := by
    have hleft : IntervalIntegrable (fun x ↦ heteroOUFlux D τ α p x / (D x) ^ α)
        volume (-ε) 0 := by
      refine ((hJ_cont.div_const (DMinus ^ α)).intervalIntegrable (-ε) 0).congr_ae ?_
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [ae_lt_zero_uIoc (neg_nonpos.mpr hε_pos.le)] with x hx hmem
      simp [hD x, not_le.mpr (hx hmem)]
    have hright : IntervalIntegrable (fun x ↦ heteroOUFlux D τ α p x / (D x) ^ α)
        volume 0 ε := by
      refine ((hJ_cont.div_const (DPlus ^ α)).intervalIntegrable 0 ε).congr_ae ?_
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [ae_nonneg_uIoc hε_pos.le] with x hx hmem
      simp [hD x, hx hmem]
    exact hleft.trans hright
  have hp_int_eps : IntervalIntegrable p volume (-ε) ε := by
    refine hp_int.mono_set ?_
    rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
    exact Icc_subset_Icc (by linarith) hε_le
  have hxp_int : IntervalIntegrable (fun x ↦ (x / τ) * p x) volume (-ε) ε :=
    hp_int_eps.continuousOn_mul (continuous_id.div_const τ).continuousOn
  have hdrift_int : IntervalIntegrable (fun x ↦ (x / τ) * (p x / (D x) ^ α))
      volume (-ε) ε := by
    have hleft : IntervalIntegrable (fun x ↦ (x / τ) * (p x / (D x) ^ α)) volume (-ε) 0 := by
      have h0 : IntervalIntegrable (fun x ↦ ((x / τ) * p x) / DMinus ^ α) volume (-ε) 0 :=
        (hxp_int.mono_set (uIcc_subset_uIcc_left (by
          rw [uIcc_of_le (by linarith)]; exact ⟨by linarith, hε_pos.le⟩))).div_const _
      refine h0.congr_ae ?_
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [ae_lt_zero_uIoc (neg_nonpos.mpr hε_pos.le)] with x hx hmem
      simp only [hD x, not_le.mpr (hx hmem), ↓reduceIte]
      ring
    have hright : IntervalIntegrable (fun x ↦ (x / τ) * (p x / (D x) ^ α)) volume 0 ε := by
      have h0 : IntervalIntegrable (fun x ↦ ((x / τ) * p x) / DPlus ^ α) volume 0 ε :=
        (hxp_int.mono_set (uIcc_subset_uIcc_right (by
          rw [uIcc_of_le (by linarith)]
          exact ⟨neg_nonpos.mpr hε_pos.le, by linarith⟩))).div_const _
      refine h0.congr_ae ?_
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [ae_nonneg_uIoc hε_pos.le] with x hx hmem
      simp only [hD x, hx hmem, ↓reduceIte]
      ring
    exact hleft.trans hright
  have hftc : ∫ x in (-ε)..ε, deriv q x = q ε - q (-ε) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ (hq_diff x).hasDerivAt) ?_
    have hcongr : (fun x ↦ -(heteroOUFlux D τ α p x / (D x) ^ α) - (x / τ) * (p x / (D x) ^ α)) =
        deriv q := by
      ext x
      rw [hderiv_q]
      ring
    rw [← hcongr]
    exact hJ_div_int.neg.sub hdrift_int
  have hsplit : ∫ x in (-ε)..ε, deriv q x =
      -(∫ x in (-ε)..ε, heteroOUFlux D τ α p x / (D x) ^ α) -
        (∫ x in (-ε)..ε, (x / τ) * (p x / (D x) ^ α)) := by
    have hcongr : deriv q =
        fun x ↦ (-(heteroOUFlux D τ α p x / (D x) ^ α)) - (x / τ) * (p x / (D x) ^ α) := by
      ext x
      rw [hderiv_q]
      ring
    rw [hcongr, intervalIntegral.integral_sub (f := fun x ↦ -(heteroOUFlux D τ α p x / (D x) ^ α))
      (g := fun x ↦ (x / τ) * (p x / (D x) ^ α)) hJ_div_int.neg hdrift_int,
      intervalIntegral.integral_neg]
  have hbal : -(∫ x in (-ε)..ε, heteroOUFlux D τ α p x / (D x) ^ α) =
      (∫ x in (-ε)..ε, (x / τ) * (p x / (D x) ^ α)) + (q ε - q (-ε)) := by
    linarith
  refine ⟨hbal, ?_⟩
  obtain ⟨x', hx'_mem, hx'_eq⟩ := flux_div_integral_mvt hD hDMinus hDPlus hJ_cont hε_pos
  obtain ⟨x'', hx''_mem, hx''_eq⟩ :=
    drift_div_integral_mvt hD hDMinus hDPlus hp_nonneg hp_int hε_pos hε_le
  refine ⟨x', hx'_mem, x'', hx''_mem, ?_⟩
  rw [hx'_eq, hx''_eq] at hbal
  linarith

private lemma integral_subinterval_le_Icc_one {g : ℝ → ℝ}
    (hg_int : IntervalIntegrable g volume (-1) 1)
    (hg_nn : ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ g x) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∫ x in (-ε)..ε, g x ≤ ∫ x in (-1 : ℝ)..1, g x := by
  rw [intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_of_le (by norm_num)]
  have hgi : IntegrableOn g (Ioc (-1 : ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp hg_int
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc (-1 : ℝ) 1)] g :=
    (ae_restrict_iff' measurableSet_Ioc).mpr
      (Eventually.of_forall fun x hx ↦ hg_nn x ⟨hx.1.le, hx.2⟩)
  exact setIntegral_mono_set hgi hnn
    (ae_of_all _ fun _ hx ↦ Ioc_subset_Ioc (by linarith) hε1 hx)

/-- Small-interval limit ($\varepsilon \to 0^+$) of the integral balance Eq. (A.8): both the
flux integral and the drift integral on $[-\varepsilon, \varepsilon]$ vanish as
$\varepsilon \to 0^+$, whence $q(\varepsilon) - q(-\varepsilon) \to 0$. -/
theorem tendsto_interface_balance_eps_zero {D : ℝ → ℝ} {DMinus DPlus τ α : ℝ} {p q : ℝ → ℝ}
    (hD : ∀ x, D x = if 0 ≤ x then DPlus else DMinus)
    (hDMinus : 0 < DMinus) (hDPlus : 0 < DPlus)
    (hq_diff : Differentiable ℝ q) (hJ_cont : Continuous (heteroOUFlux D τ α p))
    (hp_nonneg : ∀ x, 0 ≤ p x) (hq_eq : ∀ x, q x = (D x) ^ (1 - α) * p x)
    (hp_int : IntervalIntegrable p volume (-1) 1) :
    Tendsto (fun ε ↦ ∫ x in (-ε)..ε, heteroOUFlux D τ α p x / (D x) ^ α) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun ε ↦ ∫ x in (-ε)..ε, (x / τ) * (p x / (D x) ^ α)) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun ε ↦ q ε - q (-ε)) (𝓝[>] 0) (𝓝 0) := by
  have hD_pos : ∀ x, 0 < D x := fun x ↦ by rw [hD]; split_ifs <;> assumption
  obtain ⟨m, _, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 1))
    hJ_cont.abs.continuousOn
  set M : ℝ := |heteroOUFlux D τ α p m|
  have hM : ∀ x ∈ Icc (-1 : ℝ) 1, |heteroOUFlux D τ α p x| ≤ M := fun x hx ↦ hm hx
  have hpD_int1 : IntervalIntegrable (fun x ↦ p x / (D x) ^ α) volume (-1) 1 :=
    hpD_intervalIntegrable hD hp_int le_rfl (by norm_num) (by norm_num) le_rfl
  have hpD_nn : ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ p x / (D x) ^ α := fun x _ ↦
    div_nonneg (hp_nonneg x) (Real.rpow_pos_of_pos (hD_pos x) α).le
  set C_D : ℝ := 1 / DPlus ^ α + 1 / DMinus ^ α
  set C_p : ℝ := ∫ x in (-1 : ℝ)..1, p x / (D x) ^ α
  have hJ_bound : ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      |∫ x in (-ε)..ε, heteroOUFlux D τ α p x / (D x) ^ α| ≤ M * C_D * ε := by
    intro ε hε0 hε1
    obtain ⟨x', hx'_mem, hJ_rew⟩ := flux_div_integral_mvt hD hDMinus hDPlus hJ_cont hε0
    rw [hJ_rew, abs_mul]
    have hx'1 : x' ∈ Icc (-1 : ℝ) 1 := Icc_subset_Icc (by linarith) hε1 hx'_mem
    have hcoef : 0 ≤ ε / DPlus ^ α + ε / DMinus ^ α := by positivity
    rw [abs_of_nonneg hcoef]
    calc
      |heteroOUFlux D τ α p x'| * (ε / DPlus ^ α + ε / DMinus ^ α)
        ≤ M * (ε / DPlus ^ α + ε / DMinus ^ α) := mul_le_mul_of_nonneg_right (hM x' hx'1) hcoef
      _ = M * C_D * ε := by dsimp [C_D]; ring
  have hdrift_bound : ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      |∫ x in (-ε)..ε, (x / τ) * (p x / (D x) ^ α)| ≤ (ε / |τ|) * C_p := by
    intro ε hε0 hε1
    obtain ⟨x'', hx''_mem, hD_rew⟩ :=
      drift_div_integral_mvt hD hDMinus hDPlus hp_nonneg hp_int hε0 hε1
    have h_nn : 0 ≤ ∫ x in (-ε)..ε, p x / (D x) ^ α :=
      intervalIntegral.integral_nonneg (by linarith)
        (fun x hx ↦ hpD_nn x ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    have h_le : ∫ x in (-ε)..ε, p x / (D x) ^ α ≤ C_p :=
      integral_subinterval_le_Icc_one hpD_int1 hpD_nn hε0 hε1
    have hx''_abs : |x'' / τ| ≤ ε / |τ| := by
      rw [abs_div]; exact div_le_div_of_nonneg_right (abs_le.mpr hx''_mem) (abs_nonneg τ)
    rw [hD_rew, abs_mul, abs_of_nonneg h_nn]
    exact (mul_le_mul_of_nonneg_right hx''_abs h_nn).trans
      (mul_le_mul_of_nonneg_left h_le (div_nonneg hε0.le (abs_nonneg τ)))
  have h1 : Tendsto (fun ε ↦ ∫ x in (-ε)..ε, heteroOUFlux D τ α p x / (D x) ^ α)
      (𝓝[>] 0) (𝓝 0) := by
    have hlim : Tendsto (fun ε : ℝ ↦ M * C_D * ε) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun ε : ℝ ↦ (M * C_D) * ε) (𝓝 0) (𝓝 ((M * C_D) * 0)) :=
        Filter.Tendsto.const_mul (M * C_D) tendsto_id
      simpa using h0.mono_left nhdsWithin_le_nhds
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hlim.neg) hlim
      (by filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε hε
          exact (abs_le.mp (hJ_bound hε.1 hε.2.le)).1)
      (by filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε hε
          exact (abs_le.mp (hJ_bound hε.1 hε.2.le)).2)
  have h2 : Tendsto (fun ε ↦ ∫ x in (-ε)..ε, (x / τ) * (p x / (D x) ^ α)) (𝓝[>] 0) (𝓝 0) := by
    have hlim : Tendsto (fun ε : ℝ ↦ (ε / |τ|) * C_p) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun ε : ℝ ↦ (C_p / |τ|) * ε) (𝓝 0) (𝓝 ((C_p / |τ|) * 0)) :=
        Filter.Tendsto.const_mul (C_p / |τ|) tendsto_id
      have h0' : Tendsto (fun ε : ℝ ↦ (ε / |τ|) * C_p) (𝓝[>] 0) (𝓝 0) := by
        refine (by simpa using h0.mono_left nhdsWithin_le_nhds :
          Tendsto (fun ε : ℝ ↦ (C_p / |τ|) * ε) (𝓝[>] 0) (𝓝 0)).congr (fun ε ↦ by ring)
      exact h0'
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hlim.neg) hlim
      (by filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε hε
          exact (abs_le.mp (hdrift_bound hε.1 hε.2.le)).1)
      (by filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε hε
          exact (abs_le.mp (hdrift_bound hε.1 hε.2.le)).2)
  have h3 : Tendsto (fun ε ↦ q ε - q (-ε)) (𝓝[>] 0) (𝓝 0) := by
    have hdiff := (h1.neg).sub h2
    simp only [neg_zero, sub_zero] at hdiff
    refine hdiff.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε hε
    have hbal := (interface_integral_balance hD hDMinus hDPlus hq_diff hJ_cont
      hp_nonneg hq_eq hp_int hε.1 hε.2.le).1
    linarith
  exact ⟨h1, h2, h3⟩

/-- Interface jump condition across a step discontinuity of $D(x)$ at $x = 0$ (Appendix A,
Eq. (A.9)): continuity of the flux implies continuity of $q(x) = D^{1-\alpha}(x) p(x)$ at $0$,
so the right- and left-hand limits $D_+^{1-\alpha} p(0_+)$ and $D_-^{1-\alpha} p(0_-)$ both
converge to $q(0)$ and the integral balance holds on $[-\varepsilon, \varepsilon]$. -/
theorem interface_jump_of_continuous_flux {D : ℝ → ℝ} {DMinus DPlus τ α : ℝ} {p q : ℝ → ℝ}
    (hD : ∀ x, D x = if 0 ≤ x then DPlus else DMinus)
    (hDMinus : 0 < DMinus) (hDPlus : 0 < DPlus)
    (hq_diff : Differentiable ℝ q) (hJ_cont : Continuous (heteroOUFlux D τ α p))
    (hp_nonneg : ∀ x, 0 ≤ p x) (hq_eq : ∀ x, q x = (D x) ^ (1 - α) * p x)
    (hp_int : IntervalIntegrable p volume (-1) 1) :
    ContinuousAt q 0 ∧
      Tendsto (fun x ↦ DPlus ^ (1 - α) * p x) (𝓝[>] 0) (𝓝 (q 0)) ∧
      Tendsto (fun x ↦ DMinus ^ (1 - α) * p x) (𝓝[<] 0) (𝓝 (q 0)) ∧
      ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
        -(∫ x in (-ε)..ε, heteroOUFlux D τ α p x / (D x) ^ α) =
          (∫ x in (-ε)..ε, (x / τ) * (p x / (D x) ^ α)) + (q ε - q (-ε)) := by
  have hq_cont : ContinuousAt q 0 := hq_diff.continuous.continuousAt
  have hpos_lim : Tendsto (fun x ↦ DPlus ^ (1 - α) * p x) (𝓝[>] 0) (𝓝 (q 0)) := by
    refine (hq_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    simp [hq_eq x, hD x, hx.le]
  have hneg_lim : Tendsto (fun x ↦ DMinus ^ (1 - α) * p x) (𝓝[<] 0) (𝓝 (q 0)) := by
    refine (hq_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : x < 0)
    simp [hq_eq x, hD x, not_le.mpr hx]
  refine ⟨hq_cont, hpos_lim, hneg_lim, ?_⟩
  intro ε hε_pos hε_le
  exact (interface_integral_balance hD hDMinus hDPlus hq_diff hJ_cont
    hp_nonneg hq_eq hp_int hε_pos hε_le).1

/-- Exact interface jump equality $D_+^{1-\alpha} p(0_+) = D_-^{1-\alpha} p(0_-)$ (Eq. (A.9))
when the one-sided density limits $p(0_+)$ and $p(0_-)$ exist. -/
theorem interface_jump_eq {D : ℝ → ℝ} {DMinus DPlus τ α pMinus pPlus : ℝ} {p q : ℝ → ℝ}
    (hD : ∀ x, D x = if 0 ≤ x then DPlus else DMinus)
    (hDMinus : 0 < DMinus) (hDPlus : 0 < DPlus)
    (hq_diff : Differentiable ℝ q) (hJ_cont : Continuous (heteroOUFlux D τ α p))
    (hp_nonneg : ∀ x, 0 ≤ p x) (hq_eq : ∀ x, q x = (D x) ^ (1 - α) * p x)
    (hp_int : IntervalIntegrable p volume (-1) 1)
    (hpPlus : Tendsto p (𝓝[>] 0) (𝓝 pPlus))
    (hpMinus : Tendsto p (𝓝[<] 0) (𝓝 pMinus)) :
    DPlus ^ (1 - α) * pPlus = DMinus ^ (1 - α) * pMinus := by
  obtain ⟨_, hpos_lim, hneg_lim, _⟩ :=
    interface_jump_of_continuous_flux hD hDMinus hDPlus hq_diff hJ_cont hp_nonneg hq_eq hp_int
  have h1 : DPlus ^ (1 - α) * pPlus = q 0 :=
    tendsto_nhds_unique (hpPlus.const_mul (DPlus ^ (1 - α))) hpos_lim
  have h2 : DMinus ^ (1 - α) * pMinus = q 0 :=
    tendsto_nhds_unique (hpMinus.const_mul (DMinus ^ (1 - α))) hneg_lim
  rw [h1, h2]

end Papers.arxiv_2505_13363
