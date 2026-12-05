module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ido Fanto, Yuval Rosenblum, Ori Harel, M.
   Y. Ben Zion, Naomi Oppenheimer, "Dynamical Spreading and Memory Retention Under Power Law
   Potential", arXiv:2502.06256 (v1), https://arxiv.org/abs/2502.06256, DOI:
   https://doi.org/10.1103/v1nk-pfzj. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Continuum Continuity Equation and Self-Similar Scaling Exponents

Formalization of the self-similar density ansatz, particle-number conservation exponent
$\gamma = -\beta d$, radial continuity equation with linear velocity $v(r,t) = \beta r / t$,
continuum power-law velocity integral scaling $\beta = 1/(k+2)$, the dimensionless integral
equation for $f(\eta)$, and the transport-regime classification from `arXiv:2502.06256v1`.

## Main declarations

* `Papers.arxiv_2502_06256.selfSimilarDensity`: radial self-similar density profile
  $\rho(r,t) = A t^\gamma f(B r / t^\beta)$ (`mainArxiv.tex`).
* `Papers.arxiv_2502_06256.radialMassIntegral`,
  `radialMassIntegral_selfSimilarDensity`, `gamma_eq_neg_beta_mul_dim_of_mass_conservation`:
  mass conservation integral (`mainArxiv.tex`) forcing $\gamma = -\beta d$.
* `Papers.arxiv_2502_06256.radialContinuityResidual`,
  `selfSimilar_satisfies_radialContinuity`, `selfSimilar_velocity_eq_of_continuity`:
  radial continuity equation (`mainArxiv.tex`) and equivalence with
  the linear velocity field $v(r,t) = \beta r / t$ (`mainArxiv.tex`, L205, L309).
* `Papers.arxiv_2502_06256.continuumRadialVelocity`,
  `continuumRadialVelocity_selfSimilar_scaling`, `beta_eq_inv_k_add_two_and_eqEta`:
  scale transformation of the continuum velocity integral (`mainArxiv.tex`) yielding $\beta =
  1/(k+2)$, $k > -2$, and the dimensionless
  integral equation $\eta = \Gamma \int \dots$ with $\Gamma = B^{k+2-d}A(k+2)$
  (`mainArxiv.tex`).
* `Papers.arxiv_2502_06256.DiffusionRegime`, `classifyDiffusionRegime`:
  subdiffusive ($k > 0$), diffusive ($k = 0$), superdiffusive ($-1 < k < 0$), and ballistic
  ($k = -1$) spreading regimes (`mainArxiv.tex`, L168).

## Source correspondence

* `mainArxiv.tex`: `\label{self-similar ansatz}` (L73–77),
  `\label{con eq for sim}` (L135–137), `\label{Constraint_N}` (L140–143),
  `\label{continouum velocity}` (L147–150), `\label{eqEta}` (L155–161), and transport regimes
  (L168).

## Formalization Notes

* `radialMassIntegral_pos_exponent_nonconstant` records that the positive sign in
  $A t^{d/(k+2)} f(\eta)$ in the Discussion (`mainArxiv.tex`, L223) violates mass conservation,
  whereas $\gamma = -d/(k+2)$ in Eq. (1) (`mainArxiv.tex`, L75, L161) keeps total mass constant.
-/

public section

namespace Papers.arxiv_2502_06256

open MeasureTheory Pointwise Set

/-- Self-similar radial density profile $\rho(r,t) = A t^\gamma f(B r / t^\beta)$
(`mainArxiv.tex`). -/
noncomputable def selfSimilarDensity (A B β γ : ℝ) (f : ℝ → ℝ) (r t : ℝ) : ℝ :=
  A * t ^ γ * f (B * r / t ^ β)

/-- Unfolding lemma for `selfSimilarDensity`. -/
theorem selfSimilarDensity_def (A B β γ : ℝ) (f : ℝ → ℝ) (r t : ℝ) :
    selfSimilarDensity A B β γ f r t = A * t ^ γ * f (B * r / t ^ β) := by
  unfold selfSimilarDensity
  rfl

/-- Total particle number / radial mass integral
$M[\rho] = \Omega_d \int_0^\infty \rho(r) r^{d-1}\,dr$
(`mainArxiv.tex`). -/
noncomputable def radialMassIntegral (d : ℕ) (Ωd : ℝ) (ρ : ℝ → ℝ) : ℝ :=
  Ωd * ∫ r in Ioi (0 : ℝ), ρ r * r ^ (d - 1)

/-- Unfolding lemma for `radialMassIntegral`. -/
theorem radialMassIntegral_def (d : ℕ) (Ωd : ℝ) (ρ : ℝ → ℝ) :
    radialMassIntegral d Ωd ρ = Ωd * ∫ r in Ioi (0 : ℝ), ρ r * r ^ (d - 1) := by
  unfold radialMassIntegral
  rfl

private lemma integral_Ioi_comp_mul_pos {c : ℝ} (hc : 0 < c) (g : ℝ → ℝ) :
    (∫ r in Ioi (0 : ℝ), g (c * r)) = c⁻¹ * ∫ η in Ioi (0 : ℝ), g η := by
  have himg : (fun r : ℝ ↦ c * r) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext y
    simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact mul_pos hc hr
    · intro hy
      refine ⟨y / c, div_pos hy hc, mul_div_cancel₀ y hc.ne'⟩
  have hinj : InjOn (fun r : ℝ ↦ c * r) (Ioi (0 : ℝ)) :=
    fun _ _ _ _ h ↦ mul_left_cancel₀ hc.ne' h
  have hderiv : ∀ r ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun x : ℝ ↦ c * x) c (Ioi (0 : ℝ)) r := by
    intro r _
    simpa using ((hasDerivAt_id r).const_mul c).hasDerivWithinAt
  have hcov :
      (∫ η in (fun r : ℝ ↦ c * r) '' Ioi (0 : ℝ), g η) =
        ∫ r in Ioi (0 : ℝ), |c| • g (c * r) :=
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj g
  rw [himg] at hcov
  rw [hcov, abs_of_pos hc, integral_smul, smul_eq_mul, inv_mul_cancel_left₀ hc.ne']

/-- Evaluating `radialMassIntegral` on `selfSimilarDensity A B β γ f · t` via the change of
variables $\eta = B r / t^\beta$ yields $\frac{\Omega_d A}{B^d} t^{\gamma + \beta d}
\int_0^\infty f(\eta)\eta^{d-1}\,d\eta$. -/
theorem radialMassIntegral_selfSimilarDensity {d : ℕ} (hd : 1 ≤ d)
    (Ωd A B β γ : ℝ) (hB : 0 < B) {t : ℝ} (ht : 0 < t) (f : ℝ → ℝ) :
    radialMassIntegral d Ωd (fun r ↦ selfSimilarDensity A B β γ f r t) =
      (Ωd * A / B ^ d) * t ^ (γ + β * (d : ℝ)) *
        ∫ η in Ioi (0 : ℝ), f η * η ^ (d - 1) := by
  have htb : 0 < t ^ β := Real.rpow_pos_of_pos ht β
  set c : ℝ := B / t ^ β
  have hc : 0 < c := div_pos hB htb
  rw [radialMassIntegral_def]
  have hrew : (fun r : ℝ ↦ selfSimilarDensity A B β γ f r t * r ^ (d - 1)) =
      fun r : ℝ ↦ (A * t ^ γ * (c ^ (d - 1))⁻¹) * (f (c * r) * (c * r) ^ (d - 1)) := by
    ext r
    rw [selfSimilarDensity_def]
    have harg : B * r / t ^ β = c * r := by simp [c, div_mul_eq_mul_div]
    rw [harg, mul_pow]
    field_simp [hc.ne']
  rw [hrew, integral_const_mul, integral_Ioi_comp_mul_pos hc (fun η ↦ f η * η ^ (d - 1))]
  have hcd : c ^ (d - 1) * c = c ^ d := by
    conv_rhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
  have hpow_c : c ^ d = B ^ d / t ^ (β * (d : ℝ)) := by
    simp only [c, div_pow]
    congr 1
    rw [← Real.rpow_natCast (t ^ β) d, ← Real.rpow_mul ht.le]
  calc
    Ωd * (A * t ^ γ * (c ^ (d - 1))⁻¹ * (c⁻¹ * ∫ η in Ioi (0 : ℝ), f η * η ^ (d - 1)))
      = Ωd * A * t ^ γ * (c ^ (d - 1) * c)⁻¹ * ∫ η in Ioi (0 : ℝ), f η * η ^ (d - 1) := by
          ring
    _ = Ωd * A * t ^ γ * (c ^ d)⁻¹ * ∫ η in Ioi (0 : ℝ), f η * η ^ (d - 1) := by rw [hcd]
    _ = (Ωd * A / B ^ d) * (t ^ γ * t ^ (β * (d : ℝ))) *
          ∫ η in Ioi (0 : ℝ), f η * η ^ (d - 1) := by
          rw [hpow_c, inv_div]
          ring
    _ = (Ωd * A / B ^ d) * t ^ (γ + β * (d : ℝ)) *
          ∫ η in Ioi (0 : ℝ), f η * η ^ (d - 1) := by
          rw [← Real.rpow_add ht]

/-- Particle-number conservation (`mainArxiv.tex`) across two distinct
positive times forces $\gamma = -\beta d$ (`mainArxiv.tex`, L75, L143). -/
theorem gamma_eq_neg_beta_mul_dim_of_mass_conservation {d : ℕ} (hd : 1 ≤ d)
    {Ωd A B β γ : ℝ} (hΩ : Ωd ≠ 0) (hA : A ≠ 0) (hB : 0 < B)
    {f : ℝ → ℝ} (hM : (∫ η in Ioi (0 : ℝ), f η * η ^ (d - 1)) ≠ 0)
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (ht12 : t₁ ≠ t₂)
    (hcons : radialMassIntegral d Ωd (fun r ↦ selfSimilarDensity A B β γ f r t₁) =
      radialMassIntegral d Ωd (fun r ↦ selfSimilarDensity A B β γ f r t₂)) :
    γ = -(β * (d : ℝ)) := by
  rw [radialMassIntegral_selfSimilarDensity hd Ωd A B β γ hB ht₁ f,
    radialMassIntegral_selfSimilarDensity hd Ωd A B β γ hB ht₂ f] at hcons
  have hpre : Ωd * A / B ^ d ≠ 0 := div_ne_zero (mul_ne_zero hΩ hA) (pow_ne_zero d hB.ne')
  have hrpow_eq : t₁ ^ (γ + β * (d : ℝ)) = t₂ ^ (γ + β * (d : ℝ)) :=
    mul_left_cancel₀ hpre (mul_right_cancel₀ hM hcons)
  by_contra hne
  have hexp_ne : γ + β * (d : ℝ) ≠ 0 := by intro h; apply hne; linarith
  have hinj := Real.rpow_left_injOn hexp_ne
  exact ht12 (hinj (show t₁ ∈ {y : ℝ | 0 ≤ y} from ht₁.le)
    (show t₂ ∈ {y : ℝ | 0 ≤ y} from ht₂.le) hrpow_eq)

/-- With positive exponent $\gamma = +\beta d$ (`mainArxiv.tex`, Discussion L223) and $\beta > 0$,
$d \ge 1$, the total mass integral strictly increases with time ($t^{2\beta d}$) rather than
remaining constant. -/
theorem radialMassIntegral_pos_exponent_nonconstant {d : ℕ} (hd : 1 ≤ d)
    {Ωd A B β : ℝ} (hΩ : 0 < Ωd) (hA : 0 < A) (hB : 0 < B) (hβ : 0 < β)
    {f : ℝ → ℝ} (hM : 0 < ∫ η in Ioi (0 : ℝ), f η * η ^ (d - 1))
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht12 : t₁ < t₂) :
    radialMassIntegral d Ωd (fun r ↦ selfSimilarDensity A B β (β * (d : ℝ)) f r t₁) <
      radialMassIntegral d Ωd (fun r ↦ selfSimilarDensity A B β (β * (d : ℝ)) f r t₂) := by
  have ht₂ : 0 < t₂ := lt_trans ht₁ ht12
  rw [radialMassIntegral_selfSimilarDensity hd Ωd A B β (β * (d : ℝ)) hB ht₁ f,
    radialMassIntegral_selfSimilarDensity hd Ωd A B β (β * (d : ℝ)) hB ht₂ f]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hexp_pos : 0 < β * (d : ℝ) + β * (d : ℝ) := by positivity
  have hpre_pos : 0 < Ωd * A / B ^ d := by positivity
  exact mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_left (Real.rpow_lt_rpow ht₁.le ht12 hexp_pos) hpre_pos) hM

/-- Left-hand side $\partial_t \rho + r^{-(d-1)} \partial_r (\rho r^{d-1} v)$ of the radial
continuity equation in $d$ dimensions (`mainArxiv.tex`). -/
noncomputable def radialContinuityResidual (d : ℕ) (ρ v : ℝ → ℝ → ℝ) (r t : ℝ) : ℝ :=
  deriv (fun s ↦ ρ r s) t +
    (r ^ (d - 1))⁻¹ * deriv (fun x ↦ ρ x t * x ^ (d - 1) * v x t) r

/-- Linear self-similar velocity field $v(r,t) = \beta r / t$ (`mainArxiv.tex`, L205, L309). -/
noncomputable def selfSimilarVelocity (β : ℝ) (r t : ℝ) : ℝ := β * r / t

private lemma hasDerivAt_selfSimilarDensity_time (d : ℕ) (A B β : ℝ)
    {f : ℝ → ℝ} (hf : Differentiable ℝ f) (r : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ selfSimilarDensity A B β (-(β * (d : ℝ))) f r s)
      (-(A * β * t ^ (-(β * (d : ℝ)) - 1) *
        ((d : ℝ) * f (B * r / t ^ β) + (B * r / t ^ β) * deriv f (B * r / t ^ β)))) t := by
  set γ : ℝ := -(β * (d : ℝ))
  set η : ℝ := B * r / t ^ β
  have htb : 0 < t ^ β := Real.rpow_pos_of_pos ht β
  have h_dt_pow : HasDerivAt (fun s : ℝ ↦ s ^ γ) (γ * t ^ (γ - 1)) t := by
    simpa using (hasDerivAt_id t).rpow_const (p := γ) (Or.inl ht.ne')
  have h_dt_arg : HasDerivAt (fun s : ℝ ↦ B * r / s ^ β) (-(β * η / t)) t := by
    have hdiv : HasDerivAt (fun s : ℝ ↦ B * r / s ^ β)
        ((0 * t ^ β - (B * r) * (1 * β * t ^ (β - 1))) / (t ^ β) ^ 2) t :=
      (hasDerivAt_const t (B * r)).div
        ((hasDerivAt_id t).rpow_const (p := β) (Or.inl ht.ne')) htb.ne'
    have htb_step : t ^ (β - 1) = t ^ β * t⁻¹ := by
      rw [sub_eq_add_neg, Real.rpow_add ht, Real.rpow_neg_one]
    have hval : (0 * t ^ β - (B * r) * (1 * β * t ^ (β - 1))) / (t ^ β) ^ 2 = -(β * η / t) := by
      dsimp [η]
      rw [htb_step]
      field_simp [ht.ne', htb.ne']
      ring
    rwa [hval] at hdiv
  have h_dt_f : HasDerivAt (fun s : ℝ ↦ f (B * r / s ^ β))
      (deriv f η * -(β * η / t)) t :=
    (hf η).hasDerivAt.comp t h_dt_arg
  have hprod : HasDerivAt (fun s : ℝ ↦ (A * s ^ γ) * f (B * r / s ^ β))
      (A * (γ * t ^ (γ - 1)) * f η + A * t ^ γ * (deriv f η * -(β * η / t))) t :=
    (h_dt_pow.const_mul A).mul h_dt_f
  have ht_step : t ^ γ * t⁻¹ = t ^ (γ - 1) := by
    rw [sub_eq_add_neg, Real.rpow_add ht, Real.rpow_neg_one]
  have hval2 : A * (γ * t ^ (γ - 1)) * f η + A * t ^ γ * (deriv f η * -(β * η / t)) =
      -(A * β * t ^ (-(β * (d : ℝ)) - 1) *
        ((d : ℝ) * f (B * r / t ^ β) + (B * r / t ^ β) * deriv f (B * r / t ^ β))) := by
    dsimp [γ, η]
    calc
      A * (-(β * (d : ℝ)) * t ^ (-(β * (d : ℝ)) - 1)) * f (B * r / t ^ β) +
          A * t ^ (-(β * (d : ℝ))) * (deriv f (B * r / t ^ β) * -(β * (B * r / t ^ β) / t))
        = A * (-(β * (d : ℝ)) * t ^ (-(β * (d : ℝ)) - 1)) * f (B * r / t ^ β) +
            A * (t ^ (-(β * (d : ℝ))) * t⁻¹) *
              (deriv f (B * r / t ^ β) * -(β * (B * r / t ^ β))) := by ring
      _ = -(A * β * t ^ (-(β * (d : ℝ)) - 1) *
            ((d : ℝ) * f (B * r / t ^ β) + B * r / t ^ β * deriv f (B * r / t ^ β))) := by
            rw [ht_step]
            ring
  rw [hval2] at hprod
  exact hprod

private lemma hasDerivAt_selfSimilarFlux_space {d : ℕ} (hd : 1 ≤ d) (A B β : ℝ)
    {f : ℝ → ℝ} (hf : Differentiable ℝ f) (r : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x ↦ selfSimilarDensity A B β (-(β * (d : ℝ))) f x t *
        x ^ (d - 1) * selfSimilarVelocity β x t)
      (A * β * t ^ (-(β * (d : ℝ)) - 1) * r ^ (d - 1) *
        ((d : ℝ) * f (B * r / t ^ β) + (B * r / t ^ β) * deriv f (B * r / t ^ β))) r := by
  set γ : ℝ := -(β * (d : ℝ))
  set η : ℝ := B * r / t ^ β
  have htb : 0 < t ^ β := Real.rpow_pos_of_pos ht β
  have h_dx_arg : HasDerivAt (fun x : ℝ ↦ B * x / t ^ β) (B / t ^ β) r := by
    simpa using (((hasDerivAt_id r).const_mul B).div_const (t ^ β))
  have h_dx_f : HasDerivAt (fun x : ℝ ↦ f (B * x / t ^ β))
      (deriv f η * (B / t ^ β)) r :=
    (hf η).hasDerivAt.comp r h_dx_arg
  have h_dx_xd : HasDerivAt (fun x : ℝ ↦ x ^ d) ((d : ℝ) * r ^ (d - 1)) r := by
    simpa using (hasDerivAt_id r).fun_pow d
  have hprod : HasDerivAt
      (fun x : ℝ ↦ (A * t ^ γ * (β / t) * f (B * x / t ^ β)) * x ^ d)
      ((A * t ^ γ * (β / t) * (deriv f η * (B / t ^ β))) * r ^ d +
        (A * t ^ γ * (β / t) * f η) * ((d : ℝ) * r ^ (d - 1))) r :=
    (h_dx_f.const_mul (A * t ^ γ * (β / t))).mul h_dx_xd
  have hrew : (fun x ↦ selfSimilarDensity A B β γ f x t *
        x ^ (d - 1) * selfSimilarVelocity β x t) =
      fun x ↦ (A * t ^ γ * (β / t) * f (B * x / t ^ β)) * x ^ d := by
    ext x
    rw [selfSimilarDensity_def, selfSimilarVelocity]
    cases d with
    | zero => omega
    | succ m =>
      simp only [Nat.add_sub_cancel, pow_succ]
      ring
  rw [hrew]
  have ht_step : t ^ γ * t⁻¹ = t ^ (γ - 1) := by
    rw [sub_eq_add_neg, Real.rpow_add ht, Real.rpow_neg_one]
  have hval :
      (A * t ^ γ * (β / t) * (deriv f η * (B / t ^ β))) * r ^ d +
        (A * t ^ γ * (β / t) * f η) * ((d : ℝ) * r ^ (d - 1)) =
      A * β * t ^ (-(β * (d : ℝ)) - 1) * r ^ (d - 1) *
        ((d : ℝ) * f (B * r / t ^ β) + (B * r / t ^ β) * deriv f (B * r / t ^ β)) := by
    cases d with
    | zero => omega
    | succ m =>
      dsimp [γ, η]
      rw [← ht_step]
      simp only [pow_succ]
      field_simp [ht.ne', htb.ne']
      ring
  rwa [hval] at hprod

/-- Any differentiable self-similar density $\rho(r,t) = A t^{-\beta d} f(B r / t^\beta)$
paired with the linear radial velocity $v(r,t) = \beta r / t$ satisfies the $d$-dimensional
radial continuity equation identically for all $r > 0$ and $t > 0$ ($d \ge 1$). -/
theorem selfSimilar_satisfies_radialContinuity {d : ℕ} (hd : 1 ≤ d) (A B β : ℝ)
    {f : ℝ → ℝ} (hf : Differentiable ℝ f) {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    radialContinuityResidual d (selfSimilarDensity A B β (-(β * (d : ℝ))) f)
      (selfSimilarVelocity β) r t = 0 := by
  rw [radialContinuityResidual,
    (hasDerivAt_selfSimilarDensity_time d A B β hf r ht).deriv,
    (hasDerivAt_selfSimilarFlux_space hd A B β hf r ht).deriv]
  have hr_ne : r ^ (d - 1) ≠ 0 := pow_ne_zero (d - 1) hr.ne'
  field_simp [hr_ne]
  ring

/-- Conversely, if a differentiable self-similar density
$\rho(r,t) = A t^{-\beta d} f(B r / t^\beta)$
and velocity profile $v(\cdot, t)$ solve the radial continuity equation on $(0, R]$ with boundary
vanishing $f(B R / t^\beta) = 0$, then $\rho(r,t)(v(r,t) - \beta r / t) = 0$ on $(0, R]$
(`mainArxiv.tex`, L205, L309). -/
theorem selfSimilar_velocity_eq_of_continuity {d : ℕ} (hd : 1 ≤ d) (A B β : ℝ)
    {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    {v : ℝ → ℝ → ℝ} {t R r : ℝ} (ht : 0 < t) (hr : 0 < r) (hrR : r ≤ R)
    (hv : Differentiable ℝ (fun x ↦ v x t))
    (hfR : f (B * R / t ^ β) = 0)
    (hcont : ∀ x ∈ Ioc 0 R,
      radialContinuityResidual d (selfSimilarDensity A B β (-(β * (d : ℝ))) f) v x t = 0) :
    selfSimilarDensity A B β (-(β * (d : ℝ))) f r t *
      (v r t - selfSimilarVelocity β r t) = 0 := by
  set γ : ℝ := -(β * (d : ℝ))
  set ρ : ℝ → ℝ → ℝ := selfSimilarDensity A B β γ f
  set φ : ℝ → ℝ := fun x ↦ ρ x t * x ^ (d - 1) * (v x t - selfSimilarVelocity β x t)
  have hpow_diff : Differentiable ℝ (fun x : ℝ ↦ x ^ (d - 1)) :=
    Differentiable.pow differentiable_id (d - 1)
  have hρ_diff : Differentiable ℝ (fun x ↦ ρ x t) :=
    ((hf.comp (((differentiable_id.const_mul B).div_const (t ^ β)))).const_mul (A * t ^ γ))
  have hφ_diff : Differentiable ℝ φ :=
    (hρ_diff.mul hpow_diff).mul
      (hv.sub ((differentiable_id.const_mul β).div_const t))
  have hφ_deriv : ∀ x ∈ Ioo r R, deriv φ x = 0 := by
    intro x hx
    have hx_pos : 0 < x := lt_trans hr hx.1
    have hx_mem : x ∈ Ioc 0 R := ⟨hx_pos, hx.2.le⟩
    have hc1 := hcont x hx_mem
    have hc2 := selfSimilar_satisfies_radialContinuity hd A B β hf hx_pos ht
    dsimp [radialContinuityResidual, ρ, γ] at hc1 hc2
    have hdiff_flux :
        deriv (fun y ↦ selfSimilarDensity A B β γ f y t * y ^ (d - 1) * v y t) x -
          deriv (fun y ↦ selfSimilarDensity A B β γ f y t * y ^ (d - 1) *
            selfSimilarVelocity β y t) x = 0 := by
      have hsub := sub_eq_zero.mpr (hc1.trans hc2.symm)
      have hmul : (x ^ (d - 1))⁻¹ *
          (deriv (fun y ↦ selfSimilarDensity A B β γ f y t * y ^ (d - 1) * v y t) x -
            deriv (fun y ↦ selfSimilarDensity A B β γ f y t * y ^ (d - 1) *
              selfSimilarVelocity β y t) x) = 0 := by
        linarith
      exact (mul_eq_zero.mp hmul).resolve_left (inv_ne_zero (pow_ne_zero _ hx_pos.ne'))
    have hφ_sub : φ =
        fun y ↦ (selfSimilarDensity A B β γ f y t * y ^ (d - 1) * v y t) -
          (selfSimilarDensity A B β γ f y t * y ^ (d - 1) *
            selfSimilarVelocity β y t) := by
      ext y
      dsimp [φ, ρ, γ]
      ring
    have hd1 : Differentiable ℝ
        (fun y ↦ selfSimilarDensity A B β γ f y t * y ^ (d - 1) * v y t) :=
      (hρ_diff.mul hpow_diff).mul hv
    have hd2 : Differentiable ℝ
        (fun y ↦ selfSimilarDensity A B β γ f y t * y ^ (d - 1) *
          selfSimilarVelocity β y t) :=
      (hρ_diff.mul hpow_diff).mul ((differentiable_id.const_mul β).div_const t)
    have hsub_deriv :
        HasDerivAt
          (fun y ↦ (selfSimilarDensity A B β γ f y t * y ^ (d - 1) * v y t) -
            (selfSimilarDensity A B β γ f y t * y ^ (d - 1) *
              selfSimilarVelocity β y t))
          (deriv (fun y ↦ selfSimilarDensity A B β γ f y t * y ^ (d - 1) * v y t) x -
            deriv (fun y ↦ selfSimilarDensity A B β γ f y t * y ^ (d - 1) *
              selfSimilarVelocity β y t) x) x :=
      (hd1 x).hasDerivAt.sub (hd2 x).hasDerivAt
    rw [hφ_sub, hsub_deriv.deriv]
    exact hdiff_flux
  have hφ_const : φ r = φ R := by
    rcases eq_or_lt_of_le hrR with rfl | hlt
    · rfl
    · obtain ⟨a, ha⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero
        (convex_Ioo r R).isPreconnected hφ_diff.differentiableOn hφ_deriv
      have hcl : ∀ x ∈ Icc r R, φ x = a := by
        rw [← closure_Ioo hlt.ne]
        exact closure_minimal (fun x hx ↦ ha x hx)
          (isClosed_eq hφ_diff.continuous continuous_const)
      exact (hcl r ⟨le_rfl, hrR⟩).trans (hcl R ⟨hrR, le_rfl⟩).symm
  have hφR : φ R = 0 := by
    dsimp [φ, ρ, selfSimilarDensity]
    rw [hfR]
    ring
  rw [hφR] at hφ_const
  dsimp [φ, ρ] at hφ_const
  have hr_ne : r ^ (d - 1) ≠ 0 := pow_ne_zero (d - 1) hr.ne'
  have hfac : (selfSimilarDensity A B β γ f r t * (v r t - selfSimilarVelocity β r t)) *
      r ^ (d - 1) = 0 := by linarith
  exact (mul_eq_zero.mp hfac).resolve_right hr_ne

/-- Continuum radial velocity integral
$v(r) = \int_{|\mathbf{r}'| \le R} \frac{(\mathbf{r} - \mathbf{r}') \cdot \hat{\mathbf{e}}_0}
{\|\mathbf{r} - \mathbf{r}'\|^{k+2}} \rho(\|\mathbf{r}'\|)\,d^d r'$
on $\mathrm{EuclideanSpace}\;\mathbb{R}\;(\mathrm{Fin}\;d)$ (`mainArxiv.tex`). -/
noncomputable def continuumRadialVelocity {d : ℕ} (hd : 1 ≤ d)
    (k R : ℝ) (ρ : ℝ → ℝ) (r : ℝ) : ℝ :=
  let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  ∫ x' in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
    (inner ℝ ((r • e0) - x') e0 * ‖(r • e0) - x'‖ ^ (-(k + 2))) * ρ ‖x'‖

private lemma integral_closedBall_smul_euclidean {d : ℕ} {s : ℝ} (hs : 0 < s) (ηB : ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    (∫ x' in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (s * ηB), g x') =
      s ^ d * ∫ η' in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ηB, g (s • η') := by
  let E := EuclideanSpace ℝ (Fin d)
  let T : E → E := fun η' ↦ s • η'
  have hT_meas : MeasurableEmbedding T :=
    (Homeomorph.smulOfNeZero s hs.ne').measurableEmbedding
  have hmap : Measure.map T volume = ENNReal.ofReal (s⁻¹ ^ d) • (volume : Measure E) := by
    ext U hU
    rw [Measure.map_apply hT_meas.measurable hU, smul_apply, smul_eq_mul]
    have hpre : T ⁻¹' U = s⁻¹ • U := by
      ext η'
      simp only [mem_preimage, T, mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hs.ne'), inv_inv]
    rw [hpre, Measure.addHaar_smul volume s⁻¹ U, finrank_euclideanSpace_fin,
      abs_of_pos (pow_pos (inv_pos.mpr hs) d)]
  have hpre_ball : T ⁻¹' Metric.closedBall (0 : E) (s * ηB) = Metric.closedBall (0 : E) ηB := by
    ext η'
    simp only [mem_preimage, Metric.mem_closedBall, dist_zero_right, T, norm_smul,
      Real.norm_of_nonneg hs.le]
    exact mul_le_mul_iff_of_pos_left hs
  have hint_map :=
    hT_meas.setIntegral_map (μ := (volume : Measure E)) g (Metric.closedBall (0 : E) (s * ηB))
  rw [hpre_ball, hmap, Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul] at hint_map
  rw [← hint_map, ← mul_assoc, inv_pow, mul_inv_cancel₀ (pow_ne_zero d hs.ne'), one_mul]

/-- Scale transformation of `continuumRadialVelocity` evaluated on the self-similar density
$\rho(r', t) = A t^{-\beta d} f(B r' / t^\beta)$ at $r = \eta t^\beta / B$ and
$R = \eta_B t^\beta / B$ (`mainArxiv.tex`, L149–157). -/
theorem continuumRadialVelocity_selfSimilar_scaling {d : ℕ} (hd : 1 ≤ d)
    (A B β k ηB η : ℝ) (hB : 0 < B) {t : ℝ} (ht : 0 < t) (f : ℝ → ℝ) :
    continuumRadialVelocity hd k (t ^ β / B * ηB)
        (fun r' ↦ selfSimilarDensity A B β (-(β * (d : ℝ))) f r' t) (t ^ β / B * η) =
      A * B ^ (k + 1 - (d : ℝ)) * t ^ (-(β * (k + 1))) *
        continuumRadialVelocity hd k ηB f η := by
  have htb : 0 < t ^ β := Real.rpow_pos_of_pos ht β
  set s : ℝ := t ^ β / B
  have hs : 0 < s := div_pos htb hB
  let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  dsimp [continuumRadialVelocity]
  rw [integral_closedBall_smul_euclidean hs ηB]
  have h_integrand :
      (fun η' : EuclideanSpace ℝ (Fin d) ↦
        (inner ℝ (((s * η) • e0) - s • η') e0 *
          ‖((s * η) • e0) - s • η'‖ ^ (-(k + 2))) *
          selfSimilarDensity A B β (-(β * (d : ℝ))) f ‖s • η'‖ t) =
      fun η' : EuclideanSpace ℝ (Fin d) ↦
        (A * t ^ (-(β * (d : ℝ))) * s ^ (-(k + 1))) *
          ((inner ℝ ((η • e0) - η') e0 * ‖(η • e0) - η'‖ ^ (-(k + 2))) * f ‖η'‖) := by
    ext η'
    have hvec : ((s * η) • e0) - s • η' = s • ((η • e0) - η') := by
      rw [mul_smul, smul_sub]
    rw [hvec, inner_smul_left, norm_smul, Real.norm_of_nonneg hs.le,
      Real.mul_rpow hs.le (norm_nonneg _), selfSimilarDensity_def, norm_smul,
      Real.norm_of_nonneg hs.le]
    have harg : B * (s * ‖η'‖) / t ^ β = ‖η'‖ := by
      dsimp [s]
      field_simp [hB.ne', htb.ne']
    have hspow : s * s ^ (-(k + 2)) = s ^ (-(k + 1)) := by
      conv_rhs => rw [show -(k + 1) = 1 + -(k + 2) by ring]
      rw [Real.rpow_add hs, Real.rpow_one]
    rw [harg, starRingEnd_apply, star_trivial]
    calc
      s * inner ℝ (η • e0 - η') e0 *
          (s ^ (-(k + 2)) * ‖η • e0 - η'‖ ^ (-(k + 2))) *
          (A * t ^ (-(β * (d : ℝ))) * f ‖η'‖)
        = (A * t ^ (-(β * (d : ℝ))) * (s * s ^ (-(k + 2)))) *
            (inner ℝ (η • e0 - η') e0 * ‖η • e0 - η'‖ ^ (-(k + 2)) * f ‖η'‖) := by ring
      _ = (A * t ^ (-(β * (d : ℝ))) * s ^ (-(k + 1))) *
            (inner ℝ (η • e0 - η') e0 * ‖η • e0 - η'‖ ^ (-(k + 2)) * f ‖η'‖) := by rw [hspow]
  rw [h_integrand, integral_const_mul]
  have hs_d : (s ^ d : ℝ) = s ^ (d : ℝ) := (Real.rpow_natCast s d).symm
  have hs_comb : s ^ (d : ℝ) * s ^ (-(k + 1)) = s ^ ((d : ℝ) - (k + 1)) := by
    rw [← Real.rpow_add hs, sub_eq_add_neg]
  have hs_expand : s ^ ((d : ℝ) - (k + 1)) =
      B ^ (k + 1 - (d : ℝ)) * t ^ (β * ((d : ℝ) - (k + 1))) := by
    dsimp [s]
    rw [Real.div_rpow htb.le hB.le, ← Real.rpow_mul ht.le, div_eq_mul_inv,
      ← Real.rpow_neg hB.le]
    have hneg : -((d : ℝ) - (k + 1)) = k + 1 - (d : ℝ) := by ring
    rw [hneg, mul_comm]
  have ht_comb : t ^ (-(β * (d : ℝ))) * t ^ (β * ((d : ℝ) - (k + 1))) =
      t ^ (-(β * (k + 1))) := by
    rw [← Real.rpow_add ht]
    congr 1
    ring
  calc
    s ^ d * ((A * t ^ (-(β * (d : ℝ))) * s ^ (-(k + 1))) *
        ∫ η' in Metric.closedBall 0 ηB,
          inner ℝ (η • e0 - η') e0 * ‖η • e0 - η'‖ ^ (-(k + 2)) * f ‖η'‖)
      = (A * (s ^ (d : ℝ) * s ^ (-(k + 1))) * t ^ (-(β * (d : ℝ)))) *
          ∫ η' in Metric.closedBall 0 ηB,
            inner ℝ (η • e0 - η') e0 * ‖η • e0 - η'‖ ^ (-(k + 2)) * f ‖η'‖ := by
          rw [hs_d]
          ring
    _ = (A * B ^ (k + 1 - (d : ℝ)) *
          (t ^ (-(β * (d : ℝ))) * t ^ (β * ((d : ℝ) - (k + 1))))) *
          ∫ η' in Metric.closedBall 0 ηB,
            inner ℝ (η • e0 - η') e0 * ‖η • e0 - η'‖ ^ (-(k + 2)) * f ‖η'‖ := by
          rw [hs_comb, hs_expand]
          ring
    _ = A * B ^ (k + 1 - (d : ℝ)) * t ^ (-(β * (k + 1))) *
          ∫ η' in Metric.closedBall 0 ηB,
            inner ℝ (η • e0 - η') e0 * ‖η • e0 - η'‖ ^ (-(k + 2)) * f ‖η'‖ := by
          rw [ht_comb]

/-- Equating the continuum power-law velocity integral with the self-similar continuity
velocity $v(r,t) = \beta r / t$ across two distinct positive times yields:
1. $k + 2 \neq 0$ and $\beta = \frac{1}{k+2}$ (`mainArxiv.tex`, L76, L153),
2. $\beta > 0 \iff k > -2$ (`mainArxiv.tex`, L160), and
3. the dimensionless integral equation $\eta = \Gamma \int \dots$ with
   $\Gamma = B^{k+2-d} A (k+2)$ (`mainArxiv.tex`, L157–159). -/
theorem beta_eq_inv_k_add_two_and_eqEta {d : ℕ} (hd : 1 ≤ d)
    {A B β k ηB η : ℝ} (hA : A ≠ 0) (hB : 0 < B) (hη : η ≠ 0)
    {f : ℝ → ℝ} (hI : continuumRadialVelocity hd k ηB f η ≠ 0)
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (ht12 : t₁ ≠ t₂)
    (hmatch₁ : continuumRadialVelocity hd k (t₁ ^ β / B * ηB)
        (fun r' ↦ selfSimilarDensity A B β (-(β * (d : ℝ))) f r' t₁) (t₁ ^ β / B * η) =
      selfSimilarVelocity β (t₁ ^ β / B * η) t₁)
    (hmatch₂ : continuumRadialVelocity hd k (t₂ ^ β / B * ηB)
        (fun r' ↦ selfSimilarDensity A B β (-(β * (d : ℝ))) f r' t₂) (t₂ ^ β / B * η) =
      selfSimilarVelocity β (t₂ ^ β / B * η) t₂) :
    k + 2 ≠ 0 ∧ β = 1 / (k + 2) ∧ (0 < β ↔ -2 < k) ∧
      η = (B ^ (k + 2 - (d : ℝ)) * A * (k + 2)) * continuumRadialVelocity hd k ηB f η := by
  set I : ℝ := continuumRadialVelocity hd k ηB f η
  set C : ℝ := A * B ^ (k + 1 - (d : ℝ)) * I
  have hC : C ≠ 0 :=
    mul_ne_zero (mul_ne_zero hA (Real.rpow_pos_of_pos hB _).ne') hI
  have hβ_ne : β ≠ 0 := by
    intro hβ0
    rw [continuumRadialVelocity_selfSimilar_scaling hd A B β k ηB η hB ht₁ f,
      selfSimilarVelocity, hβ0] at hmatch₁
    simp only [zero_mul, zero_div] at hmatch₁
    have hzero := (mul_eq_zero.mp hmatch₁).resolve_right hI
    exact mul_ne_zero (mul_ne_zero hA (Real.rpow_pos_of_pos hB _).ne')
      (Real.rpow_pos_of_pos ht₁ _).ne' hzero
  have heq_pow : ∀ {t : ℝ}, 0 < t →
      continuumRadialVelocity hd k (t ^ β / B * ηB)
        (fun r' ↦ selfSimilarDensity A B β (-(β * (d : ℝ))) f r' t) (t ^ β / B * η) =
        selfSimilarVelocity β (t ^ β / B * η) t →
      C * t ^ (-(β * (k + 1))) = (β * η / B) * t ^ (β - 1) := by
    intro t ht hm
    rw [continuumRadialVelocity_selfSimilar_scaling hd A B β k ηB η hB ht f,
      selfSimilarVelocity] at hm
    have htb_step : t ^ β * t⁻¹ = t ^ (β - 1) := by
      rw [sub_eq_add_neg, Real.rpow_add ht, Real.rpow_neg_one]
    calc
      C * t ^ (-(β * (k + 1)))
        = A * B ^ (k + 1 - (d : ℝ)) * t ^ (-(β * (k + 1))) *
            continuumRadialVelocity hd k ηB f η := by
            dsimp [C, I]
            ring
      _ = β * (t ^ β / B * η) / t := hm
      _ = (β * η / B) * (t ^ β * t⁻¹) := by ring
      _ = (β * η / B) * t ^ (β - 1) := by rw [htb_step]
  have h1 := heq_pow ht₁ hmatch₁
  have h2 := heq_pow ht₂ hmatch₂
  have hD : β * η / B ≠ 0 := div_ne_zero (mul_ne_zero hβ_ne hη) hB.ne'
  have hratio : t₁ ^ (β * (k + 2) - 1) = t₂ ^ (β * (k + 2) - 1) := by
    have hstep1 : t₁ ^ (β * (k + 2) - 1) = C / (β * η / B) := by
      have hexp : β * (k + 2) - 1 = (β - 1) - (-(β * (k + 1))) := by ring
      rw [hexp, Real.rpow_sub ht₁, div_eq_div_iff
        (Real.rpow_pos_of_pos ht₁ _).ne' hD]
      linarith
    have hstep2 : t₂ ^ (β * (k + 2) - 1) = C / (β * η / B) := by
      have hexp : β * (k + 2) - 1 = (β - 1) - (-(β * (k + 1))) := by ring
      rw [hexp, Real.rpow_sub ht₂, div_eq_div_iff
        (Real.rpow_pos_of_pos ht₂ _).ne' hD]
      linarith
    exact hstep1.trans hstep2.symm
  have hβk : β * (k + 2) = 1 := by
    by_contra hne
    have hexp_ne : β * (k + 2) - 1 ≠ 0 := sub_ne_zero.mpr hne
    exact ht12 (Real.rpow_left_injOn hexp_ne
      (show t₁ ∈ {y : ℝ | 0 ≤ y} from ht₁.le)
      (show t₂ ∈ {y : ℝ | 0 ≤ y} from ht₂.le) hratio)
  have hk2_ne : k + 2 ≠ 0 := right_ne_zero_of_mul_eq_one hβk
  have hβ_eq : β = 1 / (k + 2) := eq_one_div_of_mul_eq_one_left hβk
  refine ⟨hk2_ne, hβ_eq, ?_, ?_⟩
  · rw [hβ_eq, one_div_pos]
    constructor <;> intro h <;> linarith
  · have hexp_same : -(β * (k + 1)) = β - 1 := by linarith
    rw [hexp_same] at h1
    have hcoeff : C = β * η / B :=
      mul_right_cancel₀ (Real.rpow_pos_of_pos ht₁ _).ne' h1
    have hB_pow : B * B ^ (k + 1 - (d : ℝ)) = B ^ (k + 2 - (d : ℝ)) := by
      conv_rhs => rw [show k + 2 - (d : ℝ) = 1 + (k + 1 - (d : ℝ)) by ring]
      rw [Real.rpow_add hB, Real.rpow_one]
    dsimp [C, I] at hcoeff
    rw [hβ_eq] at hcoeff
    calc
      η = (1 / (k + 2) * η / B) * (B * (k + 2)) := by field_simp [hB.ne', hk2_ne]
      _ = (A * B ^ (k + 1 - (d : ℝ)) * continuumRadialVelocity hd k ηB f η) *
            (B * (k + 2)) := by rw [← hcoeff]
      _ = (B ^ (k + 2 - (d : ℝ)) * A * (k + 2)) * continuumRadialVelocity hd k ηB f η := by
            rw [← hB_pow]
            ring

/-- Transport / spreading classification controlled by the power-law exponent $k$ via
$\beta = 1/(k+2)$, independent of spatial dimension (`mainArxiv.tex`, L168). -/
inductive DiffusionRegime
  | subdiffusive
  | diffusive
  | superdiffusive
  | ballistic
  | hyperballistic
  deriving DecidableEq, Repr

/-- Classify the spreading regime for $k > -2$ according to $\beta = 1/(k+2)$
(`mainArxiv.tex`, L168). -/
noncomputable def classifyDiffusionRegime (k : ℝ) : DiffusionRegime :=
  if 0 < k then DiffusionRegime.subdiffusive
  else if k = 0 then DiffusionRegime.diffusive
  else if -1 < k then DiffusionRegime.superdiffusive
  else if k = -1 then DiffusionRegime.ballistic
  else DiffusionRegime.hyperballistic

/-- For $k > 0$, spreading is subdiffusive ($0 < \beta < 1/2$). -/
theorem classifyDiffusionRegime_subdiffusive {k : ℝ} (hk : 0 < k) :
    classifyDiffusionRegime k = DiffusionRegime.subdiffusive ∧
      0 < 1 / (k + 2) ∧ 1 / (k + 2) < 1 / 2 := by
  refine ⟨by simp [classifyDiffusionRegime, hk], by positivity, ?_⟩
  rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
  linarith

/-- For $k = 0$ (logarithmic potential), spreading is diffusive ($\beta = 1/2$). -/
theorem classifyDiffusionRegime_diffusive :
    classifyDiffusionRegime 0 = DiffusionRegime.diffusive ∧ 1 / ((0 : ℝ) + 2) = 1 / 2 := by
  simp [classifyDiffusionRegime]

/-- For $-1 < k < 0$, spreading is superdiffusive ($1/2 < \beta < 1$). -/
theorem classifyDiffusionRegime_superdiffusive {k : ℝ} (hk1 : -1 < k) (hk2 : k < 0) :
    classifyDiffusionRegime k = DiffusionRegime.superdiffusive ∧
      1 / 2 < 1 / (k + 2) ∧ 1 / (k + 2) < 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [classifyDiffusionRegime, not_lt.mpr hk2.le, hk2.ne, hk1]
  · rw [div_lt_div_iff₀ (by norm_num) (by linarith)]
    linarith
  · rw [div_lt_one (by linarith)]
    linarith

/-- For $k = -1$, spreading is ballistic ($\beta = 1$). -/
theorem classifyDiffusionRegime_ballistic :
    classifyDiffusionRegime (-1) = DiffusionRegime.ballistic ∧ 1 / ((-1 : ℝ) + 2) = 1 := by
  refine ⟨by simp [classifyDiffusionRegime], by norm_num⟩

end Papers.arxiv_2502_06256
