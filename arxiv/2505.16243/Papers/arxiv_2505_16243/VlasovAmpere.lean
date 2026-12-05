module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James A. Rossmanith, Christine Vaughan, "A
   novel splitting method for Vlasov-Ampere", arXiv:2505.16243v1,
   https://arxiv.org/abs/2505.16243v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# 1D1V Vlasov–Ampère System and Classical Cheng–Knorr Splitting

Formulates the non-dimensionalized single-species 1D1V Vlasov–Ampère partial differential
equation system on phase space $(t, x, v) \in \mathbb{R} \times [a, b] \times \mathbb{R}$,
together with Gauss's law, the classical Cheng–Knorr operator splitting, the velocity-integrated
continuity equation, and time-invariance of Gauss's law.

## Main declarations

- `Papers.arxiv_2505_16243.electronMassDensity`: electron mass density
  $\rho(t, x) = \int_{-\infty}^{\infty} f(t, x, v)\,dv$.
- `Papers.arxiv_2505_16243.electronMomentumDensity`: electron momentum density
  $\mathbb{M}_1(t, x) = \int_{-\infty}^{\infty} v f(t, x, v)\,dv$.
- `Papers.arxiv_2505_16243.backgroundIonMassDensity`: stationary background ion mass density
  $\rho_0 = \frac{1}{b - a} \int_a^b \rho(0, x)\,dx$.
- `Papers.arxiv_2505_16243.backgroundIonMomentumDensity`: stationary background ion momentum
  density $J_0 = \frac{1}{b - a} \int_a^b \mathbb{M}_1(0, x)\,dx$.
- `Papers.arxiv_2505_16243.IsVlasovAmpereSolution`: predicate asserting that $(f, E)$ solves the
  1D1V Vlasov–Ampère system.
- `Papers.arxiv_2505_16243.SatisfiesGaussLaw`: predicate asserting $E_{,x} = \rho_0 - \rho$.
- `Papers.arxiv_2505_16243.IsChengKnorrProblemA`,
  `Papers.arxiv_2505_16243.IsChengKnorrProblemB`: the classical two-stage Cheng–Knorr split
  subproblems.
- `Papers.arxiv_2505_16243.hasDerivAt_gaussResidual_zero`: Gauss's law residual
  $E_{,x} - (\rho_0 - \rho)$ has zero time derivative under Ampère's law and the continuity
  equation.
- `Papers.arxiv_2505_16243.gaussLaw_propagates`: Gauss's law at $t = 0$ propagates to all times
  $t \in \mathbb{R}$.

## Source correspondence

- `introduction.tex` (`\label{sec:intro}`, lines 9–34):
  `\label{eqn:vlasovamp1}`–`\label{eqn:vlasovamp2}`, Gauss's law, and Cheng–Knorr Problem A / B.
- Formalized from `arXiv:2505.16243v1` (submitted 2025-05-22).

## Formalization Notes

None in Section 1.
-/

@[expose] public section

namespace Papers.arxiv_2505_16243

open MeasureTheory

/-! ### Phase-space densities and background ion averages -/

/-- Electron mass density $\rho(t, x) = \int_{-\infty}^{\infty} f(t, x, v)\,dv$ for a particle
distribution function $f : \mathbb{R} \to \mathbb{R} \to \mathbb{R} \to \mathbb{R}$. -/
noncomputable def electronMassDensity (f : ℝ → ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  ∫ v : ℝ, f t x v

theorem electronMassDensity_def (f : ℝ → ℝ → ℝ → ℝ) (t x : ℝ) :
    electronMassDensity f t x = ∫ v : ℝ, f t x v := rfl

@[simp]
theorem electronMassDensity_zero (t x : ℝ) :
    electronMassDensity (fun _ _ _ ↦ 0) t x = 0 := by
  simp [electronMassDensity_def]

/-- Electron momentum density $\mathbb{M}_1(t, x) = \int_{-\infty}^{\infty} v f(t, x, v)\,dv$. -/
noncomputable def electronMomentumDensity (f : ℝ → ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  ∫ v : ℝ, v * f t x v

theorem electronMomentumDensity_def (f : ℝ → ℝ → ℝ → ℝ) (t x : ℝ) :
    electronMomentumDensity f t x = ∫ v : ℝ, v * f t x v := rfl

@[simp]
theorem electronMomentumDensity_zero (t x : ℝ) :
    electronMomentumDensity (fun _ _ _ ↦ 0) t x = 0 := by
  simp [electronMomentumDensity_def]

/-- Stationary background ion mass density
$\rho_0 = \frac{1}{b - a} \int_a^b \rho(0, x)\,dx$. Requires $a \ne b$ for a non-degenerate
spatial domain $[a, b]$. -/
noncomputable def backgroundIonMassDensity (f : ℝ → ℝ → ℝ → ℝ) (a b : ℝ) : ℝ :=
  (b - a)⁻¹ * ∫ x in a..b, electronMassDensity f 0 x

theorem backgroundIonMassDensity_def (f : ℝ → ℝ → ℝ → ℝ) (a b : ℝ) :
    backgroundIonMassDensity f a b = (b - a)⁻¹ * ∫ x in a..b, electronMassDensity f 0 x := rfl

/-- Stationary background ion momentum density
$J_0 = \frac{1}{b - a} \int_a^b \mathbb{M}_1(0, x)\,dx$. Requires $a \ne b$ for a non-degenerate
spatial domain $[a, b]$. -/
noncomputable def backgroundIonMomentumDensity (f : ℝ → ℝ → ℝ → ℝ) (a b : ℝ) : ℝ :=
  (b - a)⁻¹ * ∫ x in a..b, electronMomentumDensity f 0 x

theorem backgroundIonMomentumDensity_def (f : ℝ → ℝ → ℝ → ℝ) (a b : ℝ) :
    backgroundIonMomentumDensity f a b =
      (b - a)⁻¹ * ∫ x in a..b, electronMomentumDensity f 0 x := rfl

/-! ### 1D1V Vlasov–Ampère PDE system, Gauss's law, and Cheng–Knorr splitting -/

/-- Pointwise 1D1V Vlasov transport equation
$f_{,t}(t,x,v) + v f_{,x}(t,x,v) - E(t,x) f_{,v}(t,x,v) = 0$. -/
noncomputable def IsVlasovEquation (f : ℝ → ℝ → ℝ → ℝ) (E : ℝ → ℝ → ℝ)
    (T : Set ℝ) (X : Set ℝ) : Prop :=
  ∀ t ∈ T, ∀ x ∈ X, ∀ v : ℝ,
    deriv (fun s ↦ f s x v) t + v * deriv (fun y ↦ f t y v) x -
      E t x * deriv (fun u ↦ f t x u) v = 0

@[simp]
theorem isVlasovEquation_iff (f : ℝ → ℝ → ℝ → ℝ) (E : ℝ → ℝ → ℝ) (T X : Set ℝ) :
    IsVlasovEquation f E T X ↔
      ∀ t ∈ T, ∀ x ∈ X, ∀ v : ℝ,
        deriv (fun s ↦ f s x v) t + v * deriv (fun y ↦ f t y v) x -
          E t x * deriv (fun u ↦ f t x u) v = 0 := Iff.rfl

/-- Pointwise 1D Ampère evolution equation $E_{,t}(t,x) = \mathbb{M}_1(t,x) - J_0$. -/
noncomputable def IsAmpereEquation (f : ℝ → ℝ → ℝ → ℝ) (E : ℝ → ℝ → ℝ)
    (J₀ : ℝ) (T : Set ℝ) (X : Set ℝ) : Prop :=
  ∀ t ∈ T, ∀ x ∈ X,
    deriv (fun s ↦ E s x) t = electronMomentumDensity f t x - J₀

@[simp]
theorem isAmpereEquation_iff (f : ℝ → ℝ → ℝ → ℝ) (E : ℝ → ℝ → ℝ)
    (J₀ : ℝ) (T X : Set ℝ) :
    IsAmpereEquation f E J₀ T X ↔
      ∀ t ∈ T, ∀ x ∈ X,
        deriv (fun s ↦ E s x) t = electronMomentumDensity f t x - J₀ := Iff.rfl

/-- Combined predicate for a solution $(f, E)$ of the 1D1V Vlasov–Ampère system with background ion
current $J_0$. -/
noncomputable def IsVlasovAmpereSolution (f : ℝ → ℝ → ℝ → ℝ) (E : ℝ → ℝ → ℝ)
    (J₀ : ℝ) (T : Set ℝ) (X : Set ℝ) : Prop :=
  IsVlasovEquation f E T X ∧ IsAmpereEquation f E J₀ T X

@[simp]
theorem isVlasovAmpereSolution_iff (f : ℝ → ℝ → ℝ → ℝ) (E : ℝ → ℝ → ℝ)
    (J₀ : ℝ) (T X : Set ℝ) :
    IsVlasovAmpereSolution f E J₀ T X ↔
      IsVlasovEquation f E T X ∧ IsAmpereEquation f E J₀ T X := Iff.rfl

/-- Gauss's law $E_{,x}(t,x) = \rho_0 - \rho(t,x)$ at time $t$ across spatial domain $X$. -/
noncomputable def SatisfiesGaussLaw (f : ℝ → ℝ → ℝ → ℝ) (E : ℝ → ℝ → ℝ)
    (ρ₀ : ℝ) (t : ℝ) (X : Set ℝ) : Prop :=
  ∀ x ∈ X, deriv (fun y ↦ E t y) x = ρ₀ - electronMassDensity f t x

@[simp]
theorem satisfiesGaussLaw_iff (f : ℝ → ℝ → ℝ → ℝ) (E : ℝ → ℝ → ℝ)
    (ρ₀ t : ℝ) (X : Set ℝ) :
    SatisfiesGaussLaw f E ρ₀ t X ↔
      ∀ x ∈ X, deriv (fun y ↦ E t y) x = ρ₀ - electronMassDensity f t x := Iff.rfl

/-- Classical Cheng–Knorr Problem A: spatial advection $f_{,t} + v f_{,x} = 0$ coupled with
Ampère's law $E_{,t} = \mathbb{M}_1(t,x) - J_0$. -/
noncomputable def IsChengKnorrProblemA (f : ℝ → ℝ → ℝ → ℝ) (E : ℝ → ℝ → ℝ)
    (J₀ : ℝ) (T : Set ℝ) (X : Set ℝ) : Prop :=
  (∀ t ∈ T, ∀ x ∈ X, ∀ v : ℝ,
    deriv (fun s ↦ f s x v) t + v * deriv (fun y ↦ f t y v) x = 0) ∧
    IsAmpereEquation f E J₀ T X

@[simp]
theorem isChengKnorrProblemA_iff (f : ℝ → ℝ → ℝ → ℝ) (E : ℝ → ℝ → ℝ)
    (J₀ : ℝ) (T X : Set ℝ) :
    IsChengKnorrProblemA f E J₀ T X ↔
      (∀ t ∈ T, ∀ x ∈ X, ∀ v : ℝ,
        deriv (fun s ↦ f s x v) t + v * deriv (fun y ↦ f t y v) x = 0) ∧
        IsAmpereEquation f E J₀ T X := Iff.rfl

/-- Classical Cheng–Knorr Problem B: velocity acceleration $f_{,t} - E(t,x) f_{,v} = 0$ with
stationary electric field $E_{,t} = 0$. -/
noncomputable def IsChengKnorrProblemB (f : ℝ → ℝ → ℝ → ℝ) (E : ℝ → ℝ → ℝ)
    (T : Set ℝ) (X : Set ℝ) : Prop :=
  (∀ t ∈ T, ∀ x ∈ X, ∀ v : ℝ,
    deriv (fun s ↦ f s x v) t - E t x * deriv (fun u ↦ f t x u) v = 0) ∧
    (∀ t ∈ T, ∀ x ∈ X, deriv (fun s ↦ E s x) t = 0)

@[simp]
theorem isChengKnorrProblemB_iff (f : ℝ → ℝ → ℝ → ℝ) (E : ℝ → ℝ → ℝ)
    (T X : Set ℝ) :
    IsChengKnorrProblemB f E T X ↔
      (∀ t ∈ T, ∀ x ∈ X, ∀ v : ℝ,
        deriv (fun s ↦ f s x v) t - E t x * deriv (fun u ↦ f t x u) v = 0) ∧
        (∀ t ∈ T, ∀ x ∈ X, deriv (fun s ↦ E s x) t = 0) := Iff.rfl

/-! ### Continuity equation and propagation of Gauss's law -/

/-- Integrating the Vlasov PDE over velocity $v \in [V_{\min}, V_{\max}]$ yields the
truncated-domain charge continuity balance
$\int_{V_{\min}}^{V_{\max}} f_{,t}\,dv + \int_{V_{\min}}^{V_{\max}} v f_{,x}\,dv =
E(t,x)(f(t,x,V_{\max}) - f(t,x,V_{\min}))$. -/
theorem intervalIntegral_vlasov_zero_moment
    {f : ℝ → ℝ → ℝ → ℝ} {E : ℝ → ℝ → ℝ} {T X : Set ℝ}
    (hvlasov : IsVlasovEquation f E T X) {t : ℝ} (ht : t ∈ T) {x : ℝ} (hx : x ∈ X)
    {Vmin Vmax : ℝ}
    (hint_t : IntervalIntegrable (fun v ↦ deriv (fun s ↦ f s x v) t) volume Vmin Vmax)
    (hint_x : IntervalIntegrable (fun v ↦ v * deriv (fun y ↦ f t y v) x) volume Vmin Vmax)
    (hderiv_v : ∀ v ∈ Set.uIcc Vmin Vmax,
      HasDerivAt (fun u ↦ f t x u) (deriv (fun u ↦ f t x u) v) v)
    (hint_v : IntervalIntegrable (fun v ↦ deriv (fun u ↦ f t x u) v) volume Vmin Vmax) :
    (∫ v in Vmin..Vmax, deriv (fun s ↦ f s x v) t) +
      (∫ v in Vmin..Vmax, v * deriv (fun y ↦ f t y v) x) =
      E t x * (f t x Vmax - f t x Vmin) := by
  have hpoint : ∀ v : ℝ,
      deriv (fun s ↦ f s x v) t + v * deriv (fun y ↦ f t y v) x =
        E t x * deriv (fun u ↦ f t x u) v := fun v ↦
    sub_eq_zero.mp (hvlasov t ht x hx v)
  have hsum :
      (∫ v in Vmin..Vmax, deriv (fun s ↦ f s x v) t) +
        (∫ v in Vmin..Vmax, v * deriv (fun y ↦ f t y v) x) =
      ∫ v in Vmin..Vmax, E t x * deriv (fun u ↦ f t x u) v := by
    rw [← intervalIntegral.integral_add hint_t hint_x]
    exact intervalIntegral.integral_congr fun v _ ↦ hpoint v
  rw [hsum, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_v hint_v]

/-- Under Ampère's law $E_{,t} = \mathbb{M}_1 - J_0$, equality of mixed partial derivatives
$E_{,xt} = E_{,tx}$, and the charge continuity equation $\rho_{,t} + \mathbb{M}_{1,x} = 0$, the
Gauss's law residual $G(t,x) = E_{,x}(t,x) - (\rho_0 - \rho(t,x))$ has zero time derivative at
every $(t, x)$. -/
theorem hasDerivAt_gaussResidual_zero
    {f : ℝ → ℝ → ℝ → ℝ} {E : ℝ → ℝ → ℝ} {ρ₀ J₀ t x : ℝ}
    (hEx_t : HasDerivAt (fun s ↦ deriv (fun y ↦ E s y) x)
      (deriv (fun y ↦ deriv (fun s ↦ E s y) t) x) t)
    (hAmp_x : HasDerivAt (fun y ↦ E t y) (deriv (fun y ↦ E t y) x) x)
    (hM1_x : HasDerivAt (fun y ↦ electronMomentumDensity f t y)
      (deriv (fun y ↦ electronMomentumDensity f t y) x) x)
    (hAmp_nhds : ∀ᶠ y in nhds x,
      deriv (fun s ↦ E s y) t = electronMomentumDensity f t y - J₀)
    (hρ_t : HasDerivAt (fun s ↦ electronMassDensity f s x)
      (deriv (fun s ↦ electronMassDensity f s x) t) t)
    (hcont : deriv (fun s ↦ electronMassDensity f s x) t +
      deriv (fun y ↦ electronMomentumDensity f t y) x = 0) :
    HasDerivAt (fun s ↦ deriv (fun y ↦ E s y) x - (ρ₀ - electronMassDensity f s x)) 0 t := by
  have _ := hAmp_x
  have hEt_deriv : deriv (fun y ↦ deriv (fun s ↦ E s y) t) x =
      deriv (fun y ↦ electronMomentumDensity f t y) x := by
    have hcongr : deriv (fun y ↦ deriv (fun s ↦ E s y) t) x =
        deriv (fun y ↦ electronMomentumDensity f t y - J₀) x :=
      Filter.EventuallyEq.deriv_eq hAmp_nhds
    have hsub : HasDerivAt (fun y ↦ electronMomentumDensity f t y - J₀)
        (deriv (fun y ↦ electronMomentumDensity f t y) x) x := by
      simpa using hM1_x.sub_const J₀
    rw [hcongr, hsub.deriv]
  have hcomb : HasDerivAt
      (fun s ↦ deriv (fun y ↦ E s y) x - (ρ₀ - electronMassDensity f s x))
      (deriv (fun y ↦ deriv (fun s ↦ E s y) t) x -
        (0 - deriv (fun s ↦ electronMassDensity f s x) t)) t :=
    hEx_t.sub ((hasDerivAt_const t ρ₀).sub hρ_t)
  have hval : deriv (fun y ↦ deriv (fun s ↦ E s y) t) x -
      (0 - deriv (fun s ↦ electronMassDensity f s x) t) = 0 := by
    rw [hEt_deriv]
    linarith
  rwa [hval] at hcomb

/-- **Propagation of Gauss's law**: if Gauss's law $E_{,x}(0, x) = \rho_0 - \rho(0, x)$ holds at
$t = 0$ and the Gauss residual has zero time derivative everywhere in $t \in \mathbb{R}$, then
Gauss's law holds for all $t \in \mathbb{R}$. -/
theorem gaussLaw_propagates
    {f : ℝ → ℝ → ℝ → ℝ} {E : ℝ → ℝ → ℝ} {ρ₀ : ℝ} {X : Set ℝ}
    (hinit : SatisfiesGaussLaw f E ρ₀ 0 X)
    (hres : ∀ x ∈ X, ∀ t : ℝ,
      HasDerivAt (fun s ↦ deriv (fun y ↦ E s y) x - (ρ₀ - electronMassDensity f s x)) 0 t) :
    ∀ t : ℝ, SatisfiesGaussLaw f E ρ₀ t X := by
  intro t x hx
  have h0 : deriv (fun y ↦ E 0 y) x - (ρ₀ - electronMassDensity f 0 x) = 0 :=
    sub_eq_zero.mpr (hinit x hx)
  have ht : deriv (fun y ↦ E t y) x - (ρ₀ - electronMassDensity f t x) =
      deriv (fun y ↦ E 0 y) x - (ρ₀ - electronMassDensity f 0 x) :=
    is_const_of_deriv_eq_zero (fun s ↦ (hres x hx s).differentiableAt)
      (fun s ↦ (hres x hx s).deriv) t 0
  exact sub_eq_zero.mp (ht.trans h0)

/-- Global electron charge conservation on $[a, b]$: if $\partial_t \int_a^b \rho(t, x)\,dx = 0$
for all $t \in \mathbb{R}$, then $\int_a^b \rho(t, x)\,dx = \int_a^b \rho(0, x)\,dx$ for all
$t \in \mathbb{R}$. -/
theorem totalElectronCharge_const
    {f : ℝ → ℝ → ℝ → ℝ} {a b : ℝ}
    (hdt : ∀ t : ℝ, HasDerivAt (fun s ↦ ∫ x in a..b, electronMassDensity f s x) 0 t)
    (t : ℝ) :
    (∫ x in a..b, electronMassDensity f t x) = ∫ x in a..b, electronMassDensity f 0 x := by
  exact is_const_of_deriv_eq_zero (fun s ↦ (hdt s).differentiableAt)
    (fun s ↦ (hdt s).deriv) t 0

end Papers.arxiv_2505_16243

end
