module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miha Rot, Žiga Vaupotič, Andrej
   Kolar-Požun, Gregor Kosec, "Adaptive hyperviscosity stabilisation for the RBF-FD method in
   solving advection-dominated transport equations", arXiv:2510.18772,
   https://arxiv.org/abs/2510.18772, DOI: https://doi.org/10.1016/j.jcp.2026.114828. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Papers.arxiv_2510_18772.EvolutionSchemes
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Section 4 Transport Benchmarks, Smooth Bump Profile, and Fletcher Viscous Burgers Solution

Formalization of the diagnostic error and relative discrete energy metrics, the 2D periodic linear
advection benchmark with compactly supported $C^\infty$ bump initial condition, and the 2D coupled
viscous Burgers' equation with the exact Fletcher–Zhu velocity field and lagged-velocity linearised
adaptive scheme from Section 4 (`\label{sec:numerical_results}`), Subsection 4.1
(`\label{sec:linearadvection}`), and Subsection 4.2 (`\label{sec:burgers}`) of Miha Rot, Žiga
Vaupotič, Andrej Kolar-Požun, and Gregor Kosec, *Adaptive hyperviscosity stabilisation for the
RBF-FD method in solving advection-dominated transport equations* (`arXiv:2510.18772`).

## Main declarations

- `Papers.«arxiv-2510.18772».discreteL2Norm_div_eq_relativeL2Error`,
  `Papers.«arxiv-2510.18772».relativeDiscreteEnergy`,
  `Papers.«arxiv-2510.18772».relativeDiscreteEnergy_self_eq_one`,
  `Papers.«arxiv-2510.18772».relativeDiscreteEnergy_implicitEulerEvolution_le_one`.
- `Papers.«arxiv-2510.18772».SatisfiesLinearAdvection2D`,
  `Papers.«arxiv-2510.18772».advectedProfile`, `Papers.«arxiv-2510.18772».advectionBumpIC`,
  `Papers.«arxiv-2510.18772».satisfiesLinearAdvection2D_advectedProfile`,
  `Papers.«arxiv-2510.18772».advectedProfile_single_zero_int`,
  `Papers.«arxiv-2510.18772».unitTorusL2Energy_advectedProfile_eq`,
  `Papers.«arxiv-2510.18772».contDiff_infty_advectionBumpIC`,
  `Papers.«arxiv-2510.18772».advection_stabilised_implicitEuler_step_iff`.
- `Papers.«arxiv-2510.18772».SatisfiesViscousBurgers2D`,
  `Papers.«arxiv-2510.18772».fletcherBurgersPhase`, `Papers.«arxiv-2510.18772».fletcherBurgersSol`,
  `Papers.«arxiv-2510.18772».satisfiesViscousBurgers2D_fletcherBurgersSol`,
  `Papers.«arxiv-2510.18772».norm_gradient_fletcherBurgersSol_zero`,
  `Papers.«arxiv-2510.18772».burgersLinearisedOp`,
  `Papers.«arxiv-2510.18772».burgers_lagged_implicitEuler_step_iff`,
  `Papers.«arxiv-2510.18772».periodicParameterSchedule`.

## Source correspondence

- `adaptiveHyperviscosity.tex` (`arXiv:2510.18772`, lines 466–646):
  - `\label{sec:numerical_results}` (lines 474–481): `discreteL2Norm_div_eq_relativeL2Error`,
    `relativeDiscreteEnergy`, `relativeDiscreteEnergy_congr_vol`,
    `relativeDiscreteEnergy_self_eq_one`, `relativeDiscreteEnergy_implicitEulerEvolution_le_one`.
  - `\label{sec:linearadvection}` (lines 486–503): `SatisfiesLinearAdvection2D`, `advectedProfile`,
    `satisfiesLinearAdvection2D_advectedProfile`, `advectedProfile_single_zero_int`,
    `unitTorusL2Energy_advectedProfile_eq`, `advectionBumpIC`, `support_advectionBumpIC`,
    `hasCompactSupport_advectionBumpIC`, `contDiff_infty_advectionBumpIC`,
    `advection_stabilised_implicitEuler_step_iff`.
  - `\label{sec:burgers}` (lines 577–600): `SatisfiesViscousBurgers2D`, `fletcherBurgersPhase`,
    `fletcherBurgersSol`, `satisfiesViscousBurgers2D_fletcherBurgersSol`,
    `norm_gradient_fletcherBurgersSol_zero`, `burgersLinearisedOp`,
    `burgers_lagged_implicitEuler_step_iff`, `periodicParameterSchedule`,
    `periodicParameterSchedule_eq_of_mem_window`.
-/

public section
namespace Papers.arxiv_2510_18772

open Filter Function InnerProductSpace Laplacian MeasureTheory NumericalAnalysis Set
open scoped ContDiff Gradient Matrix RealInnerProductSpace Topology

/-! ### 1. Diagnostic Error and Discrete Relative Energy Metrics -/

section DiagnosticMetrics
variable {ν : Type*} [Fintype ν]

private lemma discreteL2Norm_div_eq_l2GridNorm_div {volΩ : ℝ} (hvol : 0 < volΩ) (v u : ν → ℝ) :
    discreteL2Norm volΩ v / discreteL2Norm volΩ u = l2GridNorm v / l2GridNorm u := by
  rcases isEmpty_or_nonempty ν with hEmpty | hNonempty
  · simp [discreteL2Norm_def, l2GridNorm_def]
  · have hc : Real.sqrt (volΩ / (Fintype.card ν : ℝ)) ≠ 0 :=
      (Real.sqrt_pos.mpr (div_pos hvol (Nat.cast_pos.mpr (Fintype.card_pos (α := ν))))).ne'
    rw [discreteL2Norm_eq_sqrt_mul_l2GridNorm hvol.le,
      discreteL2Norm_eq_sqrt_mul_l2GridNorm hvol.le, mul_div_mul_left _ _ hc]

/-- For $\mathrm{vol}\Omega > 0$, `discreteL2Norm volΩ (u - u_h) / discreteL2Norm volΩ u` equals
`NumericalAnalysis.relativeL2Error u u_h`. -/
theorem discreteL2Norm_div_eq_relativeL2Error {volΩ : ℝ} (hvol : 0 < volΩ) (u u_h : ν → ℝ) :
    discreteL2Norm volΩ (u - u_h) / discreteL2Norm volΩ u = relativeL2Error u u_h := by
  rw [discreteL2Norm_div_eq_l2GridNorm_div hvol, relativeL2Error_def]

/-- Discrete relative energy $\|u_h\|_h^2 / \|u\|_h^2$ comparing $u_h$ against $u$. -/
noncomputable def relativeDiscreteEnergy (volΩ : ℝ) (u_h u : ν → ℝ) : ℝ :=
  discreteL2Norm volΩ u_h ^ 2 / discreteL2Norm volΩ u ^ 2
theorem relativeDiscreteEnergy_def (volΩ : ℝ) (u_h u : ν → ℝ) :
    relativeDiscreteEnergy volΩ u_h u =
      discreteL2Norm volΩ u_h ^ 2 / discreteL2Norm volΩ u ^ 2 := by rfl

/-- `relativeDiscreteEnergy` is nonnegative for all `volΩ`, `u_h`, and `u`. -/
theorem relativeDiscreteEnergy_nonneg (volΩ : ℝ) (u_h u : ν → ℝ) :
    0 ≤ relativeDiscreteEnergy volΩ u_h u := by exact div_nonneg (sq_nonneg _) (sq_nonneg _)

/-- For $\mathrm{vol}\Omega > 0$, `relativeDiscreteEnergy` equals
`l2GridNorm u_h ^ 2 / l2GridNorm u ^ 2`. -/
theorem relativeDiscreteEnergy_eq_l2GridNorm_sq_div {volΩ : ℝ} (hvol : 0 < volΩ) (u_h u : ν → ℝ) :
    relativeDiscreteEnergy volΩ u_h u = l2GridNorm u_h ^ 2 / l2GridNorm u ^ 2 := by
  rw [relativeDiscreteEnergy_def, ← div_pow, discreteL2Norm_div_eq_l2GridNorm_div hvol, div_pow]

/-- Volume-weight independence of `relativeDiscreteEnergy` for positive domain volumes. -/
theorem relativeDiscreteEnergy_congr_vol {vol₁ vol₂ : ℝ} (h₁ : 0 < vol₁) (h₂ : 0 < vol₂)
    (u_h u : ν → ℝ) : relativeDiscreteEnergy vol₁ u_h u = relativeDiscreteEnergy vol₂ u_h u := by
  rw [relativeDiscreteEnergy_eq_l2GridNorm_sq_div h₁,
    relativeDiscreteEnergy_eq_l2GridNorm_sq_div h₂]

/-- Unit normalization of `relativeDiscreteEnergy` for $u \ne 0$ and $\mathrm{vol}\Omega > 0$. -/
theorem relativeDiscreteEnergy_self_eq_one {volΩ : ℝ} (hvol : 0 < volΩ) {u : ν → ℝ} (hu : u ≠ 0) :
    relativeDiscreteEnergy volΩ u u = 1 := by
  have hpos : 0 < discreteL2Norm volΩ u := (discreteL2Norm_pos_iff hvol u).mpr hu
  rw [relativeDiscreteEnergy_def, div_self (pow_ne_zero 2 hpos.ne')]

/-- **Dissipative implicit Euler relative-energy bound**: for $\mathrm{vol}\Omega \ge 0$,
$\Delta t \ge 0$, and dissipative $\hat{D}_h$, a single implicit Euler step has relative discrete
energy at most $1$. -/
theorem relativeDiscreteEnergy_implicitEulerEvolution_le_one [DecidableEq ν] {volΩ Δt : ℝ}
    (hvol : 0 ≤ volΩ) (hΔt : 0 ≤ Δt) {D_hat : Matrix ν ν ℝ}
    (hdiss : ∀ v : ν → ℝ, v ⬝ᵥ (D_hat *ᵥ v) ≤ 0) (u : ν → ℝ) :
    relativeDiscreteEnergy volΩ (implicitEulerEvolution Δt D_hat *ᵥ u) u ≤ 1 := by
  rw [relativeDiscreteEnergy_def]
  rcases eq_or_lt_of_le (discreteL2Norm_nonneg volΩ u) with h0 | hpos
  · rw [← h0, zero_pow two_ne_zero, div_zero]; exact zero_le_one
  · have hle := discreteL2Norm_implicitEulerEvolution_mulVec_le_of_dissipative hvol hΔt hdiss u
    exact (div_le_one (sq_pos_of_pos hpos)).mpr
      (pow_le_pow_left₀ (discreteL2Norm_nonneg _ _) hle 2)

end DiagnosticMetrics

/-! ### 2. 2D Periodic Linear Advection and Smooth Compactly Supported Bump Profile -/

section LinearAdvection

/-- Continuous 2D constant-velocity linear advection PDE
$\partial_t u(x, t) + \langle \beta, \nabla_x u(x, t)\rangle = 0$. -/
def SatisfiesLinearAdvection2D (β : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) : Prop :=
  ∀ (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ), deriv (u x) t + ⟪β, ∇ (fun y ↦ u y t) x⟫_ℝ = 0
theorem satisfiesLinearAdvection2D_def (β : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) : SatisfiesLinearAdvection2D β u ↔
      ∀ x t, deriv (u x) t + ⟪β, ∇ (fun y ↦ u y t) x⟫_ℝ = 0 := by rfl

/-- Equivalence between gradient inner-product and directional `fderiv` forms of
`SatisfiesLinearAdvection2D`. -/
theorem satisfiesLinearAdvection2D_iff_fderiv (β : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) : SatisfiesLinearAdvection2D β u ↔
      ∀ x t, deriv (u x) t + fderiv ℝ (fun y ↦ u y t) x β = 0 := by
  simp [satisfiesLinearAdvection2D_def]

/-- Exact characteristic transport profile $u(x, t) = u_0(x - t \beta)$. -/
def advectedProfile (β : EuclideanSpace ℝ (Fin 2)) (u₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ := u₀ (x - t • β)
theorem advectedProfile_def (β : EuclideanSpace ℝ (Fin 2)) (u₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : advectedProfile β u₀ x t = u₀ (x - t • β) := by rfl
@[simp, grind =] theorem advectedProfile_zero_right (β : EuclideanSpace ℝ (Fin 2))
    (u₀ : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    advectedProfile β u₀ x 0 = u₀ x := by simp [advectedProfile_def]

/-- Joint differentiability of `advectedProfile β u₀` when $u_0$ is $C^1$. -/
theorem differentiable_advectedProfile_uncurry (β : EuclideanSpace ℝ (Fin 2))
    {u₀ : EuclideanSpace ℝ (Fin 2) → ℝ} (hu₀ : ContDiff ℝ 1 u₀) :
    Differentiable ℝ (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ advectedProfile β u₀ p.1 p.2) := by
  exact (hu₀.differentiable one_ne_zero).comp
    (differentiable_fst.sub (differentiable_snd.smul_const β))

/-- **Exact characteristic transport theorem**: for any $C^1$ initial profile $u_0$,
`advectedProfile β u₀` satisfies `SatisfiesLinearAdvection2D β`. -/
theorem satisfiesLinearAdvection2D_advectedProfile (β : EuclideanSpace ℝ (Fin 2))
    {u₀ : EuclideanSpace ℝ (Fin 2) → ℝ} (hu₀ : ContDiff ℝ 1 u₀) :
    SatisfiesLinearAdvection2D β (advectedProfile β u₀) := by
  have hd : Differentiable ℝ u₀ := hu₀.differentiable one_ne_zero
  rw [satisfiesLinearAdvection2D_iff_fderiv]; intro x t
  have hshift_t : HasDerivAt (fun s : ℝ ↦ x - s • β) (-β) t :=
    (((hasDerivAt_id t).smul_const β).congr_deriv (one_smul ℝ β)).const_sub x
  have ht : HasDerivAt (advectedProfile β u₀ x) (fderiv ℝ u₀ (x - t • β) (-β)) t :=
    (hd (x - t • β)).hasFDerivAt.comp_hasDerivAt t hshift_t
  have hx : HasFDerivAt (fun y ↦ advectedProfile β u₀ y t) (fderiv ℝ u₀ (x - t • β)) x :=
    ((hd (x - t • β)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const (t • β))).congr_fderiv
      (ContinuousLinearMap.comp_id _)
  rw [ht.deriv, hx.fderiv, map_neg, neg_add_cancel]

private lemma shift_int_smul_eq {E : Type*} [AddCommGroup E] [Module ℝ E] {f : E → ℝ} {e : E}
    (hper : ∀ x, f (x + e) = f x) (x : E) (k : ℤ) : f (x + (k : ℝ) • e) = f x := by
  have hnat : ∀ (n : ℕ) (y : E), f (y + (n : ℝ) • e) = f y := fun n ↦ by
    induction n with
    | zero => simp
    | succ m ih => intro y; rw [Nat.cast_succ, add_smul, one_smul, ← add_assoc, hper, ih]
  cases k with
  | ofNat n => exact hnat n x
  | negSucc n =>
    have h := hnat (n + 1) (x + (Int.negSucc n : ℝ) • e)
    have hc : x + (Int.negSucc n : ℝ) • e + ((n + 1 : ℕ) : ℝ) • e = x := by
      rw [add_assoc, ← add_smul, show (Int.negSucc n : ℝ) + ((n + 1 : ℕ) : ℝ) = 0 by
        push_cast; ring, zero_smul, add_zero]
    rw [hc] at h; exact h.symm

/-- **Exact integer-rotation return on $\mathbb{T}^2([0, 1])$**: if $u_0$ is $(1, 1)$-doubly
periodic and $\beta = (1, 0)$, then `advectedProfile (EuclideanSpace.single 0 1) u₀ x k = u₀ x`
for every $k \in \mathbb{Z}$. -/
theorem advectedProfile_single_zero_int {u₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hper : ∀ x, u₀ (x + EuclideanSpace.single 0 1) = u₀ x ∧
      u₀ (x + EuclideanSpace.single 1 1) = u₀ x) (x : EuclideanSpace ℝ (Fin 2)) (k : ℤ) :
    advectedProfile (EuclideanSpace.single 0 1) u₀ x (k : ℝ) = u₀ x := by
  rw [advectedProfile_def, show x - (k : ℝ) • EuclideanSpace.single 0 (1 : ℝ) =
      x + ((-k : ℤ) : ℝ) • EuclideanSpace.single 0 1 by rw [Int.cast_neg, neg_smul, sub_eq_add_neg]]
  exact shift_int_smul_eq (fun y ↦ (hper y).1) x (-k)

/-- Continuous $L^2([0, 1]^2)$ periodic energy
$\int_0^1 \int_0^1 u(x_0, x_1)^2 \, dx_1 \, dx_0$. -/
noncomputable def unitTorusL2Energy (f : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  ∫ x₀ in (0 : ℝ)..1, ∫ x₁ in (0 : ℝ)..1, (f !₂[x₀, x₁]) ^ 2
theorem unitTorusL2Energy_def (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    unitTorusL2Energy f = ∫ x₀ in (0 : ℝ)..1, ∫ x₁ in (0 : ℝ)..1, (f !₂[x₀, x₁]) ^ 2 := by rfl
private lemma periodic_one_intervalIntegral_sub {h : ℝ → ℝ} (hh : Periodic h 1) (c : ℝ) :
    (∫ s in (0 : ℝ)..1, h (s - c)) = ∫ s in (0 : ℝ)..1, h s := by
  rw [intervalIntegral.integral_comp_sub_right, zero_sub,
    show (1 : ℝ) - c = -c + 1 by ring, hh.intervalIntegral_add_eq (-c) 0, zero_add]

/-- **Conservation of $L^2([0, 1]^2)$ periodic energy** under `advectedProfile β u₀` for any
$(1, 1)$-doubly periodic $u_0$, velocity $\beta \in \mathbb{R}^2$, and time $t \in \mathbb{R}$. -/
theorem unitTorusL2Energy_advectedProfile_eq (β : EuclideanSpace ℝ (Fin 2))
    {u₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hper : ∀ x, u₀ (x + EuclideanSpace.single 0 1) = u₀ x ∧
      u₀ (x + EuclideanSpace.single 1 1) = u₀ x) (t : ℝ) :
    unitTorusL2Energy (fun x ↦ advectedProfile β u₀ x t) = unitTorusL2Energy u₀ := by
  have hpt_sub : ∀ x₀ x₁ : ℝ, !₂[x₀, x₁] - t • β = !₂[x₀ - t * β 0, x₁ - t * β 1] :=
    fun x₀ x₁ ↦ by ext i; fin_cases i <;> simp
  have hpt0 : ∀ x₀ x₁ : ℝ, !₂[x₀ + 1, x₁] = !₂[x₀, x₁] + EuclideanSpace.single 0 1 :=
    fun x₀ x₁ ↦ by ext i; fin_cases i <;> simp [EuclideanSpace.single]
  have hpt1 : ∀ x₀ x₁ : ℝ, !₂[x₀, x₁ + 1] = !₂[x₀, x₁] + EuclideanSpace.single 1 1 :=
    fun x₀ x₁ ↦ by ext i; fin_cases i <;> simp [EuclideanSpace.single]
  have hinner : ∀ z₀ : ℝ, (∫ x₁ in (0 : ℝ)..1, (u₀ !₂[z₀, x₁ - t * β 1]) ^ 2) =
      ∫ x₁ in (0 : ℝ)..1, (u₀ !₂[z₀, x₁]) ^ 2 := fun z₀ ↦
    periodic_one_intervalIntegral_sub (h := fun s ↦ (u₀ !₂[z₀, s]) ^ 2)
      (fun x₁ ↦ by dsimp only; rw [hpt1, (hper _).2]) (t * β 1)
  have houter : Periodic (fun z₀ : ℝ ↦ ∫ x₁ in (0 : ℝ)..1, (u₀ !₂[z₀, x₁]) ^ 2) 1 :=
    fun z₀ ↦ by dsimp only; simp_rw [hpt0, (hper _).1]
  simp only [unitTorusL2Energy_def, advectedProfile_def, hpt_sub, hinner]
  exact periodic_one_intervalIntegral_sub houter (t * β 0)

/-- Compactly supported smooth radial bump initial condition
$u(x, 0) = \exp\bigl((1 - R^2(\|x - x_c\|^2 - R^2)) / (\|x - x_c\|^2 - R^2)\bigr)$ for
$\|x - x_c\| < R$ and $0$ otherwise. -/
noncomputable def advectionBumpIC (center : EuclideanSpace ℝ (Fin 2)) (R : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if ‖x - center‖ < R then
    Real.exp ((1 - R ^ 2 * (‖x - center‖ ^ 2 - R ^ 2)) / (‖x - center‖ ^ 2 - R ^ 2))
  else 0
theorem advectionBumpIC_def (center : EuclideanSpace ℝ (Fin 2)) (R : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : advectionBumpIC center R x =
      if ‖x - center‖ < R then
        Real.exp ((1 - R ^ 2 * (‖x - center‖ ^ 2 - R ^ 2)) / (‖x - center‖ ^ 2 - R ^ 2))
      else 0 := by rfl

/-- Algebraic simplification $(1 - R^2 (r^2 - R^2)) / (r^2 - R^2) = -R^2 - (R^2 - r^2)^{-1}$
inside $\{r^2 \ne R^2\}$. -/
theorem advectionBumpIC_exponent_eq {r R : ℝ} (h : r ^ 2 ≠ R ^ 2) :
    (1 - R ^ 2 * (r ^ 2 - R ^ 2)) / (r ^ 2 - R ^ 2) = -R ^ 2 - (R ^ 2 - r ^ 2)⁻¹ := by
  have h1 : r ^ 2 - R ^ 2 ≠ 0 := sub_ne_zero.mpr h
  have h2 : R ^ 2 - r ^ 2 ≠ 0 := sub_ne_zero.mpr h.symm
  field_simp; ring

/-- Nonnegativity of `advectionBumpIC` across all of $\mathbb{R}^2$. -/
theorem advectionBumpIC_nonneg (center : EuclideanSpace ℝ (Fin 2)) (R : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ advectionBumpIC center R x := by
  rw [advectionBumpIC_def]; split_ifs; exacts [(Real.exp_pos _).le, le_rfl]

/-- Peak value of `advectionBumpIC` at `x = center` when $R > 0$. -/
theorem advectionBumpIC_self (center : EuclideanSpace ℝ (Fin 2)) {R : ℝ} (hR : 0 < R) :
    advectionBumpIC center R center = Real.exp (-R ^ 2 - R⁻¹ ^ 2) := by
  rw [advectionBumpIC_def, sub_self, norm_zero]; simp only [hR, ↓reduceIte]; congr 1
  have hne : R ≠ 0 := hR.ne'; field_simp; ring

/-- Strict positivity of `advectionBumpIC center R center` when $R > 0$. -/
theorem advectionBumpIC_self_pos (center : EuclideanSpace ℝ (Fin 2)) {R : ℝ} (hR : 0 < R) :
    0 < advectionBumpIC center R center := by
  rw [advectionBumpIC_self center hR]; exact Real.exp_pos _

/-- Open-ball support identity `support (advectionBumpIC center R) = Metric.ball center R`. -/
theorem support_advectionBumpIC (center : EuclideanSpace ℝ (Fin 2)) (R : ℝ) :
    support (advectionBumpIC center R) = Metric.ball center R := by
  ext x; simp [advectionBumpIC_def, Metric.mem_ball, dist_eq_norm, (Real.exp_pos _).ne']
private lemma advectionBumpIC_eq_zero_of_nonpos (center : EuclideanSpace ℝ (Fin 2)) {R : ℝ}
    (hR : R ≤ 0) : advectionBumpIC center R = 0 := by
  ext x; simp [advectionBumpIC_def, not_lt.mpr (hR.trans (norm_nonneg _))]

/-- `advectionBumpIC center R` has compact support on $\mathbb{R}^2$. -/
theorem hasCompactSupport_advectionBumpIC (center : EuclideanSpace ℝ (Fin 2)) (R : ℝ) :
    HasCompactSupport (advectionBumpIC center R) := by
  rcases le_or_gt R 0 with hR | hR
  · rw [advectionBumpIC_eq_zero_of_nonpos center hR]; exact HasCompactSupport.zero
  · rw [HasCompactSupport, tsupport, support_advectionBumpIC, closure_ball center hR.ne']
    exact isCompact_closedBall center R

private lemma advectionBumpIC_eq_exp_mul_expNegInvGlue (center : EuclideanSpace ℝ (Fin 2))
    {R : ℝ} (hR : 0 ≤ R) (x : EuclideanSpace ℝ (Fin 2)) :
    advectionBumpIC center R x =
      Real.exp (-R ^ 2) * expNegInvGlue (R ^ 2 - ‖x - center‖ ^ 2) := by
  have hlt_iff : ‖x - center‖ < R ↔ 0 < R ^ 2 - ‖x - center‖ ^ 2 := by
    rw [sub_pos, sq_lt_sq₀ (norm_nonneg _) hR]
  rw [advectionBumpIC_def]
  by_cases hx : ‖x - center‖ < R
  · have hpos : 0 < R ^ 2 - ‖x - center‖ ^ 2 := hlt_iff.mp hx
    have hglue : expNegInvGlue (R ^ 2 - ‖x - center‖ ^ 2) =
        Real.exp (-(R ^ 2 - ‖x - center‖ ^ 2)⁻¹) := by simp [expNegInvGlue, not_le.mpr hpos]
    simp only [hx, ↓reduceIte]
    rw [hglue, advectionBumpIC_exponent_eq (sub_pos.mp hpos).ne, ← Real.exp_add, sub_eq_add_neg]
  · simp only [hx, ↓reduceIte,
      expNegInvGlue.zero_of_nonpos (not_lt.mp (mt hlt_iff.mpr hx)), mul_zero]

/-- $C^n$ smoothness of `advectionBumpIC center R` for every $n \in \mathbb{N}_\infty$. -/
theorem contDiff_advectionBumpIC (center : EuclideanSpace ℝ (Fin 2)) (R : ℝ) {n : ℕ∞} :
    ContDiff ℝ n (advectionBumpIC center R) := by
  rcases lt_or_ge R 0 with hR | hR
  · rw [advectionBumpIC_eq_zero_of_nonpos center hR.le]; exact contDiff_const
  · rw [funext (advectionBumpIC_eq_exp_mul_expNegInvGlue center hR)]
    exact contDiff_const.mul (expNegInvGlue.contDiff.comp
      (contDiff_const.sub ((contDiff_id.sub contDiff_const).norm_sq ℝ)))

/-- **Full $C^\infty$ smoothness of `advectionBumpIC center R`**. -/
theorem contDiff_infty_advectionBumpIC (center : EuclideanSpace ℝ (Fin 2)) (R : ℝ) :
    ContDiff ℝ ∞ (advectionBumpIC center R) := by exact contDiff_advectionBumpIC center R (n := ⊤)

/-- **Fully discrete stabilised implicit Euler advection equivalence** when
$I - \Delta t \, \hat{D}_h$ is invertible. -/
theorem advection_stabilised_implicitEuler_step_iff {ν : Type*} [Fintype ν] [DecidableEq ν]
    {Δt γ : ℝ} {α : ℕ} {D_x D_hip : Matrix ν ν ℝ}
    (hu : IsUnit (1 - Δt • stabilisedDiffMatrix α γ D_x D_hip)) (u_next u_curr : ν → ℝ) :
    u_next - u_curr =
        Δt • (-(D_x *ᵥ u_next) + (hyperviscositySign α * γ) • (D_hip *ᵥ u_next)) ↔
      u_next = implicitEulerEvolution Δt (stabilisedDiffMatrix α γ D_x D_hip) *ᵥ u_curr := by
  have hmul : -(D_x *ᵥ u_next) + (hyperviscositySign α * γ) • (D_hip *ᵥ u_next) =
      stabilisedDiffMatrix α γ D_x D_hip *ᵥ u_next := by
    rw [stabilisedDiffMatrix_mulVec, hyperviscositySign_def]
  rw [hmul, sub_eq_iff_eq_add, add_comm, ← sub_eq_iff_eq_add, implicitEuler_step_iff hu]

end LinearAdvection

/-! ### 3. 2D Coupled Viscous Burgers' Equation, Fletcher–Zhu Solution, and Linearised Scheme -/

section ViscousBurgers

/-- Continuous 2D coupled viscous Burgers' PDE
$\partial_t u_i + (u_0 \partial_{x_0} u_i + u_1 \partial_{x_1} u_i) =
\mathrm{Re}^{-1} \Delta u_i$. -/
def SatisfiesViscousBurgers2D (Re : ℝ) (u : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) : Prop :=
  ∀ (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ),
    deriv (u i x) t +
      (u 0 x t * fderiv ℝ (fun y ↦ u i y t) x (EuclideanSpace.single 0 1) +
        u 1 x t * fderiv ℝ (fun y ↦ u i y t) x (EuclideanSpace.single 1 1)) =
      Re⁻¹ * Δ (fun y ↦ u i y t) x
theorem satisfiesViscousBurgers2D_def (Re : ℝ) (u : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) :
    SatisfiesViscousBurgers2D Re u ↔ ∀ (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ),
      deriv (u i x) t +
        (u 0 x t * fderiv ℝ (fun y ↦ u i y t) x (EuclideanSpace.single 0 1) +
          u 1 x t * fderiv ℝ (fun y ↦ u i y t) x (EuclideanSpace.single 1 1)) =
        Re⁻¹ * Δ (fun y ↦ u i y t) x := by rfl

/-- Traveling-wave phase $\theta(x, t) = \frac{\mathrm{Re}}{32}(-t - 4 x_0 + 4 x_1)$ of the
Fletcher–Zhu 2D viscous Burgers' solution. -/
noncomputable def fletcherBurgersPhase (Re : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  (Re / 32) * (-t - 4 * x 0 + 4 * x 1)
theorem fletcherBurgersPhase_def (Re : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    fletcherBurgersPhase Re x t = (Re / 32) * (-t - 4 * x 0 + 4 * x 1) := by rfl
@[simp, grind =] theorem fletcherBurgersPhase_zero (Re : ℝ) :
    fletcherBurgersPhase Re 0 0 = 0 := by simp [fletcherBurgersPhase_def]

/-- Fletcher–Zhu closed-form 2D viscous Burgers' velocity field
$u_0 = \frac{3}{4} - \frac{1}{4(1 + e^\theta)}$ and
$u_1 = \frac{3}{4} + \frac{1}{4(1 + e^\theta)}$. -/
noncomputable def fletcherBurgersSol (Re : ℝ) (i : Fin 2)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  if i = 0 then 3 / 4 - 1 / (4 * (1 + Real.exp (fletcherBurgersPhase Re x t)))
  else 3 / 4 + 1 / (4 * (1 + Real.exp (fletcherBurgersPhase Re x t)))
theorem fletcherBurgersSol_def (Re : ℝ) (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    fletcherBurgersSol Re i x t =
      if i = 0 then 3 / 4 - 1 / (4 * (1 + Real.exp (fletcherBurgersPhase Re x t)))
      else 3 / 4 + 1 / (4 * (1 + Real.exp (fletcherBurgersPhase Re x t))) := by rfl
@[simp, grind =] theorem fletcherBurgersSol_zero (Re : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    fletcherBurgersSol Re 0 x t =
      3 / 4 - 1 / (4 * (1 + Real.exp (fletcherBurgersPhase Re x t))) := by rfl
@[simp, grind =] theorem fletcherBurgersSol_one (Re : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    fletcherBurgersSol Re 1 x t =
      3 / 4 + 1 / (4 * (1 + Real.exp (fletcherBurgersPhase Re x t))) := by rfl

/-- Exact invariant component sum $u_0(x, t) + u_1(x, t) = 3 / 2$ of `fletcherBurgersSol`. -/
theorem fletcherBurgersSol_add_eq (Re : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (t : ℝ) : fletcherBurgersSol Re 0 x t + fletcherBurgersSol Re 1 x t = 3 / 2 := by
  rw [fletcherBurgersSol_zero, fletcherBurgersSol_one]; ring

private lemma quarter_inv_one_add_exp_bounds (θ : ℝ) :
    0 < 1 / (4 * (1 + Real.exp θ)) ∧ 1 / (4 * (1 + Real.exp θ)) < 1 / 4 := by
  have he : 0 < Real.exp θ := Real.exp_pos θ
  exact ⟨by positivity, (div_lt_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)⟩

/-- Strict range bounds $1 / 2 < u_0(x, t) < 3 / 4$ on `fletcherBurgersSol Re 0`. -/
theorem fletcherBurgersSol_zero_bounds (Re : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    1 / 2 < fletcherBurgersSol Re 0 x t ∧ fletcherBurgersSol Re 0 x t < 3 / 4 := by
  obtain ⟨hpos, hlt⟩ := quarter_inv_one_add_exp_bounds (fletcherBurgersPhase Re x t)
  rw [fletcherBurgersSol_zero]; exact ⟨by linarith, by linarith⟩

/-- Strict range bounds $3 / 4 < u_1(x, t) < 1$ on `fletcherBurgersSol Re 1`. -/
theorem fletcherBurgersSol_one_bounds (Re : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    3 / 4 < fletcherBurgersSol Re 1 x t ∧ fletcherBurgersSol Re 1 x t < 1 := by
  obtain ⟨hpos, hlt⟩ := quarter_inv_one_add_exp_bounds (fletcherBurgersPhase Re x t)
  rw [fletcherBurgersSol_one]; exact ⟨by linarith, by linarith⟩

private noncomputable def logisticNeg (θ : ℝ) : ℝ := (1 + Real.exp θ)⁻¹
private lemma contDiff_logisticNeg {n : ℕ∞ω} : ContDiff ℝ n logisticNeg :=
  (contDiff_const.add Real.contDiff_exp).inv fun _ ↦ by positivity
private lemma hasDerivAt_logisticNeg (θ : ℝ) :
    HasDerivAt logisticNeg (-logisticNeg θ * (1 - logisticNeg θ)) θ := by
  have hpos : (1 : ℝ) + Real.exp θ ≠ 0 := by positivity
  refine (((hasDerivAt_const θ (1 : ℝ)).fun_add (Real.hasDerivAt_exp θ)).fun_inv
    hpos).congr_deriv ?_
  simp only [logisticNeg]; field_simp; ring
private lemma deriv_logisticNeg :
    deriv logisticNeg = fun θ ↦ -logisticNeg θ * (1 - logisticNeg θ) :=
  funext fun θ ↦ (hasDerivAt_logisticNeg θ).deriv
private lemma deriv_deriv_logisticNeg (θ : ℝ) :
    deriv (deriv logisticNeg) θ =
      logisticNeg θ * (1 - logisticNeg θ) * (1 - 2 * logisticNeg θ) := by
  rw [deriv_logisticNeg]; have hd := hasDerivAt_logisticNeg θ
  rw [(hd.fun_neg.fun_mul ((hasDerivAt_const θ (1 : ℝ)).fun_sub hd)).deriv]; ring

private noncomputable def fletcherPhaseCLM (Re : ℝ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (-Re / 8) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
    (Re / 8) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
private lemma fletcherBurgersPhase_eq_clm (Re : ℝ) (y : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    fletcherBurgersPhase Re y t = -(Re / 32) * t + fletcherPhaseCLM Re y := by
  simp only [fletcherBurgersPhase_def, fletcherPhaseCLM, add_apply, smul_apply,
    EuclideanSpace.coe_proj, smul_eq_mul]; ring
private lemma hasFDerivAt_fletcherBurgersPhase_space (Re : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (t : ℝ) : HasFDerivAt (fun y ↦ fletcherBurgersPhase Re y t) (fletcherPhaseCLM Re) x := by
  rw [funext fun y ↦ fletcherBurgersPhase_eq_clm Re y t]
  exact (fletcherPhaseCLM Re).hasFDerivAt.const_add (-(Re / 32) * t)
private lemma hasGradientAt_fletcherBurgersPhase_space (Re : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (t : ℝ) : HasGradientAt (fun y ↦ fletcherBurgersPhase Re y t) !₂[-Re / 8, Re / 8] x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hasFDerivAt_fletcherBurgersPhase_space Re x t).congr_fderiv ?_
  ext y; simp [toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two, fletcherPhaseCLM]; ring
private lemma contDiff_fletcherBurgersPhase_space {n : ℕ∞ω} (Re t : ℝ) :
    ContDiff ℝ n (fun y : EuclideanSpace ℝ (Fin 2) ↦ fletcherBurgersPhase Re y t) := by
  rw [funext fun y ↦ fletcherBurgersPhase_eq_clm Re y t]
  exact contDiff_const.add (fletcherPhaseCLM Re).contDiff

private noncomputable def fletcherProfileMap (s θ : ℝ) : ℝ := 3 / 4 + (s / 4) * logisticNeg θ
private lemma contDiff_fletcherProfileMap {n : ℕ∞ω} (s : ℝ) :
    ContDiff ℝ n (fletcherProfileMap s) :=
  contDiff_const.add (contDiff_const.mul contDiff_logisticNeg)
private lemma fletcherBurgersSol_eq_profile (Re : ℝ) (i : Fin 2)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : fletcherBurgersSol Re i x t =
      fletcherProfileMap (if i = 0 then -1 else 1) (fletcherBurgersPhase Re x t) := by
  have hpos : (1 : ℝ) + Real.exp (fletcherBurgersPhase Re x t) ≠ 0 := by positivity
  fin_cases i
  · change fletcherBurgersSol Re 0 x t = fletcherProfileMap (-1) (fletcherBurgersPhase Re x t)
    rw [fletcherBurgersSol_zero, fletcherProfileMap, logisticNeg]; field_simp; ring
  · change fletcherBurgersSol Re 1 x t = fletcherProfileMap 1 (fletcherBurgersPhase Re x t)
    rw [fletcherBurgersSol_one, fletcherProfileMap, logisticNeg]; field_simp

/-- Spatial $C^\infty$ smoothness of `fletcherBurgersSol Re i · t`. -/
theorem contDiff_infty_fletcherBurgersSol_space (Re : ℝ) (i : Fin 2) (t : ℝ) :
    ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 2) ↦ fletcherBurgersSol Re i y t) := by
  rw [funext fun y ↦ fletcherBurgersSol_eq_profile Re i y t]
  exact (contDiff_fletcherProfileMap _).comp (contDiff_fletcherBurgersPhase_space Re t)

/-- Temporal $C^\infty$ smoothness of `fletcherBurgersSol Re i x`. -/
theorem contDiff_infty_fletcherBurgersSol_time (Re : ℝ) (i : Fin 2)
    (x : EuclideanSpace ℝ (Fin 2)) : ContDiff ℝ ∞ (fletcherBurgersSol Re i x) := by
  have hphase : ContDiff ℝ ∞ (fletcherBurgersPhase Re x) := by
    rw [funext fun t ↦ fletcherBurgersPhase_eq_clm Re x t]
    exact (contDiff_const.mul contDiff_id).add contDiff_const
  rw [funext fun t ↦ fletcherBurgersSol_eq_profile Re i x t]
  exact (contDiff_fletcherProfileMap _).comp hphase

private lemma hasDerivAt_fletcherProfileMap (s θ : ℝ) :
    HasDerivAt (fletcherProfileMap s) ((s / 4) * deriv logisticNeg θ) θ := by
  unfold fletcherProfileMap
  exact ((hasDerivAt_const θ (3 / 4 : ℝ)).fun_add
    ((hasDerivAt_logisticNeg θ).const_mul (s / 4))).congr_deriv (by rw [deriv_logisticNeg]; ring)
private lemma deriv_deriv_fletcherProfileMap (s θ : ℝ) :
    deriv (deriv (fletcherProfileMap s)) θ = (s / 4) * deriv (deriv logisticNeg) θ := by
  have hdf : deriv (fletcherProfileMap s) = fun τ ↦ (s / 4) * deriv logisticNeg τ :=
    funext fun τ ↦ (hasDerivAt_fletcherProfileMap s τ).deriv
  have hd : DifferentiableAt ℝ (deriv logisticNeg) θ := by
    rw [deriv_logisticNeg]
    exact (contDiff_logisticNeg (n := 1).neg.mul
      (contDiff_const.sub (contDiff_logisticNeg (n := 1)))).differentiable one_ne_zero θ
  rw [hdf]; exact (hd.hasDerivAt.const_mul (s / 4)).deriv

/-- **Exact Fletcher–Zhu 2D viscous Burgers theorem**: for every $\mathrm{Re} \ne 0$,
`fletcherBurgersSol Re` identically satisfies `SatisfiesViscousBurgers2D Re` on
$\mathbb{R}^2 \times \mathbb{R}$. -/
theorem satisfiesViscousBurgers2D_fletcherBurgersSol {Re : ℝ} (hRe : Re ≠ 0) :
    SatisfiesViscousBurgers2D Re (fletcherBurgersSol Re) := by
  rw [satisfiesViscousBurgers2D_def]; intro i x t
  set s : ℝ := if i = 0 then -1 else 1
  set q : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ fletcherBurgersPhase Re y t
  set θ : ℝ := fletcherBurgersPhase Re x t
  have hsol_x : (fun y ↦ fletcherBurgersSol Re i y t) = fletcherProfileMap s ∘ q :=
    funext fun y ↦ fletcherBurgersSol_eq_profile Re i y t
  have hphase_t : HasDerivAt (fletcherBurgersPhase Re x) (-Re / 32) t := by
    rw [funext fun τ ↦ fletcherBurgersPhase_eq_clm Re x τ]
    exact (((hasDerivAt_id t).const_mul (-(Re / 32))).congr_deriv (by ring)).add_const _
  have hdt : deriv (fletcherBurgersSol Re i x) t =
      ((s / 4) * deriv logisticNeg θ) * (-Re / 32) := by
    rw [funext fun τ ↦ fletcherBurgersSol_eq_profile Re i x τ]
    exact ((hasDerivAt_fletcherProfileMap s θ).comp t hphase_t).deriv
  have hdx := (hasDerivAt_fletcherProfileMap s θ).comp_hasFDerivAt x
    (hasFDerivAt_fletcherBurgersPhase_space Re x t)
  have hdx0 : fderiv ℝ (fun y ↦ fletcherBurgersSol Re i y t) x (EuclideanSpace.single 0 1) =
      ((s / 4) * deriv logisticNeg θ) * (-Re / 8) := by
    rw [hsol_x, hdx.fderiv]; simp [fletcherPhaseCLM, EuclideanSpace.single]
  have hdx1 : fderiv ℝ (fun y ↦ fletcherBurgersSol Re i y t) x (EuclideanSpace.single 1 1) =
      ((s / 4) * deriv logisticNeg θ) * (Re / 8) := by
    rw [hsol_x, hdx.fderiv]; simp [fletcherPhaseCLM, EuclideanSpace.single]
  have hgrad_sq : ‖∇ q x‖ ^ 2 = Re ^ 2 / 32 := by
    rw [(hasGradientAt_fletcherBurgersPhase_space Re x t).gradient, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hlap_q : Δ q x = 0 := by
    have hfd : fderiv ℝ q = fun _ ↦ fletcherPhaseCLM Re :=
      funext fun y ↦ (hasFDerivAt_fletcherBurgersPhase_space Re y t).fderiv
    rw [TauCeti.laplacian_eq_traceL, hfd, fderiv_const_apply, map_zero]
  have hlap : Δ (fun y ↦ fletcherBurgersSol Re i y t) x =
      (s / 4) * deriv (deriv logisticNeg) θ * (Re ^ 2 / 32) := by
    rw [hsol_x, (contDiff_fletcherProfileMap (n := 2) s).contDiffAt.laplacian_comp
      (contDiff_fletcherBurgersPhase_space (n := 2) Re t).contDiffAt,
      deriv_deriv_fletcherProfileMap, hgrad_sq, hlap_q, mul_zero, add_zero]
  rw [hdt, hdx0, hdx1, hlap, fletcherBurgersSol_eq_profile Re 0 x t,
    fletcherBurgersSol_eq_profile Re 1 x t, deriv_deriv_logisticNeg, deriv_logisticNeg]
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero, fletcherProfileMap, θ]
  field_simp [hRe]; ring

/-- Spatial gradient norm formula for `fletcherBurgersSol` along the shock front
`fletcherBurgersPhase Re x t = 0`. -/
theorem norm_gradient_fletcherBurgersSol_of_phase_eq_zero (Re : ℝ) (i : Fin 2)
    {x : EuclideanSpace ℝ (Fin 2)} {t : ℝ} (hθ : fletcherBurgersPhase Re x t = 0) :
    ‖∇ (fun y ↦ fletcherBurgersSol Re i y t) x‖ = (Real.sqrt 2 / 128) * |Re| := by
  set s : ℝ := if i = 0 then -1 else 1
  have hs_abs : |s| = 1 := by fin_cases i <;> simp [s]
  have hgrad : HasGradientAt (fun y ↦ fletcherBurgersSol Re i y t)
      (((s / 4) * deriv logisticNeg (fletcherBurgersPhase Re x t)) • !₂[-Re / 8, Re / 8]) x := by
    rw [hasGradientAt_iff_hasFDerivAt, funext fun y ↦ fletcherBurgersSol_eq_profile Re i y t]
    refine ((hasDerivAt_fletcherProfileMap s _).comp_hasFDerivAt x
      (hasFDerivAt_fletcherBurgersPhase_space Re x t)).congr_fderiv ?_
    ext y; simp [toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two, fletcherPhaseCLM]; ring
  have hd0 : deriv logisticNeg 0 = -1 / 4 := by rw [deriv_logisticNeg]; norm_num [logisticNeg]
  have hv_norm : ‖(!₂[-Re / 8, Re / 8] : EuclideanSpace ℝ (Fin 2))‖ =
      (Real.sqrt 2 / 8) * |Re| := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    rw [show (-Re / 8) ^ 2 + (Re / 8) ^ 2 = 2 * (Re / 8) ^ 2 by ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    ring
  rw [hgrad.gradient, hθ, hd0, norm_smul, Real.norm_eq_abs, hv_norm,
    show |(s / 4) * (-1 / 4)| = |s| / 16 by rw [abs_mul, abs_div]; norm_num; ring, hs_abs]
  ring

/-- **Shock-layer steepening law at $(x, t) = (0, 0)$**: the spatial gradient norm of
`fletcherBurgersSol Re i` at the front scales linearly as $(\sqrt{2} / 128) |\mathrm{Re}|$. -/
@[simp] theorem norm_gradient_fletcherBurgersSol_zero (Re : ℝ) (i : Fin 2) :
    ‖∇ (fun y ↦ fletcherBurgersSol Re i y 0) 0‖ = (Real.sqrt 2 / 128) * |Re| := by
  exact norm_gradient_fletcherBurgersSol_of_phase_eq_zero Re i (fletcherBurgersPhase_zero Re)

section LinearisedScheme
variable {ν : Type*} [Fintype ν] [DecidableEq ν]

/-- State-dependent lagged-velocity linearised spatial operator for 2D viscous Burgers':
$-(\mathrm{diag}(u^n) D_x + \mathrm{diag}(v^n) D_y) + \mathrm{Re}^{-1} D_\Delta +
(-1)^{\alpha+1} \gamma D_{\mathrm{hip}}$. -/
noncomputable def burgersLinearisedOp (D_x D_y D_lap D_hip : Matrix ν ν ℝ) (Re γ : ℝ) (α : ℕ)
    (u_prev v_prev : ν → ℝ) : Matrix ν ν ℝ :=
  -(Matrix.diagonal u_prev * D_x + Matrix.diagonal v_prev * D_y) + Re⁻¹ • D_lap +
    hyperviscositySign α • (γ • D_hip)
theorem burgersLinearisedOp_def (D_x D_y D_lap D_hip : Matrix ν ν ℝ) (Re γ : ℝ) (α : ℕ)
    (u_prev v_prev : ν → ℝ) : burgersLinearisedOp D_x D_y D_lap D_hip Re γ α u_prev v_prev =
      -(Matrix.diagonal u_prev * D_x + Matrix.diagonal v_prev * D_y) + Re⁻¹ • D_lap +
        hyperviscositySign α • (γ • D_hip) := by rfl

/-- Nodal action of `burgersLinearisedOp` on a discrete velocity component `w : ν → ℝ`. -/
@[simp, grind =] theorem burgersLinearisedOp_mulVec (D_x D_y D_lap D_hip : Matrix ν ν ℝ)
    (Re γ : ℝ) (α : ℕ) (u_prev v_prev w : ν → ℝ) :
    burgersLinearisedOp D_x D_y D_lap D_hip Re γ α u_prev v_prev *ᵥ w =
      -(u_prev * (D_x *ᵥ w) + v_prev * (D_y *ᵥ w)) + Re⁻¹ • (D_lap *ᵥ w) +
        (hyperviscositySign α * γ) • (D_hip *ᵥ w) := by
  have hdiag : ∀ (d z : ν → ℝ), Matrix.diagonal d *ᵥ z = d * z := fun d z ↦ by
    ext i; simp [Matrix.mulVec, dotProduct, Matrix.diagonal]
  rw [burgersLinearisedOp_def, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.neg_mulVec,
    Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hdiag, hdiag,
    Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, smul_smul]

/-- **Lagged-velocity linearised implicit Euler step equivalence** when
$I - \Delta t \, \hat{D}_h(u^n, v^n)$ is invertible. -/
theorem burgers_lagged_implicitEuler_step_iff {Δt Re γ : ℝ} {α : ℕ}
    {D_x D_y D_lap D_hip : Matrix ν ν ℝ} {u_prev v_prev : ν → ℝ}
    (hu : IsUnit (1 - Δt • burgersLinearisedOp D_x D_y D_lap D_hip Re γ α u_prev v_prev))
    (w_next w_prev : ν → ℝ) :
    w_next - w_prev = Δt • (-(u_prev * (D_x *ᵥ w_next) + v_prev * (D_y *ᵥ w_next)) +
      Re⁻¹ • (D_lap *ᵥ w_next) + (hyperviscositySign α * γ) • (D_hip *ᵥ w_next)) ↔
      w_next = implicitEulerEvolution Δt
        (burgersLinearisedOp D_x D_y D_lap D_hip Re γ α u_prev v_prev) *ᵥ w_prev := by
  rw [← burgersLinearisedOp_mulVec, sub_eq_iff_eq_add, add_comm, ← sub_eq_iff_eq_add,
    implicitEuler_step_iff hu]

end LinearisedScheme

/-- $\chi$-periodic parameter recomputation schedule $n \mapsto c(n - (n \bmod \chi))$. -/
def periodicParameterSchedule (χ : ℕ) (chooseC : ℕ → ℝ) (n : ℕ) : ℝ := chooseC (n - n % χ)
theorem periodicParameterSchedule_def (χ : ℕ) (chooseC : ℕ → ℝ) (n : ℕ) :
    periodicParameterSchedule χ chooseC n = chooseC (n - n % χ) := by rfl
@[simp, grind =] theorem periodicParameterSchedule_mul (χ : ℕ) (chooseC : ℕ → ℝ) (k : ℕ) :
    periodicParameterSchedule χ chooseC (k * χ) = chooseC (k * χ) := by
  simp [periodicParameterSchedule_def]

/-- Offset constancy of `periodicParameterSchedule` across $k \chi + r$ for $r < \chi$. -/
theorem periodicParameterSchedule_mul_add_of_lt {χ : ℕ} (chooseC : ℕ → ℝ) (k : ℕ) {r : ℕ}
    (hr : r < χ) : periodicParameterSchedule χ chooseC (k * χ + r) = chooseC (k * χ) := by
  rw [periodicParameterSchedule_def]; congr 1
  have hmod : (k * χ + r) % χ = r := by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]
  omega

/-- **Window constancy of `periodicParameterSchedule`**: on every $\chi$-step window
$k \chi \le n < (k + 1) \chi$, `periodicParameterSchedule χ chooseC n = chooseC (k * χ)`. -/
theorem periodicParameterSchedule_eq_of_mem_window {χ : ℕ} (chooseC : ℕ → ℝ) {k n : ℕ}
    (hlo : k * χ ≤ n) (hhi : n < (k + 1) * χ) :
    periodicParameterSchedule χ chooseC n = chooseC (k * χ) := by
  rw [← Nat.add_sub_of_le hlo,
    periodicParameterSchedule_mul_add_of_lt chooseC k (by rw [Nat.succ_mul] at hhi; omega)]

end ViscousBurgers
end Papers.arxiv_2510_18772
