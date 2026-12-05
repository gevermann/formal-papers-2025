module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dalal Daw, Marko Nedeljkov, Sanja Ružičić,
   "Maximal dissipation and shallow water flow -- the dam-break problem", arXiv:2502.08329,
   https://arxiv.org/abs/2502.08329. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_08329.DamBreakOptimal

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Smooth Energy Balance, Wave-Fan Rates, and Dafermos Admissibility

Formalization of the smooth energy balance relation, shock and rarefaction
energy-rate formulas, full self-similar Riemann wave profiles
`damWaveProfile`, and Dafermos maximal-dissipation energy admissibility (`IsEnergyAdmissibleOn`)
for the dam-break problem in Dalal Daw, Marko Nedeljkov, and Sanja Ružičić, *Maximal dissipation
and shallow water flow -- the dam-break problem* (`arXiv:2502.08329`).

## Main declarations

* Physical energy & smooth balance laws:
  `swPhysEnergy`, `swPhysEnergy_smooth_conservation`, `swEnergy_smooth_balance_residual`.
* Shock and $1$-rarefaction fan energy rates:
  `shockCurveProfile`, `shockWaveProfile`, `hasDerivAt_intervalTotalEnergy_shockCurve`,
  `hasDerivAt_intervalTotalEnergy_shockWave`, `rarefactionOneFan`,
  `rarefactionOneFan_satisfies_pde`, `rarefactionVacuumProfile`,
  `intervalTotalEnergy_rarefactionVacuum_nonneg`,
  `intervalTotalEnergy_phys_rarefactionVacuum_nonneg`,
  `hasDerivWithinAt_intervalTotalEnergy_rarefactionVacuum`,
  `hasDerivWithinAt_intervalTotalEnergy_phys_rarefactionVacuum`.
* Full dam-break Riemann solutions & Dafermos admissibility:
  `damWaveProfile`, `damWaveProfile_scale`, `damWaveProfile_const_outside`,
  `IsDamRiemannSolution`, `hasDerivWithinAt_intervalTotalEnergy_damWaveProfile_lit`,
  `hasDerivWithinAt_intervalTotalEnergy_damWaveProfile_phys`,
  `dam_break_optimal_phys_energy_admissible`, `dam_break_optimal_energy_admissible_of_g_eq_one`,
  `dam_break_optimal_energy_admissible_of_eq`.

## Source correspondence

Compiled source: `shallow_variable_2.tex` (`arXiv:2502.08329`).
* Section 1 & Section 3 (`\label{orig}`, lines 62–64, 362–379):
  `swPhysEnergy`, `swPhysEnergy_smooth_conservation`, `swEnergy_smooth_balance_residual`.
* Section 3 (`\label{d_optim}`, lines 442–483):
  `shockCurveProfile`, `shockWaveProfile`, `hasDerivAt_intervalTotalEnergy_shockCurve`,
  `hasDerivAt_intervalTotalEnergy_shockWave`, `rarefactionOneFan`,
  `rarefactionOneFan_satisfies_pde`, `rarefactionVacuumProfile`,
  `hasDerivWithinAt_intervalTotalEnergy_phys_rarefactionVacuum`.
* Section 5 (`\label{E}`, lines 980–1007; Theorem 5.1, lines 1115–1227; Corollary 5.1, 1232):
  `damWaveProfile`, `damWaveProfile_const_outside`, `IsDamRiemannSolution`,
  `dam_break_optimal_phys_energy_admissible`, `dam_break_optimal_energy_admissible_of_g_eq_one`,
  `dam_break_optimal_energy_admissible_of_eq`.

## Formalization Notes

See `README.md#formalization-notes`. In lines 62, 366, 375, 386, 524, 1001, and 1085 of
`shallow_variable_2.tex`, the gravitational potential term in $\eta$ is written as $b h$ rather than
$g b h$, whereas $Q = g u h (h + b) + h u^3 / 2$ carries $g b$. Lemma
`swPhysEnergy_smooth_conservation` proves exact smooth conservation for `swPhysEnergy g b V =
swEnergy g (g * b) V`, whereas `swEnergy_smooth_balance_residual` isolates the residual
`(1 - g) * b * ∂_t h` for literal `swEnergy`; Theorems `dam_break_optimal_phys_energy_admissible`,
`dam_break_optimal_energy_admissible_of_g_eq_one`, and `dam_break_optimal_energy_admissible_of_eq`
establish full `IsEnergyAdmissibleOn` for the physical energy, when $g = 1$, and at the static
threshold $[b] = \underline{h}$, respectively.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2502_08329

open MeasureTheory Set Filter Topology

/-! ### 1. Physical shallow-water energy and smooth conservation balance -/

section SmoothEnergyBalance

/-- Physical shallow-water total energy
$\eta_{\mathrm{phys}}(h, u) = h \frac{u^2}{2} + \frac{g}{2} h^2 + g b h$,
equal to `swEnergy g (g * b) V`. -/
def swPhysEnergy (g b : ℝ) (V : Fin 2 → ℝ) : ℝ :=
  swEnergy g (g * b) V

theorem swPhysEnergy_def (g b : ℝ) (V : Fin 2 → ℝ) :
    swPhysEnergy g b V = swEnergy g (g * b) V := rfl

@[simp, grind =] theorem swPhysEnergy_eq_swEnergy (g b : ℝ) (V : Fin 2 → ℝ) :
    swPhysEnergy g b V = swEnergy g (g * b) V := rfl

@[simp, grind =] theorem swPhysEnergy_pair (g b h u : ℝ) :
    swPhysEnergy g b ![h, u] = h * (u ^ 2 / 2) + g / 2 * h ^ 2 + g * b * h := rfl

private lemma hasDerivAt_swEnergy_comp {g b : ℝ} {h u : ℝ → ℝ} {t dh du : ℝ}
    (hh : HasDerivAt h dh t) (hu : HasDerivAt u du t) :
    HasDerivAt (fun s ↦ swEnergy g b ![h s, u s])
      (dh * (u t ^ 2 / 2 + g * h t + b) + h t * u t * du) t := by
  have h1 : HasDerivAt (fun s ↦ h s * (u s ^ 2 / 2))
      (dh * (u t ^ 2 / 2) + h t * ((2 * u t * du) / 2)) t :=
    hh.fun_mul (((hu.fun_pow 2).div_const 2).congr_deriv (by simp))
  have h2 : HasDerivAt (fun s ↦ g / 2 * h s ^ 2) (g / 2 * (2 * h t * dh)) t :=
    ((hh.fun_pow 2).const_mul (g / 2)).congr_deriv (by simp)
  have h3 : HasDerivAt (fun s ↦ b * h s) (b * dh) t := hh.const_mul b
  refine ((h1.fun_add h2).fun_add h3).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
    |>.congr_deriv (by ring)
  simp [swEnergy_pair]

private lemma hasDerivAt_swEnergyFlux_comp {g b : ℝ} {h u : ℝ → ℝ} {x dh du : ℝ}
    (hh : HasDerivAt h dh x) (hu : HasDerivAt u du x) :
    HasDerivAt (fun y ↦ swEnergyFlux g b ![h y, u y])
      ((2 * g * h x * u x + g * b * u x + u x ^ 3 / 2) * dh +
        (3 / 2 * h x * u x ^ 2 + g * h x * (h x + b)) * du) x := by
  have h1 : HasDerivAt (fun y ↦ g * u y * h y * (h y + b))
      (((0 * u x + g * du) * h x + g * u x * dh) * (h x + b) +
        g * u x * h x * (dh + 0)) x :=
    (((hasDerivAt_const x g).fun_mul hu).fun_mul hh).fun_mul
      (hh.fun_add (hasDerivAt_const x b))
  have h2 : HasDerivAt (fun y ↦ h y * (u y ^ 3 / 2))
      (dh * (u x ^ 3 / 2) + h x * ((3 * u x ^ 2 * du) / 2)) x :=
    hh.fun_mul (((hu.fun_pow 3).div_const 2).congr_deriv (by simp))
  refine (h1.fun_add h2).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
    |>.congr_deriv (by ring)
  simp [swEnergyFlux_pair]

/-- Smooth solutions of mass conservation $\partial_t h + \partial_x (h u) = 0$ and momentum
conservation $\partial_t (h u) + \partial_x (h u^2 + \frac{g}{2} h^2) = 0$ over a flat bed $b$
satisfy exact physical energy conservation
$\partial_t \eta_{\mathrm{phys}} + \partial_x Q = 0$. -/
theorem swPhysEnergy_smooth_conservation {g b x t ht hx ut ux : ℝ} {h u : ℝ → ℝ → ℝ}
    (hht : HasDerivAt (fun s ↦ h x s) ht t)
    (hhx : HasDerivAt (fun y ↦ h y t) hx x)
    (hut : HasDerivAt (fun s ↦ u x s) ut t)
    (hux : HasDerivAt (fun y ↦ u y t) ux x)
    (hmass : ht + (hx * u x t + h x t * ux) = 0)
    (hmom : ht * u x t + h x t * ut +
      (hx * u x t ^ 2 + 2 * h x t * u x t * ux + g * h x t * hx) = 0) :
    ∃ ηt Qx : ℝ,
      HasDerivAt (fun s ↦ swPhysEnergy g b ![h x s, u x s]) ηt t ∧
      HasDerivAt (fun y ↦ swEnergyFlux g b ![h y t, u y t]) Qx x ∧
      ηt + Qx = 0 := by
  refine ⟨ht * (u x t ^ 2 / 2 + g * h x t + g * b) + h x t * u x t * ut,
    (2 * g * h x t * u x t + g * b * u x t + u x t ^ 3 / 2) * hx +
      (3 / 2 * h x t * u x t ^ 2 + g * h x t * (h x t + b)) * ux,
    ?_, ?_, ?_⟩
  · simpa only [swPhysEnergy_eq_swEnergy] using hasDerivAt_swEnergy_comp hht hut
  · exact hasDerivAt_swEnergyFlux_comp hhx hux
  · linear_combination u x t * hmom + (g * h x t + g * b - u x t ^ 2 / 2) * hmass

/-- For literal `swEnergy` (missing $g$ on $b h$), smooth solutions of mass and momentum
balance over a constant bed $b$ satisfy
$\partial_t \eta + \partial_x Q = (1 - g) b \, \partial_t h$. -/
theorem swEnergy_smooth_balance_residual {g b x t ht hx ut ux : ℝ} {h u : ℝ → ℝ → ℝ}
    (hht : HasDerivAt (fun s ↦ h x s) ht t)
    (hhx : HasDerivAt (fun y ↦ h y t) hx x)
    (hut : HasDerivAt (fun s ↦ u x s) ut t)
    (hux : HasDerivAt (fun y ↦ u y t) ux x)
    (hmass : ht + (hx * u x t + h x t * ux) = 0)
    (hmom : ht * u x t + h x t * ut +
      (hx * u x t ^ 2 + 2 * h x t * u x t * ux + g * h x t * hx) = 0) :
    ∃ ηt Qx : ℝ,
      HasDerivAt (fun s ↦ swEnergy g b ![h x s, u x s]) ηt t ∧
      HasDerivAt (fun y ↦ swEnergyFlux g b ![h y t, u y t]) Qx x ∧
      ηt + Qx = (1 - g) * b * ht := by
  refine ⟨ht * (u x t ^ 2 / 2 + g * h x t + b) + h x t * u x t * ut,
    (2 * g * h x t * u x t + g * b * u x t + u x t ^ 3 / 2) * hx +
      (3 / 2 * h x t * u x t ^ 2 + g * h x t * (h x t + b)) * ux,
    hasDerivAt_swEnergy_comp hht hut, hasDerivAt_swEnergyFlux_comp hhx hux, ?_⟩
  linear_combination u x t * hmom + (g * h x t + g * b - u x t ^ 2 / 2) * hmass

end SmoothEnergyBalance

/-! ### 2. Shock-wave and 1-rarefaction fan interval energy rates -/

section ShockAndRarefactionRates

/-- Piecewise-constant shock profile taking state `V₀` for $x < c(t)$ and `V₁` for $x \ge c(t)$. -/
def shockCurveProfile (V₀ V₁ : Fin 2 → ℝ) (c : ℝ → ℝ) (x t : ℝ) : Fin 2 → ℝ :=
  if x < c t then V₀ else V₁

/-- Linear-speed shock profile along $x = c' t$. -/
def shockWaveProfile (V₀ V₁ : Fin 2 → ℝ) (c' x t : ℝ) : Fin 2 → ℝ :=
  shockCurveProfile V₀ V₁ (fun s ↦ c' * s) x t

theorem shockCurveProfile_def (V₀ V₁ : Fin 2 → ℝ) (c : ℝ → ℝ) (x t : ℝ) :
    shockCurveProfile V₀ V₁ c x t = if x < c t then V₀ else V₁ := rfl

@[simp, grind =] theorem shockCurveProfile_of_lt {V₀ V₁ : Fin 2 → ℝ} {c : ℝ → ℝ} {x t : ℝ}
    (hx : x < c t) : shockCurveProfile V₀ V₁ c x t = V₀ := by
  simp [shockCurveProfile_def, hx]

@[simp, grind =] theorem shockCurveProfile_of_not_lt {V₀ V₁ : Fin 2 → ℝ} {c : ℝ → ℝ} {x t : ℝ}
    (hx : ¬ x < c t) : shockCurveProfile V₀ V₁ c x t = V₁ := by
  simp [shockCurveProfile_def, hx]

theorem shockWaveProfile_def (V₀ V₁ : Fin 2 → ℝ) (c' x t : ℝ) :
    shockWaveProfile V₀ V₁ c' x t = shockCurveProfile V₀ V₁ (fun s ↦ c' * s) x t := rfl

private lemma ae_ne_real (c : ℝ) : ∀ᵐ x ∂ (volume : Measure ℝ), x ≠ c :=
  ae_iff.mpr (by simp)

private lemma integral_ite_lt (a c d A B : ℝ) (hac : a ≤ c) (hcd : c ≤ d) :
    ∫ x in a..d, (if x < c then A else B) = (c - a) * A + (d - c) * B := by
  have heq₁ : ∀ᵐ x ∂ volume, x ∈ uIoc a c → (if x < c then A else B) = A := by
    rw [uIoc_of_le hac]
    filter_upwards [ae_ne_real c] with x hx_ne hx_mem
    simp [lt_of_le_of_ne hx_mem.2 hx_ne]
  have heq₂ : ∀ᵐ x ∂ volume, x ∈ uIoc c d → (if x < c then A else B) = B := by
    rw [uIoc_of_le hcd]
    filter_upwards with x hx_mem
    simp [not_lt_of_gt hx_mem.1]
  have hi₁ : IntervalIntegrable (fun x ↦ if x < c then A else B) volume a c :=
    intervalIntegrable_const.congr_ae
      (((ae_restrict_iff' measurableSet_uIoc).mpr heq₁).mono fun _ h ↦ h.symm)
  have hi₂ : IntervalIntegrable (fun x ↦ if x < c then A else B) volume c d :=
    intervalIntegrable_const.congr_ae
      (((ae_restrict_iff' measurableSet_uIoc).mpr heq₂).mono fun _ h ↦ h.symm)
  rw [← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂,
    intervalIntegral.integral_congr_ae heq₁, intervalIntegral.integral_congr_ae heq₂,
    intervalIntegral.integral_const, intervalIntegral.integral_const,
    smul_eq_mul, smul_eq_mul]

private lemma intervalTotalEnergy_shockCurve (g b : ℝ) (V₀ V₁ : Fin 2 → ℝ) (c : ℝ → ℝ)
    {L t : ℝ} (hlo : -L ≤ c t) (hhi : c t ≤ L) :
    intervalTotalEnergy g (fun _ ↦ b) (shockCurveProfile V₀ V₁ c) L t =
      (c t + L) * swEnergy g b V₀ + (L - c t) * swEnergy g b V₁ := by
  rw [intervalTotalEnergy_def]
  have hfun : (fun x ↦ swEnergy g b (shockCurveProfile V₀ V₁ c x t)) =
      fun x ↦ if x < c t then swEnergy g b V₀ else swEnergy g b V₁ := by
    ext x; by_cases hx : x < c t <;> simp [hx]
  simp_rw [hfun]
  rw [integral_ite_lt (-L) (c t) L (swEnergy g b V₀) (swEnergy g b V₁) hlo hhi]
  ring

/-- Time derivative of the total energy on $[-L, L]$ for a shock curve $x = c(t)$ separating
constant states `V₀` and `V₁` on a flat bed `b`. -/
theorem hasDerivAt_intervalTotalEnergy_shockCurve {g b L τ dc : ℝ} {V₀ V₁ : Fin 2 → ℝ}
    {c : ℝ → ℝ} (hc : HasDerivAt c dc τ) (hlo : -L < c τ) (hhi : c τ < L) :
    HasDerivAt
      (fun t ↦ intervalTotalEnergy g (fun _ ↦ b) (shockCurveProfile V₀ V₁ c) L t)
      (shockEnergyProduction g b b dc V₀ V₁ + swEnergyFlux g b V₀ - swEnergyFlux g b V₁)
      τ := by
  have hcont : ContinuousAt c τ := hc.continuousAt
  have hev : (fun t ↦ intervalTotalEnergy g (fun _ ↦ b) (shockCurveProfile V₀ V₁ c) L t) =ᶠ[𝓝 τ]
      fun t ↦ (c t + L) * swEnergy g b V₀ + (L - c t) * swEnergy g b V₁ := by
    filter_upwards [hcont.preimage_mem_nhds (isOpen_Ioo.mem_nhds ⟨hlo, hhi⟩)] with t ht
    exact intervalTotalEnergy_shockCurve g b V₀ V₁ c ht.1.le ht.2.le
  have hderiv : HasDerivAt
      (fun t ↦ (c t + L) * swEnergy g b V₀ + (L - c t) * swEnergy g b V₁)
      (dc * swEnergy g b V₀ + (-dc) * swEnergy g b V₁) τ :=
    (((hc.add_const L).mul_const _).fun_add
      (((hasDerivAt_const τ L).fun_sub hc).mul_const _)).congr_deriv (by ring)
  refine (hderiv.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [shockEnergyProduction_def]
  ring

/-- Linear-speed shock energy derivative specialization along $x = c' t$. -/
theorem hasDerivAt_intervalTotalEnergy_shockWave {g b L τ c' : ℝ} {V₀ V₁ : Fin 2 → ℝ}
    (hlo : -L < c' * τ) (hhi : c' * τ < L) :
    HasDerivAt
      (fun t ↦ intervalTotalEnergy g (fun _ ↦ b) (shockWaveProfile V₀ V₁ c') L t)
      (shockEnergyProduction g b b c' V₀ V₁ + swEnergyFlux g b V₀ - swEnergyFlux g b V₁)
      τ := by
  have hc : HasDerivAt (fun t : ℝ ↦ c' * t) c' τ := by
    simpa using (hasDerivAt_id τ).const_mul c'
  exact hasDerivAt_intervalTotalEnergy_shockCurve hc hlo hhi

/-- Self-similar $1$-rarefaction fan state $(h(\xi), u(\xi))$ along similarity ray $\xi = x / t$
emanating from $(h_1, u_1)$ to vacuum $(0, u_1 + 2\sqrt{g h_1})$. -/
def rarefactionOneFan (g h₁ u₁ ξ : ℝ) : Fin 2 → ℝ :=
  let um := u₁ + 2 * Real.sqrt (g * h₁)
  ![(um - ξ) ^ 2 / (9 * g), (um + 2 * ξ) / 3]

theorem rarefactionOneFan_def (g h₁ u₁ ξ : ℝ) :
    rarefactionOneFan g h₁ u₁ ξ =
      let um := u₁ + 2 * Real.sqrt (g * h₁)
      ![(um - ξ) ^ 2 / (9 * g), (um + 2 * ξ) / 3] := rfl

@[simp, grind =] theorem rarefactionOneFan_zero (g h₁ u₁ ξ : ℝ) :
    rarefactionOneFan g h₁ u₁ ξ 0 = (u₁ + 2 * Real.sqrt (g * h₁) - ξ) ^ 2 / (9 * g) := rfl

@[simp, grind =] theorem rarefactionOneFan_one (g h₁ u₁ ξ : ℝ) :
    rarefactionOneFan g h₁ u₁ ξ 1 = (u₁ + 2 * Real.sqrt (g * h₁) + 2 * ξ) / 3 := rfl

/-- Matching of `rarefactionOneFan` at the left fan edge $\xi = u_1 - \sqrt{g h_1}$. -/
theorem rarefactionOneFan_left_eq {g h₁ u₁ : ℝ} (hg : 0 < g) (hh₁ : 0 ≤ h₁) :
    rarefactionOneFan g h₁ u₁ (u₁ - Real.sqrt (g * h₁)) = ![h₁, u₁] := by
  have hsq : Real.sqrt (g * h₁) ^ 2 = g * h₁ := Real.sq_sqrt (mul_nonneg hg.le hh₁)
  ext i; fin_cases i
  · change rarefactionOneFan g h₁ u₁ (u₁ - Real.sqrt (g * h₁)) 0 = ![h₁, u₁] 0
    simp only [Matrix.cons_val_zero, rarefactionOneFan_zero]
    have hexp : (u₁ + 2 * Real.sqrt (g * h₁) - (u₁ - Real.sqrt (g * h₁))) ^ 2 =
        9 * (g * h₁) := by
      calc (u₁ + 2 * Real.sqrt (g * h₁) - (u₁ - Real.sqrt (g * h₁))) ^ 2
          = 9 * Real.sqrt (g * h₁) ^ 2 := by ring
        _ = 9 * (g * h₁) := by rw [hsq]
    rw [hexp]
    field_simp [hg.ne']
  · change rarefactionOneFan g h₁ u₁ (u₁ - Real.sqrt (g * h₁)) 1 = ![h₁, u₁] 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, rarefactionOneFan_one]
    ring

/-- Matching of `rarefactionOneFan` at the dry vacuum tip $\xi = u_1 + 2\sqrt{g h_1}$. -/
theorem rarefactionOneFan_right_eq (g h₁ u₁ : ℝ) :
    rarefactionOneFan g h₁ u₁ (u₁ + 2 * Real.sqrt (g * h₁)) =
      ![0, u₁ + 2 * Real.sqrt (g * h₁)] := by
  ext i; fin_cases i
  · simp
  · simp; ring

/-- Exact characteristic identity $\lambda_1(\mathrm{fan}(\xi)) = \xi$ inside the $1$-rarefaction
fan $\xi \le u_1 + 2\sqrt{g h_1}$ for $g > 0$. -/
theorem rarefactionOneFan_eigenvalue_eq {g h₁ u₁ ξ : ℝ} (hg : 0 < g)
    (hξ : ξ ≤ u₁ + 2 * Real.sqrt (g * h₁)) :
    PDE.ShallowWater.swEigenvalues g (rarefactionOneFan g h₁ u₁ ξ) 0 = ξ := by
  rw [PDE.ShallowWater.swEigenvalues_zero, PDE.ShallowWater.waveSpeed_def]
  simp only [rarefactionOneFan_zero, rarefactionOneFan_one]
  set um := u₁ + 2 * Real.sqrt (g * h₁)
  have hsqrt : Real.sqrt (g * ((um - ξ) ^ 2 / (9 * g))) = (um - ξ) / 3 := by
    have hmul : g * ((um - ξ) ^ 2 / (9 * g)) = ((um - ξ) / 3) ^ 2 := by
      field_simp [hg.ne']; ring
    rw [hmul, Real.sqrt_sq (by linarith)]
  rw [hsqrt]
  ring

/-- Inside the $1$-rarefaction fan ($t > 0$, $g > 0$),
$(h(x, t), u(x, t)) := \mathrm{rarefactionOneFan}\ g\ h_1\ u_1\ (x / t)$ satisfies exact smooth
mass conservation, momentum conservation, and physical energy conservation
$\partial_t \eta_{\mathrm{phys}} + \partial_x Q = 0$ over any flat bed $b$. -/
theorem rarefactionOneFan_satisfies_pde {g b h₁ u₁ x t : ℝ} (hg : 0 < g) (ht : 0 < t) :
    let h : ℝ → ℝ → ℝ := fun y s ↦ rarefactionOneFan g h₁ u₁ (y / s) 0
    let u : ℝ → ℝ → ℝ := fun y s ↦ rarefactionOneFan g h₁ u₁ (y / s) 1
    ∃ ht' hx' ut' ux' ηt Qx : ℝ,
      HasDerivAt (fun s ↦ h x s) ht' t ∧
      HasDerivAt (fun y ↦ h y t) hx' x ∧
      HasDerivAt (fun s ↦ u x s) ut' t ∧
      HasDerivAt (fun y ↦ u y t) ux' x ∧
      ht' + (hx' * u x t + h x t * ux') = 0 ∧
      ht' * u x t + h x t * ut' +
        (hx' * u x t ^ 2 + 2 * h x t * u x t * ux' + g * h x t * hx') = 0 ∧
      HasDerivAt (fun s ↦ swPhysEnergy g b ![h x s, u x s]) ηt t ∧
      HasDerivAt (fun y ↦ swEnergyFlux g b ![h y t, u y t]) Qx x ∧
      ηt + Qx = 0 := by
  intro h u
  set A := u₁ + 2 * Real.sqrt (g * h₁)
  have hs_div : HasDerivAt (fun s ↦ x / s) (-x / t ^ 2) t := by
    have hinv : HasDerivAt (fun s : ℝ ↦ s⁻¹) (-(t ^ 2)⁻¹) t := hasDerivAt_inv ht.ne'
    refine ((hinv.const_mul x).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
    · simp [div_eq_mul_inv]
    · field_simp [ht.ne']
  have hx_div : HasDerivAt (fun y ↦ y / t) (1 / t) x := (hasDerivAt_id x).div_const t
  have hht : HasDerivAt (fun s ↦ h x s)
      ((-2 * (A - x / t) / (9 * g)) * (-x / t ^ 2)) t := by
    have hsub := ((hasDerivAt_const t A).fun_sub hs_div).congr_deriv (by ring :
      0 - -x / t ^ 2 = x / t ^ 2)
    have hsq := (hsub.fun_pow 2).div_const (9 * g)
    refine hsq.congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp [hg.ne', ht.ne']
  have hhx : HasDerivAt (fun y ↦ h y t)
      ((-2 * (A - x / t) / (9 * g)) * (1 / t)) x := by
    have hsub := ((hasDerivAt_const x A).fun_sub hx_div).congr_deriv (by ring :
      0 - 1 / t = -1 / t)
    have hsq := (hsub.fun_pow 2).div_const (9 * g)
    refine hsq.congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp [hg.ne', ht.ne']
  have hut : HasDerivAt (fun s ↦ u x s) ((2 / 3) * (-x / t ^ 2)) t :=
    (((hasDerivAt_const t A).fun_add (hs_div.const_mul 2)).div_const 3).congr_deriv (by ring)
  have hux : HasDerivAt (fun y ↦ u y t) ((2 / 3) * (1 / t)) x :=
    (((hasDerivAt_const x A).fun_add (hx_div.const_mul 2)).div_const 3).congr_deriv (by ring)
  have hmass : (-2 * (A - x / t) / (9 * g)) * (-x / t ^ 2) +
      (((-2 * (A - x / t) / (9 * g)) * (1 / t)) * u x t +
        h x t * ((2 / 3) * (1 / t))) = 0 := by
    simp only [h, u, rarefactionOneFan_zero, rarefactionOneFan_one]
    dsimp only [A]
    field_simp [hg.ne', ht.ne']
    ring
  have hmom : (-2 * (A - x / t) / (9 * g)) * (-x / t ^ 2) * u x t +
      h x t * ((2 / 3) * (-x / t ^ 2)) +
      (((-2 * (A - x / t) / (9 * g)) * (1 / t)) * u x t ^ 2 +
        2 * h x t * u x t * ((2 / 3) * (1 / t)) +
        g * h x t * ((-2 * (A - x / t) / (9 * g)) * (1 / t))) = 0 := by
    simp only [h, u, rarefactionOneFan_zero, rarefactionOneFan_one]
    dsimp only [A]
    field_simp [hg.ne', ht.ne']
    ring
  obtain ⟨ηt, Qx, hηt, hQx, hcons⟩ := swPhysEnergy_smooth_conservation hht hhx hut hux hmass hmom
  exact ⟨_, _, _, _, ηt, Qx, hht, hhx, hut, hux, hmass, hmom, hηt, hQx, hcons⟩

/-- Right-hand $1$-rarefaction-to-vacuum self-similar wave profile on $x \ge 0$. -/
def rarefactionVacuumProfile (g h₁ u₁ x t : ℝ) : Fin 2 → ℝ :=
  if t ≤ 0 then ![0, 0]
  else
    let l := u₁ - Real.sqrt (g * h₁)
    let um := u₁ + 2 * Real.sqrt (g * h₁)
    if x < l * t then ![h₁, u₁]
    else if x < um * t then rarefactionOneFan g h₁ u₁ (x / t)
    else ![0, 0]

theorem rarefactionVacuumProfile_def (g h₁ u₁ x t : ℝ) :
    rarefactionVacuumProfile g h₁ u₁ x t =
      if t ≤ 0 then ![0, 0]
      else
        let l := u₁ - Real.sqrt (g * h₁)
        let um := u₁ + 2 * Real.sqrt (g * h₁)
        if x < l * t then ![h₁, u₁]
        else if x < um * t then rarefactionOneFan g h₁ u₁ (x / t)
        else ![0, 0] := rfl

theorem rarefactionVacuumProfile_scale {g h₁ u₁ x t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    rarefactionVacuumProfile g h₁ u₁ x t =
      rarefactionVacuumProfile g h₁ u₁ (x * (s / t)) s := by
  have ht_not : ¬ t ≤ 0 := not_le_of_gt ht
  have hs_not : ¬ s ≤ 0 := not_le_of_gt hs
  have hsdiv : s / t > 0 := div_pos hs ht
  have h1 : ∀ a : ℝ, x * (s / t) < a * s ↔ x < a * t := by
    intro a
    have hmul : a * s = (a * t) * (s / t) := by field_simp [ht.ne']
    rw [hmul, mul_lt_mul_iff_left₀ hsdiv]
  have hxt : x * (s / t) / s = x / t := by field_simp [ht.ne', hs.ne']
  rw [rarefactionVacuumProfile_def, rarefactionVacuumProfile_def]
  simp only [ht_not, hs_not, ↓reduceIte, h1, hxt]

private def rarefactionAntideriv (g b₁ h₁ u₁ ξ : ℝ) : ℝ :=
  let V := rarefactionOneFan g h₁ u₁ ξ
  ξ * swEnergy g b₁ V - (swEnergyFlux g b₁ V + (1 - g) * b₁ * V 0 * V 1)

private lemma hasDerivAt_rarefactionAntideriv {g b₁ h₁ u₁ ξ : ℝ} (hg : 0 < g) :
    HasDerivAt (rarefactionAntideriv g b₁ h₁ u₁)
      (swEnergy g b₁ (rarefactionOneFan g h₁ u₁ ξ)) ξ := by
  set A := u₁ + 2 * Real.sqrt (g * h₁)
  have hH : HasDerivAt (fun x ↦ (A - x) ^ 2 / (9 * g)) (-2 * (A - ξ) / (9 * g)) ξ := by
    have hsub : HasDerivAt (fun x : ℝ ↦ A - x) (-1) ξ := by
      simpa using (hasDerivAt_const ξ A).fun_sub (hasDerivAt_id ξ)
    exact ((hsub.fun_pow 2).div_const (9 * g)).congr_deriv (by simp)
  have hU : HasDerivAt (fun x ↦ (A + 2 * x) / 3) (2 / 3) ξ := by
    have hadd : HasDerivAt (fun x : ℝ ↦ A + 2 * x) 2 ξ := by
      simpa using (hasDerivAt_const ξ A).fun_add ((hasDerivAt_id ξ).const_mul 2)
    exact hadd.div_const 3
  have hη := hasDerivAt_swEnergy_comp (g := g) (b := b₁) hH hU
  have hQ := hasDerivAt_swEnergyFlux_comp (g := g) (b := b₁) hH hU
  have hcorr : HasDerivAt
      (fun x ↦ (1 - g) * b₁ * ((A - x) ^ 2 / (9 * g)) * ((A + 2 * x) / 3))
      ((1 - g) * b₁ * ((-2 * (A - ξ) / (9 * g)) * ((A + 2 * ξ) / 3) +
        ((A - ξ) ^ 2 / (9 * g)) * (2 / 3))) ξ := by
    have hmul := (hH.fun_mul hU).const_mul ((1 - g) * b₁)
    refine (hmul.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)).congr_deriv (by ring)
    ring
  have hterm1 : HasDerivAt
      (fun x ↦ x * swEnergy g b₁ ![((A - x) ^ 2 / (9 * g)), ((A + 2 * x) / 3)])
      (1 * swEnergy g b₁ ![((A - ξ) ^ 2 / (9 * g)), ((A + 2 * ξ) / 3)] +
        ξ * ((-2 * (A - ξ) / (9 * g)) *
          (((A + 2 * ξ) / 3) ^ 2 / 2 + g * ((A - ξ) ^ 2 / (9 * g)) + b₁) +
          ((A - ξ) ^ 2 / (9 * g)) * ((A + 2 * ξ) / 3) * (2 / 3))) ξ :=
    (hasDerivAt_id ξ).fun_mul hη
  have hdiff := hterm1.fun_sub (hQ.fun_add hcorr)
  refine (hdiff.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)).congr_deriv ?_
  · simp [rarefactionAntideriv, rarefactionOneFan_def, A]
  · simp only [swEnergy_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      rarefactionOneFan_zero, rarefactionOneFan_one]
    dsimp only [A]
    field_simp [hg.ne']
    ring

private lemma rarefactionAntideriv_right_eq_zero (g b₁ h₁ u₁ : ℝ) :
    rarefactionAntideriv g b₁ h₁ u₁ (u₁ + 2 * Real.sqrt (g * h₁)) = 0 := by
  simp [rarefactionAntideriv, rarefactionOneFan_right_eq, swEnergy_pair, swEnergyFlux_pair]

private lemma rarefactionAntideriv_left_eq {g b₁ h₁ u₁ : ℝ} (hg : 0 < g) (hh₁ : 0 ≤ h₁) :
    rarefactionAntideriv g b₁ h₁ u₁ (u₁ - Real.sqrt (g * h₁)) =
      (u₁ - Real.sqrt (g * h₁)) * swEnergy g b₁ ![h₁, u₁] -
        (swEnergyFlux g b₁ ![h₁, u₁] + (1 - g) * b₁ * h₁ * u₁) := by
  simp only [rarefactionAntideriv, rarefactionOneFan_left_eq hg hh₁, Matrix.cons_val_zero,
    Matrix.cons_val_one]

private lemma intervalIntegrable_rarefactionVacuum {g b₁ h₁ u₁ t L : ℝ}
    (hlam : 0 ≤ u₁ - Real.sqrt (g * h₁))
    (ht : 0 < t) (hL : (u₁ + 2 * Real.sqrt (g * h₁)) * t ≤ L) :
    IntervalIntegrable
      (fun x ↦ swEnergy g b₁ (rarefactionVacuumProfile g h₁ u₁ x t)) volume 0 L := by
  set l := u₁ - Real.sqrt (g * h₁)
  set um := u₁ + 2 * Real.sqrt (g * h₁)
  have hlt_le : 0 ≤ l * t := mul_nonneg hlam ht.le
  have hl_um : l ≤ um := by dsimp [l, um]; linarith [Real.sqrt_nonneg (g * h₁)]
  have hlt_hum : l * t ≤ um * t := mul_le_mul_of_nonneg_right hl_um ht.le
  have ht_not : ¬ t ≤ 0 := not_le_of_gt ht
  have hpiece1 : ∀ᵐ x ∂ volume.restrict (uIoc 0 (l * t)),
      swEnergy g b₁ (rarefactionVacuumProfile g h₁ u₁ x t) = swEnergy g b₁ ![h₁, u₁] := by
    rw [uIoc_of_le hlt_le, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [ae_ne_real (l * t)] with x hx_ne hx_mem
    have hlt : x < l * t := lt_of_le_of_ne hx_mem.2 hx_ne
    simp [rarefactionVacuumProfile_def, ht_not, l, hlt]
  have hpiece2 : ∀ᵐ x ∂ volume.restrict (uIoc (l * t) (um * t)),
      swEnergy g b₁ (rarefactionVacuumProfile g h₁ u₁ x t) =
        swEnergy g b₁ (rarefactionOneFan g h₁ u₁ (x / t)) := by
    rw [uIoc_of_le hlt_hum, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [ae_ne_real (um * t)] with x hx_ne hx_mem
    have h1 : ¬ x < l * t := not_lt_of_gt hx_mem.1
    have h2 : x < um * t := lt_of_le_of_ne hx_mem.2 hx_ne
    simp [rarefactionVacuumProfile_def, ht_not, l, um, h1, h2]
  have hpiece3 : ∀ᵐ x ∂ volume.restrict (uIoc (um * t) L),
      swEnergy g b₁ (rarefactionVacuumProfile g h₁ u₁ x t) = 0 := by
    rw [uIoc_of_le hL, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards with x hx_mem
    have h2 : ¬ x < um * t := not_lt_of_gt hx_mem.1
    have h1 : ¬ x < l * t := by linarith [hx_mem.1, hlt_hum]
    simp [rarefactionVacuumProfile_def, ht_not, l, um, h1, h2, swEnergy_pair]
  have hcont_fan : Continuous (fun x ↦ swEnergy g b₁ (rarefactionOneFan g h₁ u₁ (x / t))) := by
    simp only [swEnergy_def, rarefactionOneFan_zero, rarefactionOneFan_one]
    fun_prop
  have hi1 : IntervalIntegrable
      (fun x ↦ swEnergy g b₁ (rarefactionVacuumProfile g h₁ u₁ x t)) volume 0 (l * t) :=
    intervalIntegrable_const.congr_ae (hpiece1.mono fun _ h ↦ h.symm)
  have hi2 : IntervalIntegrable
      (fun x ↦ swEnergy g b₁ (rarefactionVacuumProfile g h₁ u₁ x t)) volume (l * t) (um * t) :=
    (hcont_fan.intervalIntegrable (l * t) (um * t)).congr_ae (hpiece2.mono fun _ h ↦ h.symm)
  have hi3 : IntervalIntegrable
      (fun x ↦ swEnergy g b₁ (rarefactionVacuumProfile g h₁ u₁ x t)) volume (um * t) L :=
    intervalIntegrable_const.congr_ae (hpiece3.mono fun _ h ↦ h.symm)
  exact (hi1.trans hi2).trans hi3

/-- Exact energy integral of the right-hand $1$-rarefaction-to-vacuum profile on $[0, L]$ for
literal `swEnergy`, picking up the residual `(1 - g) * b₁ * h₁ * u₁` whenever $g \neq 1$. -/
theorem intervalTotalEnergy_rarefactionVacuum_nonneg {g b₁ h₁ u₁ t L : ℝ}
    (hg : 0 < g) (hh₁ : 0 ≤ h₁) (hlam : 0 ≤ u₁ - Real.sqrt (g * h₁))
    (ht : 0 < t) (hL : (u₁ + 2 * Real.sqrt (g * h₁)) * t ≤ L) :
    ∫ x in (0 : ℝ)..L, swEnergy g b₁ (rarefactionVacuumProfile g h₁ u₁ x t) =
      t * (swEnergyFlux g b₁ ![h₁, u₁] + (1 - g) * b₁ * h₁ * u₁) := by
  set l := u₁ - Real.sqrt (g * h₁)
  set um := u₁ + 2 * Real.sqrt (g * h₁)
  have hlt_le : 0 ≤ l * t := mul_nonneg hlam ht.le
  have hl_um : l ≤ um := by dsimp [l, um]; linarith [Real.sqrt_nonneg (g * h₁)]
  have hlt_hum : l * t ≤ um * t := mul_le_mul_of_nonneg_right hl_um ht.le
  have ht_not : ¬ t ≤ 0 := not_le_of_gt ht
  have hpiece1 : ∀ᵐ x ∂ volume, x ∈ uIoc 0 (l * t) →
      swEnergy g b₁ (rarefactionVacuumProfile g h₁ u₁ x t) = swEnergy g b₁ ![h₁, u₁] := by
    rw [uIoc_of_le hlt_le]
    filter_upwards [ae_ne_real (l * t)] with x hx_ne hx_mem
    have hlt : x < l * t := lt_of_le_of_ne hx_mem.2 hx_ne
    simp [rarefactionVacuumProfile_def, ht_not, l, hlt]
  have hpiece2 : ∀ᵐ x ∂ volume, x ∈ uIoc (l * t) (um * t) →
      swEnergy g b₁ (rarefactionVacuumProfile g h₁ u₁ x t) =
        swEnergy g b₁ (rarefactionOneFan g h₁ u₁ (x / t)) := by
    rw [uIoc_of_le hlt_hum]
    filter_upwards [ae_ne_real (um * t)] with x hx_ne hx_mem
    have h1 : ¬ x < l * t := not_lt_of_gt hx_mem.1
    have h2 : x < um * t := lt_of_le_of_ne hx_mem.2 hx_ne
    simp [rarefactionVacuumProfile_def, ht_not, l, um, h1, h2]
  have hpiece3 : ∀ᵐ x ∂ volume, x ∈ uIoc (um * t) L →
      swEnergy g b₁ (rarefactionVacuumProfile g h₁ u₁ x t) = 0 := by
    rw [uIoc_of_le hL]
    filter_upwards with x hx_mem
    have h2 : ¬ x < um * t := not_lt_of_gt hx_mem.1
    have h1 : ¬ x < l * t := by linarith [hx_mem.1, hlt_hum]
    simp [rarefactionVacuumProfile_def, ht_not, l, um, h1, h2, swEnergy_pair]
  have hcont_fan : Continuous (fun x ↦ swEnergy g b₁ (rarefactionOneFan g h₁ u₁ (x / t))) := by
    simp only [swEnergy_def, rarefactionOneFan_zero, rarefactionOneFan_one]
    fun_prop
  have hi1 : IntervalIntegrable
      (fun x ↦ swEnergy g b₁ (rarefactionVacuumProfile g h₁ u₁ x t)) volume 0 (l * t) :=
    intervalIntegrable_const.congr_ae
      (((ae_restrict_iff' measurableSet_uIoc).mpr hpiece1).mono fun _ h ↦ h.symm)
  have hi2 : IntervalIntegrable
      (fun x ↦ swEnergy g b₁ (rarefactionVacuumProfile g h₁ u₁ x t)) volume (l * t) (um * t) :=
    (hcont_fan.intervalIntegrable (l * t) (um * t)).congr_ae
      (((ae_restrict_iff' measurableSet_uIoc).mpr hpiece2).mono fun _ h ↦ h.symm)
  have hi3 : IntervalIntegrable
      (fun x ↦ swEnergy g b₁ (rarefactionVacuumProfile g h₁ u₁ x t)) volume (um * t) L :=
    intervalIntegrable_const.congr_ae
      (((ae_restrict_iff' measurableSet_uIoc).mpr hpiece3).mono fun _ h ↦ h.symm)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3,
    ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
    intervalIntegral.integral_congr_ae hpiece1,
    intervalIntegral.integral_congr_ae hpiece2,
    intervalIntegral.integral_congr_ae hpiece3,
    intervalIntegral.integral_const, intervalIntegral.integral_const]
  have hftc_raw : ∫ x in (l * t)..(um * t),
      swEnergy g b₁ (rarefactionOneFan g h₁ u₁ (x / t)) =
      t * rarefactionAntideriv g b₁ h₁ u₁ (um * t / t) -
        t * rarefactionAntideriv g b₁ h₁ u₁ (l * t / t) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x ↦ t * rarefactionAntideriv g b₁ h₁ u₁ (x / t)) ?_
      (hcont_fan.intervalIntegrable _ _)
    intro x _
    have hd := (hasDerivAt_rarefactionAntideriv (b₁ := b₁) (h₁ := h₁) (u₁ := u₁)
      (ξ := x / t) hg).comp x ((hasDerivAt_id x).div_const t)
    have hmul := hd.const_mul t
    refine hmul.congr_deriv ?_
    field_simp [ht.ne']
  have hftc : ∫ x in (l * t)..(um * t),
      swEnergy g b₁ (rarefactionOneFan g h₁ u₁ (x / t)) =
      t * rarefactionAntideriv g b₁ h₁ u₁ um - t * rarefactionAntideriv g b₁ h₁ u₁ l := by
    rw [hftc_raw, mul_div_cancel_right₀ _ ht.ne', mul_div_cancel_right₀ _ ht.ne']
  rw [hftc, rarefactionAntideriv_right_eq_zero, rarefactionAntideriv_left_eq hg hh₁]
  simp only [sub_zero, smul_eq_mul, mul_zero, add_zero]
  dsimp [l]
  ring

/-- Exact physical energy integral of the right-hand $1$-rarefaction-to-vacuum profile on $[0, L]$:
$\int_0^L \eta_{\mathrm{phys}} \, dx = t \, Q_{b_1}(h_1, u_1)$. -/
theorem intervalTotalEnergy_phys_rarefactionVacuum_nonneg {g b₁ h₁ u₁ t L : ℝ}
    (hg : 0 < g) (hh₁ : 0 ≤ h₁) (hlam : 0 ≤ u₁ - Real.sqrt (g * h₁))
    (ht : 0 < t) (hL : (u₁ + 2 * Real.sqrt (g * h₁)) * t ≤ L) :
    ∫ x in (0 : ℝ)..L, swPhysEnergy g b₁ (rarefactionVacuumProfile g h₁ u₁ x t) =
      t * swEnergyFlux g b₁ ![h₁, u₁] := by
  simp_rw [swPhysEnergy_eq_swEnergy]
  rw [intervalTotalEnergy_rarefactionVacuum_nonneg hg hh₁ hlam ht hL]
  have hflux : swEnergyFlux g (g * b₁) ![h₁, u₁] + (1 - g) * (g * b₁) * h₁ * u₁ =
      swEnergyFlux g b₁ ![h₁, u₁] := by
    simp only [swEnergyFlux_pair]
    ring
  rw [hflux]

/-- Forward energy derivative at $t = 0$ on $[0, L]$ for the right-hand rarefaction-to-vacuum
profile using literal `swEnergy`. -/
theorem hasDerivWithinAt_intervalTotalEnergy_rarefactionVacuum {g b₁ h₁ u₁ L : ℝ}
    (hg : 0 < g) (hh₁ : 0 ≤ h₁) (hlam : 0 ≤ u₁ - Real.sqrt (g * h₁)) (hL : 0 < L) :
    HasDerivWithinAt
      (fun t ↦ ∫ x in (0 : ℝ)..L, swEnergy g b₁ (rarefactionVacuumProfile g h₁ u₁ x t))
      (swEnergyFlux g b₁ ![h₁, u₁] + (1 - g) * b₁ * h₁ * u₁) (Ici 0) 0 := by
  set um := u₁ + 2 * Real.sqrt (g * h₁)
  have hum_nonneg : 0 ≤ um := by dsimp [um]; linarith [Real.sqrt_nonneg (g * h₁)]
  set δ := L / (um + 1)
  have hδ : 0 < δ := div_pos hL (by linarith)
  have hev : (fun t ↦ ∫ x in (0 : ℝ)..L, swEnergy g b₁ (rarefactionVacuumProfile g h₁ u₁ x t))
      =ᶠ[𝓝[≥] 0]
      fun t ↦ t * (swEnergyFlux g b₁ ![h₁, u₁] + (1 - g) * b₁ * h₁ * u₁) := by
    rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
    filter_upwards [Iio_mem_nhds hδ] with t ht_lt ht_nonneg
    rcases eq_or_lt_of_le (mem_Ici.mp ht_nonneg) with rfl | ht_pos
    · simp [rarefactionVacuumProfile_def, swEnergy_pair]
    · have hLt : um * t ≤ L := by
        have h1 : um * t ≤ (um + 1) * t := mul_le_mul_of_nonneg_right (by linarith) ht_pos.le
        have h2 : (um + 1) * t ≤ (um + 1) * δ :=
          mul_le_mul_of_nonneg_left ht_lt.le (by linarith)
        have h3 : (um + 1) * δ = L := mul_div_cancel₀ L (by linarith)
        linarith
      exact intervalTotalEnergy_rarefactionVacuum_nonneg hg hh₁ hlam ht_pos hLt
  have hlin : HasDerivWithinAt
      (fun t ↦ t * (swEnergyFlux g b₁ ![h₁, u₁] + (1 - g) * b₁ * h₁ * u₁))
      (swEnergyFlux g b₁ ![h₁, u₁] + (1 - g) * b₁ * h₁ * u₁) (Ici 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const
      (swEnergyFlux g b₁ ![h₁, u₁] + (1 - g) * b₁ * h₁ * u₁)).hasDerivWithinAt
  exact hlin.congr_of_eventuallyEq hev (by simp [rarefactionVacuumProfile_def, swEnergy_pair])

/-- Forward physical energy derivative at $t = 0$ on $[0, L]$ for the right-hand
rarefaction-to-vacuum profile. -/
theorem hasDerivWithinAt_intervalTotalEnergy_phys_rarefactionVacuum {g b₁ h₁ u₁ L : ℝ}
    (hg : 0 < g) (hh₁ : 0 ≤ h₁) (hlam : 0 ≤ u₁ - Real.sqrt (g * h₁)) (hL : 0 < L) :
    HasDerivWithinAt
      (fun t ↦ ∫ x in (0 : ℝ)..L, swPhysEnergy g b₁ (rarefactionVacuumProfile g h₁ u₁ x t))
      (swEnergyFlux g b₁ ![h₁, u₁]) (Ici 0) 0 := by
  simp_rw [swPhysEnergy_eq_swEnergy]
  have h := hasDerivWithinAt_intervalTotalEnergy_rarefactionVacuum (b₁ := g * b₁)
    hg hh₁ hlam hL
  have hflux : swEnergyFlux g (g * b₁) ![h₁, u₁] + (1 - g) * (g * b₁) * h₁ * u₁ =
      swEnergyFlux g b₁ ![h₁, u₁] := by
    simp only [swEnergyFlux_pair]
    ring
  rwa [hflux] at h

end ShockAndRarefactionRates

/-! ### 3. Full dam-break Riemann solutions and Dafermos energy admissibility -/

section DamWaveAdmissibility

/-- Full self-similar weak-solution wave profile built from a dam-break connection `(V₀, V₁)`:
initial Riemann data `if x < 0 then Vₗ else ![0, 0]` for $t \le 0$; on $x < 0$ for $t > 0$, the
$1$-shock separating `Vₗ` and `V₀` at speed $c_1$; on $x \ge 0$ for $t > 0$, the right-going
$1$-rarefaction-to-vacuum profile from `V₁`. -/
def damWaveProfile (g : ℝ) (Vₗ V₀ V₁ : Fin 2 → ℝ) (x t : ℝ) : Fin 2 → ℝ :=
  if t ≤ 0 then if x < 0 then Vₗ else ![0, 0]
  else if x < 0 then
    let c₁ := oneShockSpeed g (Vₗ 0) (Vₗ 1) (V₀ 0)
    if x < c₁ * t then Vₗ else V₀
  else
    rarefactionVacuumProfile g (V₁ 0) (V₁ 1) x t

theorem damWaveProfile_def (g : ℝ) (Vₗ V₀ V₁ : Fin 2 → ℝ) (x t : ℝ) :
    damWaveProfile g Vₗ V₀ V₁ x t =
      if t ≤ 0 then if x < 0 then Vₗ else ![0, 0]
      else if x < 0 then
        let c₁ := oneShockSpeed g (Vₗ 0) (Vₗ 1) (V₀ 0)
        if x < c₁ * t then Vₗ else V₀
      else
        rarefactionVacuumProfile g (V₁ 0) (V₁ 1) x t := rfl

@[simp] theorem damWaveProfile_of_le_zero (g : ℝ) (Vₗ V₀ V₁ : Fin 2 → ℝ) {x t : ℝ} (ht : t ≤ 0) :
    damWaveProfile g Vₗ V₀ V₁ x t = if x < 0 then Vₗ else ![0, 0] := by
  simp [damWaveProfile_def, ht]

theorem damWaveProfile_scale {g : ℝ} (Vₗ V₀ V₁ : Fin 2 → ℝ) {x t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    damWaveProfile g Vₗ V₀ V₁ x t = damWaveProfile g Vₗ V₀ V₁ (x * (s / t)) s := by
  have ht_not : ¬ t ≤ 0 := not_le_of_gt ht
  have hs_not : ¬ s ≤ 0 := not_le_of_gt hs
  have hsdiv : 0 < s / t := div_pos hs ht
  have hx0 : x * (s / t) < 0 ↔ x < 0 := by
    have hmul : (0 : ℝ) = 0 * (s / t) := by ring
    conv_lhs => rw [hmul]
    exact mul_lt_mul_iff_left₀ hsdiv
  set c₁ := oneShockSpeed g (Vₗ 0) (Vₗ 1) (V₀ 0)
  have hxc : x * (s / t) < c₁ * s ↔ x < c₁ * t := by
    have hmul : c₁ * s = (c₁ * t) * (s / t) := by field_simp [ht.ne']
    rw [hmul, mul_lt_mul_iff_left₀ hsdiv]
  rw [damWaveProfile_def, damWaveProfile_def]
  simp only [ht_not, hs_not, ↓reduceIte, hx0]
  by_cases hx : x < 0
  · simp only [hx, ↓reduceIte, c₁, hxc]
  · simp only [hx, ↓reduceIte]
    exact rarefactionVacuumProfile_scale (g := g) ht hs

/-- For any horizon $T$ and any cutoff $L > \max(-c_1 T, (u_1 + 2\sqrt{g h_1}) T)$, the wave
profile `damWaveProfile` is constant outside $[-L, L]$ for all $t \in (0, T]$ (equal to `Vₗ` at
$x = -L$ and `![0, 0]` at $x = L$), witnessing that `IsEnergyAdmissibleOn`'s tail-constancy
hypothesis is always inhabited for sufficiently large $L$. -/
theorem damWaveProfile_const_outside {g T L : ℝ} {Vₗ V₀ V₁ : Fin 2 → ℝ} (hL : 0 < L)
    (hL_bound : max (-(oneShockSpeed g (Vₗ 0) (Vₗ 1) (V₀ 0)) * T)
      ((V₁ 1 + 2 * Real.sqrt (g * V₁ 0)) * T) < L) :
    ∀ t ∈ Ioc 0 T,
      damWaveProfile g Vₗ V₀ V₁ (-L) t = Vₗ ∧
      damWaveProfile g Vₗ V₀ V₁ L t = ![0, 0] ∧
      ∀ x, L < |x| →
        damWaveProfile g Vₗ V₀ V₁ x t = damWaveProfile g Vₗ V₀ V₁ (-L) t ∨
        damWaveProfile g Vₗ V₀ V₁ x t = damWaveProfile g Vₗ V₀ V₁ L t := by
  rintro t ⟨ht_pos, ht_le⟩
  set c₁ := oneShockSpeed g (Vₗ 0) (Vₗ 1) (V₀ 0)
  set um := V₁ 1 + 2 * Real.sqrt (g * V₁ 0)
  set l := V₁ 1 - Real.sqrt (g * V₁ 0)
  have ht_not : ¬ t ≤ 0 := not_le_of_gt ht_pos
  have hc₁_lt_negL : -L < c₁ * t := by
    rcases le_or_gt c₁ 0 with hc | hc
    · have h1 : -c₁ * t ≤ -c₁ * T := mul_le_mul_of_nonneg_left ht_le (neg_nonneg.mpr hc)
      have h2 : -c₁ * T ≤ max (-c₁ * T) (um * T) := le_max_left _ _
      linarith
    · have h1 : 0 < c₁ * t := mul_pos hc ht_pos
      linarith
  have hum_lt_L : um * t < L := by
    rcases le_or_gt 0 um with hu | hu
    · have h1 : um * t ≤ um * T := mul_le_mul_of_nonneg_left ht_le hu
      have h2 : um * T ≤ max (-c₁ * T) (um * T) := le_max_right _ _
      linarith
    · have h1 : um * t < 0 := mul_neg_of_neg_of_pos hu ht_pos
      linarith
  have hl_le_um : l * t ≤ um * t := by
    have hl_um : l ≤ um := by dsimp [l, um]; linarith [Real.sqrt_nonneg (g * V₁ 0)]
    exact mul_le_mul_of_nonneg_right hl_um ht_pos.le
  have hnegL : damWaveProfile g Vₗ V₀ V₁ (-L) t = Vₗ := by
    rw [damWaveProfile_def]
    simp only [ht_not, ↓reduceIte, neg_lt_zero.mpr hL, c₁, hc₁_lt_negL]
  have hposL : damWaveProfile g Vₗ V₀ V₁ L t = ![0, 0] := by
    rw [damWaveProfile_def, rarefactionVacuumProfile_def]
    simp only [ht_not, ↓reduceIte, not_lt_of_gt hL, not_lt_of_gt hum_lt_L,
      not_lt_of_gt (hl_le_um.trans_lt hum_lt_L), l, um]
  refine ⟨hnegL, hposL, fun x hx ↦ ?_⟩
  rcases lt_or_ge x 0 with hx0 | hx0
  · left
    have hx_negL : x < -L := by
      have h1 : |x| = -x := abs_of_neg hx0
      linarith
    have hx_c : x < c₁ * t := hx_negL.trans hc₁_lt_negL
    rw [hnegL, damWaveProfile_def]
    simp only [ht_not, ↓reduceIte, hx0, c₁, hx_c]
  · right
    have hx_posL : L < x := by
      have h1 : |x| = x := abs_of_nonneg hx0
      linarith
    have hx_not : ¬ x < 0 := not_lt_of_ge hx0
    have hx_um : ¬ x < um * t := not_lt_of_gt (hum_lt_L.trans hx_posL)
    have hx_l : ¬ x < l * t := not_lt_of_gt ((hl_le_um.trans_lt hum_lt_L).trans hx_posL)
    rw [hposL, damWaveProfile_def, rarefactionVacuumProfile_def]
    simp only [ht_not, ↓reduceIte, hx_not, hx_um, hx_l, l, um]

/-- Predicates characterizing weak Riemann solutions of the dam-break problem built from an
admissible dam-break connection `(V₀, V₁)`. -/
def IsDamRiemannSolution (g b₀ b₁ : ℝ) (Vₗ : Fin 2 → ℝ)
    (W : ℝ → ℝ → Fin 2 → ℝ) : Prop :=
  ∃ V₀ V₁ : Fin 2 → ℝ, IsDamConnection g b₀ b₁ Vₗ V₀ V₁ ∧ W = damWaveProfile g Vₗ V₀ V₁

theorem isDamRiemannSolution_iff (g b₀ b₁ : ℝ) (Vₗ : Fin 2 → ℝ) (W : ℝ → ℝ → Fin 2 → ℝ) :
    IsDamRiemannSolution g b₀ b₁ Vₗ W ↔
      ∃ V₀ V₁ : Fin 2 → ℝ, IsDamConnection g b₀ b₁ Vₗ V₀ V₁ ∧ W = damWaveProfile g Vₗ V₀ V₁ :=
  Iff.rfl

private lemma damWaveProfile_eq_of_eq_lt {g : ℝ} {Vₗ V₀ V₁ V₀' V₁' : Fin 2 → ℝ}
    {τ : ℝ} (hτ : 0 < τ)
    (hagree : ∀ t < τ, ∀ x, damWaveProfile g Vₗ V₀ V₁ x t = damWaveProfile g Vₗ V₀' V₁' x t) :
    damWaveProfile g Vₗ V₀ V₁ = damWaveProfile g Vₗ V₀' V₁' := by
  ext x t i
  by_cases ht : t ≤ 0
  · simp [ht]
  · push Not at ht
    have hhalf_pos : 0 < τ / 2 := half_pos hτ
    have hhalf_lt : τ / 2 < τ := half_lt_self hτ
    have h1 := damWaveProfile_scale (g := g) Vₗ V₀ V₁ ht hhalf_pos (x := x)
    have h2 := damWaveProfile_scale (g := g) Vₗ V₀' V₁' ht hhalf_pos (x := x)
    have h3 := hagree (τ / 2) hhalf_lt (x * (τ / 2 / t))
    rw [h1, h2, h3]

private lemma damWaveProfile_intervalTotalEnergy_step {g b_lo b_hi : ℝ} {Vₗ V₀ V₁ : Fin 2 → ℝ}
    {L t : ℝ} (hg : 0 < g) (hh₁ : 0 ≤ V₁ 0)
    (hlam : 0 ≤ V₁ 1 - Real.sqrt (g * V₁ 0))
    (hc_nonpos : oneShockSpeed g (Vₗ 0) (Vₗ 1) (V₀ 0) ≤ 0)
    (ht : 0 < t)
    (hL_neg : -L ≤ oneShockSpeed g (Vₗ 0) (Vₗ 1) (V₀ 0) * t)
    (hL_pos : (V₁ 1 + 2 * Real.sqrt (g * V₁ 0)) * t ≤ L) :
    intervalTotalEnergy g (bedStep b_lo b_hi) (damWaveProfile g Vₗ V₀ V₁) L t =
      L * swEnergy g b_lo Vₗ +
        t * (-oneShockSpeed g (Vₗ 0) (Vₗ 1) (V₀ 0) * (swEnergy g b_lo V₀ - swEnergy g b_lo Vₗ) +
          (swEnergyFlux g b_hi V₁ + (1 - g) * b_hi * V₁ 0 * V₁ 1)) := by
  set c₁ := oneShockSpeed g (Vₗ 0) (Vₗ 1) (V₀ 0)
  have ht_not : ¬ t ≤ 0 := not_le_of_gt ht
  have hc_t_le : c₁ * t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc_nonpos ht.le
  have hL_nonneg : 0 ≤ L := by linarith
  have hleft_ae : ∀ᵐ x ∂ volume, x ∈ uIoc (-L) 0 →
      swEnergy g (bedStep b_lo b_hi x) (damWaveProfile g Vₗ V₀ V₁ x t) =
        if x < c₁ * t then swEnergy g b_lo Vₗ else swEnergy g b_lo V₀ := by
    rw [uIoc_of_le (by linarith)]
    filter_upwards [ae_ne_real 0] with x hx_ne hx_mem
    have hx_neg : x < 0 := lt_of_le_of_ne hx_mem.2 hx_ne
    simp only [damWaveProfile_def, ht_not, ↓reduceIte, hx_neg, bedStep_of_lt]
    by_cases hxc : x < c₁ * t
    · have hxc' : x < oneShockSpeed g (Vₗ 0) (Vₗ 1) (V₀ 0) * t := hxc
      simp [hxc, hxc']
    · have hxc' : ¬ x < oneShockSpeed g (Vₗ 0) (Vₗ 1) (V₀ 0) * t := hxc
      simp [hxc, hxc']
  have hright_ae : ∀ᵐ x ∂ volume, x ∈ uIoc 0 L →
      swEnergy g (bedStep b_lo b_hi x) (damWaveProfile g Vₗ V₀ V₁ x t) =
        swEnergy g b_hi (rarefactionVacuumProfile g (V₁ 0) (V₁ 1) x t) := by
    rw [uIoc_of_le hL_nonneg]
    filter_upwards with x hx_mem
    have hx_not : ¬ x < 0 := not_lt_of_gt hx_mem.1
    simp [damWaveProfile_def, ht_not, hx_not]
  have hi_left_rhs : IntervalIntegrable
      (fun x ↦ if x < c₁ * t then swEnergy g b_lo Vₗ else swEnergy g b_lo V₀)
      volume (-L) 0 := by
    have ha : IntervalIntegrable
        (fun x ↦ if x < c₁ * t then swEnergy g b_lo Vₗ else swEnergy g b_lo V₀)
        volume (-L) (c₁ * t) := by
      refine (intervalIntegrable_const (c := swEnergy g b_lo Vₗ)).congr_ae ?_
      rw [uIoc_of_le hL_neg, Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [ae_ne_real (c₁ * t)] with x hx_ne hx_mem
      have hlt : x < c₁ * t := lt_of_le_of_ne hx_mem.2 hx_ne
      simp [hlt]
    have hb : IntervalIntegrable
        (fun x ↦ if x < c₁ * t then swEnergy g b_lo Vₗ else swEnergy g b_lo V₀)
        volume (c₁ * t) 0 := by
      refine (intervalIntegrable_const (c := swEnergy g b_lo V₀)).congr_ae ?_
      rw [uIoc_of_le hc_t_le, Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
      filter_upwards with x hx_mem
      have hnot : ¬ x < c₁ * t := not_lt_of_gt hx_mem.1
      simp [hnot]
    exact ha.trans hb
  have hi_left : IntervalIntegrable
      (fun x ↦ swEnergy g (bedStep b_lo b_hi x) (damWaveProfile g Vₗ V₀ V₁ x t))
      volume (-L) 0 :=
    hi_left_rhs.congr_ae
      (((ae_restrict_iff' measurableSet_uIoc).mpr hleft_ae).mono fun _ h ↦ h.symm)
  have hi_right : IntervalIntegrable
      (fun x ↦ swEnergy g (bedStep b_lo b_hi x) (damWaveProfile g Vₗ V₀ V₁ x t))
      volume 0 L :=
    (intervalIntegrable_rarefactionVacuum (b₁ := b_hi) hlam ht hL_pos).congr_ae
      (((ae_restrict_iff' measurableSet_uIoc).mpr hright_ae).mono fun _ h ↦ h.symm)
  rw [intervalTotalEnergy_def, ← intervalIntegral.integral_add_adjacent_intervals hi_left hi_right,
    intervalIntegral.integral_congr_ae hleft_ae, intervalIntegral.integral_congr_ae hright_ae,
    integral_ite_lt (-L) (c₁ * t) 0 (swEnergy g b_lo Vₗ) (swEnergy g b_lo V₀) hL_neg hc_t_le,
    intervalTotalEnergy_rarefactionVacuum_nonneg hg hh₁ hlam ht hL_pos]
  have hV₁_pair : ![V₁ 0, V₁ 1] = V₁ := by ext i; fin_cases i <;> rfl
  rw [hV₁_pair]
  ring

private lemma damWaveProfile_intervalTotalEnergy_zero (g b_lo b_hi : ℝ)
    (Vₗ V₀ V₁ : Fin 2 → ℝ) {L : ℝ} (hL : 0 ≤ L) :
    intervalTotalEnergy g (bedStep b_lo b_hi) (damWaveProfile g Vₗ V₀ V₁) L 0 =
      L * swEnergy g b_lo Vₗ := by
  have hleft_ae : ∀ᵐ x ∂ volume, x ∈ uIoc (-L) 0 →
      swEnergy g (bedStep b_lo b_hi x) (damWaveProfile g Vₗ V₀ V₁ x 0) = swEnergy g b_lo Vₗ := by
    rw [uIoc_of_le (by linarith)]
    filter_upwards [ae_ne_real 0] with x hx_ne hx_mem
    have hx_neg : x < 0 := lt_of_le_of_ne hx_mem.2 hx_ne
    simp [damWaveProfile_of_le_zero, hx_neg]
  have hright_ae : ∀ᵐ x ∂ volume, x ∈ uIoc 0 L →
      swEnergy g (bedStep b_lo b_hi x) (damWaveProfile g Vₗ V₀ V₁ x 0) = 0 := by
    rw [uIoc_of_le hL]
    filter_upwards with x hx_mem
    have hx_not : ¬ x < 0 := not_lt_of_gt hx_mem.1
    simp [damWaveProfile_of_le_zero, hx_not, swEnergy_pair]
  have hi_left : IntervalIntegrable
      (fun x ↦ swEnergy g (bedStep b_lo b_hi x) (damWaveProfile g Vₗ V₀ V₁ x 0)) volume (-L) 0 :=
    intervalIntegrable_const.congr_ae
      (((ae_restrict_iff' measurableSet_uIoc).mpr hleft_ae).mono fun _ h ↦ h.symm)
  have hi_right : IntervalIntegrable
      (fun x ↦ swEnergy g (bedStep b_lo b_hi x) (damWaveProfile g Vₗ V₀ V₁ x 0)) volume 0 L :=
    intervalIntegrable_const.congr_ae
      (((ae_restrict_iff' measurableSet_uIoc).mpr hright_ae).mono fun _ h ↦ h.symm)
  rw [intervalTotalEnergy_def, ← intervalIntegral.integral_add_adjacent_intervals hi_left hi_right,
    intervalIntegral.integral_congr_ae hleft_ae, intervalIntegral.integral_congr_ae hright_ae,
    intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul]
  ring

private lemma hasDerivWithinAt_intervalTotalEnergy_damWaveProfile_step {g b_lo b_hi : ℝ}
    {Vₗ V₀ V₁ : Fin 2 → ℝ} {L : ℝ} (hg : 0 < g) (hh₁ : 0 ≤ V₁ 0)
    (hlam : 0 ≤ V₁ 1 - Real.sqrt (g * V₁ 0))
    (hc_nonpos : oneShockSpeed g (Vₗ 0) (Vₗ 1) (V₀ 0) ≤ 0) (hL : 0 < L) :
    HasDerivWithinAt
      (fun t ↦ intervalTotalEnergy g (bedStep b_lo b_hi) (damWaveProfile g Vₗ V₀ V₁) L t)
      (-oneShockSpeed g (Vₗ 0) (Vₗ 1) (V₀ 0) * (swEnergy g b_lo V₀ - swEnergy g b_lo Vₗ) +
        (swEnergyFlux g b_hi V₁ + (1 - g) * b_hi * V₁ 0 * V₁ 1))
      (Ici 0) 0 := by
  set c₁ := oneShockSpeed g (Vₗ 0) (Vₗ 1) (V₀ 0)
  set um := V₁ 1 + 2 * Real.sqrt (g * V₁ 0)
  set rate := -c₁ * (swEnergy g b_lo V₀ - swEnergy g b_lo Vₗ) +
    (swEnergyFlux g b_hi V₁ + (1 - g) * b_hi * V₁ 0 * V₁ 1)
  have hc_abs : 0 ≤ -c₁ := neg_nonneg.mpr hc_nonpos
  have hum_nonneg : 0 ≤ um := by
    dsimp [um]
    have hsqrt : Real.sqrt (g * V₁ 0) ≥ 0 := Real.sqrt_nonneg _
    linarith
  set M := max (-c₁) um + 1
  have hM : 0 < M := by positivity
  set δ := L / M
  have hδ : 0 < δ := div_pos hL hM
  have hev : (fun t ↦ intervalTotalEnergy g (bedStep b_lo b_hi)
      (damWaveProfile g Vₗ V₀ V₁) L t) =ᶠ[𝓝[≥] 0]
      fun t ↦ L * swEnergy g b_lo Vₗ + t * rate := by
    rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
    filter_upwards [Iio_mem_nhds hδ] with t ht_lt ht_nonneg
    rcases eq_or_lt_of_le (mem_Ici.mp ht_nonneg) with rfl | ht_pos
    · rw [damWaveProfile_intervalTotalEnergy_zero g b_lo b_hi Vₗ V₀ V₁ hL.le]
      ring
    · have hMt : M * t ≤ L := by
        have h1 : M * t ≤ M * δ := mul_le_mul_of_nonneg_left ht_lt.le hM.le
        have h2 : M * δ = L := mul_div_cancel₀ L hM.ne'
        linarith
      have hL_neg : -L ≤ c₁ * t := by
        have h1 : (-c₁) * t ≤ M * t :=
          mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (by linarith)) ht_pos.le
        linarith
      have hL_pos : um * t ≤ L := by
        have h1 : um * t ≤ M * t :=
          mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (by linarith)) ht_pos.le
        linarith
      exact damWaveProfile_intervalTotalEnergy_step hg hh₁ hlam hc_nonpos ht_pos hL_neg hL_pos
  have hlin : HasDerivWithinAt (fun t ↦ L * swEnergy g b_lo Vₗ + t * rate) rate (Ici 0) 0 :=
    (((hasDerivAt_const (0 : ℝ) (L * swEnergy g b_lo Vₗ)).fun_add
      ((hasDerivAt_id (0 : ℝ)).mul_const rate)).hasDerivWithinAt).congr_deriv (by simp)
  refine hlin.congr_of_eventuallyEq hev ?_
  rw [damWaveProfile_intervalTotalEnergy_zero g b_lo b_hi Vₗ V₀ V₁ hL.le]
  ring

/-- Forward derivative of total literal `swEnergy` on $[-L, L]$ at $t = 0$ for `damWaveProfile`. -/
theorem hasDerivWithinAt_intervalTotalEnergy_damWaveProfile_lit {g b₀ b₁ hₗ uₗ L : ℝ}
    {V₀ V₁ : Fin 2 → ℝ} (hg : 0 < g) (hh₁ : 0 ≤ V₁ 0)
    (hlam : 0 ≤ V₁ 1 - Real.sqrt (g * V₁ 0))
    (hc_nonpos : oneShockSpeed g hₗ uₗ (V₀ 0) ≤ 0)
    (hu₀_eq : V₀ 1 = oneShockVelocity g hₗ uₗ (V₀ 0)) (hL : 0 < L) :
    HasDerivWithinAt
      (fun t ↦ intervalTotalEnergy g (bedStep b₀ b₁)
        (damWaveProfile g ![hₗ, uₗ] V₀ V₁) L t)
      (leftShockEnergyProd g b₀ hₗ uₗ (V₀ 0) + swEnergyFlux g b₁ V₁ +
        (1 - g) * b₁ * V₁ 0 * V₁ 1)
      (Ici 0) 0 := by
  have h := hasDerivWithinAt_intervalTotalEnergy_damWaveProfile_step (g := g) (b_lo := b₀)
    (b_hi := b₁) (Vₗ := ![hₗ, uₗ]) (V₀ := V₀) (V₁ := V₁) hg hh₁ hlam hc_nonpos hL
  have hV₀_eq : V₀ = ![V₀ 0, oneShockVelocity g hₗ uₗ (V₀ 0)] := by
    ext i; fin_cases i <;> simp [hu₀_eq]
  have hrate : -oneShockSpeed g hₗ uₗ (V₀ 0) *
      (swEnergy g b₀ V₀ - swEnergy g b₀ ![hₗ, uₗ]) +
      (swEnergyFlux g b₁ V₁ + (1 - g) * b₁ * V₁ 0 * V₁ 1) =
      leftShockEnergyProd g b₀ hₗ uₗ (V₀ 0) + swEnergyFlux g b₁ V₁ +
        (1 - g) * b₁ * V₁ 0 * V₁ 1 := by
    rw [leftShockEnergyProd_def, hV₀_eq]
    simp only [Matrix.cons_val_zero]
    ring
  exact h.congr_deriv hrate

/-- Forward derivative of total physical energy `swPhysEnergy` on $[-L, L]$ at $t = 0$ for
`damWaveProfile`, equal to $\tilde{H}_{g b_0}(h_0) + Q_{b_1}(V_1)$. -/
theorem hasDerivWithinAt_intervalTotalEnergy_damWaveProfile_phys {g b₀ b₁ hₗ uₗ L : ℝ}
    {V₀ V₁ : Fin 2 → ℝ} (hg : 0 < g) (hh₁ : 0 ≤ V₁ 0)
    (hlam : 0 ≤ V₁ 1 - Real.sqrt (g * V₁ 0))
    (hc_nonpos : oneShockSpeed g hₗ uₗ (V₀ 0) ≤ 0)
    (hu₀_eq : V₀ 1 = oneShockVelocity g hₗ uₗ (V₀ 0)) (hL : 0 < L) :
    HasDerivWithinAt
      (fun t ↦ intervalTotalEnergy g (fun x ↦ g * bedStep b₀ b₁ x)
        (damWaveProfile g ![hₗ, uₗ] V₀ V₁) L t)
      (leftShockEnergyProd g (g * b₀) hₗ uₗ (V₀ 0) + swEnergyFlux g b₁ V₁)
      (Ici 0) 0 := by
  have hb_eq : (fun x ↦ g * bedStep b₀ b₁ x) = bedStep (g * b₀) (g * b₁) := by
    ext x; by_cases hx : x < 0 <;> simp [hx]
  rw [hb_eq]
  have h := hasDerivWithinAt_intervalTotalEnergy_damWaveProfile_step (g := g) (b_lo := g * b₀)
    (b_hi := g * b₁) (Vₗ := ![hₗ, uₗ]) (V₀ := V₀) (V₁ := V₁) hg hh₁ hlam hc_nonpos hL
  have hV₀_eq : V₀ = ![V₀ 0, oneShockVelocity g hₗ uₗ (V₀ 0)] := by
    ext i; fin_cases i <;> simp [hu₀_eq]
  have hrate : -oneShockSpeed g hₗ uₗ (V₀ 0) *
      (swEnergy g (g * b₀) V₀ - swEnergy g (g * b₀) ![hₗ, uₗ]) +
      (swEnergyFlux g (g * b₁) V₁ + (1 - g) * (g * b₁) * V₁ 0 * V₁ 1) =
      leftShockEnergyProd g (g * b₀) hₗ uₗ (V₀ 0) + swEnergyFlux g b₁ V₁ := by
    rw [leftShockEnergyProd_def, hV₀_eq]
    simp only [Matrix.cons_val_zero, swEnergyFlux_def]
    ring
  exact h.congr_deriv hrate

private lemma isDamConnection_shift {g b₀ b₁ b₀' b₁' : ℝ} (hstep : b₁ - b₀ = b₁' - b₀')
    {Vₗ V₀ V₁ : Fin 2 → ℝ} :
    IsDamConnection g b₀ b₁ Vₗ V₀ V₁ ↔ IsDamConnection g b₀' b₁' Vₗ V₀ V₁ := by
  simp only [isDamConnection_iff, isStationaryShadowWaveRH_iff, isJumpEntropyAdmissible_iff]
  refine and_congr_right fun _ ↦ and_congr ?_ (and_congr ?_ Iff.rfl)
  · constructor
    · rintro ⟨χ, hχ, hm, hmom⟩
      exact ⟨χ, hχ, hm, by rw [← hstep]; exact hmom⟩
    · rintro ⟨χ, hχ, hm, hmom⟩
      exact ⟨χ, hχ, hm, by rw [hstep]; exact hmom⟩
  · constructor <;> intro h <;> linarith

private lemma oneShock_mass_diff_identity {g hₗ uₗ h₀ : ℝ} (hg : 0 < g) (hhₗ : 0 < hₗ)
    (hh₀ : 0 < h₀) :
    -oneShockSpeed g hₗ uₗ h₀ * (h₀ - hₗ) =
      hₗ * uₗ - h₀ * oneShockVelocity g hₗ uₗ h₀ := by
  rw [oneShockSpeed_def, oneShockVelocity_def]
  have hrad_nonneg : 0 ≤ g / 2 * (1 / h₀ + 1 / hₗ) := by positivity
  have hS : Real.sqrt (g * (h₀ + hₗ) * h₀ / (2 * hₗ)) =
      Real.sqrt (g / 2 * (1 / h₀ + 1 / hₗ)) * h₀ := by
    have h1 : g * (h₀ + hₗ) * h₀ / (2 * hₗ) = g / 2 * (1 / h₀ + 1 / hₗ) * h₀ ^ 2 := by
      field_simp [hhₗ.ne', hh₀.ne']; ring
    rw [h1, Real.sqrt_mul hrad_nonneg, Real.sqrt_sq hh₀.le]
  rw [hS]
  ring

private lemma physRate_eq_shift {g b₀ b₁ hₗ uₗ : ℝ} {V₀ V₁ : Fin 2 → ℝ}
    (hg : 0 < g) (hhₗ : 0 < hₗ) (hhl₀ : hₗ ≤ V₀ 0)
    (hu₀_eq : V₀ 1 = oneShockVelocity g hₗ uₗ (V₀ 0))
    (hmass : V₁ 0 * V₁ 1 = V₀ 0 * V₀ 1) :
    leftShockEnergyProd g (g * b₀) hₗ uₗ (V₀ 0) + swEnergyFlux g b₁ V₁ =
      (leftShockEnergyProd g 0 hₗ uₗ (V₀ 0) + swEnergyFlux g (b₁ - b₀) V₁) +
        g * b₀ * (hₗ * uₗ) := by
  have hh₀ : 0 < V₀ 0 := hhₗ.trans_le hhl₀
  have hmass_s1 := oneShock_mass_diff_identity hg hhₗ hh₀ (uₗ := uₗ)
  rw [leftShockEnergyProd_def, leftShockEnergyProd_def, swEnergyFlux_def, swEnergyFlux_def]
  simp only [swEnergy_pair]
  have hdiff : -oneShockSpeed g hₗ uₗ (V₀ 0) * (g * b₀ * V₀ 0 - g * b₀ * hₗ) =
      g * b₀ * (hₗ * uₗ - V₀ 0 * oneShockVelocity g hₗ uₗ (V₀ 0)) := by
    calc -oneShockSpeed g hₗ uₗ (V₀ 0) * (g * b₀ * V₀ 0 - g * b₀ * hₗ)
        = g * b₀ * (-oneShockSpeed g hₗ uₗ (V₀ 0) * (V₀ 0 - hₗ)) := by ring
      _ = g * b₀ * (hₗ * uₗ - V₀ 0 * oneShockVelocity g hₗ uₗ (V₀ 0)) := by rw [hmass_s1]
  have hflux_diff : g * V₁ 1 * V₁ 0 * (V₁ 0 + b₁) -
      g * V₁ 1 * V₁ 0 * (V₁ 0 + (b₁ - b₀)) =
      g * b₀ * (V₀ 0 * oneShockVelocity g hₗ uₗ (V₀ 0)) := by
    rw [← hu₀_eq, ← hmass]
    ring
  linarith

private lemma damRate_shift_branch {g b₀ b₁ hₗ uₗ : ℝ} {V₀ V₁ : Fin 2 → ℝ}
    (hg : 0 < g) (hb : b₀ < b₁) (hhₗ : 0 < hₗ) (hsup : Real.sqrt (g * hₗ) ≤ uₗ)
    (hc0 : IsDamConnection g 0 (b₁ - b₀) ![hₗ, uₗ] V₀ V₁)
    (hmin0 : ∀ V₀' V₁' : Fin 2 → ℝ, IsDamConnection g 0 (b₁ - b₀) ![hₗ, uₗ] V₀' V₁' →
      leftShockEnergyProd g 0 hₗ uₗ (V₀ 0) + swEnergyFlux g (b₁ - b₀) V₁ ≤
        leftShockEnergyProd g 0 hₗ uₗ (V₀' 0) + swEnergyFlux g (b₁ - b₀) V₁') :
    IsDamConnection g b₀ b₁ ![hₗ, uₗ] V₀ V₁ ∧
      ∀ V₀' V₁' : Fin 2 → ℝ, IsDamConnection g b₀ b₁ ![hₗ, uₗ] V₀' V₁' →
        leftShockEnergyProd g (g * b₀) hₗ uₗ (V₀ 0) + swEnergyFlux g b₁ V₁ ≤
          leftShockEnergyProd g (g * b₀) hₗ uₗ (V₀' 0) + swEnergyFlux g b₁ V₁' := by
  have hc : IsDamConnection g b₀ b₁ ![hₗ, uₗ] V₀ V₁ :=
    (isDamConnection_shift (b₀' := 0) (b₁' := b₁ - b₀) (by ring)).mpr hc0
  refine ⟨hc, fun V₀' V₁' hconn' ↦ ?_⟩
  have hconn'' := (isDamConnection_shift (b₀' := 0) (b₁' := b₁ - b₀) (by ring)).mp hconn'
  have hS1 := dam_connection_supercritical_left_S1 hg hhₗ (by simpa using hsup) hb hc
  have hS1' := dam_connection_supercritical_left_S1 hg hhₗ (by simpa using hsup) hb hconn'
  obtain ⟨_, _, hmass, _⟩ := hc.2.1
  obtain ⟨_, _, hmass', _⟩ := hconn'.2.1
  have hu₀_eq : V₀ 1 = oneShockVelocity g hₗ uₗ (V₀ 0) := by simpa using hS1.1.2.2
  have hu₀_eq' : V₀' 1 = oneShockVelocity g hₗ uₗ (V₀' 0) := by simpa using hS1'.1.2.2
  have he1 := physRate_eq_shift (b₀ := b₀) (b₁ := b₁) hg hhₗ hS1.1.2.1.le hu₀_eq hmass
  have he2 := physRate_eq_shift (b₀ := b₀) (b₁ := b₁) hg hhₗ hS1'.1.2.1.le hu₀_eq' hmass'
  linarith [hmin0 V₀' V₁' hconn'']

private lemma damRate_of_optimal {g b₀ b₁ hₗ uₗ : ℝ}
    (hg : 0 < g) (hb : b₀ < b₁) (hhₗ : 0 < hₗ) (huₗ : 0 < uₗ)
    (hsup : Real.sqrt (g * hₗ) ≤ uₗ) (hb_le : b₁ - b₀ ≤ maxDepthRoot g hₗ uₗ) :
    ∃ hₘ ∈ branchOneDomain g b₀ b₁ hₗ uₗ,
      IsMinOn (fun h₀ ↦ damEnergyProd g 0 (b₁ - b₀) hₗ uₗ h₀ (branchOneDepth g hₗ uₗ h₀))
        (branchOneDomain g b₀ b₁ hₗ uₗ) hₘ ∧
      ∃ hₙ : ℝ,
        ((branchTwoDomain g b₀ b₁ hₗ uₗ).Nonempty →
          hₙ ∈ branchTwoDomain g b₀ b₁ hₗ uₗ ∧
            IsMinOn (fun h₀ ↦ damEnergyProd g 0 (b₁ - b₀) hₗ uₗ h₀ (h₀ - (b₁ - b₀)))
              (branchTwoDomain g b₀ b₁ hₗ uₗ) hₙ) ∧
        let M₁ := damEnergyProd g 0 (b₁ - b₀) hₗ uₗ hₘ (branchOneDepth g hₗ uₗ hₘ)
        let M₂ := damEnergyProd g 0 (b₁ - b₀) hₗ uₗ hₙ (hₙ - (b₁ - b₀))
        ((branchTwoDomain g b₀ b₁ hₗ uₗ).Nonempty ∧ M₂ < M₁ →
          let h₁ := hₙ - (b₁ - b₀)
          let u₀ := oneShockVelocity g hₗ uₗ hₙ
          let V₀ := ![hₙ, u₀]
          let V₁ := ![h₁, jumpRightVelocity hₙ u₀ h₁]
          IsDamConnection g b₀ b₁ ![hₗ, uₗ] V₀ V₁ ∧
            ∀ V₀' V₁' : Fin 2 → ℝ, IsDamConnection g b₀ b₁ ![hₗ, uₗ] V₀' V₁' →
              leftShockEnergyProd g (g * b₀) hₗ uₗ (V₀ 0) + swEnergyFlux g b₁ V₁ ≤
                leftShockEnergyProd g (g * b₀) hₗ uₗ (V₀' 0) + swEnergyFlux g b₁ V₁') ∧
        (¬ ((branchTwoDomain g b₀ b₁ hₗ uₗ).Nonempty ∧ M₂ < M₁) →
          let h₁ := branchOneDepth g hₗ uₗ hₘ
          let u₀ := oneShockVelocity g hₗ uₗ hₘ
          let V₀ := ![hₘ, u₀]
          let V₁ := ![h₁, jumpRightVelocity hₘ u₀ h₁]
          IsDamConnection g b₀ b₁ ![hₗ, uₗ] V₀ V₁ ∧
            ∀ V₀' V₁' : Fin 2 → ℝ, IsDamConnection g b₀ b₁ ![hₗ, uₗ] V₀' V₁' →
              leftShockEnergyProd g (g * b₀) hₗ uₗ (V₀ 0) + swEnergyFlux g b₁ V₁ ≤
                leftShockEnergyProd g (g * b₀) hₗ uₗ (V₀' 0) + swEnergyFlux g b₁ V₁') := by
  have hb' : 0 < (b₁ - b₀) - 0 := by linarith
  have hb_le' : (b₁ - b₀) - 0 ≤ maxDepthRoot g hₗ uₗ := by simpa using hb_le
  have hdom1 : branchOneDomain g 0 (b₁ - b₀) hₗ uₗ = branchOneDomain g b₀ b₁ hₗ uₗ := by
    ext x; simp [branchOneDomain_def, jumpRootResid_def]
  have hhat : criticalJumpDepth g 0 (b₁ - b₀) hₗ uₗ = criticalJumpDepth g b₀ b₁ hₗ uₗ := by
    simp [criticalJumpDepth_def, jumpRootResid_def]
  have hdom2 : branchTwoDomain g 0 (b₁ - b₀) hₗ uₗ = branchTwoDomain g b₀ b₁ hₗ uₗ := by
    ext x; simp [branchTwoDomain_def, hhat]
  obtain ⟨hₘ, hm_mem, hm_min, hₙ, hn_spec, h_br2, h_br1⟩ :=
    dam_break_optimal_connection hg hb' hhₗ huₗ hsup hb_le'
  rw [hdom1] at hm_mem hm_min
  rw [hdom2] at hn_spec h_br2 h_br1
  simp only [sub_zero] at hn_spec h_br2 h_br1
  refine ⟨hₘ, hm_mem, hm_min, hₙ, hn_spec, ?_⟩
  intro M₁ M₂
  constructor
  · intro hcond
    obtain ⟨hc2, hmin2⟩ := h_br2 hcond
    refine damRate_shift_branch hg hb hhₗ hsup hc2 fun V₀' V₁' hconn' ↦ ?_
    have hle := hmin2 V₀' V₁' hconn'
    rwa [damEnergyProd_def] at hle
  · intro hcond
    obtain ⟨hc1, hmin1⟩ := h_br1 hcond
    refine damRate_shift_branch hg hb hhₗ hsup hc1 fun V₀' V₁' hconn' ↦ ?_
    have hle := hmin1 V₀' V₁' hconn'
    rwa [damEnergyProd_def] at hle

private lemma damWave_phys_energy_admissible_of_min {g b₀ b₁ hₗ uₗ T : ℝ}
    {V₀ V₁ : Fin 2 → ℝ} (hg : 0 < g) (hb : b₀ < b₁) (hhₗ : 0 < hₗ)
    (hsup : Real.sqrt (g * hₗ) ≤ uₗ) (hconn : IsDamConnection g b₀ b₁ ![hₗ, uₗ] V₀ V₁)
    (hmin_rate : ∀ V₀' V₁' : Fin 2 → ℝ, IsDamConnection g b₀ b₁ ![hₗ, uₗ] V₀' V₁' →
      leftShockEnergyProd g (g * b₀) hₗ uₗ (V₀ 0) + swEnergyFlux g b₁ V₁ ≤
        leftShockEnergyProd g (g * b₀) hₗ uₗ (V₀' 0) + swEnergyFlux g b₁ V₁') :
    IsEnergyAdmissibleOn g (fun x ↦ g * bedStep b₀ b₁ x) T
      (IsDamRiemannSolution g b₀ b₁ ![hₗ, uₗ]) (damWaveProfile g ![hₗ, uₗ] V₀ V₁) := by
  intro L hL _
  rintro ⟨Vbar, ⟨V₀', V₁', hconn', rfl⟩, τ, ⟨hτ_ge, _⟩, hagree, dV, dVbar, hdV, hdVbar, hlt⟩
  rcases eq_or_lt_of_le hτ_ge with rfl | hτ_pos
  · have hS1 := dam_connection_supercritical_left_S1 hg hhₗ (by simpa using hsup) hb hconn
    have hS1' := dam_connection_supercritical_left_S1 hg hhₗ (by simpa using hsup) hb hconn'
    have hvac : 0 ≤ V₁ 0 ∧ 0 ≤ V₁ 1 - Real.sqrt (g * V₁ 0) := by
      rcases hconn.2.2.2 with rfl | ⟨h1, _, hlam⟩
      · simp
      · exact ⟨h1.le, by simpa [PDE.ShallowWater.swEigenvalues_zero,
          PDE.ShallowWater.waveSpeed_def] using hlam⟩
    have hvac' : 0 ≤ V₁' 0 ∧ 0 ≤ V₁' 1 - Real.sqrt (g * V₁' 0) := by
      rcases hconn'.2.2.2 with rfl | ⟨h1, _, hlam⟩
      · simp
      · exact ⟨h1.le, by simpa [PDE.ShallowWater.swEigenvalues_zero,
          PDE.ShallowWater.waveSpeed_def] using hlam⟩
    have hd_W := hasDerivWithinAt_intervalTotalEnergy_damWaveProfile_phys hg hvac.1 hvac.2
      hS1.2.1 hS1.1.2.2 hL (b₀ := b₀) (b₁ := b₁)
    have hd_bar := hasDerivWithinAt_intervalTotalEnergy_damWaveProfile_phys hg hvac'.1 hvac'.2
      hS1'.2.1 hS1'.1.2.2 hL (b₀ := b₀) (b₁ := b₁)
    have heq1 : dV = leftShockEnergyProd g (g * b₀) hₗ uₗ (V₀ 0) + swEnergyFlux g b₁ V₁ :=
      (uniqueDiffWithinAt_Ici 0).eq_deriv _ hdV hd_W
    have heq2 :
        dVbar = leftShockEnergyProd g (g * b₀) hₗ uₗ (V₀' 0) + swEnergyFlux g b₁ V₁' :=
      (uniqueDiffWithinAt_Ici 0).eq_deriv _ hdVbar hd_bar
    linarith [hmin_rate V₀' V₁' hconn']
  · have hprof : damWaveProfile g ![hₗ, uₗ] V₀ V₁ = damWaveProfile g ![hₗ, uₗ] V₀' V₁' :=
      damWaveProfile_eq_of_eq_lt hτ_pos hagree
    have hdV' : HasDerivWithinAt
        (fun t ↦ intervalTotalEnergy g (fun x ↦ g * bedStep b₀ b₁ x)
          (damWaveProfile g ![hₗ, uₗ] V₀' V₁') L t)
        dV (Ici τ) τ := by simpa [hprof] using hdV
    have heq : dV = dVbar := (uniqueDiffWithinAt_Ici τ).eq_deriv _ hdV' hdVbar
    linarith

private lemma damWave_lit_energy_admissible_of_min {b₀ b₁ hₗ uₗ T : ℝ}
    {V₀ V₁ : Fin 2 → ℝ} (hb : b₀ < b₁) (hhₗ : 0 < hₗ)
    (hsup : Real.sqrt (1 * hₗ) ≤ uₗ) (hconn : IsDamConnection 1 b₀ b₁ ![hₗ, uₗ] V₀ V₁)
    (hmin_rate : ∀ V₀' V₁' : Fin 2 → ℝ, IsDamConnection 1 b₀ b₁ ![hₗ, uₗ] V₀' V₁' →
      leftShockEnergyProd 1 b₀ hₗ uₗ (V₀ 0) + swEnergyFlux 1 b₁ V₁ ≤
        leftShockEnergyProd 1 b₀ hₗ uₗ (V₀' 0) + swEnergyFlux 1 b₁ V₁') :
    IsEnergyAdmissibleOn 1 (bedStep b₀ b₁) T
      (IsDamRiemannSolution 1 b₀ b₁ ![hₗ, uₗ]) (damWaveProfile 1 ![hₗ, uₗ] V₀ V₁) := by
  intro L hL _
  rintro ⟨Vbar, ⟨V₀', V₁', hconn', rfl⟩, τ, ⟨hτ_ge, _⟩, hagree, dV, dVbar, hdV, hdVbar, hlt⟩
  rcases eq_or_lt_of_le hτ_ge with rfl | hτ_pos
  · have hS1 := dam_connection_supercritical_left_S1 one_pos hhₗ (by simpa using hsup) hb hconn
    have hS1' := dam_connection_supercritical_left_S1 one_pos hhₗ (by simpa using hsup) hb hconn'
    have hvac : 0 ≤ V₁ 0 ∧ 0 ≤ V₁ 1 - Real.sqrt (1 * V₁ 0) := by
      rcases hconn.2.2.2 with rfl | ⟨h1, _, hlam⟩
      · simp
      · exact ⟨h1.le, by simpa [PDE.ShallowWater.swEigenvalues_zero,
          PDE.ShallowWater.waveSpeed_def] using hlam⟩
    have hvac' : 0 ≤ V₁' 0 ∧ 0 ≤ V₁' 1 - Real.sqrt (1 * V₁' 0) := by
      rcases hconn'.2.2.2 with rfl | ⟨h1, _, hlam⟩
      · simp
      · exact ⟨h1.le, by simpa [PDE.ShallowWater.swEigenvalues_zero,
          PDE.ShallowWater.waveSpeed_def] using hlam⟩
    have hd_W := hasDerivWithinAt_intervalTotalEnergy_damWaveProfile_lit one_pos hvac.1 hvac.2
      hS1.2.1 hS1.1.2.2 hL (b₀ := b₀) (b₁ := b₁)
    have hd_bar := hasDerivWithinAt_intervalTotalEnergy_damWaveProfile_lit one_pos hvac'.1 hvac'.2
      hS1'.2.1 hS1'.1.2.2 hL (b₀ := b₀) (b₁ := b₁)
    have hlu0 : ![hₗ, uₗ] 0 = hₗ := rfl
    have hlu1 : ![hₗ, uₗ] 1 = uₗ := rfl
    have heq1 : dV = leftShockEnergyProd 1 b₀ hₗ uₗ (V₀ 0) + swEnergyFlux 1 b₁ V₁ := by
      have hu := (uniqueDiffWithinAt_Ici 0).eq_deriv _ hdV hd_W
      rw [hlu0, hlu1] at hu
      simp only [sub_self, zero_mul, add_zero] at hu
      exact hu
    have heq2 : dVbar = leftShockEnergyProd 1 b₀ hₗ uₗ (V₀' 0) + swEnergyFlux 1 b₁ V₁' := by
      have hu := (uniqueDiffWithinAt_Ici 0).eq_deriv _ hdVbar hd_bar
      rw [hlu0, hlu1] at hu
      simp only [sub_self, zero_mul, add_zero] at hu
      exact hu
    linarith [hmin_rate V₀' V₁' hconn']
  · have hprof : damWaveProfile 1 ![hₗ, uₗ] V₀ V₁ = damWaveProfile 1 ![hₗ, uₗ] V₀' V₁' :=
      damWaveProfile_eq_of_eq_lt hτ_pos hagree
    have hdV' : HasDerivWithinAt
        (fun t ↦ intervalTotalEnergy 1 (bedStep b₀ b₁)
          (damWaveProfile 1 ![hₗ, uₗ] V₀' V₁') L t)
        dV (Ici τ) τ := by simpa [hprof] using hdV
    have heq : dV = dVbar := (uniqueDiffWithinAt_Ici τ).eq_deriv _ hdV' hdVbar
    linarith

/-- Full physical Dafermos energy admissibility (`IsEnergyAdmissibleOn`) for the optimal dam-break
wave profile over $[0, T]$ under supercritical inflow $\sqrt{g h_l} \le u_l$ and
$b_1 - b_0 \le \underline{h}$, using `swPhysEnergy g b V = swEnergy g (g * b) V`. -/
theorem dam_break_optimal_phys_energy_admissible {g b₀ b₁ hₗ uₗ T : ℝ}
    (hg : 0 < g) (hb : b₀ < b₁) (hhₗ : 0 < hₗ) (huₗ : 0 < uₗ)
    (hsup : Real.sqrt (g * hₗ) ≤ uₗ) (hb_le : b₁ - b₀ ≤ maxDepthRoot g hₗ uₗ) :
    ∃ hₘ ∈ branchOneDomain g b₀ b₁ hₗ uₗ,
      IsMinOn (fun h₀ ↦ damEnergyProd g 0 (b₁ - b₀) hₗ uₗ h₀ (branchOneDepth g hₗ uₗ h₀))
        (branchOneDomain g b₀ b₁ hₗ uₗ) hₘ ∧
      ∃ hₙ : ℝ,
        ((branchTwoDomain g b₀ b₁ hₗ uₗ).Nonempty →
          hₙ ∈ branchTwoDomain g b₀ b₁ hₗ uₗ ∧
            IsMinOn (fun h₀ ↦ damEnergyProd g 0 (b₁ - b₀) hₗ uₗ h₀ (h₀ - (b₁ - b₀)))
              (branchTwoDomain g b₀ b₁ hₗ uₗ) hₙ) ∧
        let M₁ := damEnergyProd g 0 (b₁ - b₀) hₗ uₗ hₘ (branchOneDepth g hₗ uₗ hₘ)
        let M₂ := damEnergyProd g 0 (b₁ - b₀) hₗ uₗ hₙ (hₙ - (b₁ - b₀))
        ((branchTwoDomain g b₀ b₁ hₗ uₗ).Nonempty ∧ M₂ < M₁ →
          let h₁ := hₙ - (b₁ - b₀)
          let u₀ := oneShockVelocity g hₗ uₗ hₙ
          let V₀ := ![hₙ, u₀]
          let V₁ := ![h₁, jumpRightVelocity hₙ u₀ h₁]
          let W := damWaveProfile g ![hₗ, uₗ] V₀ V₁
          IsDamConnection g b₀ b₁ ![hₗ, uₗ] V₀ V₁ ∧
            IsDamRiemannSolution g b₀ b₁ ![hₗ, uₗ] W ∧
            IsEnergyAdmissibleOn g (fun x ↦ g * bedStep b₀ b₁ x) T
              (IsDamRiemannSolution g b₀ b₁ ![hₗ, uₗ]) W) ∧
        (¬ ((branchTwoDomain g b₀ b₁ hₗ uₗ).Nonempty ∧ M₂ < M₁) →
          let h₁ := branchOneDepth g hₗ uₗ hₘ
          let u₀ := oneShockVelocity g hₗ uₗ hₘ
          let V₀ := ![hₘ, u₀]
          let V₁ := ![h₁, jumpRightVelocity hₘ u₀ h₁]
          let W := damWaveProfile g ![hₗ, uₗ] V₀ V₁
          IsDamConnection g b₀ b₁ ![hₗ, uₗ] V₀ V₁ ∧
            IsDamRiemannSolution g b₀ b₁ ![hₗ, uₗ] W ∧
            IsEnergyAdmissibleOn g (fun x ↦ g * bedStep b₀ b₁ x) T
              (IsDamRiemannSolution g b₀ b₁ ![hₗ, uₗ]) W) := by
  obtain ⟨hₘ, hm_mem, hm_min, hₙ, hn_spec, h_br2, h_br1⟩ :=
    damRate_of_optimal hg hb hhₗ huₗ hsup hb_le
  refine ⟨hₘ, hm_mem, hm_min, hₙ, hn_spec, ?_, ?_⟩
  · intro hcond
    obtain ⟨hconn, hmin_rate⟩ := h_br2 hcond
    exact ⟨hconn, ⟨_, _, hconn, rfl⟩,
      damWave_phys_energy_admissible_of_min hg hb hhₗ hsup hconn hmin_rate⟩
  · intro hcond
    obtain ⟨hconn, hmin_rate⟩ := h_br1 hcond
    exact ⟨hconn, ⟨_, _, hconn, rfl⟩,
      damWave_phys_energy_admissible_of_min hg hb hhₗ hsup hconn hmin_rate⟩

/-- Literal Dafermos energy admissibility (`IsEnergyAdmissibleOn 1 (bedStep b₀ b₁) T`) when
$g = 1$ (since $b h = g b h$). -/
theorem dam_break_optimal_energy_admissible_of_g_eq_one {b₀ b₁ hₗ uₗ T : ℝ}
    (hb : b₀ < b₁) (hhₗ : 0 < hₗ) (huₗ : 0 < uₗ)
    (hsup : Real.sqrt (1 * hₗ) ≤ uₗ) (hb_le : b₁ - b₀ ≤ maxDepthRoot 1 hₗ uₗ) :
    ∃ hₘ ∈ branchOneDomain 1 b₀ b₁ hₗ uₗ,
      IsMinOn (fun h₀ ↦ damEnergyProd 1 b₀ b₁ hₗ uₗ h₀ (branchOneDepth 1 hₗ uₗ h₀))
        (branchOneDomain 1 b₀ b₁ hₗ uₗ) hₘ ∧
      ∃ hₙ : ℝ,
        ((branchTwoDomain 1 b₀ b₁ hₗ uₗ).Nonempty →
          hₙ ∈ branchTwoDomain 1 b₀ b₁ hₗ uₗ ∧
            IsMinOn (fun h₀ ↦ damEnergyProd 1 b₀ b₁ hₗ uₗ h₀ (h₀ - (b₁ - b₀)))
              (branchTwoDomain 1 b₀ b₁ hₗ uₗ) hₙ) ∧
        let M₁ := damEnergyProd 1 b₀ b₁ hₗ uₗ hₘ (branchOneDepth 1 hₗ uₗ hₘ)
        let M₂ := damEnergyProd 1 b₀ b₁ hₗ uₗ hₙ (hₙ - (b₁ - b₀))
        ((branchTwoDomain 1 b₀ b₁ hₗ uₗ).Nonempty ∧ M₂ < M₁ →
          let h₁ := hₙ - (b₁ - b₀)
          let u₀ := oneShockVelocity 1 hₗ uₗ hₙ
          let V₀ := ![hₙ, u₀]
          let V₁ := ![h₁, jumpRightVelocity hₙ u₀ h₁]
          let W := damWaveProfile 1 ![hₗ, uₗ] V₀ V₁
          IsDamConnection 1 b₀ b₁ ![hₗ, uₗ] V₀ V₁ ∧
            IsDamRiemannSolution 1 b₀ b₁ ![hₗ, uₗ] W ∧
            IsEnergyAdmissibleOn 1 (bedStep b₀ b₁) T
              (IsDamRiemannSolution 1 b₀ b₁ ![hₗ, uₗ]) W) ∧
        (¬ ((branchTwoDomain 1 b₀ b₁ hₗ uₗ).Nonempty ∧ M₂ < M₁) →
          let h₁ := branchOneDepth 1 hₗ uₗ hₘ
          let u₀ := oneShockVelocity 1 hₗ uₗ hₘ
          let V₀ := ![hₘ, u₀]
          let V₁ := ![h₁, jumpRightVelocity hₘ u₀ h₁]
          let W := damWaveProfile 1 ![hₗ, uₗ] V₀ V₁
          IsDamConnection 1 b₀ b₁ ![hₗ, uₗ] V₀ V₁ ∧
            IsDamRiemannSolution 1 b₀ b₁ ![hₗ, uₗ] W ∧
            IsEnergyAdmissibleOn 1 (bedStep b₀ b₁) T
              (IsDamRiemannSolution 1 b₀ b₁ ![hₗ, uₗ]) W) := by
  obtain ⟨hₘ, hm_mem, hm_min, hₙ, hn_spec, h_br2, h_br1⟩ :=
    dam_break_optimal_connection (g := 1) (b₀ := b₀) (b₁ := b₁)
      one_pos (sub_pos.mpr hb) hhₗ huₗ hsup hb_le
  refine ⟨hₘ, hm_mem, hm_min, hₙ, hn_spec, ?_, ?_⟩
  · intro hcond
    obtain ⟨hc2, hmin2⟩ := h_br2 hcond
    have hmin2' : ∀ V₀' V₁' : Fin 2 → ℝ, IsDamConnection 1 b₀ b₁ ![hₗ, uₗ] V₀' V₁' →
        leftShockEnergyProd 1 b₀ hₗ uₗ (![hₙ, oneShockVelocity 1 hₗ uₗ hₙ] 0) +
          swEnergyFlux 1 b₁
            ![hₙ - (b₁ - b₀), jumpRightVelocity hₙ (oneShockVelocity 1 hₗ uₗ hₙ) (hₙ - (b₁ - b₀))] ≤
          leftShockEnergyProd 1 b₀ hₗ uₗ (V₀' 0) + swEnergyFlux 1 b₁ V₁' := by
      intro V₀' V₁' hconn'
      simpa [damEnergyProd_def] using hmin2 V₀' V₁' hconn'
    exact ⟨hc2, ⟨_, _, hc2, rfl⟩,
      damWave_lit_energy_admissible_of_min hb hhₗ hsup hc2 hmin2'⟩
  · intro hcond
    obtain ⟨hc1, hmin1⟩ := h_br1 hcond
    have hmin1' : ∀ V₀' V₁' : Fin 2 → ℝ, IsDamConnection 1 b₀ b₁ ![hₗ, uₗ] V₀' V₁' →
        leftShockEnergyProd 1 b₀ hₗ uₗ (![hₘ, oneShockVelocity 1 hₗ uₗ hₘ] 0) +
          swEnergyFlux 1 b₁
            ![branchOneDepth 1 hₗ uₗ hₘ,
              jumpRightVelocity hₘ (oneShockVelocity 1 hₗ uₗ hₘ) (branchOneDepth 1 hₗ uₗ hₘ)] ≤
          leftShockEnergyProd 1 b₀ hₗ uₗ (V₀' 0) + swEnergyFlux 1 b₁ V₁' := by
      intro V₀' V₁' hconn'
      simpa [damEnergyProd_def] using hmin1 V₀' V₁' hconn'
    exact ⟨hc1, ⟨_, _, hc1, rfl⟩,
      damWave_lit_energy_admissible_of_min hb hhₗ hsup hc1 hmin1'⟩

/-- Static boundary case $[b] = \underline{h}$: under supercritical inflow $\sqrt{g h_l} \le u_l$,
the static profile $V_0 = (\underline{h}, 0)$, $V_1 = (0, 0)$ is the unique `IsDamRiemannSolution`
and satisfies literal `IsEnergyAdmissibleOn g (bedStep b₀ b₁) T` for every $g > 0$. -/
theorem dam_break_optimal_energy_admissible_of_eq {g b₀ b₁ hₗ uₗ T : ℝ}
    (hg : 0 < g) (hhₗ : 0 < hₗ) (huₗ : 0 < uₗ) (hsup : Real.sqrt (g * hₗ) ≤ uₗ)
    (hb_eq : b₁ - b₀ = maxDepthRoot g hₗ uₗ) :
    let h₀ := maxDepthRoot g hₗ uₗ
    let W := damWaveProfile g ![hₗ, uₗ] ![h₀, 0] ![0, 0]
    IsDamConnection g b₀ b₁ ![hₗ, uₗ] ![h₀, 0] ![0, 0] ∧
      IsDamRiemannSolution g b₀ b₁ ![hₗ, uₗ] W ∧
      (∀ Vbar, IsDamRiemannSolution g b₀ b₁ ![hₗ, uₗ] Vbar → Vbar = W) ∧
      IsEnergyAdmissibleOn g (bedStep b₀ b₁) T
        (IsDamRiemannSolution g b₀ b₁ ![hₗ, uₗ]) W := by
  intro h₀ W
  have hb_pos : 0 < b₁ - b₀ := by
    rw [hb_eq]
    exact hhₗ.trans (maxDepthRoot_gt_left hg hhₗ huₗ)
  have hb_lt : b₀ < b₁ := sub_pos.mp hb_pos
  have hmem : h₀ ∈ branchOneDomain g b₀ b₁ hₗ uₗ := by
    refine ⟨⟨(leftCriticalDepth_lt_maxDepthRoot hg hhₗ huₗ).le, le_rfl⟩, ?_⟩
    rw [jumpRootResid_maxDepthRoot hg hhₗ huₗ]
    linarith
  have hconn_raw := damConnection_of_branchOne hg hb_pos hhₗ huₗ hmem
  have hu₀_zero : oneShockVelocity g hₗ uₗ h₀ = 0 :=
    oneShockVelocity_maxDepthRoot hg hhₗ huₗ
  have hh₁_zero : branchOneDepth g hₗ uₗ h₀ = 0 :=
    branchOneDepth_maxDepthRoot hg hhₗ huₗ
  have hV₀_eq : ![h₀, oneShockVelocity g hₗ uₗ h₀] = ![h₀, 0] := by
    ext i; fin_cases i <;> simp [hu₀_zero]
  have hV₁_eq : ![branchOneDepth g hₗ uₗ h₀,
      jumpRightVelocity h₀ (oneShockVelocity g hₗ uₗ h₀) (branchOneDepth g hₗ uₗ h₀)] =
      ![0, 0] := by
    ext i; fin_cases i <;> simp [hh₁_zero]
  have hconn : IsDamConnection g b₀ b₁ ![hₗ, uₗ] ![h₀, 0] ![0, 0] := by
    simpa only [hV₀_eq, hV₁_eq] using hconn_raw
  have huniq : ∀ Vbar, IsDamRiemannSolution g b₀ b₁ ![hₗ, uₗ] Vbar → Vbar = W := by
    rintro Vbar ⟨V₀', V₁', hconn', rfl⟩
    have hS1' := dam_connection_supercritical_left_S1 hg hhₗ (by simpa using hsup) hb_lt hconn'
    have hhl_0 : hₗ ≤ V₀' 0 := (hS1'.1.2.1).le
    have hu₀_nonneg : 0 ≤ oneShockVelocity g hₗ uₗ (V₀' 0) := by
      simpa [hS1'.1.2.2] using hS1'.2.2.1
    have hle_root : V₀' 0 ≤ h₀ :=
      ((maxDepthPoly_le_zero_iff hg hhₗ huₗ).2.2 (V₀' 0) hhl_0).mp
        ((zero_le_oneShockVelocity_iff hg hhₗ huₗ hhl_0).mp hu₀_nonneg)
    have hV₁_nonneg : 0 ≤ V₁' 0 := by
      rcases hconn'.2.2.2 with rfl | ⟨h1, _, _⟩
      · simp
      · exact h1.le
    have hadm : V₁' 0 + b₁ ≤ V₀' 0 + b₀ := by
      simpa [isJumpEntropyAdmissible_iff] using hconn'.2.2.1
    have hV₀_eq' : V₀' 0 = h₀ := by linarith
    have hV₁_zero' : V₁' 0 = 0 := by linarith
    have hV₀_vec : V₀' = ![h₀, 0] := by
      ext i; fin_cases i
      · exact hV₀_eq'
      · have heq := hS1'.1.2.2
        simp [heq, hV₀_eq', hu₀_zero]
    have hV₁_vec : V₁' = ![0, 0] := by
      rcases hconn'.2.2.2 with rfl | ⟨h1, _, _⟩
      · rfl
      · linarith
    rw [hV₀_vec, hV₁_vec]
  refine ⟨hconn, ⟨_, _, hconn, rfl⟩, huniq, ?_⟩
  intro L _ _
  rintro ⟨Vbar, hsol', τ, _, _, dV, dVbar, hdV, hdVbar, hlt⟩
  obtain rfl := huniq Vbar hsol'
  have heq : dV = dVbar := (uniqueDiffWithinAt_Ici τ).eq_deriv _ hdV hdVbar
  linarith

end DamWaveAdmissibility

end Papers.arxiv_2502_08329
