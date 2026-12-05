module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tommaso Tenna, "Relaxation Schemes for
   Flows in Networks: Application to Shallow Water and Blood Flow Equations", arXiv:2512.02989
   (v1), https://arxiv.org/abs/2512.02989. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2512_02989.DiscreteKinetic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuous Network Coupling and Entropy Dissipation (`arXiv:2512.02989v1`, Section 3)

Formalization of Section 3 (`\label{flows_canal_network}`, `main_Tenna.tex:255-381`) of
Tommaso Tenna (2025), *Relaxation Schemes for Flows in Networks: Application to Shallow Water
and Blood Flow Equations* (`arXiv:2512.02989v1`), establishing continuous junction and external
no-flux boundary conditions together with continuous PDE and 2-canal network entropy dissipation
for both the 1D Saint-Venant shallow water equations (flat-bottom and topographic) and the 1D
arterial blood flow conservation laws.

## Main declarations

* `IsMassConservedJunction`, `IsSWPressureContinuous`, `IsSWEnergyContinuous`,
  `IsBFPressureContinuous`, `IsNoFluxBoundaryAt`: node mass conservation, pressure/Bernoulli
  head continuity, and external no-flux boundary conditions on canal and arterial networks.
* `swEntropy` (`swEntropy_def`), `swEntropyFlux` (`swEntropyFlux_def`),
  `swEntropy_reflectiveGhost`, `swEntropyFlux_reflectiveGhost`, `convexOn_swEntropy`:
  shallow water mechanical energy-flux entropy pair, symmetry across reflective boundaries, and
  convexity on `{u : Fin 2 → ℝ | 0 < u 0}`.
* `swEntropy_hasFDerivAt`, `swEntropyFlux_hasFDerivAt`, `swEntropy_pde_balance`,
  `swEntropyFlux_sub_eq_zero_of_junction`, `swEntropyFlux_weighted_eq_of_energy_continuous`,
  `swEntropy_twoCanal_boundary_balance`, `swEntropy_twoCanal_dissipation`:
  smooth shallow water entropy conservation, junction flux cancellation, and 2-canal network
  entropy dissipation.
* `swTopoEntropy`, `swTopoEntropyFlux`, `swTopoEntropy_pde_balance`,
  `swTopoEntropy_twoCanal_dissipation`: topographic shallow water entropy pair and 2-canal
  network dissipation under continuous bottom elevation at the junction.
* `bfKappa`, `bfEntropy`, `bfEntropyFlux`, `bfViscousProduction`, `convexOn_bfEntropy`,
  `bfEntropy_pde_balance`, `bfEntropy_twoArtery_dissipation`: arterial blood flow entropy pair,
  convexity on `{u : Fin 2 → ℝ | 0 < u 0}`, inviscid/viscous smooth PDE entropy balance, and
  2-artery network entropy dissipation.

## Source correspondence

Formalizes Section 3 (`main_Tenna.tex:255-381`):
* `\label{junction_mass_cons_shallow}`, `\label{boundary_outgoing}`:
  `IsMassConservedJunction`, `IsSWPressureContinuous`, `IsSWEnergyContinuous`,
  `IsBFPressureContinuous`, `IsNoFluxBoundaryAt`.
* `\label{entropy_pair}`, `\label{entropy_inequality_junction_shallow}`
  (`main_Tenna.tex:318-360`):
  `swEntropy`, `swEntropyFlux`, `convexOn_swEntropy`, `swEntropy_pde_balance`,
  `swEntropy_singleCanal_dissipation`, `swEntropy_twoCanal_dissipation`, `swTopoEntropy`,
  `swTopoEntropyFlux`, `swTopoEntropy_pde_balance`, `swTopoEntropy_twoCanal_dissipation`.
* Arterial blood flow entropy dissipation (`main_Tenna.tex:361-381`):
  `bfKappa`, `bfEntropy`, `bfEntropyFlux`, `bfViscousProduction`, `convexOn_bfEntropy`,
  `bfEntropy_pde_balance`, `bfEntropy_twoArtery_dissipation`.

## Formalization notes

* In `main_Tenna.tex:335`, the 2-canal boundary-flux integral writes
  `-∫ [G(U_ℓ(s, L_ℓ)) - G(U_r(s, L_r))] ds - ∫ [G(U_ℓ(s, 0)) - G(U_r(s, 0))] ds`, giving the
  wrong signs to `G(U_r(s, L_r))` and `G(U_ℓ(s, 0))` (`counterexample_twoCanal_boundary_sign`;
  repaired in `swEntropy_twoCanal_boundary_balance`, while
  `\label{entropy_inequality_junction_shallow}` remains valid under no-flux boundaries).
* In `main_Tenna.tex:368-370`, `G(U)` includes a spurious `-a₀^γ κ v` term from the reference
  integration constant in `π(a)` (`counterexample_bfEntropyFlux_spurious_term`) and omits `ρ`
  in `κ = β / (3 ρ √a₀)`; removing `-a₀^γ κ v` yields exact inviscid conservation in
  `bfEntropy_pde_balance`.
* In `main_Tenna.tex:378`, the viscous entropy inequality writes `∂_t η(U) + ∂_x G(U) ≤ σ(U) v`
  instead of `∂_t η(U) + ∂_x G(U) ≤ -σ(U)` (`counterexample_bfViscous_cubic_rhs`; repaired in
  `bfEntropy_pde_balance`).
-/

public section

noncomputable section

namespace Papers.arxiv_2512_02989

open Matrix MeasureTheory Set

/-! ### 1. Canal Network Junction and External Boundary Conditions -/

section NetworkCoupling

/-- Weighted mass-flux conservation at a junction connecting `n` incoming canals with cross
sections `αIn` and `m` outgoing canals with cross sections `αOut`:
`∑ i, αIn i * uIn i 1 = ∑ j, αOut j * uOut j 1`. -/
def IsMassConservedJunction {n m : ℕ} (αIn : Fin n → ℝ) (αOut : Fin m → ℝ)
    (uIn : Fin n → Fin 2 → ℝ) (uOut : Fin m → Fin 2 → ℝ) : Prop :=
  (∑ i, αIn i * uIn i 1) = ∑ j, αOut j * uOut j 1

@[simp, grind =]
theorem isMassConservedJunction_iff {n m : ℕ} (αIn : Fin n → ℝ) (αOut : Fin m → ℝ)
    (uIn : Fin n → Fin 2 → ℝ) (uOut : Fin m → Fin 2 → ℝ) :
    IsMassConservedJunction αIn αOut uIn uOut ↔
      (∑ i, αIn i * uIn i 1) = ∑ j, αOut j * uOut j 1 := by rfl

/-- Unweighted junction mass conservation (`α = 1`), covering equal-width canals and arterial
blood flow junctions (`∑ i, (a v)_i = ∑ j, (a v)_j`). -/
theorem isMassConservedJunction_ones_iff {n m : ℕ}
    (uIn : Fin n → Fin 2 → ℝ) (uOut : Fin m → Fin 2 → ℝ) :
    IsMassConservedJunction (fun _ ↦ 1) (fun _ ↦ 1) uIn uOut ↔
      (∑ i, uIn i 1) = ∑ j, uOut j 1 := by
  simp [isMassConservedJunction_iff]

/-- Specialization of `IsMassConservedJunction` to a 2-canal junction (`n = m = 1`). -/
theorem isMassConservedJunction_twoCanal_iff (αL αR : ℝ) (uL uR : Fin 2 → ℝ) :
    IsMassConservedJunction ![αL] ![αR] ![uL] ![uR] ↔ αL * uL 1 = αR * uR 1 := by
  simp [isMassConservedJunction_iff]

/-- Hydrostatic flow-pressure continuity `(1 / 2) g h₁² = (1 / 2) g h₂²` at a shallow water
junction node. -/
def IsSWPressureContinuous (g : ℝ) (u₁ u₂ : Fin 2 → ℝ) : Prop :=
  (1 / 2 : ℝ) * g * u₁ 0 ^ 2 = (1 / 2 : ℝ) * g * u₂ 0 ^ 2

@[simp, grind =]
theorem isSWPressureContinuous_iff (g : ℝ) (u₁ u₂ : Fin 2 → ℝ) :
    IsSWPressureContinuous g u₁ u₂ ↔
      (1 / 2 : ℝ) * g * u₁ 0 ^ 2 = (1 / 2 : ℝ) * g * u₂ 0 ^ 2 := by rfl

/-- For `g ≠ 0` and nonnegative water heights, shallow water pressure continuity is equivalent
to water-height equality `u₁ 0 = u₂ 0`. -/
theorem isSWPressureContinuous_iff_height_eq {g : ℝ} (hg : g ≠ 0) {u₁ u₂ : Fin 2 → ℝ}
    (h₁ : 0 ≤ u₁ 0) (h₂ : 0 ≤ u₂ 0) :
    IsSWPressureContinuous g u₁ u₂ ↔ u₁ 0 = u₂ 0 := by
  rw [isSWPressureContinuous_iff]
  constructor
  · intro hp
    have hsq : u₁ 0 ^ 2 = u₂ 0 ^ 2 :=
      mul_left_cancel₀ (mul_ne_zero (by norm_num : (1 / 2 : ℝ) ≠ 0) hg) hp
    rw [← Real.sqrt_sq h₁, ← Real.sqrt_sq h₂, hsq]
  · intro hh
    rw [hh]

/-- Bernoulli total-head (energy) continuity `h₁ + v₁² / (2 g) = h₂ + v₂² / (2 g)` at a
shallow water junction node. -/
def IsSWEnergyContinuous (g : ℝ) (u₁ u₂ : Fin 2 → ℝ) : Prop :=
  u₁ 0 + swVel u₁ ^ 2 / (2 * g) = u₂ 0 + swVel u₂ ^ 2 / (2 * g)

@[simp, grind =]
theorem isSWEnergyContinuous_iff (g : ℝ) (u₁ u₂ : Fin 2 → ℝ) :
    IsSWEnergyContinuous g u₁ u₂ ↔
      u₁ 0 + swVel u₁ ^ 2 / (2 * g) = u₂ 0 + swVel u₂ ^ 2 / (2 * g) := by rfl

/-- Arterial blood flow pressure continuity `p₁(a₁) = p₂(a₂)` at a vascular junction node. -/
def IsBFPressureContinuous (pRef₁ β₁ a₀₁ pRef₂ β₂ a₀₂ : ℝ) (u₁ u₂ : Fin 2 → ℝ) : Prop :=
  bfPressure pRef₁ β₁ a₀₁ (u₁ 0) = bfPressure pRef₂ β₂ a₀₂ (u₂ 0)

@[simp, grind =]
theorem isBFPressureContinuous_iff (pRef₁ β₁ a₀₁ pRef₂ β₂ a₀₂ : ℝ) (u₁ u₂ : Fin 2 → ℝ) :
    IsBFPressureContinuous pRef₁ β₁ a₀₁ pRef₂ β₂ a₀₂ u₁ u₂ ↔
      bfPressure pRef₁ β₁ a₀₁ (u₁ 0) = bfPressure pRef₂ β₂ a₀₂ (u₂ 0) := by rfl

/-- When two arteries share identical reference parameters `(pRef, β, a₀)` with `β ≠ 0` and
`0 < a₀`, pressure continuity for nonnegative areas is equivalent to `u₁ 0 = u₂ 0`. -/
theorem isBFPressureContinuous_same_iff_area_eq (pRef : ℝ) {β a₀ : ℝ} (hβ : β ≠ 0)
    (ha₀ : 0 < a₀) {u₁ u₂ : Fin 2 → ℝ} (h₁ : 0 ≤ u₁ 0) (h₂ : 0 ≤ u₂ 0) :
    IsBFPressureContinuous pRef β a₀ pRef β a₀ u₁ u₂ ↔ u₁ 0 = u₂ 0 := by
  rw [isBFPressureContinuous_iff, bfPressure_def, bfPressure_def]
  constructor
  · intro hp
    have hmul : β * (Real.sqrt (u₁ 0 / a₀) - 1) = β * (Real.sqrt (u₂ 0 / a₀) - 1) := by
      linarith
    have hsub := mul_left_cancel₀ hβ hmul
    have hsqrt : Real.sqrt (u₁ 0 / a₀) = Real.sqrt (u₂ 0 / a₀) := by linarith
    have hdiv : u₁ 0 / a₀ = u₂ 0 / a₀ := by
      rw [← Real.sq_sqrt (div_nonneg h₁ ha₀.le), ← Real.sq_sqrt (div_nonneg h₂ ha₀.le), hsqrt]
    exact (div_left_inj₀ ha₀.ne').mp hdiv
  · intro ha
    rw [ha]

/-- External no-flux wall boundary condition `∂_x h(t, x₀) = 0` and `v(t, x₀) = 0` for all
`t ≥ 0` (applicable both to shallow water depth `h` and arterial section area `a`). -/
def IsNoFluxBoundaryAt (U : ℝ → ℝ → Fin 2 → ℝ) (x₀ : ℝ) : Prop :=
  ∀ t ≥ 0, deriv (fun x ↦ U t x 0) x₀ = 0 ∧ swVel (U t x₀) = 0

@[simp, grind =]
theorem isNoFluxBoundaryAt_iff (U : ℝ → ℝ → Fin 2 → ℝ) (x₀ : ℝ) :
    IsNoFluxBoundaryAt U x₀ ↔
      ∀ t ≥ 0, deriv (fun x ↦ U t x 0) x₀ = 0 ∧ swVel (U t x₀) = 0 := by rfl

/-- Continuous linear functional `w ↦ v ⬝ᵥ w` on `Fin 2 → ℝ` representing scalar gradients. -/
def dotProductCLM (v : Fin 2 → ℝ) : (Fin 2 → ℝ) →L[ℝ] ℝ :=
  v 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
    v 1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1

theorem dotProductCLM_def (v : Fin 2 → ℝ) :
    dotProductCLM v =
      v 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
        v 1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1 := by rfl

@[simp, grind =]
theorem dotProductCLM_apply (v w : Fin 2 → ℝ) : dotProductCLM v w = v ⬝ᵥ w := by
  simp [dotProductCLM_def, dotProduct, Fin.sum_univ_two]

end NetworkCoupling

/-! ### 2. Space-Time Integral Entropy Balance on a Single Canal -/

section IntegralBalance

/-- Integrating a smooth pointwise dissipation inequality `∂_t η + ∂_x G ≤ 0` over the
space-time rectangle `[0, t] × [0, L]` yields the single-canal integral entropy inequality
`(∫ x in 0..L, η t x) - (∫ x in 0..L, η 0 x) ≤ -∫ s in 0..t, (G s L - G s 0)`. -/
theorem canal_integral_entropy_le_of_hasDerivAt {t L : ℝ} (ht : 0 ≤ t) (hL : 0 ≤ L)
    {η G ηt Gx : ℝ → ℝ → ℝ}
    (hη_cont : ContinuousOn (Function.uncurry η) (Icc 0 t ×ˢ Icc 0 L))
    (hG_cont : ContinuousOn (Function.uncurry G) (Icc 0 t ×ˢ Icc 0 L))
    (hηt_cont : ContinuousOn (Function.uncurry ηt) (Icc 0 t ×ˢ Icc 0 L))
    (hGx_cont : ContinuousOn (Function.uncurry Gx) (Icc 0 t ×ˢ Icc 0 L))
    (hηt : ∀ x ∈ Icc 0 L, ∀ s ∈ Icc 0 t, HasDerivAt (fun τ ↦ η τ x) (ηt s x) s)
    (hGx : ∀ s ∈ Icc 0 t, ∀ x ∈ Icc 0 L, HasDerivAt (fun y ↦ G s y) (Gx s x) x)
    (hdiss : ∀ s ∈ Icc 0 t, ∀ x ∈ Icc 0 L, ηt s x + Gx s x ≤ 0) :
    (∫ x in 0..L, η t x) - (∫ x in 0..L, η 0 x) ≤
      -∫ s in 0..t, (G s L - G s 0) := by
  have huT : uIcc 0 t = Icc 0 t := uIcc_of_le ht
  have huL : uIcc 0 L = Icc 0 L := uIcc_of_le hL
  have sliceX : ∀ {H : ℝ → ℝ → ℝ}, ContinuousOn H.uncurry (Icc 0 t ×ˢ Icc 0 L) →
      ∀ s ∈ Icc 0 t, IntervalIntegrable (H s) volume 0 L := fun hH s hs ↦
    ContinuousOn.intervalIntegrable (huL ▸
      hH.comp (continuousOn_const.prodMk continuousOn_id) fun x hx ↦ ⟨hs, hx⟩)
  have sliceT : ∀ {H : ℝ → ℝ → ℝ}, ContinuousOn H.uncurry (Icc 0 t ×ˢ Icc 0 L) →
      ∀ x ∈ Icc 0 L, IntervalIntegrable (fun s ↦ H s x) volume 0 t := fun hH x hx ↦
    ContinuousOn.intervalIntegrable (huT ▸
      hH.comp (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ ⟨hs, hx⟩)
  have hftc_t : ∀ x ∈ uIcc 0 L, (∫ s in 0..t, ηt s x) = η t x - η 0 x := fun x hx ↦
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ hηt x (huL ▸ hx) s (huT ▸ hs)) (sliceT hηt_cont x (huL ▸ hx))
  have hswap : (∫ x in 0..L, ∫ s in 0..t, ηt s x) = ∫ s in 0..t, ∫ x in 0..L, ηt s x := by
    let F : ℝ → ℝ → ℝ := fun x s ↦ ηt s x
    have hF_cont : ContinuousOn F.uncurry (Icc 0 L ×ˢ Icc 0 t) :=
      hηt_cont.comp continuous_swap.continuousOn fun p hp ↦ ⟨hp.2, hp.1⟩
    have hF_int : IntegrableOn F.uncurry (uIoc 0 L ×ˢ uIoc 0 t) :=
      (hF_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (prod_mono (by rw [uIoc_of_le hL]; exact Ioc_subset_Icc_self)
          (by rw [uIoc_of_le ht]; exact Ioc_subset_Icc_self))
    exact intervalIntegral_intervalIntegral_swap (E := ℝ) hF_int
  have lhs_eq :
      (∫ x in 0..L, η t x) - (∫ x in 0..L, η 0 x) = ∫ s in 0..t, ∫ x in 0..L, ηt s x := by
    rw [← intervalIntegral.integral_sub (sliceX hη_cont t (right_mem_Icc.mpr ht))
      (sliceX hη_cont 0 (left_mem_Icc.mpr ht)),
      ← intervalIntegral.integral_congr hftc_t, hswap]
  have hslice : ∀ s ∈ Icc 0 t, (∫ x in 0..L, ηt s x) ≤ -(G s L - G s 0) := by
    intro s hs
    have hftc_x : (∫ x in 0..L, Gx s x) = G s L - G s 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x hx ↦ hGx s hs x (huL ▸ hx)) (sliceX hGx_cont s hs)
    have hmono : (∫ x in 0..L, ηt s x) ≤ ∫ x in 0..L, -Gx s x :=
      intervalIntegral.integral_mono_on hL (sliceX hηt_cont s hs) (sliceX hGx_cont s hs).neg
        fun x hx ↦ by linarith [hdiss s hs x hx]
    rwa [intervalIntegral.integral_neg, hftc_x] at hmono
  have hslice_int : IntervalIntegrable (fun s ↦ ∫ x in 0..L, ηt s x) volume 0 t := by
    have hprod0 : IntegrableOn (Function.uncurry ηt) (uIoc 0 t ×ˢ uIoc 0 L)
        ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
      (hηt_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (prod_mono (by rw [uIoc_of_le ht]; exact Ioc_subset_Icc_self)
          (by rw [uIoc_of_le hL]; exact Ioc_subset_Icc_self))
    have hprod : Integrable (Function.uncurry ηt)
        (((volume : Measure ℝ).restrict (uIoc 0 t)).prod
          ((volume : Measure ℝ).restrict (uIoc 0 L))) := by
      rwa [Measure.prod_restrict]
    rw [intervalIntegrable_iff]
    exact hprod.integral_prod_left.congr (Filter.Eventually.of_forall fun s ↦ by
      simp [intervalIntegral.integral_of_le hL, uIoc_of_le hL])
  rw [lhs_eq, ← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_mono_on ht hslice_int
    ((sliceT hG_cont L (right_mem_Icc.mpr hL)).sub
      (sliceT hG_cont 0 (left_mem_Icc.mpr hL))).neg hslice

private theorem twoBranch_dissipation_of_flux_cancel {t ELt EL0 ERt ER0 : ℝ} (ht : 0 ≤ t)
    {fL f0L fR f0R : ℝ → ℝ}
    (hL_ineq : ELt - EL0 ≤ -∫ s in 0..t, (fL s - f0L s))
    (hR_ineq : ERt - ER0 ≤ -∫ s in 0..t, (fR s - f0R s))
    (h0L : ∀ s ∈ Icc 0 t, f0L s = 0)
    (hRR : ∀ s ∈ Icc 0 t, fR s = 0)
    (hJ : ∀ s ∈ Icc 0 t, fL s = f0R s) :
    ELt + ERt ≤ EL0 + ER0 := by
  have huT : uIcc 0 t = Icc 0 t := uIcc_of_le ht
  have hL_eq : (∫ s in 0..t, (fL s - f0L s)) = ∫ s in 0..t, fL s :=
    intervalIntegral.integral_congr fun s hs ↦ by rw [h0L s (huT ▸ hs), sub_zero]
  have hR_eq : (∫ s in 0..t, (fR s - f0R s)) = ∫ s in 0..t, -fL s :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [hRR s (huT ▸ hs), zero_sub, hJ s (huT ▸ hs)]
  rw [hL_eq] at hL_ineq
  rw [hR_eq, intervalIntegral.integral_neg] at hR_ineq
  linarith

end IntegralBalance

/-! ### 3. Shallow Water Continuous Entropy Pair and 2-Canal Dissipation -/

section ShallowWaterEntropy

/-- Mechanical energy (entropy) `η(u) = (1 / 2) q² / h + (1 / 2) g h²` of the 1D shallow water
equations in conservative variables `u = (h, q)ᵀ`. -/
def swEntropy (g : ℝ) (u : Fin 2 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * u 1 ^ 2 / u 0 + (1 / 2 : ℝ) * g * u 0 ^ 2

theorem swEntropy_def (g : ℝ) (u : Fin 2 → ℝ) :
    swEntropy g u = (1 / 2 : ℝ) * u 1 ^ 2 / u 0 + (1 / 2 : ℝ) * g * u 0 ^ 2 := by rfl

/-- Shallow water entropy flux `G(u) = ((1 / 2) q² / h + g h²) (q / h)`. -/
def swEntropyFlux (g : ℝ) (u : Fin 2 → ℝ) : ℝ :=
  ((1 / 2 : ℝ) * u 1 ^ 2 / u 0 + g * u 0 ^ 2) * (u 1 / u 0)

theorem swEntropyFlux_def (g : ℝ) (u : Fin 2 → ℝ) :
    swEntropyFlux g u = ((1 / 2 : ℝ) * u 1 ^ 2 / u 0 + g * u 0 ^ 2) * (u 1 / u 0) := by rfl

/-- Primitive-variable form `η(h, h v) = (1 / 2) h v² + (1 / 2) g h²` for `h ≠ 0`. -/
theorem swEntropy_swState (g : ℝ) {h : ℝ} (hh : h ≠ 0) (v : ℝ) :
    swEntropy g (swState h v) = (1 / 2 : ℝ) * h * v ^ 2 + (1 / 2 : ℝ) * g * h ^ 2 := by
  rw [swEntropy_def, swState_zero, swState_one]
  field_simp [hh]

/-- Primitive-variable form `G(h, h v) = ((1 / 2) h v² + g h²) v` for `h ≠ 0`. -/
theorem swEntropyFlux_swState (g : ℝ) {h : ℝ} (hh : h ≠ 0) (v : ℝ) :
    swEntropyFlux g (swState h v) = ((1 / 2 : ℝ) * h * v ^ 2 + g * h ^ 2) * v := by
  rw [swEntropyFlux_def, swState_zero, swState_one]
  field_simp [hh]

/-- Expanded conservative-variable expression `G(u) = (1 / 2) q³ / h² + g h q`. -/
theorem swEntropyFlux_eq_discharge (g : ℝ) (u : Fin 2 → ℝ) :
    swEntropyFlux g u = (1 / 2 : ℝ) * u 1 ^ 3 / u 0 ^ 2 + g * u 0 * u 1 := by
  rw [swEntropyFlux_def]
  by_cases hu : u 0 = 0
  · simp [hu]
  · field_simp [hu]

/-- Nonnegativity of shallow water entropy for `0 ≤ g` and `0 ≤ u 0`. -/
theorem swEntropy_nonneg {g : ℝ} (hg : 0 ≤ g) {u : Fin 2 → ℝ} (hu : 0 ≤ u 0) :
    0 ≤ swEntropy g u := by
  rw [swEntropy_def]
  positivity

/-- Shallow water entropy is even across a reflective ghost boundary `(h, -q)ᵀ`. -/
@[simp]
theorem swEntropy_reflectiveGhost (g : ℝ) (u : Fin 2 → ℝ) :
    swEntropy g (reflectiveGhost u) = swEntropy g u := by
  simp [swEntropy_def, reflectiveGhost_zero, reflectiveGhost_one]

/-- Shallow water entropy flux is odd across a reflective ghost boundary `(h, -q)ᵀ`. -/
@[simp]
theorem swEntropyFlux_reflectiveGhost (g : ℝ) (u : Fin 2 → ℝ) :
    swEntropyFlux g (reflectiveGhost u) = -swEntropyFlux g u := by
  rw [swEntropyFlux_def, swEntropyFlux_def, reflectiveGhost_zero, reflectiveGhost_one]
  ring

/-- Vanishing of shallow water entropy flux whenever fluid velocity `swVel u = 0`. -/
theorem swEntropyFlux_of_vel_zero (g : ℝ) {u : Fin 2 → ℝ} (hv : swVel u = 0) :
    swEntropyFlux g u = 0 := by
  rw [swEntropyFlux_def, ← swVel_def, hv, mul_zero]

/-- Vanishing of shallow water entropy flux whenever discharge `u 1 = 0`. -/
theorem swEntropyFlux_of_discharge_zero (g : ℝ) {u : Fin 2 → ℝ} (hq : u 1 = 0) :
    swEntropyFlux g u = 0 := by
  rw [swEntropyFlux_def, hq, zero_div, mul_zero]

/-- Under an external no-flux boundary condition at `x₀`, `swEntropyFlux` vanishes for `t ≥ 0`. -/
theorem swEntropyFlux_eq_zero_of_isNoFluxBoundaryAt (g : ℝ) {U : ℝ → ℝ → Fin 2 → ℝ}
    {x₀ t : ℝ} (hbc : IsNoFluxBoundaryAt U x₀) (ht : 0 ≤ t) :
    swEntropyFlux g (U t x₀) = 0 :=
  swEntropyFlux_of_vel_zero g ((isNoFluxBoundaryAt_iff U x₀).mp hbc t ht).2

private theorem convex_pos_first_coord : Convex ℝ {u : Fin 2 → ℝ | 0 < u 0} := by
  intro u hu w hw a b ha hb hab
  simp only [mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hu hw ⊢
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simp only [zero_add] at hab
    subst hab
    linarith
  · exact add_pos_of_pos_of_nonneg (mul_pos ha' hu) (mul_nonneg hb hw.le)

/-- Convexity of the shallow water entropy `swEntropy g` on `{u : Fin 2 → ℝ | 0 < u 0}` for
`0 ≤ g`. -/
theorem convexOn_swEntropy {g : ℝ} (hg : 0 ≤ g) :
    ConvexOn ℝ {u : Fin 2 → ℝ | 0 < u 0} (swEntropy g) := by
  refine ⟨convex_pos_first_coord, fun u hu w hw a b ha hb hab ↦ ?_⟩
  simp only [mem_ofPred_eq] at hu hw
  have hc : 0 < a * u 0 + b * w 0 := convex_pos_first_coord hu hw ha hb hab
  simp only [swEntropy_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hkin :
      (1 / 2 : ℝ) * (a * u 1 + b * w 1) ^ 2 / (a * u 0 + b * w 0) ≤
        a * ((1 / 2 : ℝ) * u 1 ^ 2 / u 0) + b * ((1 / 2 : ℝ) * w 1 ^ 2 / w 0) := by
    suffices h0 : 0 ≤
        a * ((1 / 2 : ℝ) * u 1 ^ 2 / u 0) + b * ((1 / 2 : ℝ) * w 1 ^ 2 / w 0) -
          (1 / 2 : ℝ) * (a * u 1 + b * w 1) ^ 2 / (a * u 0 + b * w 0) by linarith
    have hid :
        a * ((1 / 2 : ℝ) * u 1 ^ 2 / u 0) + b * ((1 / 2 : ℝ) * w 1 ^ 2 / w 0) -
          (1 / 2 : ℝ) * (a * u 1 + b * w 1) ^ 2 / (a * u 0 + b * w 0) =
          (1 / 2 : ℝ) * a * b * (u 1 * w 0 - w 1 * u 0) ^ 2 /
            (u 0 * w 0 * (a * u 0 + b * w 0)) := by
      have hu0 : u 0 ≠ 0 := hu.ne'
      have hw0 : w 0 ≠ 0 := hw.ne'
      have hc0 : a * u 0 + b * w 0 ≠ 0 := hc.ne'
      field_simp [hu0, hw0, hc0]
      ring
    rw [hid]
    positivity
  have hpot :
      (1 / 2 : ℝ) * g * (a * u 0 + b * w 0) ^ 2 ≤
        a * ((1 / 2 : ℝ) * g * u 0 ^ 2) + b * ((1 / 2 : ℝ) * g * w 0 ^ 2) := by
    have hdiff :
        a * ((1 / 2 : ℝ) * g * u 0 ^ 2) + b * ((1 / 2 : ℝ) * g * w 0 ^ 2) -
          (1 / 2 : ℝ) * g * (a * u 0 + b * w 0) ^ 2 =
          (1 / 2 : ℝ) * g * a * b * (u 0 - w 0) ^ 2 := by
      have hb' : b = 1 - a := by linarith
      subst hb'
      ring
    linarith [show 0 ≤ (1 / 2 : ℝ) * g * a * b * (u 0 - w 0) ^ 2 by positivity]
  linarith

/-- Gradient (entropic variable) `∇η(u) = (-(1 / 2) v² + g h, v)ᵀ` of `swEntropy g`. -/
def swEntropyGrad (g : ℝ) (u : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![-(1 / 2 : ℝ) * swVel u ^ 2 + g * u 0, swVel u]

theorem swEntropyGrad_def (g : ℝ) (u : Fin 2 → ℝ) :
    swEntropyGrad g u = ![-(1 / 2 : ℝ) * swVel u ^ 2 + g * u 0, swVel u] := by rfl

@[simp, grind =]
theorem swEntropyGrad_zero (g : ℝ) (u : Fin 2 → ℝ) :
    swEntropyGrad g u 0 = -(1 / 2 : ℝ) * swVel u ^ 2 + g * u 0 := by rfl

@[simp, grind =]
theorem swEntropyGrad_one (g : ℝ) (u : Fin 2 → ℝ) :
    swEntropyGrad g u 1 = swVel u := by rfl

/-- Gradient `∇G(u) = (-v³ + g h v, (3 / 2) v² + g h)ᵀ` of `swEntropyFlux g`. -/
def swEntropyFluxGrad (g : ℝ) (u : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![-swVel u ^ 3 + g * u 0 * swVel u, (3 / 2 : ℝ) * swVel u ^ 2 + g * u 0]

theorem swEntropyFluxGrad_def (g : ℝ) (u : Fin 2 → ℝ) :
    swEntropyFluxGrad g u =
      ![-swVel u ^ 3 + g * u 0 * swVel u, (3 / 2 : ℝ) * swVel u ^ 2 + g * u 0] := by rfl

@[simp, grind =]
theorem swEntropyFluxGrad_zero (g : ℝ) (u : Fin 2 → ℝ) :
    swEntropyFluxGrad g u 0 = -swVel u ^ 3 + g * u 0 * swVel u := by rfl

@[simp, grind =]
theorem swEntropyFluxGrad_one (g : ℝ) (u : Fin 2 → ℝ) :
    swEntropyFluxGrad g u 1 = (3 / 2 : ℝ) * swVel u ^ 2 + g * u 0 := by rfl

private theorem swVel_hasFDerivAt {u : Fin 2 → ℝ} (hu : u 0 ≠ 0) :
    HasFDerivAt swVel (dotProductCLM ![-swVel u / u 0, (u 0)⁻¹]) u := by
  let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
  have hinv0 := (hasDerivAt_inv hu).comp_hasFDerivAt u p0.hasFDerivAt
  convert! p1.hasFDerivAt.fun_mul hinv0 using 1
  ext w
  simp only [p0, p1, dotProductCLM_apply, dotProduct, Fin.sum_univ_two, swVel_def, add_apply,
    smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Function.comp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hu]

private theorem kineticEnergy_hasFDerivAt {u : Fin 2 → ℝ} (hu : u 0 ≠ 0) :
    HasFDerivAt (fun x : Fin 2 → ℝ ↦ (1 / 2 : ℝ) * x 1 ^ 2 / x 0)
      (dotProductCLM ![-(1 / 2 : ℝ) * swVel u ^ 2, swVel u]) u := by
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
  convert! ((p1.hasFDerivAt.fun_mul (swVel_hasFDerivAt hu)).const_mul (1 / 2 : ℝ)) using 1
  · ext x; simp [p1, swVel_def, div_eq_mul_inv, sq, mul_assoc]
  · ext w
    simp only [p1, dotProductCLM_apply, dotProduct, Fin.sum_univ_two, swVel_def, add_apply,
      smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    field_simp [hu]
    ring

private theorem barotropicEntropy_hasFDerivAt {P : ℝ → ℝ} {P' : ℝ} {u : Fin 2 → ℝ}
    (hu : u 0 ≠ 0) (hP : HasDerivAt P P' (u 0)) :
    HasFDerivAt (fun x : Fin 2 → ℝ ↦ (1 / 2 : ℝ) * x 1 ^ 2 / x 0 + P (x 0))
      (dotProductCLM ![-(1 / 2 : ℝ) * swVel u ^ 2 + P', swVel u]) u := by
  have hp0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt (x := u)
  convert! (kineticEnergy_hasFDerivAt hu).fun_add (hP.comp_hasFDerivAt u hp0) using 1
  ext w
  simp only [dotProductCLM_apply, dotProduct, Fin.sum_univ_two, add_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private theorem barotropicEntropyFlux_hasFDerivAt {Q : ℝ → ℝ} {Q' : ℝ} {u : Fin 2 → ℝ}
    (hu : u 0 ≠ 0) (hQ : HasDerivAt Q Q' (u 0)) :
    HasFDerivAt (fun x : Fin 2 → ℝ ↦ ((1 / 2 : ℝ) * x 1 ^ 2 / x 0 + Q (x 0)) * (x 1 / x 0))
      (dotProductCLM ![-swVel u ^ 3 + (Q' - Q (u 0) / u 0) * swVel u,
        (3 / 2 : ℝ) * swVel u ^ 2 + Q (u 0) / u 0]) u := by
  have hp0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt (x := u)
  have hleft := (kineticEnergy_hasFDerivAt hu).fun_add (hQ.comp_hasFDerivAt u hp0)
  convert! hleft.fun_mul (swVel_hasFDerivAt hu) using 1
  ext w
  simp only [dotProductCLM_apply, dotProduct, Fin.sum_univ_two, swVel_def, add_apply,
    smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Function.comp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hu]
  ring

/-- Fréchet derivative of `swEntropy g` at any state `u` with `u 0 ≠ 0`. -/
theorem swEntropy_hasFDerivAt (g : ℝ) {u : Fin 2 → ℝ} (hu : u 0 ≠ 0) :
    HasFDerivAt (swEntropy g) (dotProductCLM (swEntropyGrad g u)) u := by
  have hP : HasDerivAt (fun h : ℝ ↦ (1 / 2 : ℝ) * g * h ^ 2) (g * u 0) (u 0) := by
    convert! ((hasDerivAt_pow 2 (u 0)).const_mul ((1 / 2 : ℝ) * g)) using 1
    ring
  exact barotropicEntropy_hasFDerivAt hu hP

/-- Fréchet derivative of `swEntropyFlux g` at any state `u` with `u 0 ≠ 0`. -/
theorem swEntropyFlux_hasFDerivAt (g : ℝ) {u : Fin 2 → ℝ} (hu : u 0 ≠ 0) :
    HasFDerivAt (swEntropyFlux g) (dotProductCLM (swEntropyFluxGrad g u)) u := by
  have hQ : HasDerivAt (fun h : ℝ ↦ g * h ^ 2) (2 * g * u 0) (u 0) := by
    convert! ((hasDerivAt_pow 2 (u 0)).const_mul g) using 1
    ring
  convert! barotropicEntropyFlux_hasFDerivAt hu hQ using 1
  ext w
  simp only [dotProductCLM_apply, dotProduct, Fin.sum_univ_two, swEntropyFluxGrad_zero,
    swEntropyFluxGrad_one, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hu]
  ring

/-- Pointwise chain-rule entropy conservation `∂_t η(U) + ∂_x G(U) = 0` for smooth solutions of
the flat-bottom shallow water conservation law `∂_t U + ∂_x (swFlux g U) = 0`. -/
theorem swEntropy_pde_balance (g : ℝ) {U : ℝ → ℝ → Fin 2 → ℝ} {t x : ℝ}
    {Ut Ux Fx : Fin 2 → ℝ} (hu : U t x 0 ≠ 0)
    (hUt : HasDerivAt (fun s ↦ U s x) Ut t)
    (hUx : HasDerivAt (fun y ↦ U t y) Ux x)
    (hFx : HasDerivAt (fun y ↦ swFlux g (U t y)) Fx x)
    (hpde : Ut + Fx = 0) :
    HasDerivAt (fun s ↦ swEntropy g (U s x)) (swEntropyGrad g (U t x) ⬝ᵥ Ut) t ∧
      HasDerivAt (fun y ↦ swEntropyFlux g (U t y)) (swEntropyFluxGrad g (U t x) ⬝ᵥ Ux) x ∧
      swEntropyGrad g (U t x) ⬝ᵥ Ut + swEntropyFluxGrad g (U t x) ⬝ᵥ Ux = 0 := by
  have hηt := (swEntropy_hasFDerivAt g hu).comp_hasDerivAt t hUt
  rw [dotProductCLM_apply] at hηt
  have hGx := (swEntropyFlux_hasFDerivAt g hu).comp_hasDerivAt x hUx
  rw [dotProductCLM_apply] at hGx
  have hFx' := (swFlux_hasFDerivAt g hu).comp_hasDerivAt x hUx
  have hFx_eq : Fx = swJacobian g (U t x 0) (swVel (U t x)) *ᵥ Ux := hFx.unique hFx'
  have hUt_eq : Ut = -(swJacobian g (U t x 0) (swVel (U t x)) *ᵥ Ux) :=
    eq_neg_of_add_eq_zero_left (hFx_eq ▸ hpde)
  refine ⟨hηt, hGx, ?_⟩
  rw [hUt_eq]
  simp only [dotProduct, Fin.sum_univ_two, Matrix.mulVec, Pi.neg_apply, swEntropyGrad_zero,
    swEntropyGrad_one, swEntropyFluxGrad_zero, swEntropyFluxGrad_one, swJacobian_00,
    swJacobian_01, swJacobian_10, swJacobian_11]
  ring

/-- Single-canal shallow water entropy dissipation under external no-flux boundary conditions
at both canal endpoints `0` and `L`. -/
theorem swEntropy_singleCanal_dissipation {g L t : ℝ} (ht : 0 ≤ t)
    (U : ℝ → ℝ → Fin 2 → ℝ)
    (hineq : (∫ x in 0..L, swEntropy g (U t x)) - (∫ x in 0..L, swEntropy g (U 0 x)) ≤
      -∫ s in 0..t, (swEntropyFlux g (U s L) - swEntropyFlux g (U s 0)))
    (hbc0 : IsNoFluxBoundaryAt U 0) (hbcL : IsNoFluxBoundaryAt U L) :
    (∫ x in 0..L, swEntropy g (U t x)) ≤ ∫ x in 0..L, swEntropy g (U 0 x) := by
  have hz : (∫ s in 0..t, (swEntropyFlux g (U s L) - swEntropyFlux g (U s 0))) = 0 := by
    have hcongr : EqOn (fun s ↦ swEntropyFlux g (U s L) - swEntropyFlux g (U s 0))
        (fun _ ↦ (0 : ℝ)) (uIcc 0 t) := fun s hs ↦ by
      have hs0 : 0 ≤ s := ((uIcc_of_le ht) ▸ hs).1
      dsimp only
      rw [swEntropyFlux_eq_zero_of_isNoFluxBoundaryAt g hbcL hs0,
        swEntropyFlux_eq_zero_of_isNoFluxBoundaryAt g hbc0 hs0, sub_self]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
  linarith

/-- Junction entropy-flux cancellation `G(uL) - G(uR) = 0` under discharge conservation
`uL 1 = uR 1` and hydrostatic pressure continuity (`IsSWPressureContinuous`). -/
theorem swEntropyFlux_sub_eq_zero_of_junction {g : ℝ} (hg : g ≠ 0) {uL uR : Fin 2 → ℝ}
    (hL : 0 ≤ uL 0) (hR : 0 ≤ uR 0) (hq : uL 1 = uR 1)
    (hp : IsSWPressureContinuous g uL uR) :
    swEntropyFlux g uL - swEntropyFlux g uR = 0 := by
  have hh : uL 0 = uR 0 := (isSWPressureContinuous_iff_height_eq hg hL hR).mp hp
  rw [swEntropyFlux_eq_discharge, swEntropyFlux_eq_discharge, hh, hq, sub_self]

/-- Weighted-width junction entropy-flux continuity `αL G(uL) = αR G(uR)` under weighted mass
conservation `αL uL 1 = αR uR 1` and Bernoulli head continuity (`IsSWEnergyContinuous`). -/
theorem swEntropyFlux_weighted_eq_of_energy_continuous {g αL αR : ℝ} (hg : g ≠ 0)
    {uL uR : Fin 2 → ℝ} (hL : uL 0 ≠ 0) (hR : uR 0 ≠ 0)
    (hmass : αL * uL 1 = αR * uR 1) (henergy : IsSWEnergyContinuous g uL uR) :
    αL * swEntropyFlux g uL = αR * swEntropyFlux g uR := by
  have hfactor : ∀ {u : Fin 2 → ℝ}, u 0 ≠ 0 →
      swEntropyFlux g u = g * (u 0 + swVel u ^ 2 / (2 * g)) * u 1 := by
    intro u hu
    rw [swEntropyFlux_def, swVel_def]
    field_simp [hu, hg]
    ring
  rw [hfactor hL, hfactor hR, (isSWEnergyContinuous_iff g uL uR).mp henergy]
  calc
    αL * (g * (uR 0 + swVel uR ^ 2 / (2 * g)) * uL 1) =
        g * (uR 0 + swVel uR ^ 2 / (2 * g)) * (αL * uL 1) := by ring
    _ = g * (uR 0 + swVel uR ^ 2 / (2 * g)) * (αR * uR 1) := by rw [hmass]
    _ = αR * (g * (uR 0 + swVel uR ^ 2 / (2 * g)) * uR 1) := by ring

/-- Exact 2-canal boundary-flux entropy balance separating the junction jump
`G(UL(s, LL)) - G(UR(s, 0))` and the external boundary fluxes `G(UR(s, LR)) - G(UL(s, 0))`. -/
theorem swEntropy_twoCanal_boundary_balance (g LL LR t : ℝ) (UL UR : ℝ → ℝ → Fin 2 → ℝ)
    (hL_ineq : (∫ x in 0..LL, swEntropy g (UL t x)) - (∫ x in 0..LL, swEntropy g (UL 0 x)) ≤
      -∫ s in 0..t, (swEntropyFlux g (UL s LL) - swEntropyFlux g (UL s 0)))
    (hR_ineq : (∫ x in 0..LR, swEntropy g (UR t x)) - (∫ x in 0..LR, swEntropy g (UR 0 x)) ≤
      -∫ s in 0..t, (swEntropyFlux g (UR s LR) - swEntropyFlux g (UR s 0)))
    (hintLL : IntervalIntegrable (fun s ↦ swEntropyFlux g (UL s LL)) volume 0 t)
    (hintL0 : IntervalIntegrable (fun s ↦ swEntropyFlux g (UL s 0)) volume 0 t)
    (hintRR : IntervalIntegrable (fun s ↦ swEntropyFlux g (UR s LR)) volume 0 t)
    (hintR0 : IntervalIntegrable (fun s ↦ swEntropyFlux g (UR s 0)) volume 0 t) :
    (∫ x in 0..LL, swEntropy g (UL t x)) + (∫ x in 0..LR, swEntropy g (UR t x)) ≤
      (∫ x in 0..LL, swEntropy g (UL 0 x)) + (∫ x in 0..LR, swEntropy g (UR 0 x)) -
        (∫ s in 0..t, (swEntropyFlux g (UL s LL) - swEntropyFlux g (UR s 0))) -
        ∫ s in 0..t, (swEntropyFlux g (UR s LR) - swEntropyFlux g (UL s 0)) := by
  have h1 := intervalIntegral.integral_sub hintLL hintL0
  have h2 := intervalIntegral.integral_sub hintRR hintR0
  have h3 := intervalIntegral.integral_sub hintLL hintR0
  have h4 := intervalIntegral.integral_sub hintRR hintL0
  linarith

/-- Two-canal shallow water total entropy dissipation under external no-flux boundary
conditions and node mass/pressure coupling. -/
theorem swEntropy_twoCanal_dissipation {g LL LR t : ℝ} (hg : g ≠ 0) (ht : 0 ≤ t)
    (UL UR : ℝ → ℝ → Fin 2 → ℝ)
    (hL_ineq : (∫ x in 0..LL, swEntropy g (UL t x)) - (∫ x in 0..LL, swEntropy g (UL 0 x)) ≤
      -∫ s in 0..t, (swEntropyFlux g (UL s LL) - swEntropyFlux g (UL s 0)))
    (hR_ineq : (∫ x in 0..LR, swEntropy g (UR t x)) - (∫ x in 0..LR, swEntropy g (UR 0 x)) ≤
      -∫ s in 0..t, (swEntropyFlux g (UR s LR) - swEntropyFlux g (UR s 0)))
    (hbcL : ∀ s ∈ Icc 0 t, swVel (UL s 0) = 0)
    (hbcR : ∀ s ∈ Icc 0 t, swVel (UR s LR) = 0)
    (hposL : ∀ s ∈ Icc 0 t, 0 ≤ UL s LL 0)
    (hposR : ∀ s ∈ Icc 0 t, 0 ≤ UR s 0 0)
    (hmass : ∀ s ∈ Icc 0 t, UL s LL 1 = UR s 0 1)
    (hpress : ∀ s ∈ Icc 0 t, IsSWPressureContinuous g (UL s LL) (UR s 0)) :
    (∫ x in 0..LL, swEntropy g (UL t x)) + (∫ x in 0..LR, swEntropy g (UR t x)) ≤
      (∫ x in 0..LL, swEntropy g (UL 0 x)) + (∫ x in 0..LR, swEntropy g (UR 0 x)) :=
  twoBranch_dissipation_of_flux_cancel ht hL_ineq hR_ineq
    (fun s hs ↦ swEntropyFlux_of_vel_zero g (hbcL s hs))
    (fun s hs ↦ swEntropyFlux_of_vel_zero g (hbcR s hs))
    (fun s hs ↦ sub_eq_zero.mp (swEntropyFlux_sub_eq_zero_of_junction hg
      (hposL s hs) (hposR s hs) (hmass s hs) (hpress s hs)))

/-- Smooth shallow water counterexample on `[0, 1]` and `[0, 1]` satisfying `h > 0`, the PDE
`∂_t U + ∂_x F(U) = 0`, junction mass conservation, and junction pressure/height continuity,
showing that pairing `[G(UL(s, LL)) - G(UR(s, LR))]` and `[G(UL(s, 0)) - G(UR(s, 0))]`
violates the 2-canal entropy inequality in `main_Tenna.tex:335`. -/
theorem counterexample_twoCanal_boundary_sign :
    let g := (1 : ℝ)
    let LL := (1 : ℝ)
    let LR := (1 : ℝ)
    let t := (1 : ℝ)
    let UL : ℝ → ℝ → Fin 2 → ℝ := fun s x ↦ ![(2 - s)⁻¹, (2 - x) * (2 - s)⁻¹ ^ 2]
    let UR : ℝ → ℝ → Fin 2 → ℝ := fun s x ↦ ![(2 - s)⁻¹, (1 - x) * (2 - s)⁻¹ ^ 2]
    (∀ s < 2, ∀ x : ℝ,
      0 < UL s x 0 ∧ 0 < UR s x 0 ∧
      (∃ UtL FxL : Fin 2 → ℝ,
        HasDerivAt (fun τ ↦ UL τ x) UtL s ∧
        HasDerivAt (fun y ↦ swFlux g (UL s y)) FxL x ∧ UtL + FxL = 0) ∧
      (∃ UtR FxR : Fin 2 → ℝ,
        HasDerivAt (fun τ ↦ UR τ x) UtR s ∧
        HasDerivAt (fun y ↦ swFlux g (UR s y)) FxR x ∧ UtR + FxR = 0)) ∧
      (∀ s : ℝ,
        UL s LL 1 = UR s 0 1 ∧ UL s LL 0 = UR s 0 0 ∧
        IsMassConservedJunction ![1] ![1] ![UL s LL] ![UR s 0] ∧
        IsSWPressureContinuous g (UL s LL) (UR s 0)) ∧
      ¬ ((∫ x in 0..LL, swEntropy g (UL t x)) + (∫ x in 0..LR, swEntropy g (UR t x)) ≤
          (∫ x in 0..LL, swEntropy g (UL 0 x)) + (∫ x in 0..LR, swEntropy g (UR 0 x)) -
            (∫ s in 0..t, (swEntropyFlux g (UL s LL) - swEntropyFlux g (UR s LR))) -
            ∫ s in 0..t, (swEntropyFlux g (UL s 0) - swEntropyFlux g (UR s 0))) := by
  intro g LL LR t UL UR
  have hpde : ∀ c : ℝ, ∀ {s : ℝ}, s < 2 → ∀ x : ℝ,
      0 < (2 - s)⁻¹ ∧
      ∃ Ut Fx : Fin 2 → ℝ,
        HasDerivAt (fun τ ↦ (![(2 - τ)⁻¹, (c - x) * (2 - τ)⁻¹ ^ 2] : Fin 2 → ℝ)) Ut s ∧
        HasDerivAt (fun y ↦ swFlux 1 ![(2 - s)⁻¹, (c - y) * (2 - s)⁻¹ ^ 2]) Fx x ∧
        Ut + Fx = 0 := by
    intro c s hs x
    have hpos : 0 < 2 - s := sub_pos.mpr hs
    have hne : 2 - s ≠ 0 := hpos.ne'
    refine ⟨inv_pos.mpr hpos, ![(2 - s)⁻¹ ^ 2, 2 * (c - x) * (2 - s)⁻¹ ^ 3],
      ![-(2 - s)⁻¹ ^ 2, -2 * (c - x) * (2 - s)⁻¹ ^ 3], ?_, ?_, ?_⟩
    · have h0 : HasDerivAt (fun τ : ℝ ↦ (2 - τ)⁻¹) ((2 - s)⁻¹ ^ 2) s := by
        convert! ((hasDerivAt_id s).const_sub (2 : ℝ)).inv hne using 1
        simp only [id_eq]; field_simp [hne]
      have h1 : HasDerivAt (fun τ : ℝ ↦ (c - x) * (2 - τ)⁻¹ ^ 2)
          (2 * (c - x) * (2 - s)⁻¹ ^ 3) s := by
        convert! (h0.fun_mul h0).const_mul (c - x) using 1 <;> [ext τ; skip] <;> ring
      refine hasDerivAt_pi.mpr fun i ↦ ?_
      revert i; rw [Fin.forall_fin_two]; exact ⟨h0, h1⟩
    · have hq : HasDerivAt (fun y : ℝ ↦ (c - y) * (2 - s)⁻¹ ^ 2) (-((2 - s)⁻¹ ^ 2)) x := by
        convert! ((hasDerivAt_id x).const_sub c).mul_const ((2 - s)⁻¹ ^ 2) using 1; ring
      have hmom : HasDerivAt
          (fun y : ℝ ↦ ((c - y) * (2 - s)⁻¹ ^ 2) ^ 2 / (2 - s)⁻¹ +
            (1 / 2 : ℝ) * 1 * (2 - s)⁻¹ ^ 2)
          (-2 * (c - x) * (2 - s)⁻¹ ^ 3) x := by
        convert! ((hq.fun_mul hq).div_const ((2 - s)⁻¹)).add_const
          ((1 / 2 : ℝ) * 1 * (2 - s)⁻¹ ^ 2) using 1
        · ext y; ring
        · field_simp [hne]; ring
      refine hasDerivAt_pi.mpr fun i ↦ ?_
      revert i; rw [Fin.forall_fin_two]
      exact ⟨by simpa only [swFlux_zero, Matrix.cons_val_one, Matrix.cons_val_zero] using hq,
        by simpa only [swFlux_one, Matrix.cons_val_one, Matrix.cons_val_zero] using hmom⟩
    · ext i; revert i; rw [Fin.forall_fin_two]
      simp only [Pi.add_apply, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨by ring, by ring⟩
  have hEnt : ∀ s c : ℝ,
      (∫ x in (0 : ℝ)..1, swEntropy 1 ![(2 - s)⁻¹, (c - x) * (2 - s)⁻¹ ^ 2]) =
        -((1 / 2 : ℝ) * (2 - s)⁻¹ ^ 3 / 3) * (c - 1) ^ 3 + (1 / 2 : ℝ) * (2 - s)⁻¹ ^ 2 +
          ((1 / 2 : ℝ) * (2 - s)⁻¹ ^ 3 / 3) * c ^ 3 := by
    intro s c
    set a := (1 / 2 : ℝ) * (2 - s)⁻¹ ^ 3
    set b := (1 / 2 : ℝ) * (2 - s)⁻¹ ^ 2
    have heq : (fun x : ℝ ↦ swEntropy 1 ![(2 - s)⁻¹, (c - x) * (2 - s)⁻¹ ^ 2]) =
        fun x : ℝ ↦ a * (c - x) ^ 2 + b := by
      ext x; simp only [swEntropy_def, Matrix.cons_val_zero, Matrix.cons_val_one, a, b]
      by_cases hr : (2 - s)⁻¹ = 0
      · simp [hr]
      · field_simp [hr]
    have hd : ∀ x ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun y : ℝ ↦ -(a / 3) * (c - y) ^ 3 + b * y) (a * (c - x) ^ 2 + b) x := by
      intro x _
      have h1 : HasDerivAt (fun y : ℝ ↦ -(a / 3) * (c - y) ^ 3) (a * (c - x) ^ 2) x := by
        convert! (((hasDerivAt_id x).const_sub c).pow 3).const_mul (-(a / 3)) using 1
        simp only [id_eq]; ring
      convert! h1.fun_add ((hasDerivAt_id x).const_mul b) using 1; ring
    rw [heq, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (((continuous_const.mul ((continuous_const.sub continuous_id).pow 2)).add
        continuous_const).intervalIntegrable 0 1)]
    ring
  have hFluxInt : ∀ a b : ℝ,
      (∫ s in (0 : ℝ)..1, (a * (2 - s)⁻¹ ^ 4 + b * (2 - s)⁻¹ ^ 3)) =
        (a / 3 + b / 2) - (a / 24 + b / 8) := by
    intro a b
    have hne : ∀ s ∈ uIcc (0 : ℝ) 1, (2 - s : ℝ) ≠ 0 := fun s hs ↦ by
      have hs1 : s ≤ (1 : ℝ) := ((uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)) ▸ hs).2
      linarith
    have hd : ∀ s ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun τ : ℝ ↦ (a / 3) * (2 - τ)⁻¹ ^ 3 + (b / 2) * (2 - τ)⁻¹ ^ 2)
          (a * (2 - s)⁻¹ ^ 4 + b * (2 - s)⁻¹ ^ 3) s := by
      intro s hs
      have hi : HasDerivAt (fun τ : ℝ ↦ (2 - τ)⁻¹) ((2 - s)⁻¹ ^ 2) s := by
        convert! ((hasDerivAt_id s).const_sub (2 : ℝ)).inv (hne s hs) using 1
        simp only [id_eq]; field_simp [hne s hs]
      convert! (((hi.pow 3).const_mul (a / 3)).fun_add ((hi.pow 2).const_mul (b / 2))) using 1
      ring
    have hinv : ContinuousOn (fun s : ℝ ↦ (2 - s)⁻¹) (uIcc (0 : ℝ) 1) :=
      ContinuousOn.inv₀ (continuous_const.sub continuous_id).continuousOn hne
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuousOn_const.mul (hinv.pow 4)).add
        (continuousOn_const.mul (hinv.pow 3))).intervalIntegrable]
    norm_num; ring
  have hFluxDiff : ∀ cL cR : ℝ,
      (∫ s in (0 : ℝ)..1,
        (swEntropyFlux 1 ![(2 - s)⁻¹, cL * (2 - s)⁻¹ ^ 2] -
         swEntropyFlux 1 ![(2 - s)⁻¹, cR * (2 - s)⁻¹ ^ 2])) =
        ((1 / 2 : ℝ) * (cL ^ 3 - cR ^ 3) / 3 + (cL - cR) / 2) -
          ((1 / 2 : ℝ) * (cL ^ 3 - cR ^ 3) / 24 + (cL - cR) / 8) := by
    intro cL cR
    rw [intervalIntegral.integral_congr (fun s hs ↦ ?_), hFluxInt]
    have hs1 : s ≤ (1 : ℝ) := ((uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)) ▸ hs).2
    have hr : (2 - s : ℝ)⁻¹ ≠ 0 := inv_ne_zero (by linarith)
    simp only [swEntropyFlux_def, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hr]; ring
  refine ⟨fun s hs x ↦ ⟨(hpde 2 hs x).1, (hpde 1 hs x).1, (hpde 2 hs x).2, (hpde 1 hs x).2⟩,
    fun s ↦ ?_, ?_⟩
  · dsimp only [g, LL, UL, UR]
    have hq : (![(2 - s)⁻¹, (2 - 1) * (2 - s)⁻¹ ^ 2] : Fin 2 → ℝ) 1 =
        (![(2 - s)⁻¹, (1 - 0) * (2 - s)⁻¹ ^ 2] : Fin 2 → ℝ) 1 :=
      show (2 - 1) * (2 - s)⁻¹ ^ 2 = (1 - 0) * (2 - s)⁻¹ ^ 2 by ring
    have hh : (![(2 - s)⁻¹, (2 - 1) * (2 - s)⁻¹ ^ 2] : Fin 2 → ℝ) 0 =
        (![(2 - s)⁻¹, (1 - 0) * (2 - s)⁻¹ ^ 2] : Fin 2 → ℝ) 0 := rfl
    refine ⟨hq, hh, ?_, ?_⟩
    · rw [isMassConservedJunction_twoCanal_iff, one_mul, one_mul]; exact hq
    · rw [isSWPressureContinuous_iff, hh]
  · dsimp only [g, LL, LR, t, UL, UR]
    rw [hEnt 1 2, hEnt 1 1, hEnt 0 2, hEnt 0 1, hFluxDiff (2 - 1) (1 - 1),
      hFluxDiff (2 - 0) (1 - 0)]
    norm_num

/-! #### Topographic Shallow Water Entropy Pair (`main_Tenna.tex:350-360`) -/

/-- Topographic shallow water entropy `η̃(u, z) = η(u) + g h z`. -/
def swTopoEntropy (g z : ℝ) (u : Fin 2 → ℝ) : ℝ :=
  swEntropy g u + g * u 0 * z

theorem swTopoEntropy_def (g z : ℝ) (u : Fin 2 → ℝ) :
    swTopoEntropy g z u = swEntropy g u + g * u 0 * z := by rfl

/-- Topographic shallow water entropy flux `G̃(u, z) = G(u) + g q z`. -/
def swTopoEntropyFlux (g z : ℝ) (u : Fin 2 → ℝ) : ℝ :=
  swEntropyFlux g u + g * u 1 * z

theorem swTopoEntropyFlux_def (g z : ℝ) (u : Fin 2 → ℝ) :
    swTopoEntropyFlux g z u = swEntropyFlux g u + g * u 1 * z := by rfl

/-- Smooth PDE entropy conservation `∂_t η̃ + ∂_x G̃ = 0` for shallow water over stationary
topography `z : ℝ → ℝ` satisfying `∂_t U + ∂_x (swFlux g U) = swTopographySource g z_x U`. -/
theorem swTopoEntropy_pde_balance (g : ℝ) {U : ℝ → ℝ → Fin 2 → ℝ} {z : ℝ → ℝ}
    {t x zx : ℝ} {Ut Ux Fx : Fin 2 → ℝ} (hu : U t x 0 ≠ 0)
    (hz : HasDerivAt z zx x)
    (hUt : HasDerivAt (fun s ↦ U s x) Ut t)
    (hUx : HasDerivAt (fun y ↦ U t y) Ux x)
    (hFx : HasDerivAt (fun y ↦ swFlux g (U t y)) Fx x)
    (hpde : Ut + Fx = swTopographySource g zx (U t x)) :
    let ηt := swEntropyGrad g (U t x) ⬝ᵥ Ut + g * Ut 0 * z x
    let Gx := swEntropyFluxGrad g (U t x) ⬝ᵥ Ux + g * (Ux 1 * z x + U t x 1 * zx)
    HasDerivAt (fun s ↦ swTopoEntropy g (z x) (U s x)) ηt t ∧
      HasDerivAt (fun y ↦ swTopoEntropyFlux g (z y) (U t y)) Gx x ∧
      ηt + Gx = 0 := by
  intro ηt Gx
  have hUt0 : HasDerivAt (fun s ↦ U s x 0) (Ut 0) t :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt.comp_hasDerivAt
      t hUt
  have hUx1 : HasDerivAt (fun y ↦ U t y 1) (Ux 1) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt.comp_hasDerivAt
      x hUx
  have hη_base := (swEntropy_hasFDerivAt g hu).comp_hasDerivAt t hUt
  rw [dotProductCLM_apply] at hη_base
  have hG_base := (swEntropyFlux_hasFDerivAt g hu).comp_hasDerivAt x hUx
  rw [dotProductCLM_apply] at hG_base
  have hηt : HasDerivAt (fun s ↦ swTopoEntropy g (z x) (U s x)) ηt t := by
    convert! hη_base.fun_add ((hUt0.const_mul g).mul_const (z x)) using 1
  have hGx : HasDerivAt (fun y ↦ swTopoEntropyFlux g (z y) (U t y)) Gx x := by
    convert! hG_base.fun_add ((hUx1.const_mul g).fun_mul hz) using 1
    dsimp [Gx]
    ring
  have hFx' := (swFlux_hasFDerivAt g hu).comp_hasDerivAt x hUx
  have hFx_eq : Fx = swJacobian g (U t x 0) (swVel (U t x)) *ᵥ Ux := hFx.unique hFx'
  have hUt_eq : Ut = swTopographySource g zx (U t x) -
      swJacobian g (U t x 0) (swVel (U t x)) *ᵥ Ux :=
    eq_sub_of_add_eq (hFx_eq ▸ hpde)
  refine ⟨hηt, hGx, ?_⟩
  dsimp only [ηt, Gx]
  rw [hUt_eq]
  simp only [dotProduct, Fin.sum_univ_two, Matrix.mulVec, Pi.sub_apply, swEntropyGrad_zero,
    swEntropyGrad_one, swEntropyFluxGrad_zero, swEntropyFluxGrad_one, swJacobian_00,
    swJacobian_01, swJacobian_10, swJacobian_11, swTopographySource_zero,
    swTopographySource_one, swVel_def]
  field_simp [hu]
  ring

/-- Two-canal topographic shallow water entropy dissipation when bottom elevation is continuous
at the junction (`zL LL = zR 0`). -/
theorem swTopoEntropy_twoCanal_dissipation {g LL LR t : ℝ} (hg : g ≠ 0) (ht : 0 ≤ t)
    (zL zR : ℝ → ℝ) (UL UR : ℝ → ℝ → Fin 2 → ℝ) (hzJ : zL LL = zR 0)
    (hL_ineq : (∫ x in 0..LL, swTopoEntropy g (zL x) (UL t x)) -
        (∫ x in 0..LL, swTopoEntropy g (zL x) (UL 0 x)) ≤
      -∫ s in 0..t, (swTopoEntropyFlux g (zL LL) (UL s LL) -
        swTopoEntropyFlux g (zL 0) (UL s 0)))
    (hR_ineq : (∫ x in 0..LR, swTopoEntropy g (zR x) (UR t x)) -
        (∫ x in 0..LR, swTopoEntropy g (zR x) (UR 0 x)) ≤
      -∫ s in 0..t, (swTopoEntropyFlux g (zR LR) (UR s LR) -
        swTopoEntropyFlux g (zR 0) (UR s 0)))
    (hbcL : ∀ s ∈ Icc 0 t, UL s 0 1 = 0)
    (hbcR : ∀ s ∈ Icc 0 t, UR s LR 1 = 0)
    (hposL : ∀ s ∈ Icc 0 t, 0 ≤ UL s LL 0)
    (hposR : ∀ s ∈ Icc 0 t, 0 ≤ UR s 0 0)
    (hmass : ∀ s ∈ Icc 0 t, UL s LL 1 = UR s 0 1)
    (hpress : ∀ s ∈ Icc 0 t, IsSWPressureContinuous g (UL s LL) (UR s 0)) :
    (∫ x in 0..LL, swTopoEntropy g (zL x) (UL t x)) +
        (∫ x in 0..LR, swTopoEntropy g (zR x) (UR t x)) ≤
      (∫ x in 0..LL, swTopoEntropy g (zL x) (UL 0 x)) +
        (∫ x in 0..LR, swTopoEntropy g (zR x) (UR 0 x)) :=
  twoBranch_dissipation_of_flux_cancel ht hL_ineq hR_ineq
    (fun s hs ↦ by
      rw [swTopoEntropyFlux_def, swEntropyFlux_of_discharge_zero g (hbcL s hs), hbcL s hs]; ring)
    (fun s hs ↦ by
      rw [swTopoEntropyFlux_def, swEntropyFlux_of_discharge_zero g (hbcR s hs), hbcR s hs]; ring)
    (fun s hs ↦ by
      have hj := sub_eq_zero.mp (swEntropyFlux_sub_eq_zero_of_junction hg
        (hposL s hs) (hposR s hs) (hmass s hs) (hpress s hs))
      rw [swTopoEntropyFlux_def, swTopoEntropyFlux_def, hj, hmass s hs, hzJ])

end ShallowWaterEntropy

/-! ### 4. Arterial Blood Flow Continuous Entropy Pair and Viscous Dissipation -/

section BloodFlowEntropy

/-- Arterial elastic entropy constant `κ = (1 / 3) β / (ρ √a₀)`. -/
def bfKappa (β ρ a₀ : ℝ) : ℝ :=
  (1 / 3 : ℝ) * β / (ρ * Real.sqrt a₀)

theorem bfKappa_def (β ρ a₀ : ℝ) :
    bfKappa β ρ a₀ = (1 / 3 : ℝ) * β / (ρ * Real.sqrt a₀) := by rfl

/-- Arterial blood flow entropy `η(u) = (1 / 2) q² / a + 2 κ a^(3/2)` (`γ = 3 / 2`). -/
def bfEntropy (β ρ a₀ : ℝ) (u : Fin 2 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * u 1 ^ 2 / u 0 + 2 * bfKappa β ρ a₀ * (u 0 * Real.sqrt (u 0))

theorem bfEntropy_def (β ρ a₀ : ℝ) (u : Fin 2 → ℝ) :
    bfEntropy β ρ a₀ u =
      (1 / 2 : ℝ) * u 1 ^ 2 / u 0 + 2 * bfKappa β ρ a₀ * (u 0 * Real.sqrt (u 0)) := by rfl

/-- Arterial blood flow entropy flux `G(u) = ((1 / 2) q² / a + 3 κ a^(3/2)) (q / a)`. -/
def bfEntropyFlux (β ρ a₀ : ℝ) (u : Fin 2 → ℝ) : ℝ :=
  ((1 / 2 : ℝ) * u 1 ^ 2 / u 0 + 3 * bfKappa β ρ a₀ * (u 0 * Real.sqrt (u 0))) *
    (u 1 / u 0)

theorem bfEntropyFlux_def (β ρ a₀ : ℝ) (u : Fin 2 → ℝ) :
    bfEntropyFlux β ρ a₀ u =
      ((1 / 2 : ℝ) * u 1 ^ 2 / u 0 + 3 * bfKappa β ρ a₀ * (u 0 * Real.sqrt (u 0))) *
        (u 1 / u 0) := by rfl

/-- Arterial viscous dissipation rate `σ(u) = 2 (α / (α - 1)) ν v²`. -/
def bfViscousProduction (α ν : ℝ) (u : Fin 2 → ℝ) : ℝ :=
  2 * (α / (α - 1)) * ν * (u 1 / u 0) ^ 2

theorem bfViscousProduction_def (α ν : ℝ) (u : Fin 2 → ℝ) :
    bfViscousProduction α ν u = 2 * (α / (α - 1)) * ν * (u 1 / u 0) ^ 2 := by rfl

/-- Nonnegativity of `bfViscousProduction α ν u` for momentum profile `1 < α` and `0 ≤ ν`. -/
theorem bfViscousProduction_nonneg {α ν : ℝ} (hα : 1 < α) (hν : 0 ≤ ν) (u : Fin 2 → ℝ) :
    0 ≤ bfViscousProduction α ν u := by
  rw [bfViscousProduction_def]
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := by linarith
  positivity

/-- Arterial entropy is even across a reflective ghost boundary `(a, -q)ᵀ`. -/
@[simp]
theorem bfEntropy_reflectiveGhost (β ρ a₀ : ℝ) (u : Fin 2 → ℝ) :
    bfEntropy β ρ a₀ (reflectiveGhost u) = bfEntropy β ρ a₀ u := by
  simp [bfEntropy_def, reflectiveGhost_zero, reflectiveGhost_one]

/-- Arterial entropy flux is odd across a reflective ghost boundary `(a, -q)ᵀ`. -/
@[simp]
theorem bfEntropyFlux_reflectiveGhost (β ρ a₀ : ℝ) (u : Fin 2 → ℝ) :
    bfEntropyFlux β ρ a₀ (reflectiveGhost u) = -bfEntropyFlux β ρ a₀ u := by
  rw [bfEntropyFlux_def, bfEntropyFlux_def, reflectiveGhost_zero, reflectiveGhost_one]
  ring

/-- Vanishing of arterial entropy flux whenever fluid velocity `swVel u = 0`. -/
theorem bfEntropyFlux_of_vel_zero (β ρ a₀ : ℝ) {u : Fin 2 → ℝ} (hv : swVel u = 0) :
    bfEntropyFlux β ρ a₀ u = 0 := by
  rw [bfEntropyFlux_def, ← swVel_def, hv, mul_zero]

private theorem hasDerivAt_mul_sqrt {a : ℝ} (ha : 0 < a) :
    HasDerivAt (fun x : ℝ ↦ x * Real.sqrt x) ((3 / 2 : ℝ) * Real.sqrt a) a := by
  have hid : HasDerivAt (fun x : ℝ ↦ x) 1 a := hasDerivAt_id a
  have hmul := hid.mul (hid.sqrt ha.ne')
  convert hmul using 1
  have has : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  have hsq : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
  field_simp [has]
  rw [hsq]
  ring

private theorem convexOn_Ioi_mul_sqrt :
    ConvexOn ℝ (Ioi (0 : ℝ)) (fun x : ℝ ↦ x * Real.sqrt x) := by
  refine MonotoneOn.convexOn_of_deriv (convex_Ioi 0)
    (continuous_id.mul Real.continuous_sqrt).continuousOn ?_ ?_
  · rw [isOpen_Ioi.interior_eq]
    intro x hx
    exact (hasDerivAt_mul_sqrt hx).differentiableAt.differentiableWithinAt
  · rw [isOpen_Ioi.interior_eq]
    intro x hx y hy hxy
    rw [(hasDerivAt_mul_sqrt hx).deriv, (hasDerivAt_mul_sqrt hy).deriv]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hxy) (by norm_num)

/-- Convexity of the arterial entropy `bfEntropy β ρ a₀` on `{u : Fin 2 → ℝ | 0 < u 0}` for
`0 ≤ β`, `0 < ρ`, and `0 < a₀`. -/
theorem convexOn_bfEntropy {β ρ a₀ : ℝ} (hβ : 0 ≤ β) (hρ : 0 < ρ) (ha₀ : 0 < a₀) :
    ConvexOn ℝ {u : Fin 2 → ℝ | 0 < u 0} (bfEntropy β ρ a₀) := by
  refine ⟨convex_pos_first_coord, fun u hu w hw a b ha hb hab ↦ ?_⟩
  have hkin := (convexOn_swEntropy (g := 0) le_rfl).2 hu hw ha hb hab
  simp only [swEntropy_def, mul_zero, zero_mul, add_zero] at hkin
  have h32 := convexOn_Ioi_mul_sqrt.2 hu hw ha hb hab
  have hκ : 0 ≤ 2 * bfKappa β ρ a₀ := by
    rw [bfKappa_def]
    positivity
  have helast := mul_le_mul_of_nonneg_left h32 hκ
  simp only [bfEntropy_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hkin helast ⊢
  linarith

/-- Gradient `∇η(u) = (-(1 / 2) v² + 3 κ √a, v)ᵀ` of `bfEntropy β ρ a₀`. -/
def bfEntropyGrad (β ρ a₀ : ℝ) (u : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![-(1 / 2 : ℝ) * swVel u ^ 2 + 3 * bfKappa β ρ a₀ * Real.sqrt (u 0), swVel u]

theorem bfEntropyGrad_def (β ρ a₀ : ℝ) (u : Fin 2 → ℝ) :
    bfEntropyGrad β ρ a₀ u =
      ![-(1 / 2 : ℝ) * swVel u ^ 2 + 3 * bfKappa β ρ a₀ * Real.sqrt (u 0), swVel u] := by rfl

/-- Gradient `∇G(u) = (-v³ + (3 / 2) κ √a v, (3 / 2) v² + 3 κ √a)ᵀ` of `bfEntropyFlux β ρ a₀`. -/
def bfEntropyFluxGrad (β ρ a₀ : ℝ) (u : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![-swVel u ^ 3 + (3 / 2 : ℝ) * bfKappa β ρ a₀ * Real.sqrt (u 0) * swVel u,
    (3 / 2 : ℝ) * swVel u ^ 2 + 3 * bfKappa β ρ a₀ * Real.sqrt (u 0)]

theorem bfEntropyFluxGrad_def (β ρ a₀ : ℝ) (u : Fin 2 → ℝ) :
    bfEntropyFluxGrad β ρ a₀ u =
      ![-swVel u ^ 3 + (3 / 2 : ℝ) * bfKappa β ρ a₀ * Real.sqrt (u 0) * swVel u,
        (3 / 2 : ℝ) * swVel u ^ 2 + 3 * bfKappa β ρ a₀ * Real.sqrt (u 0)] := by rfl

@[simp, grind =]
theorem bfEntropyGrad_zero (β ρ a₀ : ℝ) (u : Fin 2 → ℝ) :
    bfEntropyGrad β ρ a₀ u 0 =
      -(1 / 2 : ℝ) * swVel u ^ 2 + 3 * bfKappa β ρ a₀ * Real.sqrt (u 0) := by rfl

@[simp, grind =]
theorem bfEntropyGrad_one (β ρ a₀ : ℝ) (u : Fin 2 → ℝ) :
    bfEntropyGrad β ρ a₀ u 1 = swVel u := by rfl

@[simp, grind =]
theorem bfEntropyFluxGrad_zero (β ρ a₀ : ℝ) (u : Fin 2 → ℝ) :
    bfEntropyFluxGrad β ρ a₀ u 0 =
      -swVel u ^ 3 + (3 / 2 : ℝ) * bfKappa β ρ a₀ * Real.sqrt (u 0) * swVel u := by rfl

@[simp, grind =]
theorem bfEntropyFluxGrad_one (β ρ a₀ : ℝ) (u : Fin 2 → ℝ) :
    bfEntropyFluxGrad β ρ a₀ u 1 =
      (3 / 2 : ℝ) * swVel u ^ 2 + 3 * bfKappa β ρ a₀ * Real.sqrt (u 0) := by rfl

/-- Fréchet derivative of `bfEntropy β ρ a₀` at any state `u` with `0 < u 0`. -/
theorem bfEntropy_hasFDerivAt (β ρ a₀ : ℝ) {u : Fin 2 → ℝ} (hu : 0 < u 0) :
    HasFDerivAt (bfEntropy β ρ a₀) (dotProductCLM (bfEntropyGrad β ρ a₀ u)) u := by
  have hP : HasDerivAt (fun a : ℝ ↦ 2 * bfKappa β ρ a₀ * (a * Real.sqrt a))
      (3 * bfKappa β ρ a₀ * Real.sqrt (u 0)) (u 0) := by
    convert! (hasDerivAt_mul_sqrt hu).const_mul (2 * bfKappa β ρ a₀) using 1
    ring
  exact barotropicEntropy_hasFDerivAt hu.ne' hP

/-- Fréchet derivative of `bfEntropyFlux β ρ a₀` at any state `u` with `0 < u 0`. -/
theorem bfEntropyFlux_hasFDerivAt (β ρ a₀ : ℝ) {u : Fin 2 → ℝ} (hu : 0 < u 0) :
    HasFDerivAt (bfEntropyFlux β ρ a₀) (dotProductCLM (bfEntropyFluxGrad β ρ a₀ u)) u := by
  have hQ : HasDerivAt (fun a : ℝ ↦ 3 * bfKappa β ρ a₀ * (a * Real.sqrt a))
      ((9 / 2 : ℝ) * bfKappa β ρ a₀ * Real.sqrt (u 0)) (u 0) := by
    convert! (hasDerivAt_mul_sqrt hu).const_mul (3 * bfKappa β ρ a₀) using 1
    ring
  convert! barotropicEntropyFlux_hasFDerivAt hu.ne' hQ using 1
  ext w
  simp only [dotProductCLM_apply, dotProduct, Fin.sum_univ_two, bfEntropyFluxGrad_zero,
    bfEntropyFluxGrad_one, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hu.ne']
  ring

/-- Smooth PDE arterial entropy balance: for solutions of
`∂_t U + ∂_x (bfFlux 1 β ρ a₀ U) = bfSource αFric ν U` with `0 < U t x 0`, `0 < a₀`, and
`ρ ≠ 0`, one has `∂_t η(U) + ∂_x G(U) = -bfViscousProduction αFric ν (U t x)` (hence `= 0`
in the inviscid limit `ν = 0`, and `≤ 0` whenever `1 < αFric` and `0 ≤ ν`). -/
theorem bfEntropy_pde_balance (β αFric ν : ℝ) {ρ a₀ : ℝ} (hρ : ρ ≠ 0) (ha₀ : 0 < a₀)
    {U : ℝ → ℝ → Fin 2 → ℝ} {t x : ℝ} {Ut Ux Fx : Fin 2 → ℝ} (hu : 0 < U t x 0)
    (hUt : HasDerivAt (fun s ↦ U s x) Ut t)
    (hUx : HasDerivAt (fun y ↦ U t y) Ux x)
    (hFx : HasDerivAt (fun y ↦ bfFlux 1 β ρ a₀ (U t y)) Fx x)
    (hpde : Ut + Fx = bfSource αFric ν (U t x)) :
    HasDerivAt (fun s ↦ bfEntropy β ρ a₀ (U s x)) (bfEntropyGrad β ρ a₀ (U t x) ⬝ᵥ Ut) t ∧
      HasDerivAt (fun y ↦ bfEntropyFlux β ρ a₀ (U t y))
        (bfEntropyFluxGrad β ρ a₀ (U t x) ⬝ᵥ Ux) x ∧
      bfEntropyGrad β ρ a₀ (U t x) ⬝ᵥ Ut + bfEntropyFluxGrad β ρ a₀ (U t x) ⬝ᵥ Ux =
        -bfViscousProduction αFric ν (U t x) := by
  have hηt := (bfEntropy_hasFDerivAt β ρ a₀ hu).comp_hasDerivAt t hUt
  rw [dotProductCLM_apply] at hηt
  have hGx := (bfEntropyFlux_hasFDerivAt β ρ a₀ hu).comp_hasDerivAt x hUx
  rw [dotProductCLM_apply] at hGx
  have hFx' := (bfFlux_hasFDerivAt 1 β ρ ha₀ hu).comp_hasDerivAt x hUx
  have hFx_eq : Fx = bfJacobian 1 β ρ a₀ (U t x 0) (swVel (U t x)) *ᵥ Ux := hFx.unique hFx'
  have hUt_eq : Ut = bfSource αFric ν (U t x) -
      bfJacobian 1 β ρ a₀ (U t x 0) (swVel (U t x)) *ᵥ Ux :=
    eq_sub_of_add_eq (hFx_eq ▸ hpde)
  refine ⟨hηt, hGx, ?_⟩
  have hpi : (1 / ρ) * bfIntegratedPressureDeriv β a₀ (U t x 0) =
      (3 / 2 : ℝ) * bfKappa β ρ a₀ * Real.sqrt (U t x 0) := by
    rw [bfIntegratedPressureDeriv_def, bfKappa_def]
    have ha₀s : Real.sqrt a₀ ≠ 0 := (Real.sqrt_pos.mpr ha₀).ne'
    field_simp [hρ, ha₀s]
  rw [hUt_eq]
  simp only [dotProduct, Fin.sum_univ_two, Matrix.mulVec, Pi.sub_apply, bfEntropyGrad_zero,
    bfEntropyGrad_one, bfEntropyFluxGrad_zero, bfEntropyFluxGrad_one, bfJacobian_00,
    bfJacobian_01, bfJacobian_10, bfJacobian_11, bfSource_zero, bfSource_one,
    bfViscousProduction_def, hpi, swVel_def]
  ring

/-- Two-artery network total entropy dissipation under external no-flux boundary conditions,
junction flow conservation, and arterial pressure continuity. -/
theorem bfEntropy_twoArtery_dissipation (pRef : ℝ) {β ρ a₀ LL LR t : ℝ} (hβ : β ≠ 0)
    (ha₀ : 0 < a₀) (ht : 0 ≤ t) (UL UR : ℝ → ℝ → Fin 2 → ℝ)
    (hL_ineq : (∫ x in 0..LL, bfEntropy β ρ a₀ (UL t x)) -
        (∫ x in 0..LL, bfEntropy β ρ a₀ (UL 0 x)) ≤
      -∫ s in 0..t, (bfEntropyFlux β ρ a₀ (UL s LL) - bfEntropyFlux β ρ a₀ (UL s 0)))
    (hR_ineq : (∫ x in 0..LR, bfEntropy β ρ a₀ (UR t x)) -
        (∫ x in 0..LR, bfEntropy β ρ a₀ (UR 0 x)) ≤
      -∫ s in 0..t, (bfEntropyFlux β ρ a₀ (UR s LR) - bfEntropyFlux β ρ a₀ (UR s 0)))
    (hbcL : ∀ s ∈ Icc 0 t, swVel (UL s 0) = 0)
    (hbcR : ∀ s ∈ Icc 0 t, swVel (UR s LR) = 0)
    (hposL : ∀ s ∈ Icc 0 t, 0 ≤ UL s LL 0)
    (hposR : ∀ s ∈ Icc 0 t, 0 ≤ UR s 0 0)
    (hmass : ∀ s ∈ Icc 0 t, UL s LL 1 = UR s 0 1)
    (hpress : ∀ s ∈ Icc 0 t, IsBFPressureContinuous pRef β a₀ pRef β a₀ (UL s LL) (UR s 0)) :
    (∫ x in 0..LL, bfEntropy β ρ a₀ (UL t x)) + (∫ x in 0..LR, bfEntropy β ρ a₀ (UR t x)) ≤
      (∫ x in 0..LL, bfEntropy β ρ a₀ (UL 0 x)) +
        (∫ x in 0..LR, bfEntropy β ρ a₀ (UR 0 x)) :=
  twoBranch_dissipation_of_flux_cancel ht hL_ineq hR_ineq
    (fun s hs ↦ bfEntropyFlux_of_vel_zero β ρ a₀ (hbcL s hs))
    (fun s hs ↦ bfEntropyFlux_of_vel_zero β ρ a₀ (hbcR s hs))
    (fun s hs ↦ by
      have ha := (isBFPressureContinuous_same_iff_area_eq pRef hβ ha₀
        (hposL s hs) (hposR s hs)).mp (hpress s hs)
      have hu_eq : UL s LL = UR s 0 := by
        ext i; revert i; rw [Fin.forall_fin_two]; exact ⟨ha, hmass s hs⟩
      rw [hu_eq])

/-- Exact smooth subcritical compression solution `U(t, x) = ((1 - t)⁻¹, -x ((1 - t)⁻¹)²)ᵀ` on
`{t < 1} × ℝ` of the inviscid arterial blood flow system (`ν = 0`), showing that subtracting
`(a₀ √a₀) κ v` from `bfEntropyFlux` violates `∂_t η + ∂_x G ≤ 0` at `(0, 0)`. -/
theorem counterexample_bfEntropyFlux_spurious_term :
    let β := (3 : ℝ)
    let ρ := (1 : ℝ)
    let a₀ := (1 : ℝ)
    let U : ℝ → ℝ → Fin 2 → ℝ := fun t x ↦ ![(1 - t)⁻¹, -x * (1 - t)⁻¹ ^ 2]
    let paperFlux : (Fin 2 → ℝ) → ℝ := fun u ↦
      bfEntropyFlux β ρ a₀ u - (a₀ * Real.sqrt a₀) * bfKappa β ρ a₀ * swVel u
    IsSubcriticalBF β ρ a₀ (U 0 0 0) (swVel (U 0 0)) ∧
      (∀ t < 1, ∀ x : ℝ, 0 < U t x 0 ∧
        ∃ Ut Fx : Fin 2 → ℝ,
          HasDerivAt (fun s ↦ U s x) Ut t ∧
          HasDerivAt (fun y ↦ bfFlux 1 β ρ a₀ (U t y)) Fx x ∧
          Ut + Fx = 0) ∧
      ¬ (deriv (fun s ↦ bfEntropy β ρ a₀ (U s 0)) 0 +
          deriv (fun y ↦ paperFlux (U 0 y)) 0 ≤ 0) := by
  intro β ρ a₀ U paperFlux
  refine ⟨?_, ?_, ?_⟩
  · simp only [isSubcriticalBF_iff, bfMoensKorteweg_def, bfIntegratedPressureDeriv_def, U,
      swVel_def, Matrix.cons_val_zero, Matrix.cons_val_one, β, ρ, a₀]
    norm_num
  · intro t ht x
    have hpos : 0 < 1 - t := sub_pos.mpr ht
    have hne : 1 - t ≠ 0 := hpos.ne'
    refine ⟨inv_pos.mpr hpos, ![(1 - t)⁻¹ ^ 2, -2 * x * (1 - t)⁻¹ ^ 3],
      ![-((1 - t)⁻¹ ^ 2), 2 * x * (1 - t)⁻¹ ^ 3], ?_, ?_, ?_⟩
    · have h0 : HasDerivAt (fun s : ℝ ↦ (1 - s)⁻¹) ((1 - t)⁻¹ ^ 2) t := by
        convert! ((hasDerivAt_id t).const_sub (1 : ℝ)).inv hne using 1
        simp only [id_eq]; field_simp [hne]
      have h1 : HasDerivAt (fun s : ℝ ↦ -x * (1 - s)⁻¹ ^ 2) (-2 * x * (1 - t)⁻¹ ^ 3) t := by
        convert! (h0.fun_mul h0).const_mul (-x) using 1 <;> [ext s; skip] <;> ring
      refine hasDerivAt_pi.mpr fun i ↦ ?_
      revert i; rw [Fin.forall_fin_two]; exact ⟨h0, h1⟩
    · have hq : HasDerivAt (fun y : ℝ ↦ -y * (1 - t)⁻¹ ^ 2) (-((1 - t)⁻¹ ^ 2)) x := by
        convert! ((hasDerivAt_id x).neg).mul_const ((1 - t)⁻¹ ^ 2) using 1; ring
      have hmom : HasDerivAt
          (fun y : ℝ ↦ 1 * (-y * (1 - t)⁻¹ ^ 2) ^ 2 / (1 - t)⁻¹ +
            1 / 1 * bfIntegratedPressure 3 1 (1 - t)⁻¹)
          (2 * x * (1 - t)⁻¹ ^ 3) x := by
        have hsq := ((hq.fun_mul hq).const_mul (1 : ℝ)).div_const (1 - t)⁻¹
        convert! hsq.add_const (1 / 1 * bfIntegratedPressure 3 1 (1 - t)⁻¹) using 1
        · ext y; ring
        · field_simp [hne]; ring
      refine hasDerivAt_pi.mpr fun i ↦ ?_
      revert i; rw [Fin.forall_fin_two]
      refine ⟨?_, ?_⟩
      · simpa only [bfFlux_zero, U, Matrix.cons_val_one, Matrix.cons_val_zero] using hq
      · simpa only [bfFlux_one, U, β, ρ, a₀, Matrix.cons_val_one, Matrix.cons_val_zero] using hmom
    · ext i; revert i; rw [Fin.forall_fin_two]; simp
  · have hη : HasDerivAt (fun s ↦ bfEntropy β ρ a₀ (U s 0)) 3 0 := by
      have hUt0 : HasDerivAt (fun s ↦ U s 0) ![1, 0] 0 := by
        have h0 : HasDerivAt (fun s : ℝ ↦ (1 - s)⁻¹) 1 0 := by
          convert! ((hasDerivAt_id (0 : ℝ)).const_sub (1 : ℝ)).inv (by norm_num) using 1
          norm_num
        refine hasDerivAt_pi.mpr fun i ↦ ?_
        revert i; rw [Fin.forall_fin_two]
        exact ⟨h0, by simpa [U] using hasDerivAt_const (0 : ℝ) (0 : ℝ)⟩
      have hpos0 : 0 < U 0 0 0 := by simp [U]
      have hcomp := (bfEntropy_hasFDerivAt β ρ a₀ hpos0).comp_hasDerivAt
        (f := fun s ↦ U s 0) (0 : ℝ) hUt0
      convert! hcomp using 1
      simp only [dotProductCLM_apply, dotProduct, Fin.sum_univ_two, bfEntropyGrad_zero,
        bfEntropyGrad_one, bfKappa_def, swVel_def, U, β, ρ, a₀, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      norm_num
    have hG : HasDerivAt (fun y ↦ paperFlux (U 0 y)) (-2) 0 := by
      rw [show (fun y : ℝ ↦ paperFlux (U 0 y)) = fun y : ℝ ↦ -(1 / 2 : ℝ) * y ^ 3 - 2 * y from by
        ext y; simp only [paperFlux, bfEntropyFlux_def, bfKappa_def, swVel_def, U, β, ρ, a₀,
          Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num; ring]
      convert! (((hasDerivAt_pow 3 (0 : ℝ)).const_mul (-(1 / 2 : ℝ))).fun_sub
        ((hasDerivAt_id (0 : ℝ)).const_mul 2)) using 1
      norm_num
    rw [hη.deriv, hG.deriv]; norm_num

/-- Global smooth subcritical solution `U(t, x) = (1, -2 exp(-4 t))ᵀ` on `ℝ²` of the viscous
arterial blood flow conservation law `∂_t U + ∂_x (bfFlux α β ρ a₀ U) = bfSource α ν U`,
refuting the cubic viscous right-hand side `∂_t η(U) + ∂_x G(U) ≤ σ(U) v` at `(0, 0)`. -/
theorem counterexample_bfViscous_cubic_rhs :
    let α := (2 : ℝ)
    let β := (18 : ℝ)
    let ρ := (1 : ℝ)
    let a₀ := (1 : ℝ)
    let ν := (1 : ℝ)
    let U : ℝ → ℝ → Fin 2 → ℝ := fun t _ ↦ ![1, -2 * Real.exp (-4 * t)]
    1 < α ∧ 0 < ν ∧
      IsSubcriticalBF β ρ a₀ (U 0 0 0) (swVel (U 0 0)) ∧
      (∀ t x : ℝ, 0 < U t x 0 ∧
        ∃ Ut Fx : Fin 2 → ℝ,
          HasDerivAt (fun s ↦ U s x) Ut t ∧
          HasDerivAt (fun y ↦ bfFlux α β ρ a₀ (U t y)) Fx x ∧
          Ut + Fx = bfSource α ν (U t x)) ∧
      ¬ (deriv (fun s ↦ bfEntropy β ρ a₀ (U s 0)) 0 +
          deriv (fun y ↦ bfEntropyFlux β ρ a₀ (U 0 y)) 0 ≤
          bfViscousProduction α ν (U 0 0) * swVel (U 0 0)) := by
  intro α β ρ a₀ ν U
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_⟩
  · simp only [isSubcriticalBF_iff, bfMoensKorteweg_def, bfIntegratedPressureDeriv_def, U,
      swVel_def, Matrix.cons_val_zero, Matrix.cons_val_one, β, ρ, a₀, mul_zero, Real.exp_zero]
    rw [show 1 / (1 : ℝ) * (18 * Real.sqrt 1 / (2 * Real.sqrt 1)) = 3 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  · intro t x
    refine ⟨by simp [U], ![0, 8 * Real.exp (-4 * t)], 0, ?_,
      hasDerivAt_const x (bfFlux α β ρ a₀ ![1, -2 * Real.exp (-4 * t)]), ?_⟩
    · have hexp : HasDerivAt (fun s : ℝ ↦ -2 * Real.exp (-4 * s)) (8 * Real.exp (-4 * t)) t := by
        convert! (((hasDerivAt_id t).const_mul (-4 : ℝ)).exp).const_mul (-2 : ℝ) using 1
        simp only [id_eq]; ring
      refine hasDerivAt_pi.mpr fun i ↦ ?_
      revert i; rw [Fin.forall_fin_two]; exact ⟨hasDerivAt_const t 1, hexp⟩
    · ext i; revert i; rw [Fin.forall_fin_two]
      simp only [Pi.add_apply, Pi.zero_apply, add_zero, bfSource_zero, bfSource_one, U, α, ν,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨trivial, by ring⟩
  · have hη : HasDerivAt (fun s ↦ bfEntropy β ρ a₀ (U s 0)) (-16) 0 := by
      rw [show (fun s : ℝ ↦ bfEntropy β ρ a₀ (U s 0)) =
          fun s : ℝ ↦ 2 * Real.exp (-8 * s) + 12 from by
        ext s
        simp only [bfEntropy_def, bfKappa_def, U, β, ρ, a₀, Matrix.cons_val_zero,
          Matrix.cons_val_one, Real.sqrt_one]
        rw [show (-2 * Real.exp (-4 * s)) ^ 2 = 4 * (Real.exp (-4 * s) * Real.exp (-4 * s)) by
          ring, ← Real.exp_add, show -4 * s + -4 * s = -8 * s by ring]
        ring]
      convert! ((((hasDerivAt_id (0 : ℝ)).const_mul (-8 : ℝ)).exp).const_mul (2 : ℝ)).add_const
        (12 : ℝ) using 1
      simp only [id_eq, mul_zero, Real.exp_zero]; norm_num
    have hG : HasDerivAt (fun y ↦ bfEntropyFlux β ρ a₀ (U 0 y)) 0 0 :=
      hasDerivAt_const (0 : ℝ) (bfEntropyFlux β ρ a₀ ![1, -2 * Real.exp (-4 * 0)])
    rw [hη.deriv, hG.deriv]
    simp only [bfViscousProduction_def, swVel_def, U, α, ν, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_zero, Real.exp_zero]
    norm_num

end BloodFlowEntropy

/-! ### 5. Joint-Hypothesis Non-Vacuity Witnesses -/

section Witnesses

private theorem isNoFluxBoundaryAt_const_zero (x₀ : ℝ) :
    IsNoFluxBoundaryAt (fun _ _ ↦ (![2, 0] : Fin 2 → ℝ)) x₀ := by
  rw [isNoFluxBoundaryAt_iff]
  exact fun _ _ ↦ ⟨by simp, by simp [swVel_def]⟩

private theorem swTopoEntropy_lakeAtRest_ineq {g t L c zx : ℝ} (ht : 0 ≤ t) (hL : 0 ≤ L)
    (z : ℝ → ℝ) (hz : ∀ x, HasDerivAt z zx x)
    (hpos : ∀ x ∈ Icc 0 L, c - z x ≠ 0) :
    let U : ℝ → ℝ → Fin 2 → ℝ := fun _ x ↦ ![c - z x, 0]
    (∫ x in 0..L, swTopoEntropy g (z x) (U t x)) -
        (∫ x in 0..L, swTopoEntropy g (z x) (U 0 x)) ≤
      -∫ s in 0..t, (swTopoEntropyFlux g (z L) (U s L) -
        swTopoEntropyFlux g (z 0) (U s 0)) := by
  intro U
  have hz_cont : Continuous z := continuous_iff_continuousAt.mpr fun x ↦ (hz x).continuousAt
  have hη_cont : ContinuousOn
      (Function.uncurry fun s x ↦ swTopoEntropy g (z x) (U s x)) (Icc 0 t ×ˢ Icc 0 L) := by
    rw [show (Function.uncurry fun s x ↦ swTopoEntropy g (z x) (U s x)) =
        fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) * g * (c - z p.2) ^ 2 + g * (c - z p.2) * z p.2 from by
      ext p; simp [Function.uncurry, swTopoEntropy_def, swEntropy_def, U]]
    exact ((continuous_const.mul ((continuous_const.sub (hz_cont.comp continuous_snd)).pow 2)).add
      ((continuous_const.mul (continuous_const.sub (hz_cont.comp continuous_snd))).mul
        (hz_cont.comp continuous_snd))).continuousOn
  have hG_cont : ContinuousOn
      (Function.uncurry fun s x ↦ swTopoEntropyFlux g (z x) (U s x)) (Icc 0 t ×ˢ Icc 0 L) := by
    rw [show (Function.uncurry fun s x ↦ swTopoEntropyFlux g (z x) (U s x)) =
        fun _ : ℝ × ℝ ↦ (0 : ℝ) from by
      ext p; simp [Function.uncurry, swTopoEntropyFlux_def, swEntropyFlux_def, U]]
    exact continuousOn_const
  have hpde : ∀ s ∈ Icc 0 t, ∀ x ∈ Icc 0 L,
      HasDerivAt (fun τ ↦ swTopoEntropy g (z x) (U τ x)) 0 s ∧
      HasDerivAt (fun y ↦ swTopoEntropyFlux g (z y) (U s y)) 0 x := by
    intro s _ x hx
    have hUx0 : HasDerivAt (fun y ↦ c - z y) (-zx) x := by
      simpa using (hasDerivAt_const x c).fun_sub (hz x)
    have hUx : HasDerivAt (fun y ↦ U s y) ![-zx, 0] x := by
      refine hasDerivAt_pi.mpr fun i ↦ ?_
      revert i; rw [Fin.forall_fin_two]; exact ⟨hUx0, hasDerivAt_const x 0⟩
    have hFx1 : HasDerivAt (fun y ↦ (1 / 2 : ℝ) * g * (c - z y) ^ 2) (-g * (c - z x) * zx) x :=
      ((hUx0.pow 2).const_mul ((1 / 2 : ℝ) * g)).congr_deriv (by ring)
    have hFx : HasDerivAt (fun y ↦ swFlux g (U s y)) ![0, -g * (c - z x) * zx] x := by
      rw [show (fun y ↦ swFlux g (U s y)) =
          fun y ↦ ![0, (1 / 2 : ℝ) * g * (c - z y) ^ 2] from by
        ext y i; revert i; rw [Fin.forall_fin_two]
        simp only [PDE.ShallowWater.swFlux_zero, PDE.ShallowWater.swFlux_one,
          Matrix.cons_val_zero, Matrix.cons_val_one, U]
        exact ⟨trivial, by ring⟩]
      refine hasDerivAt_pi.mpr fun i ↦ ?_
      revert i; rw [Fin.forall_fin_two]; exact ⟨hasDerivAt_const x 0, hFx1⟩
    have hsrc : (0 : Fin 2 → ℝ) + ![0, -g * (c - z x) * zx] = swTopographySource g zx (U s x) := by
      ext i; revert i; rw [Fin.forall_fin_two]; simp [U]
    have hbal := swTopoEntropy_pde_balance g (hpos x hx) (hz x) (hasDerivAt_const s (U s x))
      hUx hFx hsrc
    have hη0 : swEntropyGrad g (U s x) ⬝ᵥ (0 : Fin 2 → ℝ) + g * (0 : Fin 2 → ℝ) 0 * z x = 0 := by
      simp
    have hGx0 : swEntropyFluxGrad g (U s x) ⬝ᵥ ![-zx, 0] +
        g * ((![-zx, 0] : Fin 2 → ℝ) 1 * z x + U s x 1 * zx) = 0 := by linarith [hbal.2.2, hη0]
    exact ⟨hη0 ▸ hbal.1, hGx0 ▸ hbal.2.1⟩
  exact canal_integral_entropy_le_of_hasDerivAt ht hL hη_cont hG_cont
    continuousOn_const continuousOn_const
    (fun x hx s hs ↦ (hpde s hs x hx).1) (fun s hs x hx ↦ (hpde s hs x hx).2)
    (fun _ _ _ _ ↦ by norm_num)

/-- Joint-hypothesis witness instantiating `swEntropy_singleCanal_dissipation` and
`swEntropy_twoCanal_dissipation` (via `swEntropy_pde_balance`,
`canal_integral_entropy_le_of_hasDerivAt`, and `swEntropyFlux_sub_eq_zero_of_junction`) on
positive smooth stationary shallow water data satisfying `IsNoFluxBoundaryAt`,
`IsMassConservedJunction`, and `IsSWPressureContinuous`. -/
theorem witness_swEntropy_singleAndTwoCanal_dissipation :
    let g := (1 : ℝ)
    let LL := (2 : ℝ)
    let LR := (3 : ℝ)
    let t := (1 : ℝ)
    let UL : ℝ → ℝ → Fin 2 → ℝ := fun _ _ ↦ ![2, 0]
    let UR : ℝ → ℝ → Fin 2 → ℝ := fun _ _ ↦ ![2, 0]
    0 < g ∧ 0 < LL ∧ 0 < LR ∧ 0 < t ∧
      (∀ s x, 0 < UL s x 0 ∧ 0 < UR s x 0) ∧
      IsNoFluxBoundaryAt UL 0 ∧ IsNoFluxBoundaryAt UL LL ∧
      IsNoFluxBoundaryAt UR 0 ∧ IsNoFluxBoundaryAt UR LR ∧
      (∀ s ∈ Icc 0 t,
        IsMassConservedJunction ![1] ![1] ![UL s LL] ![UR s 0] ∧
        IsSWPressureContinuous g (UL s LL) (UR s 0) ∧
        swEntropyFlux g (UL s LL) - swEntropyFlux g (UR s 0) = 0) ∧
      ((∫ x in 0..LL, swEntropy g (UL t x)) ≤ ∫ x in 0..LL, swEntropy g (UL 0 x)) ∧
      ((∫ x in 0..LL, swEntropy g (UL t x)) + (∫ x in 0..LR, swEntropy g (UR t x)) ≤
        (∫ x in 0..LL, swEntropy g (UL 0 x)) + (∫ x in 0..LR, swEntropy g (UR 0 x))) := by
  intro g LL LR t UL UR
  have hpos : ∀ s x, 0 < UL s x 0 ∧ 0 < UR s x 0 := fun _ _ ↦ by simp [UL, UR]
  have hbcL0 : IsNoFluxBoundaryAt UL 0 := isNoFluxBoundaryAt_const_zero 0
  have hbcLL : IsNoFluxBoundaryAt UL LL := isNoFluxBoundaryAt_const_zero LL
  have hbcRLR : IsNoFluxBoundaryAt UR LR := isNoFluxBoundaryAt_const_zero LR
  have hpress : ∀ s ∈ Icc 0 t, IsSWPressureContinuous g (UL s LL) (UR s 0) :=
    fun _ _ ↦ by simp [isSWPressureContinuous_iff, UL, UR]
  have hL_ineq : (∫ x in 0..LL, swEntropy g (UL t x)) - (∫ x in 0..LL, swEntropy g (UL 0 x)) ≤
      -∫ s in 0..t, (swEntropyFlux g (UL s LL) - swEntropyFlux g (UL s 0)) := by
    simp [UL, intervalIntegral.integral_zero]
  have hR_ineq : (∫ x in 0..LR, swEntropy g (UR t x)) - (∫ x in 0..LR, swEntropy g (UR 0 x)) ≤
      -∫ s in 0..t, (swEntropyFlux g (UR s LR) - swEntropyFlux g (UR s 0)) := by
    simp [UR, intervalIntegral.integral_zero]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, hpos,
    hbcL0, hbcLL, isNoFluxBoundaryAt_const_zero 0, hbcRLR,
    fun s hs ↦ ⟨by simp [UL, UR], hpress s hs, swEntropyFlux_sub_eq_zero_of_junction
      (by norm_num [g]) (hpos s LL).1.le (hpos s 0).2.le rfl (hpress s hs)⟩,
    swEntropy_singleCanal_dissipation (by norm_num [t]) UL hL_ineq hbcL0 hbcLL,
    swEntropy_twoCanal_dissipation (by norm_num [g]) (by norm_num [t]) UL UR hL_ineq hR_ineq
      (fun s hs ↦ ((isNoFluxBoundaryAt_iff UL 0).mp hbcL0 s hs.1).2)
      (fun s hs ↦ ((isNoFluxBoundaryAt_iff UR LR).mp hbcRLR s hs.1).2)
      (fun s _ ↦ (hpos s LL).1.le) (fun s _ ↦ (hpos s 0).2.le) (fun _ _ ↦ rfl) hpress⟩

/-- Joint-hypothesis witness instantiating `swTopoEntropy_twoCanal_dissipation` (via
`swTopoEntropy_pde_balance` and `canal_integral_entropy_le_of_hasDerivAt`) on a non-flat smooth
lake-at-rest profile with continuous junction bottom elevation `zL LL = zR 0`. -/
theorem witness_swTopoEntropy_twoCanal_dissipation :
    let g := (1 : ℝ)
    let LL := (2 : ℝ)
    let LR := (3 : ℝ)
    let t := (1 : ℝ)
    let zL : ℝ → ℝ := fun x ↦ 1 + x
    let zR : ℝ → ℝ := fun x ↦ 3 - x
    let UL : ℝ → ℝ → Fin 2 → ℝ := fun _ x ↦ ![4 - zL x, 0]
    let UR : ℝ → ℝ → Fin 2 → ℝ := fun _ x ↦ ![4 - zR x, 0]
    0 < g ∧ 0 < LL ∧ 0 < LR ∧ 0 < t ∧
      zL 0 ≠ zL LL ∧ zR 0 ≠ zR LR ∧ zL LL = zR 0 ∧
      (∀ s ∈ Icc 0 t, ∀ x ∈ Icc 0 LL, 0 < UL s x 0) ∧
      (∀ s ∈ Icc 0 t, ∀ x ∈ Icc 0 LR, 0 < UR s x 0) ∧
      (∀ s ∈ Icc 0 t,
        IsMassConservedJunction ![1] ![1] ![UL s LL] ![UR s 0] ∧
        IsSWPressureContinuous g (UL s LL) (UR s 0)) ∧
      ((∫ x in 0..LL, swTopoEntropy g (zL x) (UL t x)) +
          (∫ x in 0..LR, swTopoEntropy g (zR x) (UR t x)) ≤
        (∫ x in 0..LL, swTopoEntropy g (zL x) (UL 0 x)) +
          (∫ x in 0..LR, swTopoEntropy g (zR x) (UR 0 x))) := by
  intro g LL LR t zL zR UL UR
  have ht : 0 ≤ t := by norm_num [t]
  have hLL : 0 ≤ LL := by norm_num [LL]
  have hLR : 0 ≤ LR := by norm_num [LR]
  have hposL : ∀ s ∈ Icc 0 t, ∀ x ∈ Icc 0 LL, 0 < UL s x 0 :=
    fun _ _ x hx ↦ by dsimp only [UL, zL, Matrix.cons_val_zero]; linarith [hx.2]
  have hposR : ∀ s ∈ Icc 0 t, ∀ x ∈ Icc 0 LR, 0 < UR s x 0 :=
    fun _ _ x hx ↦ by dsimp only [UR, zR, Matrix.cons_val_zero]; linarith [hx.1]
  have hpress : ∀ s ∈ Icc 0 t, IsSWPressureContinuous g (UL s LL) (UR s 0) :=
    fun _ _ ↦ by simp [isSWPressureContinuous_iff, UL, UR, zL, zR, LL, g]; norm_num
  have hL_ineq := swTopoEntropy_lakeAtRest_ineq (g := g) (c := 4) (zx := 1) ht hLL zL
    (fun x ↦ by simpa using (hasDerivAt_id x).const_add (1 : ℝ))
    (fun x hx ↦ (hposL 0 (left_mem_Icc.mpr ht) x hx).ne')
  have hR_ineq := swTopoEntropy_lakeAtRest_ineq (g := g) (c := 4) (zx := -1) ht hLR zR
    (fun x ↦ by simpa using (hasDerivAt_const x (3 : ℝ)).fun_sub (hasDerivAt_id x))
    (fun x hx ↦ (hposR 0 (left_mem_Icc.mpr ht) x hx).ne')
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num [zL, LL], by norm_num [zR, LR], by norm_num [zL, zR, LL], hposL, hposR,
    fun s hs ↦ ⟨by simp [UL, UR], hpress s hs⟩, ?_⟩
  exact swTopoEntropy_twoCanal_dissipation (by norm_num [g]) ht zL zR UL UR
    (by norm_num [zL, zR, LL]) hL_ineq hR_ineq (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun s hs ↦ (hposL s hs LL (right_mem_Icc.mpr hLL)).le)
    (fun s hs ↦ (hposR s hs 0 (left_mem_Icc.mpr hLR)).le) (fun _ _ ↦ rfl) hpress

/-- Joint-hypothesis witness instantiating `bfEntropy_twoArtery_dissipation` (via
`bfEntropy_pde_balance`, `bfViscousProduction_nonneg`, and
`canal_integral_entropy_le_of_hasDerivAt`) on positive smooth 2-artery blood flow data satisfying
`IsBFPressureContinuous`, `IsMassConservedJunction`, and `IsNoFluxBoundaryAt`. -/
theorem witness_bfEntropy_twoArtery_dissipation :
    let pRef := (0 : ℝ)
    let β := (2 : ℝ)
    let ρ := (1 : ℝ)
    let a₀ := (1 : ℝ)
    let LL := (2 : ℝ)
    let LR := (3 : ℝ)
    let t := (1 : ℝ)
    let UL : ℝ → ℝ → Fin 2 → ℝ := fun _ _ ↦ ![2, 0]
    let UR : ℝ → ℝ → Fin 2 → ℝ := fun _ _ ↦ ![2, 0]
    0 < β ∧ 0 < ρ ∧ 0 < a₀ ∧ 0 < LL ∧ 0 < LR ∧ 0 < t ∧
      (∀ s x, 0 < UL s x 0 ∧ 0 < UR s x 0) ∧
      IsNoFluxBoundaryAt UL 0 ∧ IsNoFluxBoundaryAt UL LL ∧
      IsNoFluxBoundaryAt UR 0 ∧ IsNoFluxBoundaryAt UR LR ∧
      (∀ s ∈ Icc 0 t,
        IsMassConservedJunction ![1] ![1] ![UL s LL] ![UR s 0] ∧
        IsBFPressureContinuous pRef β a₀ pRef β a₀ (UL s LL) (UR s 0)) ∧
      ((∫ x in 0..LL, bfEntropy β ρ a₀ (UL t x)) +
          (∫ x in 0..LR, bfEntropy β ρ a₀ (UR t x)) ≤
        (∫ x in 0..LL, bfEntropy β ρ a₀ (UL 0 x)) +
          (∫ x in 0..LR, bfEntropy β ρ a₀ (UR 0 x))) := by
  intro pRef β ρ a₀ LL LR t UL UR
  have hpos : ∀ s x, 0 < UL s x 0 ∧ 0 < UR s x 0 := fun _ _ ↦ by simp [UL, UR]
  have hbcL0 : IsNoFluxBoundaryAt UL 0 := isNoFluxBoundaryAt_const_zero 0
  have hbcRLR : IsNoFluxBoundaryAt UR LR := isNoFluxBoundaryAt_const_zero LR
  have hpress : ∀ s ∈ Icc 0 t, IsBFPressureContinuous pRef β a₀ pRef β a₀ (UL s LL) (UR s 0) :=
    fun _ _ ↦ by simp [isBFPressureContinuous_iff, UL, UR]
  have hL_ineq : (∫ x in 0..LL, bfEntropy β ρ a₀ (UL t x)) -
        (∫ x in 0..LL, bfEntropy β ρ a₀ (UL 0 x)) ≤
      -∫ s in 0..t, (bfEntropyFlux β ρ a₀ (UL s LL) - bfEntropyFlux β ρ a₀ (UL s 0)) := by
    simp [UL, intervalIntegral.integral_zero]
  have hR_ineq : (∫ x in 0..LR, bfEntropy β ρ a₀ (UR t x)) -
        (∫ x in 0..LR, bfEntropy β ρ a₀ (UR 0 x)) ≤
      -∫ s in 0..t, (bfEntropyFlux β ρ a₀ (UR s LR) - bfEntropyFlux β ρ a₀ (UR s 0)) := by
    simp [UR, intervalIntegral.integral_zero]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, hpos,
    hbcL0, isNoFluxBoundaryAt_const_zero LL, isNoFluxBoundaryAt_const_zero 0, hbcRLR,
    fun s hs ↦ ⟨by simp [UL, UR], hpress s hs⟩, ?_⟩
  exact bfEntropy_twoArtery_dissipation pRef (by norm_num [β]) (by norm_num [a₀])
    (by norm_num [t]) UL UR hL_ineq hR_ineq
    (fun s hs ↦ ((isNoFluxBoundaryAt_iff UL 0).mp hbcL0 s hs.1).2)
    (fun s hs ↦ ((isNoFluxBoundaryAt_iff UR LR).mp hbcRLR s hs.1).2)
    (fun s _ ↦ (hpos s LL).1.le) (fun s _ ↦ (hpos s 0).2.le) (fun _ _ ↦ rfl) hpress

/-- Joint-hypothesis witness instantiating `swEntropyFlux_weighted_eq_of_energy_continuous` and
`IsMassConservedJunction` on a nontrivial positive width-jump junction state (`αL ≠ αR`,
`uL 1 ≠ 0`, `uL 0 ≠ uR 0`) satisfying `IsSWEnergyContinuous`. -/
theorem witness_swEntropyFlux_weighted_energy_junction :
    let g := (1 : ℝ)
    let αL := (5 : ℝ)
    let αR := (4 : ℝ)
    let uL : Fin 2 → ℝ := ![4, 4]
    let uR : Fin 2 → ℝ := ![5 / 2, 5]
    0 < g ∧ 0 < αL ∧ 0 < αR ∧ αL ≠ αR ∧
      0 < uL 0 ∧ 0 < uR 0 ∧ uL 0 ≠ uR 0 ∧ uL 1 ≠ 0 ∧ uR 1 ≠ 0 ∧
      IsMassConservedJunction ![αL] ![αR] ![uL] ![uR] ∧
      IsSWEnergyContinuous g uL uR ∧
      αL * swEntropyFlux g uL = αR * swEntropyFlux g uR := by
  intro g αL αR uL uR
  have hmass_eq : αL * uL 1 = αR * uR 1 := by norm_num [αL, αR, uL, uR]
  have henergy : IsSWEnergyContinuous g uL uR := by
    simp [isSWEnergyContinuous_iff, swVel_def, uL, uR, g]; norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num [uL], by norm_num [uR],
    by norm_num [uL, uR], by norm_num [uL], by norm_num [uR],
    (isMassConservedJunction_twoCanal_iff αL αR uL uR).mpr hmass_eq, henergy,
    swEntropyFlux_weighted_eq_of_energy_continuous (by norm_num) (by norm_num [uL])
      (by norm_num [uR]) hmass_eq henergy⟩

end Witnesses

end Papers.arxiv_2512_02989
