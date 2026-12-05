module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sigifredo Herrón, Emer Lopera, and Diana
   Sánchez, "Nonexistence of positive radial solutions for semipositone φ-Laplacian problems with
   superlinear reaction term", arXiv:2508.05930 (HLS_Nonexistence-phi-Laplace.tex),
   https://arxiv.org/abs/2508.05930. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors or copyright holders is implied. See README.md. -/

public import Papers.arxiv_2508_05930.RadialSolutions

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Energy Functional, Monotonicity, and Central Lower Bound

This module formalizes the weight primitive $\Phi(t) = \int_0^t \varphi(s)\,ds$, the radial
energy functional $E(r)$ associated with the radial $\varphi$-Laplacian ODE, its pointwise
derivative and nonpositivity on $(0, 1]$, energy nonnegativity on $[0, 1]$, and the central
value lower bound $u(0) \ge U_0$ for positive radial solutions.

## Main declarations

* `PhiLaplace.phiPrimitive`, `PhiLaplace.phiPrimitive_def`, `PhiLaplace.phiPrimitive_zero`,
  `PhiLaplace.phiPrimitive_neg`, `PhiLaplace.hasDerivAt_phiPrimitive`,
  `PhiLaplace.continuous_phiPrimitive`, `PhiLaplace.phiPrimitive_nonneg`,
  `PhiLaplace.phiPrimitive_le_mul_phiProd`, `PhiLaplace.phiPrimitive_le_phiProd_mul_self`.
* `PhiLaplace.radialEnergy`, `PhiLaplace.radialEnergy_def`,
  `PhiLaplace.radialEnergy_eq_of_mem_Ioo`, `PhiLaplace.radialEnergy_zero`,
  `PhiLaplace.radialEnergy_one`, `PhiLaplace.radialEnergy_one_nonneg`,
  `PhiLaplace.continuousOn_radialEnergy`, `PhiLaplace.hasDerivWithinAt_radialEnergy_Ioc`,
  `PhiLaplace.hasDerivAt_radialEnergy_of_mem_Ioo`, `PhiLaplace.antitoneOn_radialEnergy`,
  `PhiLaplace.radialEnergy_nonneg`.
* `PhiLaplace.energyZero_le_eval_zero`, `PhiLaplace.energyZero_le_eval_zero_pde`.

## Source correspondence

* `HLS_Nonexistence-phi-Laplace.tex`:
  * `\Phi(t) := \int_0^t \varphi(s)\,ds`: `PhiLaplace.phiPrimitive`.
  * `\eqref{def_energy1}`: `PhiLaplace.radialEnergy`.
  * Remark `\ref{deri_energia}` and `\eqref{derivada_energia}`:
    `PhiLaplace.hasDerivWithinAt_radialEnergy_Ioc`,
    `PhiLaplace.hasDerivAt_radialEnergy_of_mem_Ioo`.
  * Remark `\ref{signo_var-phi}`: `PhiLaplace.phiPrimitive_le_phiProd_mul_self`,
    `PhiLaplace.radialEnergy_one_nonneg`, `PhiLaplace.antitoneOn_radialEnergy`,
    `PhiLaplace.radialEnergy_nonneg`.
  * Lemma `\ref{lemma1}`: `PhiLaplace.energyZero_le_eval_zero`,
    `PhiLaplace.energyZero_le_eval_zero_pde`.

-/

@[expose] public section

namespace Papers.arxiv_2508_05930.PhiLaplace

open scoped Topology

/-! ### Weight Primitive $\Phi(t) = \int_0^t \varphi(s)\,ds$ -/

/-- The weight primitive $\Phi(t) = \int_0^t \varphi(s)\,ds$. -/
noncomputable def phiPrimitive (ϕ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, phiProd ϕ s

/-- Defining formula for `PhiLaplace.phiPrimitive`. -/
theorem phiPrimitive_def (ϕ : ℝ → ℝ) (t : ℝ) :
    phiPrimitive ϕ t = ∫ s in (0 : ℝ)..t, phiProd ϕ s :=
  rfl

@[simp, grind =]
theorem phiPrimitive_zero (ϕ : ℝ → ℝ) : phiPrimitive ϕ 0 = 0 := by
  rw [phiPrimitive_def, intervalIntegral.integral_same]

section PhiPrimitiveProps

variable {p c₁ c₂ : ℝ} {ϕ : ℝ → ℝ}

/-- Under `IsPhiWeight`, `phiPrimitive ϕ` is an even function. -/
theorem phiPrimitive_neg (hϕ : IsPhiWeight p c₁ c₂ ϕ) (t : ℝ) :
    phiPrimitive ϕ (-t) = phiPrimitive ϕ t := by
  have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := t) (phiProd ϕ)
  simp only [neg_zero, phiProd_neg hϕ, intervalIntegral.integral_neg] at hcomp
  rw [intervalIntegral.integral_symm 0 (-t)] at hcomp
  rw [phiPrimitive_def, phiPrimitive_def]
  linarith

/-- Under `IsPhiWeight`, `phiPrimitive ϕ` has derivative `phiProd ϕ t` at every `t : ℝ`. -/
theorem hasDerivAt_phiPrimitive (hϕ : IsPhiWeight p c₁ c₂ ϕ) (t : ℝ) :
    HasDerivAt (phiPrimitive ϕ) (phiProd ϕ t) t := by
  have hcont := continuous_phiProd hϕ
  simpa only [← phiPrimitive_def] using intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable 0 t) hcont.aestronglyMeasurable.stronglyMeasurableAtFilter
    hcont.continuousAt

/-- Under `IsPhiWeight`, `phiPrimitive ϕ` is continuous on `ℝ`. -/
theorem continuous_phiPrimitive (hϕ : IsPhiWeight p c₁ c₂ ϕ) :
    Continuous (phiPrimitive ϕ) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_phiPrimitive hϕ t).continuousAt

/-- Under `IsPhiWeight`, `phiPrimitive ϕ t ≥ 0` for all `t : ℝ`. -/
theorem phiPrimitive_nonneg (hϕ : IsPhiWeight p c₁ c₂ ϕ) (t : ℝ) :
    0 ≤ phiPrimitive ϕ t := by
  rcases le_total 0 t with ht | ht
  · rw [phiPrimitive_def]
    exact intervalIntegral.integral_nonneg ht fun s hs ↦ phiProd_nonneg_of_nonneg hϕ hs.1
  · rw [← neg_neg t, phiPrimitive_neg hϕ, phiPrimitive_def]
    exact intervalIntegral.integral_nonneg (neg_nonneg.mpr ht) fun s hs ↦
      phiProd_nonneg_of_nonneg hϕ hs.1

/-- Under `IsPhiWeight`, `phiPrimitive ϕ t ≤ t * phiProd ϕ t` for `t ≥ 0`. -/
theorem phiPrimitive_le_mul_phiProd (hϕ : IsPhiWeight p c₁ c₂ ϕ) {t : ℝ} (ht : 0 ≤ t) :
    phiPrimitive ϕ t ≤ t * phiProd ϕ t := by
  have hint1 : IntervalIntegrable (phiProd ϕ) MeasureTheory.volume 0 t :=
    (continuous_phiProd hϕ).intervalIntegrable 0 t
  have hint2 : IntervalIntegrable (fun _ : ℝ ↦ phiProd ϕ t) MeasureTheory.volume 0 t :=
    intervalIntegrable_const
  have hmono : ∫ s in (0 : ℝ)..t, phiProd ϕ s ≤ ∫ _ in (0 : ℝ)..t, phiProd ϕ t :=
    intervalIntegral.integral_mono_on ht hint1 hint2 fun s hs ↦
      (strictMono_phiProd hϕ).monotone hs.2
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, ← phiPrimitive_def] at hmono
  exact hmono

/-- Under `IsPhiWeight`, `0 ≤ phiProd ϕ s * s - phiPrimitive ϕ s` for every `s : ℝ`. -/
theorem phiPrimitive_le_phiProd_mul_self (hϕ : IsPhiWeight p c₁ c₂ ϕ) (s : ℝ) :
    0 ≤ phiProd ϕ s * s - phiPrimitive ϕ s := by
  rcases le_total 0 s with hs | hs
  · linarith [phiPrimitive_le_mul_phiProd hϕ hs]
  · have hpos := phiPrimitive_le_mul_phiProd hϕ (neg_nonneg.mpr hs)
    rw [phiPrimitive_neg hϕ, phiProd_neg hϕ] at hpos
    linarith

end PhiPrimitiveProps

/-! ### Radial Energy Functional and Monotonicity -/

/-- The radial energy functional
$E(r) = \lambda F(u(r)) + \varphi(u'(r)) u'(r) - \Phi(u'(r))$ on $[0, 1]$, expressed via
`derivWithin u (Set.Icc 0 1) r` so it is well-defined up to both endpoints `0` and `1`. -/
noncomputable def radialEnergy (ϕ f : ℝ → ℝ) (lam : ℝ) (u : ℝ → ℝ) (r : ℝ) : ℝ :=
  lam * reactionPrimitive f (u r) +
    phiProd ϕ (derivWithin u (Set.Icc 0 1) r) * derivWithin u (Set.Icc 0 1) r -
    phiPrimitive ϕ (derivWithin u (Set.Icc 0 1) r)

/-- Defining formula for `PhiLaplace.radialEnergy`. -/
theorem radialEnergy_def (ϕ f : ℝ → ℝ) (lam : ℝ) (u : ℝ → ℝ) (r : ℝ) :
    radialEnergy ϕ f lam u r =
      lam * reactionPrimitive f (u r) +
        phiProd ϕ (derivWithin u (Set.Icc 0 1) r) * derivWithin u (Set.Icc 0 1) r -
        phiPrimitive ϕ (derivWithin u (Set.Icc 0 1) r) :=
  rfl

section RadialEnergyProps

variable {N : ℕ} {p c₁ c₂ : ℝ} {ϕ f : ℝ → ℝ} {lam : ℝ} {u : ℝ → ℝ}

/-- On the interior `(0, 1)`, `radialEnergy` uses the classical derivative `deriv u r`. -/
theorem radialEnergy_eq_of_mem_Ioo (hu : IsRadialODESol N ϕ f lam u)
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    radialEnergy ϕ f lam u r =
      lam * reactionPrimitive f (u r) +
        phiProd ϕ (deriv u r) * deriv u r - phiPrimitive ϕ (deriv u r) := by
  rw [radialEnergy_def, hu.derivWithin_eq_deriv_of_mem_Ioo hr]

/-- At `r = 0`, `radialEnergy ϕ f lam u 0 = lam * reactionPrimitive f (u 0)`. -/
theorem radialEnergy_zero (hu : IsRadialODESol N ϕ f lam u) :
    radialEnergy ϕ f lam u 0 = lam * reactionPrimitive f (u 0) := by
  rw [radialEnergy_def, hu.derivWithin_zero, phiProd_zero, zero_mul, phiPrimitive_zero,
    add_zero, sub_zero]

/-- At `r = 1`, `radialEnergy ϕ f lam u 1` reduces to the kinetic Legendre term at `u'(1)`. -/
theorem radialEnergy_one (hu : IsRadialODESol N ϕ f lam u) :
    radialEnergy ϕ f lam u 1 =
      phiProd ϕ (derivWithin u (Set.Icc 0 1) 1) * derivWithin u (Set.Icc 0 1) 1 -
        phiPrimitive ϕ (derivWithin u (Set.Icc 0 1) 1) := by
  rw [radialEnergy_def, hu.eval_one, reactionPrimitive_zero, mul_zero, zero_add]

/-- At `r = 1`, `radialEnergy ϕ f lam u 1 ≥ 0`. -/
theorem radialEnergy_one_nonneg (hϕ : IsPhiWeight p c₁ c₂ ϕ)
    (hu : IsRadialODESol N ϕ f lam u) :
    0 ≤ radialEnergy ϕ f lam u 1 := by
  rw [radialEnergy_one hu]
  exact phiPrimitive_le_phiProd_mul_self hϕ _

/-- Continuity of `radialEnergy ϕ f lam u` on `[0, 1]`. -/
theorem continuousOn_radialEnergy (hϕ : IsPhiWeight p c₁ c₂ ϕ)
    (hf : ContinuousOn f (Set.Ici 0)) (hu : IsRadialODESol N ϕ f lam u)
    (hu_nn : ∀ r ∈ Set.Icc (0 : ℝ) 1, 0 ≤ u r) :
    ContinuousOn (radialEnergy ϕ f lam u) (Set.Icc 0 1) := by
  have hfun : radialEnergy ϕ f lam u = fun r ↦
      lam * reactionPrimitive f (u r) +
        phiProd ϕ (derivWithin u (Set.Icc 0 1) r) * derivWithin u (Set.Icc 0 1) r -
        phiPrimitive ϕ (derivWithin u (Set.Icc 0 1) r) :=
    funext (radialEnergy_def ϕ f lam u)
  rw [hfun]
  have hF : ContinuousOn (fun r ↦ lam * reactionPrimitive f (u r)) (Set.Icc 0 1) :=
    continuousOn_const.mul ((continuousOn_reactionPrimitive hf).comp hu.continuousOn hu_nn)
  have hdu := hu.continuousOn_derivWithin
  have hφ : ContinuousOn (fun r ↦ phiProd ϕ (derivWithin u (Set.Icc 0 1) r)) (Set.Icc 0 1) :=
    (continuous_phiProd hϕ).comp_continuousOn hdu
  have hΦ : ContinuousOn (fun r ↦ phiPrimitive ϕ (derivWithin u (Set.Icc 0 1) r)) (Set.Icc 0 1) :=
    (continuous_phiPrimitive hϕ).comp_continuousOn hdu
  exact (hF.add (hφ.mul hdu)).sub hΦ

private lemma hasDerivWithinAt_phiProd_derivWithin_Ioc (hN : 1 < N)
    (hϕ : IsPhiWeight p c₁ c₂ ϕ) (hf : ContinuousOn f (Set.Ici 0))
    (hu : IsRadialODESol N ϕ f lam u) (hu_nn : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ u s)
    {r : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) 1) :
    HasDerivWithinAt (fun s ↦ phiProd ϕ (derivWithin u (Set.Icc 0 1) s))
      (-(((N : ℝ) - 1) / r * phiProd ϕ (derivWithin u (Set.Icc 0 1) r) + lam * f (u r)))
      (Set.Icc 0 1) r := by
  rcases eq_or_lt_of_le hr.2 with rfl | hr1
  · let g : ℝ → ℝ := fun t ↦ lam * t ^ (N - 1) * f (u t)
    let I : ℝ → ℝ := fun s ↦ ∫ t in (0 : ℝ)..s, g t
    have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
      (continuous_const.mul (continuous_pow (N - 1))).continuousOn.mul
        (hf.comp hu.continuousOn hu_nn)
    have hI_int : IntervalIntegrable g MeasureTheory.volume 0 1 :=
      hg_cont.intervalIntegrable_of_Icc zero_le_one
    have hI_deriv : HasDerivWithinAt I (g 1) (Set.Icc 0 1) 1 := by
      have hmeas : StronglyMeasurableAtFilter g (𝓝[≤] 1) MeasureTheory.volume := by
        rw [← nhdsWithin_Icc_eq_nhdsLE (zero_lt_one (α := ℝ))]
        exact hg_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc 1
      have hc : ContinuousWithinAt g (Set.Iic 1) 1 := by
        rw [ContinuousWithinAt, ← nhdsWithin_Icc_eq_nhdsLE (zero_lt_one (α := ℝ))]
        exact hg_cont 1 (Set.right_mem_Icc.mpr zero_le_one)
      exact (intervalIntegral.integral_hasDerivWithinAt_right hI_int hmeas hc).mono
        Set.Icc_subset_Iic_self
    have hpow_deriv : HasDerivWithinAt (fun s : ℝ ↦ (s ^ (N - 1))⁻¹)
        (-(((N - 1 : ℕ) : ℝ) * (1 : ℝ) ^ (N - 1 - 1)) / ((1 : ℝ) ^ (N - 1)) ^ 2)
        (Set.Icc 0 1) 1 :=
      (HasDerivAt.inv (hasDerivAt_pow (N - 1) (1 : ℝ))
        (by rw [one_pow]; exact one_ne_zero)).hasDerivWithinAt
    have hprod_deriv : HasDerivWithinAt (fun s ↦ -((s ^ (N - 1))⁻¹ * I s))
        (-((-(((N - 1 : ℕ) : ℝ) * (1 : ℝ) ^ (N - 1 - 1)) / ((1 : ℝ) ^ (N - 1)) ^ 2) * I 1 +
          ((1 : ℝ) ^ (N - 1))⁻¹ * g 1)) (Set.Icc 0 1) 1 :=
      (hpow_deriv.mul hI_deriv).neg
    have hI1 : -I 1 = phiProd ϕ (derivWithin u (Set.Icc 0 1) 1) := by
      have hid := hu.rpow_mul_phiProd_deriv_eq_neg_integral_of_nonneg hN hϕ.continuous hf hu_nn
        ⟨zero_lt_one, le_rfl⟩
      rw [one_pow, one_mul] at hid
      exact hid.symm
    have hev : (fun s ↦ phiProd ϕ (derivWithin u (Set.Icc 0 1) s)) =ᶠ[𝓝[Set.Icc 0 1] 1]
        fun s ↦ -((s ^ (N - 1))⁻¹ * I s) := by
      have hpos : Set.Ioc (0 : ℝ) 1 ∈ 𝓝[Set.Icc 0 1] 1 := by
        refine Filter.mem_of_superset
          (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one))) ?_
        intro s hs
        exact ⟨hs.2, hs.1.2⟩
      filter_upwards [hpos] with s hs
      have hid := hu.rpow_mul_phiProd_deriv_eq_neg_integral_of_nonneg hN hϕ.continuous hf hu_nn hs
      have hs_ne : s ^ (N - 1) ≠ 0 := pow_ne_zero _ hs.1.ne'
      symm
      calc -((s ^ (N - 1))⁻¹ * I s)
          = (s ^ (N - 1))⁻¹ * (-I s) := by ring
        _ = (s ^ (N - 1))⁻¹ * (s ^ (N - 1) * phiProd ϕ (derivWithin u (Set.Icc 0 1) s)) := by
            rw [hid]
        _ = phiProd ϕ (derivWithin u (Set.Icc 0 1) s) := by
            rw [← mul_assoc, inv_mul_cancel₀ hs_ne, one_mul]
    have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub hN.le, Nat.cast_one]
    refine (hprod_deriv.congr_of_eventuallyEq hev
      (hev.self_of_nhdsWithin (Set.right_mem_Icc.mpr zero_le_one))).congr_deriv ?_
    have hI1' : I 1 = -phiProd ϕ (derivWithin u (Set.Icc 0 1) 1) := by linarith
    simp only [g, hcast, one_pow, div_one, mul_one, hI1']
    ring
  · have hr_oo : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr.1, hr1⟩
    have hed := ((isRadialODESol_iff_edradial hN ϕ f lam u).mp hu).2.2.1 r hr_oo
    have hdiff_at : DifferentiableAt ℝ (fun s ↦ phiProd ϕ (deriv u s)) r :=
      ((hu.contDiffOn_phiProd.differentiableOn one_ne_zero) r hr_oo).differentiableAt
        (isOpen_Ioo.mem_nhds hr_oo)
    have hd_at : HasDerivAt (fun s ↦ phiProd ϕ (deriv u s))
        (-(((N : ℝ) - 1) / r * phiProd ϕ (deriv u r) + lam * f (u r))) r :=
      hdiff_at.hasDerivAt.congr_deriv (by linarith)
    have hev : (fun s ↦ phiProd ϕ (derivWithin u (Set.Icc 0 1) s)) =ᶠ[𝓝[Set.Icc 0 1] r]
        fun s ↦ phiProd ϕ (deriv u s) := by
      filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hr_oo)] with s hs
      rw [hu.derivWithin_eq_deriv_of_mem_Ioo hs]
    rw [hu.derivWithin_eq_deriv_of_mem_Ioo hr_oo]
    exact (hd_at.hasDerivWithinAt (s := Set.Icc 0 1)).congr_of_eventuallyEq hev
      (by rw [hu.derivWithin_eq_deriv_of_mem_Ioo hr_oo])

private lemma hasDerivWithinAt_radialEnergy_aux (hϕ : IsPhiWeight p c₁ c₂ ϕ)
    (hf : ContinuousOn f (Set.Ici 0)) (hu : IsRadialODESol N ϕ f lam u)
    (hu_nn : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ u s) {r : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) 1)
    (hφ_diff : HasDerivWithinAt (fun s ↦ phiProd ϕ (derivWithin u (Set.Icc 0 1) s))
      (-(((N : ℝ) - 1) / r * phiProd ϕ (derivWithin u (Set.Icc 0 1) r) + lam * f (u r)))
      (Set.Icc 0 1) r) :
    HasDerivWithinAt (radialEnergy ϕ f lam u)
      (-(((N : ℝ) - 1) / r) * phiProd ϕ (derivWithin u (Set.Icc 0 1) r) *
        derivWithin u (Set.Icc 0 1) r) (Set.Icc 0 1) r := by
  let v : ℝ → ℝ := derivWithin u (Set.Icc 0 1)
  let w : ℝ → ℝ := fun s ↦ phiProd ϕ (v s)
  let w' : ℝ := -(((N : ℝ) - 1) / r * w r + lam * f (u r))
  have hr_icc : r ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self hr
  have hv_cont : ContinuousWithinAt v (Set.Icc 0 1) r := hu.continuousOn_derivWithin r hr_icc
  have hu_deriv : HasDerivWithinAt u (v r) (Set.Icc 0 1) r := hu.hasDerivWithinAt_of_mem_Icc hr_icc
  rcases eq_or_ne (v r) 0 with hvr0 | hvr_ne
  · have hzero : -(((N : ℝ) - 1) / r) * phiProd ϕ (v r) * v r = 0 := by
      simp [hvr0]
    rw [hzero, hasDerivWithinAt_iff_tendsto_slope]
    have hEr : radialEnergy ϕ f lam u r = lam * reactionPrimitive f (u r) := by
      rw [radialEnergy_def]
      change lam * reactionPrimitive f (u r) + phiProd ϕ (v r) * v r - phiPrimitive ϕ (v r) = _
      rw [hvr0, phiProd_zero, zero_mul, phiPrimitive_zero, add_zero, sub_zero]
    have hF_tend : Filter.Tendsto
        (fun s ↦ lam * ((reactionPrimitive f (u s) - reactionPrimitive f (u r)) / (s - r)))
        (𝓝[Set.Icc 0 1 \ {r}] r) (𝓝 0) := by
      let B : ℝ := sSup ((fun y ↦ |f y|) '' Set.Icc 0 (u r + 1))
      have hB_bound : ∀ y ∈ Set.Icc (0 : ℝ) (u r + 1), |f y| ≤ B := fun y hy ↦
        le_csSup ((isCompact_Icc.image_of_continuousOn
          ((hf.mono Set.Icc_subset_Ici_self).abs)).bddAbove) ⟨y, hy, rfl⟩
      have hu_tend : Filter.Tendsto u (𝓝[Set.Icc 0 1 \ {r}] r) (𝓝 (u r)) :=
        (hu.continuousOn r hr_icc).tendsto.mono_left (nhdsWithin_mono r Set.sdiff_subset)
      have hu_near : ∀ᶠ s in 𝓝[Set.Icc 0 1 \ {r}] r,
          s ∈ Set.Icc (0 : ℝ) 1 ∧ u s ≤ u r + 1 := by
        have h1 : ∀ᶠ s in 𝓝[Set.Icc 0 1 \ {r}] r, s ∈ Set.Icc (0 : ℝ) 1 :=
          Filter.eventually_of_mem self_mem_nhdsWithin fun _ hs ↦ hs.1
        have h2 : ∀ᶠ s in 𝓝[Set.Icc 0 1 \ {r}] r, u s < u r + 1 :=
          hu_tend.eventually (gt_mem_nhds (lt_add_one (u r)))
        exact h1.and (h2.mono fun _ h ↦ h.le)
      have hslope_zero : Filter.Tendsto (fun s ↦ ‖slope u r s‖)
          (𝓝[Set.Icc 0 1 \ {r}] r) (𝓝 0) := by
        have hsl := (hasDerivWithinAt_iff_tendsto_slope.mp hu_deriv).norm
        rwa [hvr0, norm_zero] at hsl
      have hquot_zero : Filter.Tendsto
          (fun s ↦ (reactionPrimitive f (u s) - reactionPrimitive f (u r)) / (s - r))
          (𝓝[Set.Icc 0 1 \ {r}] r) (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
          (by simpa only [mul_zero] using hslope_zero.const_mul B)
          (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        filter_upwards [hu_near] with s ⟨hs_icc, hs_le⟩
        have hint_diff : reactionPrimitive f (u s) - reactionPrimitive f (u r) =
            ∫ y in (u r)..(u s), f y := by
          have ha : IntervalIntegrable f MeasureTheory.volume 0 (u r) :=
            (hf.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc (hu_nn r hr_icc)
          have hb : IntervalIntegrable f MeasureTheory.volume 0 (u s) :=
            (hf.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc (hu_nn s hs_icc)
          rw [reactionPrimitive_def, reactionPrimitive_def]
          exact intervalIntegral.integral_interval_sub_left hb ha
        have hbound_y : ∀ y ∈ Set.uIoc (u r) (u s), ‖f y‖ ≤ B := by
          intro y hy
          have hy_icc : y ∈ Set.uIcc (u r) (u s) := Set.uIoc_subset_uIcc hy
          have hy0 : 0 ≤ y := le_trans (le_min (hu_nn r hr_icc) (hu_nn s hs_icc)) hy_icc.1
          have hy1 : y ≤ u r + 1 := le_trans hy_icc.2 (max_le (by linarith) hs_le)
          simpa only [Real.norm_eq_abs] using hB_bound y ⟨hy0, hy1⟩
        have hnorm_int := intervalIntegral.norm_integral_le_of_norm_le_const hbound_y
        rw [hint_diff, Real.norm_eq_abs, abs_div]
        calc |∫ y in (u r)..(u s), f y| / |s - r|
            ≤ (B * |u s - u r|) / |s - r| :=
              div_le_div_of_nonneg_right hnorm_int (abs_nonneg _)
          _ = B * ‖slope u r s‖ := by
              rw [slope_def_field, Real.norm_eq_abs, abs_div]; ring
      simpa only [mul_zero] using hquot_zero.const_mul lam
    have hkin_tend : Filter.Tendsto (fun s ↦ (w s * v s) / (s - r))
        (𝓝[Set.Icc 0 1 \ {r}] r) (𝓝 0) := by
      have hw_slope : Filter.Tendsto (slope w r) (𝓝[Set.Icc 0 1 \ {r}] r) (𝓝 w') :=
        hasDerivWithinAt_iff_tendsto_slope.mp hφ_diff
      have hv_zero : Filter.Tendsto v (𝓝[Set.Icc 0 1 \ {r}] r) (𝓝 0) := by
        simpa only [hvr0] using hv_cont.tendsto.mono_left (nhdsWithin_mono r Set.sdiff_subset)
      have hmul : Filter.Tendsto (fun s ↦ slope w r s * v s)
          (𝓝[Set.Icc 0 1 \ {r}] r) (𝓝 (w' * 0)) := hw_slope.mul hv_zero
      rw [mul_zero] at hmul
      refine hmul.congr' ?_
      filter_upwards with s
      have hwr : w r = 0 := by simp [w, hvr0]
      rw [slope_def_field, hwr, sub_zero, div_mul_eq_mul_div]
    have hΦ_tend : Filter.Tendsto (fun s ↦ phiPrimitive ϕ (v s) / (s - r))
        (𝓝[Set.Icc 0 1 \ {r}] r) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa only [norm_zero] using hkin_tend.norm)
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      filter_upwards with s
      have h1 : 0 ≤ phiPrimitive ϕ (v s) := phiPrimitive_nonneg hϕ (v s)
      have h2 : phiPrimitive ϕ (v s) ≤ w s * v s := by
        have hp := phiPrimitive_le_phiProd_mul_self hϕ (v s)
        change 0 ≤ w s * v s - phiPrimitive ϕ (v s) at hp
        linarith
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_div, abs_of_nonneg h1,
        abs_of_nonneg (le_trans h1 h2)]
      exact div_le_div_of_nonneg_right h2 (abs_nonneg _)
    have hcomb := (hF_tend.add hkin_tend).sub hΦ_tend
    rw [add_zero, sub_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards with s
    rw [slope_def_field]
    calc lam * ((reactionPrimitive f (u s) - reactionPrimitive f (u r)) / (s - r)) +
          w s * v s / (s - r) - phiPrimitive ϕ (v s) / (s - r)
        = (lam * reactionPrimitive f (u s) + w s * v s - phiPrimitive ϕ (v s) -
            lam * reactionPrimitive f (u r)) / (s - r) := by ring
      _ = (radialEnergy ϕ f lam u s - radialEnergy ϕ f lam u r) / (s - r) := by
          rw [hEr, radialEnergy_def]
  · have hwr_ne : w r ≠ 0 := by
      intro h0
      apply hvr_ne
      apply (strictMono_phiProd hϕ).injective
      exact h0.trans (phiProd_zero ϕ).symm
    have hF_deriv : HasDerivWithinAt (fun s ↦ lam * reactionPrimitive f (u s))
        (lam * (f (u r) * v r)) (Set.Icc 0 1) r :=
      ((hasDerivWithinAt_reactionPrimitive_Ici hf (hu_nn r hr_icc)).comp r hu_deriv
        (fun s hs ↦ hu_nn s hs)).const_mul lam
    let v' : ℝ := (deriv (phiProd ϕ) (v r))⁻¹ * w'
    have hinv_at : HasDerivAt (phiProdInv hϕ) (deriv (phiProd ϕ) (v r))⁻¹ (w r) := by
      have hd := hasDerivAt_phiProdInv_of_ne_zero hϕ hwr_ne
      rwa [phiProdInv_phiProd hϕ (v r)] at hd
    have hv_deriv : HasDerivWithinAt v v' (Set.Icc 0 1) r := by
      have hcomp := hinv_at.comp_hasDerivWithinAt r hφ_diff
      have hfun : phiProdInv hϕ ∘ w = v := funext fun s ↦ phiProdInv_phiProd hϕ (v s)
      rwa [hfun] at hcomp
    have hkin_deriv : HasDerivWithinAt (fun s ↦ w s * v s) (w' * v r + w r * v') (Set.Icc 0 1) r :=
      hφ_diff.mul hv_deriv
    have hΦ_deriv : HasDerivWithinAt (fun s ↦ phiPrimitive ϕ (v s)) (w r * v') (Set.Icc 0 1) r :=
      (hasDerivAt_phiPrimitive hϕ (v r)).comp_hasDerivWithinAt r hv_deriv
    have htot := (hF_deriv.add hkin_deriv).sub hΦ_deriv
    change HasDerivWithinAt (radialEnergy ϕ f lam u)
      (lam * (f (u r) * v r) + (w' * v r + w r * v') - w r * v') (Set.Icc 0 1) r at htot
    refine htot.congr_deriv ?_
    dsimp only [w']
    ring

/-- Derivative formula for `radialEnergy ϕ f lam u` on `(0, 1]` within `[0, 1]` when `1 < N`,
`IsPhiWeight p c₁ c₂ ϕ`, `f` is continuous on `[0, ∞)`, and `u` is a nonnegative radial ODE
solution. -/
theorem hasDerivWithinAt_radialEnergy_Ioc (hN : 1 < N) (hϕ : IsPhiWeight p c₁ c₂ ϕ)
    (hf : ContinuousOn f (Set.Ici 0)) (hu : IsRadialODESol N ϕ f lam u)
    (hu_nn : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ u s) {r : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) 1) :
    HasDerivWithinAt (radialEnergy ϕ f lam u)
      (-(((N : ℝ) - 1) / r) * phiProd ϕ (derivWithin u (Set.Icc 0 1) r) *
        derivWithin u (Set.Icc 0 1) r) (Set.Icc 0 1) r :=
  hasDerivWithinAt_radialEnergy_aux hϕ hf hu hu_nn hr
    (hasDerivWithinAt_phiProd_derivWithin_Ioc hN hϕ hf hu hu_nn hr)

/-- Interior derivative formula for `radialEnergy ϕ f lam u` on `(0, 1)` when `1 < N`,
`IsPhiWeight p c₁ c₂ ϕ`, `f` is continuous on `[0, ∞)`, and `u` is a nonnegative radial ODE
solution. -/
theorem hasDerivAt_radialEnergy_of_mem_Ioo (hN : 1 < N) (hϕ : IsPhiWeight p c₁ c₂ ϕ)
    (hf : ContinuousOn f (Set.Ici 0)) (hu : IsRadialODESol N ϕ f lam u)
    (hu_nn : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ u s) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (radialEnergy ϕ f lam u)
      (-(((N : ℝ) - 1) / r) * phiProd ϕ (deriv u r) * deriv u r) r := by
  have hd := (hasDerivWithinAt_radialEnergy_Ioc hN hϕ hf hu hu_nn
    (Set.Ioo_subset_Ioc_self hr)).hasDerivAt (Icc_mem_nhds hr.1 hr.2)
  rwa [hu.derivWithin_eq_deriv_of_mem_Ioo hr] at hd

/-- Under `1 < N`, `IsPhiWeight`, `ContinuousOn f [0, ∞)`, and a radial ODE solution `u` that is
nonnegative on `[0, 1]`, `radialEnergy ϕ f lam u` is nonincreasing on `[0, 1]`. -/
theorem antitoneOn_radialEnergy (hN : 1 < N) (hϕ : IsPhiWeight p c₁ c₂ ϕ)
    (hf : ContinuousOn f (Set.Ici 0)) (hu : IsRadialODESol N ϕ f lam u)
    (hu_nn : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ u s) :
    AntitoneOn (radialEnergy ϕ f lam u) (Set.Icc 0 1) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
    (continuousOn_radialEnergy hϕ hf hu hu_nn)
    (f' := fun r ↦ -(((N : ℝ) - 1) / r) * phiProd ϕ (deriv u r) * deriv u r) ?_ ?_
  · intro r hr
    rw [interior_Icc] at hr
    exact (hasDerivAt_radialEnergy_of_mem_Ioo hN hϕ hf hu hu_nn hr).hasDerivWithinAt
  · intro r hr
    rw [interior_Icc] at hr
    have hN1 : (0 : ℝ) ≤ (N : ℝ) - 1 := by
      have hN_cast : (1 : ℝ) < (N : ℝ) := Nat.one_lt_cast.mpr hN
      linarith
    have hdiv : 0 ≤ ((N : ℝ) - 1) / r := div_nonneg hN1 hr.1.le
    have hquad : 0 ≤ phiProd ϕ (deriv u r) * deriv u r := by
      rcases le_total 0 (deriv u r) with hs | hs
      · exact mul_nonneg (phiProd_nonneg_of_nonneg hϕ hs) hs
      · have hp := phiProd_nonneg_of_nonneg hϕ (neg_nonneg.mpr hs)
        rw [phiProd_neg hϕ] at hp
        have hmul := mul_nonneg hp (neg_nonneg.mpr hs)
        linarith
    nlinarith

/-- Nonnegativity of `radialEnergy ϕ f lam u` on `[0, 1]` under `1 < N`, `IsPhiWeight`,
`ContinuousOn f [0, ∞)`, and a radial ODE solution `u` nonnegative on `[0, 1]`. -/
theorem radialEnergy_nonneg (hN : 1 < N) (hϕ : IsPhiWeight p c₁ c₂ ϕ)
    (hf : ContinuousOn f (Set.Ici 0)) (hu : IsRadialODESol N ϕ f lam u)
    (hu_nn : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ u s) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ radialEnergy ϕ f lam u r :=
  le_trans (radialEnergy_one_nonneg hϕ hu)
    (antitoneOn_radialEnergy hN hϕ hf hu hu_nn hr (Set.right_mem_Icc.mpr zero_le_one) hr.2)

end RadialEnergyProps

/-! ### Central Value Lower Bound -/

/-- Under `1 < N`, `IsPhiWeight`, `IsSemipositoneF1`, and `λ > 0`, any positive radial ODE
solution `u` satisfies `energyZero f ≤ u 0`. -/
theorem energyZero_le_eval_zero {N : ℕ} {p c₁ c₂ u₀ : ℝ} {ϕ f : ℝ → ℝ} {lam : ℝ} {u : ℝ → ℝ}
    (hN : 1 < N) (hϕ : IsPhiWeight p c₁ c₂ ϕ) (hf₁ : IsSemipositoneF1 f u₀)
    (hlam : 0 < lam) (hu : IsPositiveRadialODESol N ϕ f lam u) :
    energyZero f ≤ u 0 := by
  have hE0_nonneg : 0 ≤ radialEnergy ϕ f lam u 0 :=
    radialEnergy_nonneg hN hϕ hf₁.continuousOn hu.toODESol
      (fun _ hs ↦ hu.nonneg_of_mem_Icc hs) (Set.left_mem_Icc.mpr zero_le_one)
  rw [radialEnergy_zero hu.toODESol] at hE0_nonneg
  have hF0_nonneg : 0 ≤ reactionPrimitive f (u 0) := nonneg_of_mul_nonneg_right hE0_nonneg hlam
  by_contra hlt
  have hu0_pos : 0 < u 0 := hu.pos_of_mem_Ico (Set.left_mem_Ico.mpr zero_lt_one)
  have hF0_neg : reactionPrimitive f (u 0) < 0 :=
    reactionPrimitive_neg_of_mem_Ioo hf₁ ⟨hu0_pos, lt_of_not_ge hlt⟩
  linarith

/-- Under `1 < N`, `IsPhiWeight`, `IsSemipositoneF1`, and `λ > 0`, any positive radial PDE
solution `U` on the unit ball satisfies `energyZero f ≤ U 0`. -/
theorem energyZero_le_eval_zero_pde {N : ℕ} {p c₁ c₂ u₀ : ℝ} {ϕ f : ℝ → ℝ} {lam : ℝ}
    {U : EuclideanSpace ℝ (Fin N) → ℝ}
    (hN : 1 < N) (hϕ : IsPhiWeight p c₁ c₂ ϕ) (hf₁ : IsSemipositoneF1 f u₀)
    (hlam : 0 < lam) (hU : IsPositiveRadialPDESol N ϕ f lam U) :
    energyZero f ≤ U 0 := by
  have hode := hU.toODE hN hϕ hf₁.continuousOn
  simpa only [zero_smul] using energyZero_le_eval_zero hN hϕ hf₁ hlam hode

end Papers.arxiv_2508_05930.PhiLaplace
