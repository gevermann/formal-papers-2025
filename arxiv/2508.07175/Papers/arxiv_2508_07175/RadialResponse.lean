module

/- Source paper attribution (adapted work):
   Adapted from Dambaru Bhatta et al. (https://arxiv.org/abs/2508.07175); copyright (c) 2025 the
   author(s), CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement implied. See
   Papers/arxiv_2508_07175/README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Dambaru Bhatta, Saugata Ghosh, and
S. M. Mallikarjunaiah, "Computational investigation of crack-tip fields in a compressed nonlinear
strain-limiting material", arXiv:2508.07175 (v1), https://arxiv.org/abs/2508.07175. Original paper
copyright (c) 2025 the author(s), licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2508_07175/README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Radial Strain-Limiting and Inverted Hyperelastic Response Laws

Hilbert-space calculus of the normalized Rajagopal–Walton–Mai algebraically nonlinear
strain-limiting constitutive response, its inverted hyperelastic stress law, its globally
well-posed $\delta$-clamped Lipschitz regularization, its scalar stored-energy potential, and its
asymptotic and parametric dependence on $\alpha > 0$ and $\beta \ge 0$.

## Main declarations

* `strainWeight`, `radialStrainProfile`, `radialStrainMap`, `norm_radialStrainMap_lt`,
  `sSup_range_norm_radialStrainMap`: strain-limiting response, uniform bound $< 1/\beta$, supremum.
* `hasDerivAt_radialStrainProfile`, `strictMonoOn_radialStrainProfile`,
  `abs_radialStrainProfile_sub_le`, `inner_radialStrainMap_sub_sub`, `norm_radialStrainMap_sub_sq`,
  `inner_radialStrainMap_sub_pos`, `lipschitzWith_radialStrainMap`,
  `strainWeight_mul_norm_sq_le_inner_radialStrainMap`, `linear_growth_le_inner_radialStrainMap`:
  scalar derivative, strict monotonicity, $1$-Lipschitz continuity, and coercivity laws.
* `hyperelasticSecant`, `radialStressMap`, `radialStrainEquiv`,
  `norm_sub_sq_le_inner_radialStressMap`: inverted hyperelastic stress law, exact bijection
  `V ≃ {y : V // ‖y‖ < 1 / β}`, and $1$-strong monotonicity.
* `clampedSecant`, `clampedStressMap`, `clampedStressMap_eq_radialStressMap`,
  `norm_sub_sq_le_inner_clampedStressMap`, `lipschitzWith_clampedStressMap`,
  `exists_lipschitzWith_clampedStressMap`, `hyperelasticSecant_sub_one_le`,
  `abs_hyperelasticSecant_sub_le`: $\delta$-clamped global regularization and small-$\beta$ bounds.
* `radialEnergyProfile`, `radialStoredEnergy`, `radialStoredEnergy_zero_beta`,
  `radialStoredEnergy_two_eq`, `hasFDerivAt_radialStoredEnergy`,
  `strictConvexOn_radialStoredEnergy`: stored-energy potential, Fréchet derivative, convexity.
* `tendsto_radialStrainMap_beta_zero`, `tendsto_radialStressMap_beta_zero`,
  `tendsto_radialStrainMap_alpha_atTop`, `tendsto_radialStrainMap_alpha_atTop_self_iff`,
  `tendsto_radialStressMap_alpha_atTop`, `norm_radialStrainMap_lt_of_beta_lt`,
  `half_inner_radialStrainMap_lt_of_beta_lt`, `norm_radialStrainMap_lt_of_alpha_lt`: asymptotic
  limits and strict parametric monotonicity in $\beta$ and $\alpha$.

## Source correspondence

* `arXiv:2508.07175v1`, Section 2 (`def-F`), Remark 1 (`eq:inverted_hyperelastic`), Section 3
  Assumption A1, Section 4.1 (`def:A-L`), Section 5, and Section 6.

## Formalization Notes

* In Section 2 (after `def-F`), the text states unconditionally that as $\alpha \to \infty$ the
  model converges to linearized elasticity. While this holds on $\beta \|y\| < 1$ for
  `radialStressMap` (`tendsto_radialStressMap_alpha_atTop`), for $\beta > 0$ `radialStrainMap α β x`
  converges as $\alpha \to +\infty$ to $(\max(1, \beta \|x\|))^{-1} x$
  (`tendsto_radialStrainMap_alpha_atTop`), equaling $x$ iff $\beta \|x\| \le 1$
  (`tendsto_radialStrainMap_alpha_atTop_self_iff`).
-/

public section

namespace Papers.arxiv_2508_07175

open Filter Set
open scoped InnerProductSpace Topology

/-! ### Scalar strain-limiting weight and radial profile -/

/-- Normalized scalar strain-limiting weight $(1 + (\beta |r|)^\alpha)^{-1/\alpha}$, equal to $1$
at $\beta = 0$. -/
noncomputable def strainWeight (α β r : ℝ) : ℝ :=
  if β = 0 then 1 else (1 + (β * |r|) ^ α) ^ (-(1 / α))

lemma strainWeight_def (α β r : ℝ) :
    strainWeight α β r = if β = 0 then 1 else (1 + (β * |r|) ^ α) ^ (-(1 / α)) := by rfl

@[simp, grind =] lemma strainWeight_zero_beta (α r : ℝ) : strainWeight α 0 r = 1 := by
  simp [strainWeight]
@[simp, grind =] lemma strainWeight_zero_right (α β : ℝ) : strainWeight α β 0 = 1 := by
  by_cases hβ : β = 0; · simp [hβ]
  by_cases hα : α = 0 <;> simp [strainWeight, *]
@[simp, grind =] lemma strainWeight_abs (α β r : ℝ) :
    strainWeight α β |r| = strainWeight α β r := by simp [strainWeight]
@[simp, grind =] lemma strainWeight_neg (α β r : ℝ) :
    strainWeight α β (-r) = strainWeight α β r := by simp [strainWeight]

/-- For $\alpha > 0$ and $r \ge 0$, `strainWeight α β r = (1 + (β * r) ^ α) ^ (-(1 / α))`. -/
lemma strainWeight_of_nonneg {α β r : ℝ} (hα : 0 < α) (hr : 0 ≤ r) :
    strainWeight α β r = (1 + (β * r) ^ α) ^ (-(1 / α)) := by
  by_cases hβ : β = 0 <;> simp [strainWeight, hβ, abs_of_nonneg hr, Real.zero_rpow hα.ne']

/-- Strict positivity of `strainWeight α β r` for $\alpha > 0$ and $\beta \ge 0$. -/
theorem strainWeight_pos {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (r : ℝ) :
    0 < strainWeight α β r := by
  rw [← strainWeight_abs, strainWeight_of_nonneg hα (abs_nonneg r)]
  refine Real.rpow_pos_of_pos ?_ _
  linarith [Real.rpow_nonneg (mul_nonneg hβ (abs_nonneg r)) α]

lemma strainWeight_nonneg {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (r : ℝ) :
    0 ≤ strainWeight α β r :=
  (strainWeight_pos hα hβ r).le

/-- Upper bound `strainWeight α β r ≤ 1` for $\alpha > 0$ and $\beta \ge 0$. -/
theorem strainWeight_le_one {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (r : ℝ) :
    strainWeight α β r ≤ 1 := by
  rw [← strainWeight_abs, strainWeight_of_nonneg hα (abs_nonneg r)]
  have h1 : 1 ≤ 1 + (β * |r|) ^ α := by
    linarith [Real.rpow_nonneg (mul_nonneg hβ (abs_nonneg r)) α]
  simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one h1
    (neg_nonpos.mpr (div_nonneg zero_le_one hα.le))

/-- `strainWeight α β` is antitone on $[0, \infty)$ for $\alpha > 0$ and $\beta \ge 0$. -/
theorem antitoneOn_strainWeight {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) :
    AntitoneOn (strainWeight α β) (Ici 0) := by
  intro r₁ hr₁ r₂ hr₂ hr
  rw [strainWeight_of_nonneg hα hr₁, strainWeight_of_nonneg hα hr₂]
  have hb₁ : 0 < 1 + (β * r₁) ^ α := by linarith [Real.rpow_nonneg (mul_nonneg hβ hr₁) α]
  have hb : 1 + (β * r₁) ^ α ≤ 1 + (β * r₂) ^ α := by
    linarith [Real.rpow_le_rpow (mul_nonneg hβ hr₁) (mul_le_mul_of_nonneg_left hr hβ) hα.le]
  exact Real.rpow_le_rpow_of_nonpos hb₁ hb (neg_nonpos.mpr (div_nonneg zero_le_one hα.le))

/-- Scalar radial strain-limiting profile `r * strainWeight α β r`. -/
noncomputable def radialStrainProfile (α β r : ℝ) : ℝ := r * strainWeight α β r

lemma radialStrainProfile_def (α β r : ℝ) :
    radialStrainProfile α β r = r * strainWeight α β r := by rfl
@[simp, grind =] lemma radialStrainProfile_zero_beta (α r : ℝ) :
    radialStrainProfile α 0 r = r := by simp [radialStrainProfile]
@[simp, grind =] lemma radialStrainProfile_zero_right (α β : ℝ) :
    radialStrainProfile α β 0 = 0 := by simp [radialStrainProfile]
@[simp, grind =] lemma radialStrainProfile_neg (α β r : ℝ) :
    radialStrainProfile α β (-r) = -radialStrainProfile α β r := by simp [radialStrainProfile]
lemma radialStrainProfile_nonneg {α β r : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hr : 0 ≤ r) :
    0 ≤ radialStrainProfile α β r := mul_nonneg hr (strainWeight_nonneg hα hβ r)

private lemma strainWeight_rpow_alpha {α β r : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hr : 0 ≤ r) :
    strainWeight α β r ^ α = (1 + (β * r) ^ α)⁻¹ := by
  rw [strainWeight_of_nonneg hα hr]
  have hbase : 0 ≤ 1 + (β * r) ^ α := by linarith [Real.rpow_nonneg (mul_nonneg hβ hr) α]
  rw [← Real.rpow_mul hbase, neg_mul, div_mul_cancel₀ 1 hα.ne', Real.rpow_neg_one]

/-- Strict upper bound `radialStrainProfile α β r < 1 / β` for $\alpha, \beta > 0, r \ge 0$. -/
theorem radialStrainProfile_lt_one_div {α β r : ℝ} (hα : 0 < α) (hβ : 0 < β) (hr : 0 ≤ r) :
    radialStrainProfile α β r < 1 / β := by
  rw [lt_div_iff₀' hβ]
  have hrpow : (β * radialStrainProfile α β r) ^ α < 1 := by
    have hmul : β * radialStrainProfile α β r = (β * r) * strainWeight α β r := by
      rw [radialStrainProfile_def]; ring
    rw [hmul, Real.mul_rpow (mul_nonneg hβ.le hr) (strainWeight_nonneg hα hβ.le r),
      strainWeight_rpow_alpha hα hβ.le hr, ← div_eq_mul_inv,
      div_lt_one (by linarith [Real.rpow_nonneg (mul_nonneg hβ.le hr) α])]
    linarith
  by_contra! hge
  exact hrpow.not_ge (Real.one_le_rpow hge hα.le)

/-- Continuity of `radialStrainProfile α β` on $\mathbb{R}$ for $\alpha > 0$ and $\beta \ge 0$. -/
theorem continuous_radialStrainProfile {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) :
    Continuous (radialStrainProfile α β) := by
  by_cases hβ₀ : β = 0
  · subst hβ₀
    exact (funext (radialStrainProfile_zero_beta α)) ▸ continuous_id
  · refine continuous_id.mul ?_
    have hbase : Continuous fun r : ℝ ↦ 1 + (β * |r|) ^ α :=
      continuous_const.add
        ((continuous_const.mul (continuous_abs (G := ℝ))).rpow_const fun _ ↦ Or.inr hα.le)
    have hw : Continuous fun r : ℝ ↦ (1 + (β * |r|) ^ α) ^ (-(1 / α)) :=
      hbase.rpow_const fun r ↦ Or.inl
        (by linarith [Real.rpow_nonneg (mul_nonneg hβ (abs_nonneg r)) α] :
          0 < 1 + (β * |r|) ^ α).ne'
    have heq : strainWeight α β = fun r : ℝ ↦ (1 + (β * |r|) ^ α) ^ (-(1 / α)) := by
      ext r; simp [strainWeight_def, hβ₀]
    exact heq ▸ hw

/-- Derivative of `radialStrainProfile α β` on $(0, \infty)$ for $\alpha > 0$ and $\beta \ge 0$. -/
theorem hasDerivAt_radialStrainProfile {α β r : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hr : 0 < r) :
    HasDerivAt (radialStrainProfile α β) ((1 + (β * r) ^ α) ^ (-(1 + 1 / α))) r := by
  rcases eq_or_lt_of_le hβ with rfl | hβ_pos
  · have hval : (1 + (0 * r) ^ α) ^ (-(1 + 1 / α)) = 1 := by simp [Real.zero_rpow hα.ne']
    rw [hval]
    exact (hasDerivAt_id' r).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ radialStrainProfile_zero_beta α t)
  · have hbr : 0 < β * r := mul_pos hβ_pos hr
    have hu_pos : 0 < 1 + (β * r) ^ α := by linarith [Real.rpow_pos_of_pos hbr α]
    have hd_br := (hasDerivAt_id' r).const_mul β
    rw [mul_one] at hd_br
    have hd_u : HasDerivAt (fun t : ℝ ↦ 1 + (β * t) ^ α) (β * α * (β * r) ^ (α - 1)) r :=
      (hd_br.rpow_const (Or.inl hbr.ne')).const_add 1
    have hd_prod : HasDerivAt (fun t : ℝ ↦ t * (1 + (β * t) ^ α) ^ (-(1 / α)))
        (1 * (1 + (β * r) ^ α) ^ (-(1 / α)) + r * ((β * α * (β * r) ^ (α - 1)) * (-(1 / α)) *
          (1 + (β * r) ^ α) ^ (-(1 / α) - 1))) r :=
      (hasDerivAt_id' r).mul (hd_u.rpow_const (p := -(1 / α)) (Or.inl hu_pos.ne'))
    have hderiv_eq : 1 * (1 + (β * r) ^ α) ^ (-(1 / α)) +
        r * ((β * α * (β * r) ^ (α - 1)) * (-(1 / α)) * (1 + (β * r) ^ α) ^ (-(1 / α) - 1)) =
        (1 + (β * r) ^ α) ^ (-(1 + 1 / α)) := by
      have hpow_br : (β * r) ^ (α - 1) * (β * r) = (β * r) ^ α := by
        rw [← Real.rpow_add_one hbr.ne' (α - 1)]; ring_nf
      have hu_split : (1 + (β * r) ^ α) ^ (-(1 / α)) =
          (1 + (β * r) ^ α) ^ (-(1 + 1 / α)) * (1 + (β * r) ^ α) := by
        rw [← Real.rpow_add_one hu_pos.ne' (-(1 + 1 / α))]; ring_nf
      have hexp : -(1 / α) - 1 = -(1 + 1 / α) := by ring
      have hterm : r * ((β * α * (β * r) ^ (α - 1)) * (-(1 / α)) *
          (1 + (β * r) ^ α) ^ (-(1 / α) - 1)) =
          -(1 + (β * r) ^ α) ^ (-(1 + 1 / α)) * (β * r) ^ α := by
        rw [hexp]
        calc r * ((β * α * (β * r) ^ (α - 1)) * (-(1 / α)) * (1 + (β * r) ^ α) ^ (-(1 + 1 / α)))
            = -((1 / α * α) * (1 + (β * r) ^ α) ^ (-(1 + 1 / α)) *
                ((β * r) ^ (α - 1) * (β * r))) := by ring
          _ = -(1 + (β * r) ^ α) ^ (-(1 + 1 / α)) * (β * r) ^ α := by
            rw [one_div_mul_cancel hα.ne', hpow_br]; ring
      rw [one_mul, hterm, hu_split]; ring
    rw [← hderiv_eq]
    refine hd_prod.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hr] with t ht
    simp only [radialStrainProfile_def, strainWeight_of_nonneg hα ht.le]

/-- Strict monotonicity of `radialStrainProfile α β` on $[0, \infty)$. -/
theorem strictMonoOn_radialStrainProfile {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) :
    StrictMonoOn (radialStrainProfile α β) (Ici 0) := by
  intro r₁ hr₁ r₂ _ hr
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (radialStrainProfile α β)
    (fun t ↦ (1 + (β * t) ^ α) ^ (-(1 + 1 / α))) hr
    (continuous_radialStrainProfile hα hβ).continuousOn
    (fun t ht ↦ hasDerivAt_radialStrainProfile hα hβ (lt_of_le_of_lt hr₁ ht.1))
  have hc_pos : 0 < c := lt_of_le_of_lt hr₁ hc.1
  have hu_pos : 0 < 1 + (β * c) ^ α := by linarith [Real.rpow_nonneg (mul_nonneg hβ hc_pos.le) α]
  have hsub_pos : 0 < r₂ - r₁ := sub_pos.mpr hr
  rw [eq_div_iff hsub_pos.ne'] at hslope
  linarith [mul_pos (Real.rpow_pos_of_pos hu_pos (-(1 + 1 / α))) hsub_pos]

private lemma mvt_lip_on_Icc {f f' : ℝ → ℝ} {R M : ℝ} (hcont : ContinuousOn f (Icc 0 R))
    (hd : ∀ c ∈ Ioo 0 R, HasDerivAt f (f' c) c ∧ 0 ≤ f' c ∧ f' c ≤ M)
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₁R : r₁ ≤ R) (hr₂ : 0 ≤ r₂) (hr₂R : r₂ ≤ R) :
    |f r₁ - f r₂| ≤ M * |r₁ - r₂| := by
  have hstep : ∀ {a b : ℝ}, 0 ≤ a → a < b → b ≤ R → 0 ≤ f b - f a ∧ f b - f a ≤ M * (b - a) := by
    intro a b ha hab hbR
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hab
      (hcont.mono (Icc_subset_Icc ha hbR))
      (fun t ht ↦ (hd t ⟨lt_of_le_of_lt ha ht.1, ht.2.trans_le hbR⟩).1)
    obtain ⟨_, hd0, hdM⟩ := hd c ⟨lt_of_le_of_lt ha hc.1, hc.2.trans_le hbR⟩
    have hsub : 0 < b - a := sub_pos.mpr hab
    rw [eq_div_iff hsub.ne'] at hslope
    exact ⟨by nlinarith, by nlinarith⟩
  rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
  · obtain ⟨hnn, hbd⟩ := hstep hr₁ hlt hr₂R
    rwa [abs_sub_comm, abs_of_nonneg hnn, abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)]
  · simp
  · obtain ⟨hnn, hbd⟩ := hstep hr₂ hgt hr₁R
    rwa [abs_of_nonneg hnn, abs_of_pos (sub_pos.mpr hgt)]

/-- Scalar nonexpansiveness of `radialStrainProfile α β` on $[0, \infty)$. -/
theorem abs_radialStrainProfile_sub_le {α β r₁ r₂ : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    |radialStrainProfile α β r₁ - radialStrainProfile α β r₂| ≤ |r₁ - r₂| := by
  have hexp : -(1 + 1 / α) ≤ 0 := neg_nonpos.mpr (by positivity)
  simpa using mvt_lip_on_Icc (R := max r₁ r₂) (M := 1)
    (continuous_radialStrainProfile hα hβ).continuousOn
    (fun c hc ↦ by
      have hu_ge : 1 ≤ 1 + (β * c) ^ α := by
        linarith [Real.rpow_nonneg (mul_nonneg hβ hc.1.le) α]
      exact ⟨hasDerivAt_radialStrainProfile hα hβ hc.1, Real.rpow_nonneg (by linarith) _,
        by simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one hu_ge hexp⟩)
    hr₁ (le_max_left _ _) hr₂ (le_max_right _ _)

/-! ### Vector strain-limiting map on normed and inner product spaces -/

section NormedSpace
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Normalized vector strain-limiting response map
$\mathcal{F}_{\alpha,\beta}(x) = \mathrm{strainWeight}(\alpha,\beta,\|x\|)\,x$. -/
noncomputable def radialStrainMap (α β : ℝ) (x : V) : V := strainWeight α β ‖x‖ • x

lemma radialStrainMap_def (α β : ℝ) (x : V) :
    radialStrainMap α β x = strainWeight α β ‖x‖ • x := by rfl
@[simp, grind =] lemma radialStrainMap_zero_beta (α : ℝ) (x : V) : radialStrainMap α 0 x = x := by
  simp [radialStrainMap]
@[simp, grind =] lemma radialStrainMap_zero_right (α β : ℝ) : radialStrainMap α β (0 : V) = 0 := by
  simp [radialStrainMap]
@[simp, grind =] lemma radialStrainMap_neg (α β : ℝ) (x : V) :
    radialStrainMap α β (-x) = -radialStrainMap α β x := by simp [radialStrainMap]

/-- Norm identity `‖radialStrainMap α β x‖ = radialStrainProfile α β ‖x‖`. -/
theorem norm_radialStrainMap {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (x : V) :
    ‖radialStrainMap α β x‖ = radialStrainProfile α β ‖x‖ := by
  rw [radialStrainMap_def, norm_smul, Real.norm_of_nonneg (strainWeight_nonneg hα hβ ‖x‖),
    radialStrainProfile_def, mul_comm]

/-- Uniform strain-limiting bound `‖radialStrainMap α β x‖ < 1 / β` for $\alpha > 0, \beta > 0$. -/
theorem norm_radialStrainMap_lt {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (x : V) :
    ‖radialStrainMap α β x‖ < 1 / β :=
  norm_radialStrainMap hα hβ.le x ▸ radialStrainProfile_lt_one_div hα hβ (norm_nonneg x)

/-- Boundedness above of the range of norms of `radialStrainMap α β`. -/
theorem bddAbove_range_norm_radialStrainMap {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    BddAbove (range fun x : V ↦ ‖radialStrainMap α β x‖) :=
  ⟨1 / β, by rintro _ ⟨x, rfl⟩; exact (norm_radialStrainMap_lt hα hβ x).le⟩

end NormedSpace

section InnerProductSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private lemma inner_radial_sub_sub (w : ℝ → ℝ) (x₁ x₂ : V) :
    ⟪w ‖x₁‖ • x₁ - w ‖x₂‖ • x₂, x₁ - x₂⟫_ℝ =
      (‖x₁‖ * w ‖x₁‖ - ‖x₂‖ * w ‖x₂‖) * (‖x₁‖ - ‖x₂‖) +
        (w ‖x₁‖ + w ‖x₂‖) * (‖x₁‖ * ‖x₂‖ - ⟪x₁, x₂⟫_ℝ) := by
  rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, real_inner_comm x₁ x₂]
  ring

private lemma norm_radial_sub_sq (w : ℝ → ℝ) (x₁ x₂ : V) :
    ‖w ‖x₁‖ • x₁ - w ‖x₂‖ • x₂‖ ^ 2 =
      (‖x₁‖ * w ‖x₁‖ - ‖x₂‖ * w ‖x₂‖) ^ 2 +
        2 * w ‖x₁‖ * w ‖x₂‖ * (‖x₁‖ * ‖x₂‖ - ⟪x₁, x₂⟫_ℝ) := by
  rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
    sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
  ring

private lemma norm_sub_sq_eq_radial (x₁ x₂ : V) :
    ‖x₁ - x₂‖ ^ 2 = (‖x₁‖ - ‖x₂‖) ^ 2 + 2 * (‖x₁‖ * ‖x₂‖ - ⟪x₁, x₂⟫_ℝ) := by
  simpa using norm_radial_sub_sq (fun _ ↦ 1) x₁ x₂

private lemma norm_mul_norm_sub_inner_nonneg (x₁ x₂ : V) : 0 ≤ ‖x₁‖ * ‖x₂‖ - ⟪x₁, x₂⟫_ℝ :=
  sub_nonneg.mpr (real_inner_le_norm x₁ x₂)

private lemma le_of_nonneg_of_sq_le_sq {a b : ℝ} (hb : 0 ≤ b) (hsq : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  by_contra! hlt
  nlinarith

private lemma norm_sub_sq_le_inner_radial {w : ℝ → ℝ} {y₁ y₂ : V}
    (hw₁ : 1 ≤ w ‖y₁‖) (hw₂ : 1 ≤ w ‖y₂‖)
    (hmono : (‖y₁‖ ≤ ‖y₂‖ → w ‖y₁‖ ≤ w ‖y₂‖) ∧ (‖y₂‖ ≤ ‖y₁‖ → w ‖y₂‖ ≤ w ‖y₁‖)) :
    ‖y₁ - y₂‖ ^ 2 ≤ ⟪w ‖y₁‖ • y₁ - w ‖y₂‖ • y₂, y₁ - y₂⟫_ℝ := by
  rw [inner_radial_sub_sub, norm_sub_sq_eq_radial]
  have hcs := norm_mul_norm_sub_inner_nonneg y₁ y₂
  have hterm₂ :
      2 * (‖y₁‖ * ‖y₂‖ - ⟪y₁, y₂⟫_ℝ) ≤ (w ‖y₁‖ + w ‖y₂‖) * (‖y₁‖ * ‖y₂‖ - ⟪y₁, y₂⟫_ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) hcs
  have hterm₁ : (‖y₁‖ - ‖y₂‖) ^ 2 ≤ (‖y₁‖ * w ‖y₁‖ - ‖y₂‖ * w ‖y₂‖) * (‖y₁‖ - ‖y₂‖) := by
    rcases le_total ‖y₁‖ ‖y₂‖ with hle | hge
    · have hdiff : ‖y₂‖ - ‖y₁‖ ≤ ‖y₂‖ * w ‖y₂‖ - ‖y₁‖ * w ‖y₁‖ := by
        linarith [le_mul_of_one_le_right (sub_nonneg.mpr hle) hw₂,
          mul_nonneg (norm_nonneg y₁) (sub_nonneg.mpr (hmono.1 hle))]
      nlinarith [mul_le_mul_of_nonneg_right hdiff (sub_nonneg.mpr hle)]
    · have hdiff : ‖y₁‖ - ‖y₂‖ ≤ ‖y₁‖ * w ‖y₁‖ - ‖y₂‖ * w ‖y₂‖ := by
        linarith [le_mul_of_one_le_right (sub_nonneg.mpr hge) hw₁,
          mul_nonneg (norm_nonneg y₂) (sub_nonneg.mpr (hmono.2 hge))]
      nlinarith [mul_le_mul_of_nonneg_right hdiff (sub_nonneg.mpr hge)]
  linarith

/-- Exact inner-product decomposition for `radialStrainMap α β`. -/
theorem inner_radialStrainMap_sub_sub (α β : ℝ) (x₁ x₂ : V) :
    ⟪radialStrainMap α β x₁ - radialStrainMap α β x₂, x₁ - x₂⟫_ℝ =
      (radialStrainProfile α β ‖x₁‖ - radialStrainProfile α β ‖x₂‖) * (‖x₁‖ - ‖x₂‖) +
        (strainWeight α β ‖x₁‖ + strainWeight α β ‖x₂‖) * (‖x₁‖ * ‖x₂‖ - ⟪x₁, x₂⟫_ℝ) :=
  inner_radial_sub_sub (strainWeight α β) x₁ x₂

/-- Exact squared-norm decomposition for `radialStrainMap α β`. -/
theorem norm_radialStrainMap_sub_sq (α β : ℝ) (x₁ x₂ : V) :
    ‖radialStrainMap α β x₁ - radialStrainMap α β x₂‖ ^ 2 =
      (radialStrainProfile α β ‖x₁‖ - radialStrainProfile α β ‖x₂‖) ^ 2 +
        2 * strainWeight α β ‖x₁‖ * strainWeight α β ‖x₂‖ * (‖x₁‖ * ‖x₂‖ - ⟪x₁, x₂⟫_ℝ) :=
  norm_radial_sub_sq (strainWeight α β) x₁ x₂

/-- Strict monotonicity of `radialStrainMap α β` for $\alpha > 0$ and $\beta \ge 0$. -/
theorem inner_radialStrainMap_sub_pos {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) {x₁ x₂ : V}
    (hne : x₁ ≠ x₂) :
    0 < ⟪radialStrainMap α β x₁ - radialStrainMap α β x₂, x₁ - x₂⟫_ℝ := by
  rw [inner_radialStrainMap_sub_sub]
  have hw_sum : 0 < strainWeight α β ‖x₁‖ + strainWeight α β ‖x₂‖ :=
    add_pos (strainWeight_pos hα hβ ‖x₁‖) (strainWeight_pos hα hβ ‖x₂‖)
  have hcs := norm_mul_norm_sub_inner_nonneg x₁ x₂
  rcases lt_trichotomy ‖x₁‖ ‖x₂‖ with hlt | heq | hgt
  · have hg := strictMonoOn_radialStrainProfile hα hβ (norm_nonneg x₁) (norm_nonneg x₂) hlt
    linarith [mul_pos_of_neg_of_neg (sub_neg.mpr hg) (sub_neg.mpr hlt), mul_nonneg hw_sum.le hcs]
  · have hnorm_pos : 0 < ‖x₁ - x₂‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hne)
    rw [norm_sub_sq_eq_radial, heq, sub_self] at hnorm_pos
    have hcs_pos : 0 < ‖x₂‖ * ‖x₂‖ - ⟪x₁, x₂⟫_ℝ := by linarith
    rw [heq]
    have hprod_pos : 0 < (strainWeight α β ‖x₂‖ + strainWeight α β ‖x₂‖) *
        (‖x₂‖ * ‖x₂‖ - ⟪x₁, x₂⟫_ℝ) := mul_pos (heq ▸ hw_sum) hcs_pos
    linarith
  · have hg := strictMonoOn_radialStrainProfile hα hβ (norm_nonneg x₂) (norm_nonneg x₁) hgt
    linarith [mul_pos (sub_pos.mpr hg) (sub_pos.mpr hgt), mul_nonneg hw_sum.le hcs]

/-- Global nonexpansiveness of `radialStrainMap α β` on any real inner product space. -/
theorem norm_radialStrainMap_sub_le {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (x₁ x₂ : V) :
    ‖radialStrainMap α β x₁ - radialStrainMap α β x₂‖ ≤ ‖x₁ - x₂‖ := by
  refine le_of_nonneg_of_sq_le_sq (norm_nonneg _) ?_
  rw [norm_radialStrainMap_sub_sq, norm_sub_sq_eq_radial]
  have hg : (radialStrainProfile α β ‖x₁‖ - radialStrainProfile α β ‖x₂‖) ^ 2 ≤
      (‖x₁‖ - ‖x₂‖) ^ 2 := by
    rw [← sq_abs, ← sq_abs (‖x₁‖ - ‖x₂‖)]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (abs_radialStrainProfile_sub_le hα hβ (norm_nonneg x₁) (norm_nonneg x₂)) 2
  have hw_prod : strainWeight α β ‖x₁‖ * strainWeight α β ‖x₂‖ ≤ 1 := by
    simpa using mul_le_mul (strainWeight_le_one hα hβ ‖x₁‖) (strainWeight_le_one hα hβ ‖x₂‖)
      (strainWeight_nonneg hα hβ ‖x₂‖) zero_le_one
  nlinarith [norm_mul_norm_sub_inner_nonneg x₁ x₂]

/-- Global $1$-Lipschitz continuity of `radialStrainMap α β` for $\alpha > 0$ and $\beta \ge 0$. -/
theorem lipschitzWith_radialStrainMap {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) :
    LipschitzWith 1 (radialStrainMap α β : V → V) :=
  LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
    simpa [dist_eq_norm] using norm_radialStrainMap_sub_le hα hβ x₁ x₂

/-- Inner-product Lipschitz bound for `radialStrainMap α β` for $\alpha > 0$ and $\beta \ge 0$. -/
theorem inner_radialStrainMap_sub_le_norm_sq {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (x₁ x₂ : V) :
    ⟪radialStrainMap α β x₁ - radialStrainMap α β x₂, x₁ - x₂⟫_ℝ ≤ ‖x₁ - x₂‖ ^ 2 := by
  calc
    ⟪radialStrainMap α β x₁ - radialStrainMap α β x₂, x₁ - x₂⟫_ℝ
      ≤ ‖radialStrainMap α β x₁ - radialStrainMap α β x₂‖ * ‖x₁ - x₂‖ := real_inner_le_norm _ _
    _ ≤ ‖x₁ - x₂‖ * ‖x₁ - x₂‖ :=
        mul_le_mul_of_nonneg_right (norm_radialStrainMap_sub_le hα hβ x₁ x₂) (norm_nonneg _)
    _ = ‖x₁ - x₂‖ ^ 2 := (sq _).symm

/-- Bounded-ball quadratic coercivity of `radialStrainMap α β` for $\|x\| \le R$. -/
theorem strainWeight_mul_norm_sq_le_inner_radialStrainMap {α β R : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    {x : V} (hx : ‖x‖ ≤ R) :
    strainWeight α β R * ‖x‖ ^ 2 ≤ ⟪radialStrainMap α β x, x⟫_ℝ := by
  rw [radialStrainMap_def, real_inner_smul_left, real_inner_self_eq_norm_sq]
  exact mul_le_mul_of_nonneg_right
    (antitoneOn_strainWeight hα hβ (norm_nonneg x) ((norm_nonneg x).trans hx) hx) (sq_nonneg ‖x‖)

/-- Global $1$-coercivity (linear growth) of `radialStrainMap α β` for $\alpha > 0, \beta > 0$. -/
theorem linear_growth_le_inner_radialStrainMap {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (x : V) :
    (2 : ℝ) ^ (-(1 / α)) * β⁻¹ * ‖x‖ - (β⁻¹) ^ 2 ≤ ⟪radialStrainMap α β x, x⟫_ℝ := by
  rw [radialStrainMap_def, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hexp : -(1 / α) ≤ 0 := neg_nonpos.mpr (div_nonneg zero_le_one hα.le)
  have htwo_le : (2 : ℝ) ^ (-(1 / α)) ≤ 1 := by
    simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one (by norm_num : (1 : ℝ) ≤ 2) hexp
  rcases le_or_gt (β * ‖x‖) 1 with hle | hgt
  · have hx_le : ‖x‖ ≤ β⁻¹ := by rw [inv_eq_one_div, le_div_iff₀' hβ]; exact hle
    have hprod_le : (2 : ℝ) ^ (-(1 / α)) * β⁻¹ * ‖x‖ ≤ (β⁻¹) ^ 2 := by
      calc (2 : ℝ) ^ (-(1 / α)) * β⁻¹ * ‖x‖ ≤ 1 * β⁻¹ * β⁻¹ := by gcongr
        _ = (β⁻¹) ^ 2 := by ring
    linarith [mul_nonneg (strainWeight_nonneg hα hβ.le ‖x‖) (sq_nonneg ‖x‖)]
  · have hx_pos : 0 < ‖x‖ := pos_of_mul_pos_right (zero_lt_one.trans hgt) hβ.le
    have hpow_ge : 1 ≤ (β * ‖x‖) ^ α := Real.one_le_rpow hgt.le hα.le
    have hw_ge : (2 : ℝ) ^ (-(1 / α)) * (β * ‖x‖)⁻¹ ≤ strainWeight α β ‖x‖ := by
      rw [strainWeight_of_nonneg hα hx_pos.le]
      have hstep := Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith :
        1 + (β * ‖x‖) ^ α ≤ 2 * (β * ‖x‖) ^ α) hexp
      rwa [Real.mul_rpow zero_le_two (Real.rpow_nonneg (mul_nonneg hβ.le hx_pos.le) α),
        ← Real.rpow_mul (mul_nonneg hβ.le hx_pos.le), mul_neg, mul_one_div_cancel hα.ne',
        Real.rpow_neg_one] at hstep
    have h1 := mul_le_mul_of_nonneg_right hw_ge (sq_nonneg ‖x‖)
    have h2 : (2 : ℝ) ^ (-(1 / α)) * (β * ‖x‖)⁻¹ * ‖x‖ ^ 2 =
        (2 : ℝ) ^ (-(1 / α)) * β⁻¹ * ‖x‖ := by field_simp [hβ.ne', hx_pos.ne']
    linarith [sq_nonneg β⁻¹]

end InnerProductSpace

/-! ### Inverted hyperelastic secant profile and exact sub-limiting bijection -/

/-- Inverted hyperelastic secant weight $(1 - (\beta |s|)^\alpha)^{-1/\alpha}$, equal to $1$ at
$\beta = 0$. -/
noncomputable def hyperelasticSecant (α β s : ℝ) : ℝ :=
  if β = 0 then 1 else (1 - (β * |s|) ^ α) ^ (-(1 / α))

lemma hyperelasticSecant_def (α β s : ℝ) :
    hyperelasticSecant α β s = if β = 0 then 1 else (1 - (β * |s|) ^ α) ^ (-(1 / α)) := by rfl
@[simp, grind =] lemma hyperelasticSecant_zero_beta (α s : ℝ) : hyperelasticSecant α 0 s = 1 := by
  simp [hyperelasticSecant]
@[simp, grind =] lemma hyperelasticSecant_zero_right (α β : ℝ) : hyperelasticSecant α β 0 = 1 := by
  by_cases hβ : β = 0; · simp [hβ]
  by_cases hα : α = 0 <;> simp [hyperelasticSecant, *]
@[simp, grind =] lemma hyperelasticSecant_abs (α β s : ℝ) :
    hyperelasticSecant α β |s| = hyperelasticSecant α β s := by simp [hyperelasticSecant]
@[simp, grind =] lemma hyperelasticSecant_neg (α β s : ℝ) :
    hyperelasticSecant α β (-s) = hyperelasticSecant α β s := by simp [hyperelasticSecant]

/-- For $\alpha > 0$ and $s \ge 0$, `hyperelasticSecant α β s = (1 - (β * s) ^ α) ^ (-(1 / α))`. -/
lemma hyperelasticSecant_of_nonneg {α β s : ℝ} (hα : 0 < α) (hs : 0 ≤ s) :
    hyperelasticSecant α β s = (1 - (β * s) ^ α) ^ (-(1 / α)) := by
  by_cases hβ : β = 0 <;> simp [hyperelasticSecant, hβ, abs_of_nonneg hs, Real.zero_rpow hα.ne']

private lemma sub_rpow_pos_of_mul_lt_one {α β s : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hs : 0 ≤ s)
    (hbs : β * s < 1) : 0 < 1 - (β * s) ^ α :=
  sub_pos.mpr (Real.rpow_lt_one (mul_nonneg hβ hs) hbs hα)

private lemma one_sub_one_sub_rpow_pos {α δ : ℝ} (hα : 0 < α) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    0 < 1 - (1 - δ) ^ α :=
  sub_pos.mpr (Real.rpow_lt_one (sub_nonneg.mpr hδ₁.le) (by linarith) hα)

/-- Lower bound `1 ≤ hyperelasticSecant α β s` on $\{s \ge 0 \mid \beta s < 1\}$. -/
theorem one_le_hyperelasticSecant {α β s : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hs : 0 ≤ s)
    (hbs : β * s < 1) : 1 ≤ hyperelasticSecant α β s := by
  rw [hyperelasticSecant_of_nonneg hα hs]
  have hle : 1 - (β * s) ^ α ≤ 1 := by linarith [Real.rpow_nonneg (mul_nonneg hβ hs) α]
  simpa using Real.rpow_le_rpow_of_nonpos (sub_rpow_pos_of_mul_lt_one hα hβ hs hbs) hle
    (neg_nonpos.mpr (div_nonneg zero_le_one hα.le))

/-- Lower bound `1 ≤ hyperelasticSecant α β s` on $[0, 1/\beta)$ for $\alpha > 0, \beta > 0$. -/
theorem one_le_hyperelasticSecant_of_lt_one_div {α β s : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hs : 0 ≤ s) (hs_lt : s < 1 / β) : 1 ≤ hyperelasticSecant α β s :=
  one_le_hyperelasticSecant hα hβ.le hs ((lt_div_iff₀' hβ).mp hs_lt)

/-- Monotonicity of `hyperelasticSecant α β` on $\{s \ge 0 \mid \beta s < 1\}$. -/
theorem monotoneOn_hyperelasticSecant {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) :
    MonotoneOn (hyperelasticSecant α β) {s : ℝ | 0 ≤ s ∧ β * s < 1} := by
  rintro s₁ ⟨hs₁, _⟩ s₂ ⟨hs₂, hbs₂⟩ hle
  rw [hyperelasticSecant_of_nonneg hα hs₁, hyperelasticSecant_of_nonneg hα hs₂]
  have hpow := Real.rpow_le_rpow (mul_nonneg hβ hs₁) (mul_le_mul_of_nonneg_left hle hβ) hα.le
  exact Real.rpow_le_rpow_of_nonpos (sub_rpow_pos_of_mul_lt_one hα hβ hs₂ hbs₂) (by linarith)
    (neg_nonpos.mpr (div_nonneg zero_le_one hα.le))

/-- Strict monotonicity of $s \mapsto s\,\mathrm{hyperelasticSecant}(\alpha,\beta,s)$ on
$[0, 1/\beta)$ for $\alpha > 0$ and $\beta > 0$. -/
theorem strictMonoOn_mul_hyperelasticSecant {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    StrictMonoOn (fun s ↦ s * hyperelasticSecant α β s) {s : ℝ | 0 ≤ s ∧ s < 1 / β} := by
  rintro s₁ ⟨hs₁, hs₁_lt⟩ s₂ ⟨hs₂, hs₂_lt⟩ hlt
  have hbs₁ : β * s₁ < 1 := (lt_div_iff₀' hβ).mp hs₁_lt
  have hbs₂ : β * s₂ < 1 := (lt_div_iff₀' hβ).mp hs₂_lt
  calc s₁ * hyperelasticSecant α β s₁ ≤ s₁ * hyperelasticSecant α β s₂ :=
        mul_le_mul_of_nonneg_left
          (monotoneOn_hyperelasticSecant hα hβ.le ⟨hs₁, hbs₁⟩ ⟨hs₂, hbs₂⟩ hlt.le) hs₁
    _ < s₂ * hyperelasticSecant α β s₂ :=
        mul_lt_mul_of_pos_right hlt
          (zero_lt_one.trans_le (one_le_hyperelasticSecant hα hβ.le hs₂ hbs₂))

/-- Scalar left-cancellation identity between `hyperelasticSecant` and `strainWeight`. -/
theorem hyperelasticSecant_radialStrainProfile_mul_strainWeight {α β r : ℝ} (hα : 0 < α)
    (hβ : 0 ≤ β) (hr : 0 ≤ r) :
    hyperelasticSecant α β (radialStrainProfile α β r) * strainWeight α β r = 1 := by
  rw [hyperelasticSecant_of_nonneg hα (radialStrainProfile_nonneg hα hβ hr),
    strainWeight_of_nonneg hα hr]
  have hmul : β * radialStrainProfile α β r = (β * r) * strainWeight α β r := by
    rw [radialStrainProfile_def]; ring
  have hu_pos : 0 < 1 + (β * r) ^ α := by linarith [Real.rpow_nonneg (mul_nonneg hβ hr) α]
  have h1m : 1 - (β * radialStrainProfile α β r) ^ α = (1 + (β * r) ^ α)⁻¹ := by
    rw [hmul, Real.mul_rpow (mul_nonneg hβ hr) (strainWeight_nonneg hα hβ r),
      strainWeight_rpow_alpha hα hβ hr]
    field_simp [hu_pos.ne']; ring
  rw [h1m, ← Real.rpow_neg_one (1 + (β * r) ^ α), ← Real.rpow_mul hu_pos.le,
    ← Real.rpow_add hu_pos]
  norm_num

/-- Scalar right-cancellation identity between `strainWeight` and `hyperelasticSecant`. -/
theorem strainWeight_mul_hyperelasticSecant_eq_one {α β s : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (hs : 0 ≤ s) (hbs : β * s < 1) :
    strainWeight α β (s * hyperelasticSecant α β s) * hyperelasticSecant α β s = 1 := by
  have hsec_nn : 0 ≤ hyperelasticSecant α β s :=
    zero_le_one.trans (one_le_hyperelasticSecant hα hβ hs hbs)
  have hv_pos := sub_rpow_pos_of_mul_lt_one hα hβ hs hbs
  have hsec_rpow : hyperelasticSecant α β s ^ α = (1 - (β * s) ^ α)⁻¹ := by
    rw [hyperelasticSecant_of_nonneg hα hs, ← Real.rpow_mul hv_pos.le, neg_mul,
      div_mul_cancel₀ 1 hα.ne', Real.rpow_neg_one]
  have h1p : 1 + (β * (s * hyperelasticSecant α β s)) ^ α = (1 - (β * s) ^ α)⁻¹ := by
    have hmul : β * (s * hyperelasticSecant α β s) = (β * s) * hyperelasticSecant α β s := by ring
    rw [hmul, Real.mul_rpow (mul_nonneg hβ hs) hsec_nn, hsec_rpow]
    field_simp [hv_pos.ne']; ring
  rw [strainWeight_of_nonneg hα (mul_nonneg hs hsec_nn), h1p, hyperelasticSecant_of_nonneg hα hs,
    ← Real.rpow_neg_one (1 - (β * s) ^ α), ← Real.rpow_mul hv_pos.le, ← Real.rpow_add hv_pos]
  norm_num

/-- Scalar right-inverse identity `radialStrainProfile α β (s * hyperelasticSecant α β s) = s`. -/
theorem radialStrainProfile_mul_hyperelasticSecant {α β s : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (hs : 0 ≤ s) (hbs : β * s < 1) :
    radialStrainProfile α β (s * hyperelasticSecant α β s) = s := by
  rw [radialStrainProfile_def, mul_assoc, mul_comm (hyperelasticSecant α β s),
    strainWeight_mul_hyperelasticSecant_eq_one hα hβ hs hbs, mul_one]

section StressNormedSpace
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Normalized inverted hyperelastic stress response map
$\mathcal{S}_{\alpha,\beta}(y) = \mathrm{hyperelasticSecant}(\alpha,\beta,\|y\|)\,y$. -/
noncomputable def radialStressMap (α β : ℝ) (y : V) : V := hyperelasticSecant α β ‖y‖ • y

lemma radialStressMap_def (α β : ℝ) (y : V) :
    radialStressMap α β y = hyperelasticSecant α β ‖y‖ • y := by rfl
@[simp, grind =] lemma radialStressMap_zero_beta (α : ℝ) (y : V) : radialStressMap α 0 y = y := by
  simp [radialStressMap]
@[simp, grind =] lemma radialStressMap_zero_right (α β : ℝ) : radialStressMap α β (0 : V) = 0 := by
  simp [radialStressMap]
@[simp, grind =] lemma radialStressMap_neg (α β : ℝ) (y : V) :
    radialStressMap α β (-y) = -radialStressMap α β y := by simp [radialStressMap]

/-- Left-inversion `radialStressMap α β (radialStrainMap α β x) = x` on all of `V`. -/
theorem radialStressMap_radialStrainMap {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (x : V) :
    radialStressMap α β (radialStrainMap α β x) = x := by
  rw [radialStressMap_def, norm_radialStrainMap hα hβ, radialStrainMap_def, smul_smul,
    hyperelasticSecant_radialStrainProfile_mul_strainWeight hα hβ (norm_nonneg x), one_smul]

/-- Right-inversion `radialStrainMap α β (radialStressMap α β y) = y` for $\beta \|y\| < 1$. -/
theorem radialStrainMap_radialStressMap {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) {y : V}
    (hy : β * ‖y‖ < 1) :
    radialStrainMap α β (radialStressMap α β y) = y := by
  have hsec_nn : 0 ≤ hyperelasticSecant α β ‖y‖ :=
    zero_le_one.trans (one_le_hyperelasticSecant hα hβ (norm_nonneg y) hy)
  have hnorm : ‖radialStressMap α β y‖ = ‖y‖ * hyperelasticSecant α β ‖y‖ := by
    rw [radialStressMap_def, norm_smul, Real.norm_of_nonneg hsec_nn, mul_comm]
  rw [radialStrainMap_def, hnorm, radialStressMap_def, smul_smul,
    strainWeight_mul_hyperelasticSecant_eq_one hα hβ (norm_nonneg y) hy, one_smul]

/-- Right-inversion on the open ball $\|y\| < 1 / \beta$ for $\alpha > 0$ and $\beta > 0$. -/
theorem radialStrainMap_radialStressMap_of_lt_one_div {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {y : V}
    (hy : ‖y‖ < 1 / β) :
    radialStrainMap α β (radialStressMap α β y) = y :=
  radialStrainMap_radialStressMap hα hβ.le ((lt_div_iff₀' hβ).mp hy)

/-- Exact equivalence `V ≃ {y : V // ‖y‖ < 1 / β}` onto the sub-limiting open ball. -/
noncomputable def radialStrainEquiv (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) :
    V ≃ {y : V // ‖y‖ < 1 / β} where
  toFun x := ⟨radialStrainMap α β x, norm_radialStrainMap_lt hα hβ x⟩
  invFun y := radialStressMap α β y.1
  left_inv x := radialStressMap_radialStrainMap hα hβ.le x
  right_inv y := Subtype.ext (radialStrainMap_radialStressMap_of_lt_one_div hα hβ y.2)

@[simp, grind =] lemma coe_radialStrainEquiv_apply {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (x : V) :
    (radialStrainEquiv α β hα hβ x : V) = radialStrainMap α β x := by rfl

@[simp, grind =] lemma radialStrainEquiv_symm_apply {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (y : {y : V // ‖y‖ < 1 / β}) :
    (radialStrainEquiv α β hα hβ).symm y = radialStressMap α β y.1 := by rfl

/-- On nontrivial `V`, the norms of `radialStrainMap α β` equal $[0, 1/\beta)$. -/
theorem range_norm_radialStrainMap [Nontrivial V] {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (range fun x : V ↦ ‖radialStrainMap α β x‖) = Ico 0 (1 / β) := by
  ext s
  refine ⟨by rintro ⟨x, rfl⟩; exact ⟨norm_nonneg _, norm_radialStrainMap_lt hα hβ x⟩, ?_⟩
  rintro ⟨hs₀, hs₁⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let y : V := (s / ‖v‖) • v
  have hy_norm : ‖y‖ = s := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hs₀ hv_pos.le), div_mul_cancel₀ s hv_pos.ne']
  refine ⟨radialStressMap α β y, ?_⟩
  dsimp only
  rw [radialStrainMap_radialStressMap_of_lt_one_div hα hβ (hy_norm.trans_lt hs₁), hy_norm]

/-- Exact supremum `sSup (range fun x : V ↦ ‖radialStrainMap α β x‖) = 1 / β` on nontrivial `V`. -/
theorem sSup_range_norm_radialStrainMap [Nontrivial V] {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    sSup (range fun x : V ↦ ‖radialStrainMap α β x‖) = 1 / β := by
  rw [range_norm_radialStrainMap hα hβ, csSup_Ico (div_pos one_pos hβ)]

end StressNormedSpace

section StressInnerProductSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Strong $1$-monotonicity of `radialStressMap α β` when $\beta \|y_1\| < 1, \beta \|y_2\| < 1$. -/
theorem norm_sub_sq_le_inner_radialStressMap {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) {y₁ y₂ : V}
    (hy₁ : β * ‖y₁‖ < 1) (hy₂ : β * ‖y₂‖ < 1) :
    ‖y₁ - y₂‖ ^ 2 ≤ ⟪radialStressMap α β y₁ - radialStressMap α β y₂, y₁ - y₂⟫_ℝ :=
  norm_sub_sq_le_inner_radial
    (one_le_hyperelasticSecant hα hβ (norm_nonneg y₁) hy₁)
    (one_le_hyperelasticSecant hα hβ (norm_nonneg y₂) hy₂)
    ⟨fun hle ↦ monotoneOn_hyperelasticSecant hα hβ ⟨norm_nonneg y₁, hy₁⟩ ⟨norm_nonneg y₂, hy₂⟩ hle,
     fun hge ↦ monotoneOn_hyperelasticSecant hα hβ ⟨norm_nonneg y₂, hy₂⟩ ⟨norm_nonneg y₁, hy₁⟩ hge⟩

/-- Quadratic coercivity `‖y‖ ^ 2 ≤ ⟪radialStressMap α β y, y⟫_ℝ` for $\beta \|y\| < 1$. -/
theorem norm_sq_le_inner_radialStressMap {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) {y : V}
    (hy : β * ‖y‖ < 1) :
    ‖y‖ ^ 2 ≤ ⟪radialStressMap α β y, y⟫_ℝ := by
  simpa using norm_sub_sq_le_inner_radialStressMap hα hβ hy (by simp : β * ‖(0 : V)‖ < 1)

end StressInnerProductSpace

/-! ### Clamped global regularization and quantitative small-$\beta$ estimates -/

/-- Globally well-posed $\delta$-clamped hyperelastic secant weight. -/
noncomputable def clampedSecant (α β δ s : ℝ) : ℝ :=
  if β = 0 then 1 else hyperelasticSecant α β (min |s| ((1 - δ) / β))

lemma clampedSecant_def (α β δ s : ℝ) :
    clampedSecant α β δ s =
      if β = 0 then 1 else hyperelasticSecant α β (min |s| ((1 - δ) / β)) := by rfl

@[simp, grind =] lemma clampedSecant_zero_beta (α δ s : ℝ) : clampedSecant α 0 δ s = 1 := by
  simp [clampedSecant]

@[simp, grind =] lemma clampedSecant_abs (α β δ s : ℝ) :
    clampedSecant α β δ |s| = clampedSecant α β δ s := by simp [clampedSecant]

@[simp, grind =] lemma clampedSecant_neg (α β δ s : ℝ) :
    clampedSecant α β δ (-s) = clampedSecant α β δ s := by simp [clampedSecant]

/-- Sub-limiting agreement `clampedSecant α β δ s = hyperelasticSecant α β s`. -/
theorem clampedSecant_eq_hyperelasticSecant (α : ℝ) {β δ s : ℝ} (hβ : 0 ≤ β)
    (hs : β * |s| ≤ 1 - δ) :
    clampedSecant α β δ s = hyperelasticSecant α β s := by
  rcases eq_or_lt_of_le hβ with rfl | hβ_pos
  · simp
  · simp only [clampedSecant_def, hβ_pos.ne', ↓reduceIte,
      min_eq_left ((le_div_iff₀' hβ_pos).mpr hs), hyperelasticSecant_abs]

private lemma clamped_arg_bounds {β δ : ℝ} (hβ : 0 < β) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (s : ℝ) :
    0 ≤ min |s| ((1 - δ) / β) ∧ β * min |s| ((1 - δ) / β) ≤ 1 - δ ∧
      β * min |s| ((1 - δ) / β) < 1 := by
  have hm_nn : 0 ≤ min |s| ((1 - δ) / β) :=
    le_min (abs_nonneg s) (div_nonneg (sub_nonneg.mpr hδ₁.le) hβ.le)
  have hbm : β * min |s| ((1 - δ) / β) ≤ 1 - δ := by
    calc β * min |s| ((1 - δ) / β) ≤ β * ((1 - δ) / β) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hβ.le
      _ = 1 - δ := mul_div_cancel₀ _ hβ.ne'
  exact ⟨hm_nn, hbm, by linarith⟩

/-- Uniform lower bound `1 ≤ clampedSecant α β δ s` for $\alpha > 0$, $\beta \ge 0$, and
$0 < \delta < 1$. -/
theorem one_le_clampedSecant {α β δ : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (s : ℝ) :
    1 ≤ clampedSecant α β δ s := by
  rcases eq_or_lt_of_le hβ with rfl | hβ_pos
  · simp
  · obtain ⟨hm_nn, _, hm_lt⟩ := clamped_arg_bounds hβ_pos hδ₀ hδ₁ s
    simp only [clampedSecant_def, hβ_pos.ne', ↓reduceIte]
    exact one_le_hyperelasticSecant hα hβ_pos.le hm_nn hm_lt

/-- Uniform upper bound `clampedSecant α β δ s ≤ (1 - (1 - δ) ^ α) ^ (-(1 / α))`. -/
theorem clampedSecant_le {α β δ : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (s : ℝ) :
    clampedSecant α β δ s ≤ (1 - (1 - δ) ^ α) ^ (-(1 / α)) := by
  have h1m_pos := one_sub_one_sub_rpow_pos hα hδ₀ hδ₁
  have hexp : -(1 / α) ≤ 0 := neg_nonpos.mpr (div_nonneg zero_le_one hα.le)
  rcases eq_or_lt_of_le hβ with rfl | hβ_pos
  · rw [clampedSecant_zero_beta]
    have h1m_le : 1 - (1 - δ) ^ α ≤ 1 := by linarith [Real.rpow_nonneg (sub_nonneg.mpr hδ₁.le) α]
    simpa using Real.rpow_le_rpow_of_nonpos h1m_pos h1m_le hexp
  · obtain ⟨hm_nn, hbm, _⟩ := clamped_arg_bounds hβ_pos hδ₀ hδ₁ s
    simp only [clampedSecant_def, hβ_pos.ne', ↓reduceIte, hyperelasticSecant_of_nonneg hα hm_nn]
    have hpow := Real.rpow_le_rpow (mul_nonneg hβ_pos.le hm_nn) hbm hα.le
    exact Real.rpow_le_rpow_of_nonpos h1m_pos (by linarith) hexp

/-- Monotonicity of `clampedSecant α β δ` on $[0, \infty)$ for $\delta \in (0, 1)$. -/
theorem monotoneOn_clampedSecant {α β δ : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hδ₀ : 0 < δ)
    (hδ₁ : δ < 1) :
    MonotoneOn (clampedSecant α β δ) (Ici 0) := by
  intro s₁ hs₁ s₂ hs₂ hle
  rcases eq_or_lt_of_le hβ with rfl | hβ_pos
  · simp
  · obtain ⟨hm₁_nn, _, hm₁_lt⟩ := clamped_arg_bounds hβ_pos hδ₀ hδ₁ s₁
    obtain ⟨hm₂_nn, _, hm₂_lt⟩ := clamped_arg_bounds hβ_pos hδ₀ hδ₁ s₂
    simp only [clampedSecant_def, hβ_pos.ne', ↓reduceIte]
    rw [abs_of_nonneg hs₁] at hm₁_nn hm₁_lt ⊢
    rw [abs_of_nonneg hs₂] at hm₂_nn hm₂_lt ⊢
    exact monotoneOn_hyperelasticSecant hα hβ_pos.le ⟨hm₁_nn, hm₁_lt⟩ ⟨hm₂_nn, hm₂_lt⟩
      (min_le_min_right _ hle)

private lemma continuousOn_hyperelasticSecant_Icc {α β a b : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (ha : 0 ≤ a) (hbb : β * b < 1) :
    ContinuousOn (hyperelasticSecant α β) (Icc a b) := by
  have hbase : ContinuousOn (fun t : ℝ ↦ 1 - (β * t) ^ α) (Icc a b) :=
    continuousOn_const.sub
      ((continuousOn_const.mul continuousOn_id).rpow_const fun _ _ ↦ Or.inr hα.le)
  refine (hbase.rpow_const fun t ht ↦ Or.inl ?_).congr
    fun t ht ↦ hyperelasticSecant_of_nonneg hα (ha.trans ht.1)
  exact (sub_rpow_pos_of_mul_lt_one hα hβ (ha.trans ht.1)
    ((mul_le_mul_of_nonneg_left ht.2 hβ).trans_lt hbb)).ne'

private lemma hasDerivAt_hyperelasticSecant {α β s : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hs : 0 < s) (hbs : β * s < 1) :
    HasDerivAt (hyperelasticSecant α β)
      ((1 - (β * s) ^ α) ^ (-(1 / α) - 1) * s ^ (α - 1) * β ^ α) s := by
  have hbs_pos : 0 < β * s := mul_pos hβ hs
  have hv_pos := sub_rpow_pos_of_mul_lt_one hα hβ.le hs.le hbs
  have hd_bs := (hasDerivAt_id' s).const_mul β
  rw [mul_one] at hd_bs
  have hd_v := HasDerivAt.const_sub 1 (hd_bs.rpow_const (p := α) (Or.inl hbs_pos.ne'))
  have hd_sec := hd_v.rpow_const (p := -(1 / α)) (Or.inl hv_pos.ne')
  have hval : (-(β * α * (β * s) ^ (α - 1))) * (-(1 / α)) * (1 - (β * s) ^ α) ^ (-(1 / α) - 1) =
      (1 - (β * s) ^ α) ^ (-(1 / α) - 1) * s ^ (α - 1) * β ^ α := by
    have hb_pow : β * β ^ (α - 1) = β ^ α := by
      rw [mul_comm, ← Real.rpow_add_one hβ.ne' (α - 1)]; ring_nf
    rw [Real.mul_rpow hβ.le hs.le]
    calc (-(β * α * (β ^ (α - 1) * s ^ (α - 1)))) * (-(1 / α)) * (1 - (β * s) ^ α) ^ (-(1 / α) - 1)
        = (1 / α * α) * (1 - (β * s) ^ α) ^ (-(1 / α) - 1) * s ^ (α - 1) * (β * β ^ (α - 1)) := by
            ring
      _ = (1 - (β * s) ^ α) ^ (-(1 / α) - 1) * s ^ (α - 1) * β ^ α := by
            rw [one_div_mul_cancel hα.ne', hb_pow]; ring
  rw [← hval]
  refine hd_sec.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hs ((lt_div_iff₀' hβ).mpr hbs)] with t ht
  exact hyperelasticSecant_of_nonneg hα ht.1.le ▸ rfl

private lemma hasDerivAt_mul_hyperelasticSecant {α β s : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hs : 0 < s) (hbs : β * s < 1) :
    HasDerivAt (fun t ↦ t * hyperelasticSecant α β t) ((1 - (β * s) ^ α) ^ (-(1 + 1 / α))) s := by
  have hv_pos := sub_rpow_pos_of_mul_lt_one hα hβ.le hs.le hbs
  have hd_prod : HasDerivAt (fun t ↦ t * hyperelasticSecant α β t)
      (1 * hyperelasticSecant α β s +
        s * ((1 - (β * s) ^ α) ^ (-(1 / α) - 1) * s ^ (α - 1) * β ^ α)) s :=
    (hasDerivAt_id' s).mul (hasDerivAt_hyperelasticSecant hα hβ hs hbs)
  convert hd_prod using 1
  have hs_pow : s * s ^ (α - 1) = s ^ α := by
    rw [mul_comm, ← Real.rpow_add_one hs.ne' (α - 1)]; ring_nf
  have hv_split : (1 - (β * s) ^ α) ^ (-(1 / α)) =
      (1 - (β * s) ^ α) ^ (-(1 + 1 / α)) * (1 - (β * s) ^ α) := by
    rw [← Real.rpow_add_one hv_pos.ne' (-(1 + 1 / α))]; ring_nf
  have hexp : -(1 / α) - 1 = -(1 + 1 / α) := by ring
  rw [one_mul, hyperelasticSecant_of_nonneg hα hs.le, hexp, hv_split, Real.mul_rpow hβ.le hs.le]
  calc (1 - (β ^ α * s ^ α)) ^ (-(1 + 1 / α))
      = (1 - (β ^ α * s ^ α)) ^ (-(1 + 1 / α)) * (1 - β ^ α * s ^ α) +
          (1 - (β ^ α * s ^ α)) ^ (-(1 + 1 / α)) * (s * s ^ (α - 1)) * β ^ α := by
            rw [hs_pow]; ring
    _ = (1 - (β ^ α * s ^ α)) ^ (-(1 + 1 / α)) * (1 - β ^ α * s ^ α) +
          s * ((1 - (β ^ α * s ^ α)) ^ (-(1 + 1 / α)) * s ^ (α - 1) * β ^ α) := by ring

private lemma abs_mul_clampedSecant_sub_le {α β δ s₁ s₂ : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) :
    |s₁ * clampedSecant α β δ s₁ - s₂ * clampedSecant α β δ s₂| ≤
      (1 - (1 - δ) ^ α) ^ (-(1 + 1 / α)) * |s₁ - s₂| := by
  let M : ℝ := (1 - (1 - δ) ^ α) ^ (-(1 + 1 / α))
  have h1m_pos := one_sub_one_sub_rpow_pos hα hδ₀ hδ₁
  have h1m_le : 1 - (1 - δ) ^ α ≤ 1 := by linarith [Real.rpow_nonneg (sub_nonneg.mpr hδ₁.le) α]
  have hexp_M : -(1 + 1 / α) ≤ 0 := neg_nonpos.mpr (by positivity)
  have h1_le_M : 1 ≤ M := by simpa [M] using Real.rpow_le_rpow_of_nonpos h1m_pos h1m_le hexp_M
  have hsec_max_le_M : (1 - (1 - δ) ^ α) ^ (-(1 / α)) ≤ M :=
    Real.rpow_le_rpow_of_exponent_ge h1m_pos h1m_le (by linarith)
  rcases eq_or_lt_of_le hβ with rfl | hβ_pos
  · simp only [clampedSecant_zero_beta, mul_one]
    exact le_mul_of_one_le_left (abs_nonneg _) h1_le_M
  · let sStar : ℝ := (1 - δ) / β
    have hsStar_nn : 0 ≤ sStar := div_nonneg (sub_nonneg.mpr hδ₁.le) hβ_pos.le
    have hbsStar : β * sStar = 1 - δ := mul_div_cancel₀ _ hβ_pos.ne'
    have hsStar_lt : β * sStar < 1 := by linarith
    have hsub : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ sStar →
        b * clampedSecant α β δ b - a * clampedSecant α β δ a ≤ M * (b - a) := by
      intro a b ha hab hb_le
      have hag : ∀ t ≤ sStar, 0 ≤ t → clampedSecant α β δ t = hyperelasticSecant α β t :=
        fun t ht htnn ↦ clampedSecant_eq_hyperelasticSecant α hβ_pos.le
          (by rw [abs_of_nonneg htnn, ← hbsStar]; exact mul_le_mul_of_nonneg_left ht hβ_pos.le)
      have hlip := mvt_lip_on_Icc (f := fun t ↦ t * hyperelasticSecant α β t)
        (f' := fun t ↦ (1 - (β * t) ^ α) ^ (-(1 + 1 / α))) (R := sStar) (M := M)
        (continuousOn_id.mul (continuousOn_hyperelasticSecant_Icc hα hβ_pos.le le_rfl hsStar_lt))
        (fun c hc ↦ by
          have hbc : β * c ≤ 1 - δ := hbsStar ▸ mul_le_mul_of_nonneg_left hc.2.le hβ_pos.le
          have hpow := Real.rpow_le_rpow (mul_nonneg hβ_pos.le hc.1.le) hbc hα.le
          exact ⟨hasDerivAt_mul_hyperelasticSecant hα hβ_pos hc.1 (by linarith),
            Real.rpow_nonneg (by linarith) _,
            Real.rpow_le_rpow_of_nonpos h1m_pos (by linarith) hexp_M⟩)
        (ha.trans hab) hb_le ha (hab.trans hb_le)
      rw [abs_of_nonneg (sub_nonneg.mpr hab)] at hlip
      rw [hag b hb_le (ha.trans hab), hag a (hab.trans hb_le) ha]
      exact (abs_le.mp hlip).2
    have hsup : ∀ {a b : ℝ}, sStar ≤ a → a ≤ b →
        b * clampedSecant α β δ b - a * clampedSecant α β δ a ≤ M * (b - a) := by
      intro a b ha_ge hab
      have hca : clampedSecant α β δ a = hyperelasticSecant α β sStar := by
        simp only [clampedSecant_def, hβ_pos.ne', ↓reduceIte, abs_of_nonneg (hsStar_nn.trans ha_ge)]
        exact congrArg (hyperelasticSecant α β) (min_eq_right ha_ge)
      have hcb : clampedSecant α β δ b = hyperelasticSecant α β sStar := by
        simp only [clampedSecant_def, hβ_pos.ne', ↓reduceIte,
          abs_of_nonneg ((hsStar_nn.trans ha_ge).trans hab)]
        exact congrArg (hyperelasticSecant α β) (min_eq_right (ha_ge.trans hab))
      have hsec_le : hyperelasticSecant α β sStar ≤ M :=
        hca ▸ (clampedSecant_le hα hβ_pos.le hδ₀ hδ₁ a).trans hsec_max_le_M
      rw [hca, hcb, ← sub_mul, mul_comm M]
      exact mul_le_mul_of_nonneg_left hsec_le (sub_nonneg.mpr hab)
    have hall : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b →
        0 ≤ b * clampedSecant α β δ b - a * clampedSecant α β δ a ∧
          b * clampedSecant α β δ b - a * clampedSecant α β δ a ≤ M * (b - a) := by
      intro a b ha hab
      refine ⟨sub_nonneg.mpr (mul_le_mul hab
        (monotoneOn_clampedSecant hα hβ_pos.le hδ₀ hδ₁ ha (ha.trans hab) hab)
        (zero_le_one.trans (one_le_clampedSecant hα hβ_pos.le hδ₀ hδ₁ a)) (ha.trans hab)), ?_⟩
      rcases le_or_gt b sStar with hb_le | hb_gt
      · exact hsub ha hab hb_le
      · rcases le_or_gt sStar a with ha_ge | ha_lt
        · exact hsup ha_ge hab
        · linarith [hsub ha ha_lt.le le_rfl, hsup le_rfl hb_gt.le]
    rcases le_total s₁ s₂ with hle | hge
    · obtain ⟨hnn, hbd⟩ := hall hs₁ hle
      rwa [abs_sub_comm, abs_of_nonneg hnn, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
    · obtain ⟨hnn, hbd⟩ := hall hs₂ hge
      rwa [abs_of_nonneg hnn, abs_of_nonneg (sub_nonneg.mpr hge)]

section ClampedNormedSpace
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Globally well-posed $\delta$-clamped hyperelastic stress map
$\mathcal{S}_{\alpha,\beta,\delta}(y) = \mathrm{clampedSecant}(\alpha,\beta,\delta,\|y\|)\,y$. -/
noncomputable def clampedStressMap (α β δ : ℝ) (y : V) : V := clampedSecant α β δ ‖y‖ • y

lemma clampedStressMap_def (α β δ : ℝ) (y : V) :
    clampedStressMap α β δ y = clampedSecant α β δ ‖y‖ • y := by rfl
@[simp, grind =] lemma clampedStressMap_zero_beta (α δ : ℝ) (y : V) :
    clampedStressMap α 0 δ y = y := by simp [clampedStressMap]
@[simp, grind =] lemma clampedStressMap_zero_right (α β δ : ℝ) :
    clampedStressMap α β δ (0 : V) = 0 := by simp [clampedStressMap]
@[simp, grind =] lemma clampedStressMap_neg (α β δ : ℝ) (y : V) :
    clampedStressMap α β δ (-y) = -clampedStressMap α β δ y := by simp [clampedStressMap]

/-- Sub-limiting agreement `clampedStressMap α β δ y = radialStressMap α β y` when
$\beta \|y\| \le 1 - \delta$. -/
theorem clampedStressMap_eq_radialStressMap (α : ℝ) {β δ : ℝ} (hβ : 0 ≤ β) {y : V}
    (hy : β * ‖y‖ ≤ 1 - δ) :
    clampedStressMap α β δ y = radialStressMap α β y := by
  rw [clampedStressMap_def, radialStressMap_def,
    clampedSecant_eq_hyperelasticSecant α hβ (by simpa [abs_of_nonneg (norm_nonneg y)] using hy)]

end ClampedNormedSpace

section ClampedInnerProductSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Global $1$-strong monotonicity of `clampedStressMap α β δ` on all of `V`. -/
theorem norm_sub_sq_le_inner_clampedStressMap {α β δ : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (y₁ y₂ : V) :
    ‖y₁ - y₂‖ ^ 2 ≤ ⟪clampedStressMap α β δ y₁ - clampedStressMap α β δ y₂, y₁ - y₂⟫_ℝ :=
  norm_sub_sq_le_inner_radial
    (one_le_clampedSecant hα hβ hδ₀ hδ₁ ‖y₁‖)
    (one_le_clampedSecant hα hβ hδ₀ hδ₁ ‖y₂‖)
    ⟨fun hle ↦ monotoneOn_clampedSecant hα hβ hδ₀ hδ₁ (norm_nonneg y₁) (norm_nonneg y₂) hle,
     fun hge ↦ monotoneOn_clampedSecant hα hβ hδ₀ hδ₁ (norm_nonneg y₂) (norm_nonneg y₁) hge⟩

/-- Explicit global Lipschitz norm bound for `clampedStressMap α β δ` on all of `V`. -/
theorem norm_clampedStressMap_sub_le {α β δ : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hδ₀ : 0 < δ)
    (hδ₁ : δ < 1) (y₁ y₂ : V) :
    ‖clampedStressMap α β δ y₁ - clampedStressMap α β δ y₂‖ ≤
      (1 - (1 - δ) ^ α) ^ (-(1 + 1 / α)) * ‖y₁ - y₂‖ := by
  let M : ℝ := (1 - (1 - δ) ^ α) ^ (-(1 + 1 / α))
  have h1m_pos := one_sub_one_sub_rpow_pos hα hδ₀ hδ₁
  have hM_nn : 0 ≤ M := Real.rpow_nonneg h1m_pos.le _
  have h1m_le : 1 - (1 - δ) ^ α ≤ 1 := by linarith [Real.rpow_nonneg (sub_nonneg.mpr hδ₁.le) α]
  have hsec_le_M : ∀ s : ℝ, clampedSecant α β δ s ≤ M := fun s ↦
    (clampedSecant_le hα hβ hδ₀ hδ₁ s).trans
      (Real.rpow_le_rpow_of_exponent_ge h1m_pos h1m_le (by linarith))
  refine le_of_nonneg_of_sq_le_sq (mul_nonneg hM_nn (norm_nonneg _)) ?_
  rw [clampedStressMap_def, clampedStressMap_def, norm_radial_sub_sq, mul_pow,
    norm_sub_sq_eq_radial]
  have hsq_abs := pow_le_pow_left₀ (abs_nonneg _)
    (abs_mul_clampedSecant_sub_le hα hβ hδ₀ hδ₁ (norm_nonneg y₁) (norm_nonneg y₂)) 2
  rw [sq_abs, mul_pow, sq_abs] at hsq_abs
  have hw₂_nn : 0 ≤ clampedSecant α β δ ‖y₂‖ :=
    zero_le_one.trans (one_le_clampedSecant hα hβ hδ₀ hδ₁ ‖y₂‖)
  have hw_prod : clampedSecant α β δ ‖y₁‖ * clampedSecant α β δ ‖y₂‖ ≤ M ^ 2 := by
    simpa [sq] using mul_le_mul (hsec_le_M ‖y₁‖) (hsec_le_M ‖y₂‖) hw₂_nn hM_nn
  nlinarith [norm_mul_norm_sub_inner_nonneg y₁ y₂]

/-- Global Lipschitz continuity of `clampedStressMap α β δ` on all of `V`. -/
theorem lipschitzWith_clampedStressMap {α β δ : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hδ₀ : 0 < δ)
    (hδ₁ : δ < 1) :
    LipschitzWith (Real.toNNReal ((1 - (1 - δ) ^ α) ^ (-(1 + 1 / α))))
      (clampedStressMap α β δ : V → V) := by
  refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
  have hM_nn : 0 ≤ (1 - (1 - δ) ^ α) ^ (-(1 + 1 / α)) :=
    Real.rpow_nonneg (one_sub_one_sub_rpow_pos hα hδ₀ hδ₁).le _
  rw [Real.coe_toNNReal _ hM_nn, dist_eq_norm, dist_eq_norm]
  exact norm_clampedStressMap_sub_le hα hβ hδ₀ hδ₁ y₁ y₂

/-- Existence of a global `NNReal` Lipschitz constant
$L \le (1 - (1 - \delta)^\alpha)^{-(1+1/\alpha)}$ for `clampedStressMap α β δ` on all of `V`. -/
theorem exists_lipschitzWith_clampedStressMap {α β δ : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    ∃ L : NNReal, (L : ℝ) ≤ (1 - (1 - δ) ^ α) ^ (-(1 + 1 / α)) ∧
      LipschitzWith L (clampedStressMap α β δ : V → V) := by
  refine ⟨Real.toNNReal ((1 - (1 - δ) ^ α) ^ (-(1 + 1 / α))), ?_,
    lipschitzWith_clampedStressMap hα hβ hδ₀ hδ₁⟩
  rw [Real.coe_toNNReal _ (Real.rpow_nonneg (one_sub_one_sub_rpow_pos hα hδ₀ hδ₁).le _)]

end ClampedInnerProductSpace

/-- Nonnegativity of `hyperelasticSecant α β s - 1` when $0 \le s$ and $\beta s \le 1 - \delta$. -/
theorem hyperelasticSecant_sub_one_nonneg {α β δ s : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hδ₀ : 0 < δ)
    (hs : 0 ≤ s) (hbs : β * s ≤ 1 - δ) :
    0 ≤ hyperelasticSecant α β s - 1 :=
  sub_nonneg.mpr (one_le_hyperelasticSecant hα hβ hs (by linarith))

/-- Quantitative small-$\beta$ perturbation upper bound on `hyperelasticSecant`. -/
theorem hyperelasticSecant_sub_one_le {α β δ s : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hδ₀ : 0 < δ)
    (hδ₁ : δ < 1) (hs : 0 ≤ s) (hbs : β * s ≤ 1 - δ) :
    hyperelasticSecant α β s - 1 ≤
      ((1 - (1 - δ) ^ α) ^ (-(1 + 1 / α)) / α) * (β * s) ^ α := by
  let u : ℝ := (β * s) ^ α
  have hu_nn : 0 ≤ u := Real.rpow_nonneg (mul_nonneg hβ hs) α
  have hu_le : u ≤ (1 - δ) ^ α := Real.rpow_le_rpow (mul_nonneg hβ hs) hbs hα.le
  have h1m_pos := one_sub_one_sub_rpow_pos hα hδ₀ hδ₁
  rw [hyperelasticSecant_of_nonneg hα hs]
  rcases eq_or_lt_of_le hu_nn with hu_zero | hu_pos
  · dsimp only [u] at hu_zero
    rw [← hu_zero]
    simp
  · let φ : ℝ → ℝ := fun t ↦ (1 - t) ^ (-(1 / α))
    have hcont : ContinuousOn φ (Icc 0 u) :=
      (continuousOn_const.sub continuousOn_id).rpow_const fun t ht ↦ Or.inl
        (by linarith [ht.2] : 0 < 1 - t).ne'
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ
      (fun t ↦ (1 - t) ^ (-(1 + 1 / α)) / α) hu_pos hcont
      (fun t ht ↦ by
        have ht_pos : 0 < 1 - t := by linarith [ht.2]
        have hd : HasDerivAt φ ((-1) * (-(1 / α)) * (1 - t) ^ (-(1 / α) - 1)) t :=
          (HasDerivAt.const_sub 1 (hasDerivAt_id' t)).rpow_const
            (p := -(1 / α)) (Or.inl ht_pos.ne')
        have hexp : -(1 / α) - 1 = -(1 + 1 / α) := by ring
        convert hd using 1
        rw [hexp]; ring)
    have hd_le : (1 - c) ^ (-(1 + 1 / α)) / α ≤ (1 - (1 - δ) ^ α) ^ (-(1 + 1 / α)) / α :=
      div_le_div_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos h1m_pos (by linarith [hc.2]) (neg_nonpos.mpr (by positivity)))
        hα.le
    have hφ0 : φ 0 = 1 := by simp [φ]
    rw [hφ0, sub_zero, eq_div_iff hu_pos.ne'] at hslope
    exact hslope.symm.trans_le (mul_le_mul_of_nonneg_right hd_le hu_pos.le)

/-- Quantitative Lipschitz estimate for `hyperelasticSecant` on $[0, R]$ when $\alpha \ge 1$ and
$\beta R \le 1 - \delta$ ($0 < \delta < 1$). -/
theorem abs_hyperelasticSecant_sub_le {α β δ R s₁ s₂ : ℝ} (hα : 1 ≤ α) (hβ : 0 ≤ β)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hs₁ : 0 ≤ s₁) (hs₁R : s₁ ≤ R) (hs₂ : 0 ≤ s₂) (hs₂R : s₂ ≤ R)
    (hbR : β * R ≤ 1 - δ) :
    |hyperelasticSecant α β s₁ - hyperelasticSecant α β s₂| ≤
      (1 - (1 - δ) ^ α) ^ (-(1 / α) - 1) * R ^ (α - 1) * β ^ α * |s₁ - s₂| := by
  have hα_pos : 0 < α := zero_lt_one.trans_le hα
  have h1m_pos := one_sub_one_sub_rpow_pos hα_pos hδ₀ hδ₁
  rcases eq_or_lt_of_le hβ with rfl | hβ_pos
  · simp [Real.zero_rpow hα_pos.ne']
  · have hbR_lt : β * R < 1 := by linarith
    refine mvt_lip_on_Icc (R := R)
      (f' := fun t ↦ (1 - (β * t) ^ α) ^ (-(1 / α) - 1) * t ^ (α - 1) * β ^ α)
      (continuousOn_hyperelasticSecant_Icc hα_pos hβ_pos.le le_rfl hbR_lt)
      (fun c hc ↦ ?_) hs₁ hs₁R hs₂ hs₂R
    have hbc_lt : β * c < 1 := (mul_lt_mul_of_pos_left hc.2 hβ_pos).trans hbR_lt
    have hpow_bc := Real.rpow_le_rpow (mul_nonneg hβ_pos.le hc.1.le)
      ((mul_le_mul_of_nonneg_left hc.2.le hβ_pos.le).trans hbR) hα_pos.le
    have h1m_le_c : 1 - (1 - δ) ^ α ≤ 1 - (β * c) ^ α := by linarith
    have hexp : -(1 / α) - 1 ≤ 0 := by
      have : 0 ≤ 1 / α + 1 := by positivity
      linarith
    have hf1 := Real.rpow_le_rpow_of_nonpos h1m_pos h1m_le_c hexp
    have hf2 := Real.rpow_le_rpow hc.1.le hc.2.le (sub_nonneg.mpr hα)
    refine ⟨hasDerivAt_hyperelasticSecant hα_pos hβ_pos hc.1 hbc_lt,
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _)
        (Real.rpow_nonneg hc.1.le _)) (Real.rpow_nonneg hβ_pos.le α),
      mul_le_mul_of_nonneg_right
        (mul_le_mul hf1 hf2 (Real.rpow_nonneg hc.1.le _) (Real.rpow_nonneg h1m_pos.le _))
        (Real.rpow_nonneg hβ_pos.le α)⟩

/-! ### Hyperelastic scalar stored-energy potential -/

/-- Scalar radial stored-energy profile
$\Phi_{\alpha,\beta}(s) = \int_0^{|s|} r\,\mathrm{hyperelasticSecant}(\alpha,\beta,r)\,dr$. -/
noncomputable def radialEnergyProfile (α β s : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..|s|, r * hyperelasticSecant α β r

lemma radialEnergyProfile_def (α β s : ℝ) :
    radialEnergyProfile α β s = ∫ r in (0 : ℝ)..|s|, r * hyperelasticSecant α β r := by rfl
@[simp, grind =] lemma radialEnergyProfile_zero_right (α β : ℝ) :
    radialEnergyProfile α β 0 = 0 := by simp [radialEnergyProfile]
@[simp, grind =] lemma radialEnergyProfile_abs (α β s : ℝ) :
    radialEnergyProfile α β |s| = radialEnergyProfile α β s := by simp [radialEnergyProfile]
@[simp, grind =] lemma radialEnergyProfile_neg (α β s : ℝ) :
    radialEnergyProfile α β (-s) = radialEnergyProfile α β s := by simp [radialEnergyProfile]

@[simp, grind =] lemma radialEnergyProfile_zero_beta (α s : ℝ) :
    radialEnergyProfile α 0 s = (1 / 2 : ℝ) * s ^ 2 := by
  rw [radialEnergyProfile_def]
  simp only [hyperelasticSecant_zero_beta, mul_one]
  have hd : ∀ r ∈ uIcc (0 : ℝ) |s|, HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) r r := fun r _ ↦ by
    convert ((hasDerivAt_pow 2 r).const_mul (1 / 2 : ℝ)) using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (continuous_id.intervalIntegrable _ _)]
  simp [sq_abs]

private lemma radialEnergyProfile_eq_sq_integral (α β s : ℝ) :
    radialEnergyProfile α β s =
      ∫ u in (0 : ℝ)..s ^ 2, (1 / 2 : ℝ) * hyperelasticSecant α β (Real.sqrt |u|) := by
  let g : ℝ → ℝ := fun u ↦ (1 / 2 : ℝ) * hyperelasticSecant α β (Real.sqrt |u|)
  have hcomp := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := (0 : ℝ)) (b := |s|) (f := fun x : ℝ ↦ x ^ 2) (f' := fun x : ℝ ↦ 2 * x) (g := g)
    (continuous_pow 2).continuousOn
    (fun x _ ↦ by convert hasDerivAt_pow 2 x using 1; ring)
    (fun x hx ↦ by rw [min_eq_left (abs_nonneg s)] at hx; linarith [hx.1])
  have hcongr : (∫ r in (0 : ℝ)..|s|, r * hyperelasticSecant α β r) =
      ∫ r in (0 : ℝ)..|s|, (g ∘ fun x : ℝ ↦ x ^ 2) r * (2 * r) := by
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le (abs_nonneg s)] at hr
    simp only [Function.comp_apply, g, abs_of_nonneg (sq_nonneg r), Real.sqrt_sq hr.1]; ring
  rw [radialEnergyProfile_def, hcongr, hcomp]
  simp [g, sq_abs]

section StoredEnergyNormedGroup
variable {V : Type*} [NormedAddCommGroup V]

/-- Normalized hyperelastic stored-energy functional
$\mathcal{W}_{\alpha,\beta}(y) = \mathrm{radialEnergyProfile}(\alpha,\beta,\|y\|)$. -/
noncomputable def radialStoredEnergy (α β : ℝ) (y : V) : ℝ := radialEnergyProfile α β ‖y‖

lemma radialStoredEnergy_def (α β : ℝ) (y : V) :
    radialStoredEnergy α β y = radialEnergyProfile α β ‖y‖ := by rfl
@[simp, grind =] lemma radialStoredEnergy_zero_right (α β : ℝ) :
    radialStoredEnergy α β (0 : V) = 0 := by simp [radialStoredEnergy]
@[simp, grind =] lemma radialStoredEnergy_neg (α β : ℝ) (y : V) :
    radialStoredEnergy α β (-y) = radialStoredEnergy α β y := by simp [radialStoredEnergy]
/-- At $\beta = 0$, `radialStoredEnergy α 0 y = (1 / 2) * ‖y‖ ^ 2`. -/
@[simp, grind =] theorem radialStoredEnergy_zero_beta (α : ℝ) (y : V) :
    radialStoredEnergy α 0 y = (1 / 2 : ℝ) * ‖y‖ ^ 2 := by simp [radialStoredEnergy]

/-- Closed-form evaluation of `radialStoredEnergy 2 β y` for $\beta > 0$ and $\beta \|y\| \le 1$. -/
theorem radialStoredEnergy_two_eq {β : ℝ} (hβ : 0 < β) {y : V} (hy : β * ‖y‖ ≤ 1) :
    radialStoredEnergy 2 β y = (1 - Real.sqrt (1 - (β * ‖y‖) ^ 2)) / β ^ 2 := by
  rw [radialStoredEnergy_def, radialEnergyProfile_def, abs_of_nonneg (norm_nonneg y)]
  let F : ℝ → ℝ := fun r ↦ (1 - Real.sqrt (1 - (β * r) ^ 2)) / β ^ 2
  have hF_cont : ContinuousOn F (Icc 0 ‖y‖) :=
    ((continuous_const.sub (Real.continuous_sqrt.comp (continuous_const.sub
      ((continuous_const.mul continuous_id).pow 2)))).div_const _).continuousOn
  have hF_deriv : ∀ r ∈ Ioo 0 ‖y‖, HasDerivAt F (r * hyperelasticSecant 2 β r) r := by
    intro r hr
    have hbr_lt : β * r < 1 := (mul_lt_mul_of_pos_left hr.2 hβ).trans_le hy
    have h1m_pos : 0 < 1 - (β * r) ^ 2 := by
      have hsq := pow_lt_pow_left₀ hbr_lt (mul_nonneg hβ.le hr.1.le) two_ne_zero
      linarith
    have hd_bt := (hasDerivAt_id' r).const_mul β
    rw [mul_one] at hd_bt
    have hd_sq : HasDerivAt (fun t : ℝ ↦ (β * t) ^ 2) (2 * (β * r) ^ (2 - 1) * β) r := hd_bt.pow 2
    have hd_in := HasDerivAt.const_sub 1 hd_sq
    have hd_F : HasDerivAt F
        (-(-(2 * (β * r) ^ (2 - 1) * β) / (2 * Real.sqrt (1 - (β * r) ^ 2))) / β ^ 2) r :=
      (HasDerivAt.const_sub 1 (hd_in.sqrt h1m_pos.ne')).div_const (β ^ 2)
    convert hd_F using 1
    have hsqrt_pos : 0 < Real.sqrt (1 - (β * r) ^ 2) := Real.sqrt_pos.mpr h1m_pos
    have hsec2 : hyperelasticSecant 2 β r = (Real.sqrt (1 - (β * r) ^ 2))⁻¹ := by
      rw [hyperelasticSecant_of_nonneg zero_lt_two hr.1.le, Real.rpow_two,
        Real.rpow_neg h1m_pos.le, ← Real.sqrt_eq_rpow]
    rw [hsec2]
    field_simp [hβ.ne', hsqrt_pos.ne']
    ring
  have hF_nn : ∀ r ∈ Ioo (min 0 ‖y‖) (max 0 ‖y‖), 0 ≤ r * hyperelasticSecant 2 β r := by
    rw [min_eq_left (norm_nonneg y), max_eq_right (norm_nonneg y)]
    exact fun r hr ↦ mul_nonneg hr.1.le (zero_le_one.trans
      (one_le_hyperelasticSecant zero_lt_two hβ.le hr.1.le
        ((mul_lt_mul_of_pos_left hr.2 hβ).trans_le hy)))
  have hcont_u : ContinuousOn F (uIcc 0 ‖y‖) := by rwa [uIcc_of_le (norm_nonneg y)]
  have hint := intervalIntegral.intervalIntegrable_deriv_of_nonneg hcont_u
    (by rwa [min_eq_left (norm_nonneg y), max_eq_right (norm_nonneg y)]) hF_nn
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (norm_nonneg y) hF_cont hF_deriv hint]
  simp [F]

end StoredEnergyNormedGroup

section StoredEnergyInnerProductSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Exact Fréchet derivative of `radialStoredEnergy α β` at every point $y \in V$ in the open ball
$\{y \in V \mid \beta \|y\| < 1\}$ (including $y = 0$). -/
theorem hasFDerivAt_radialStoredEnergy {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) {y : V}
    (hy : β * ‖y‖ < 1) :
    HasFDerivAt (radialStoredEnergy α β) (innerSL ℝ (radialStressMap α β y)) y := by
  let k : ℝ → ℝ := fun u ↦ (1 / 2 : ℝ) * hyperelasticSecant α β (Real.sqrt |u|)
  let U : Set ℝ := {u : ℝ | β * Real.sqrt |u| < 1}
  have hU_open : IsOpen U :=
    isOpen_lt (continuous_const.mul (Real.continuous_sqrt.comp (continuous_abs (G := ℝ))))
      continuous_const
  have hk_cont : ContinuousOn k U := by
    rcases eq_or_lt_of_le hβ with rfl | hβ_pos
    · have heq : k = fun _ ↦ (1 / 2 : ℝ) := by ext u; simp [k]
      exact heq ▸ continuousOn_const
    · refine continuousOn_const.mul ?_
      have hbase : ContinuousOn (fun u : ℝ ↦ 1 - (β * Real.sqrt |u|) ^ α) U :=
        continuousOn_const.sub ((continuousOn_const.mul
          (Real.continuous_sqrt.comp (continuous_abs (G := ℝ))).continuousOn).rpow_const
          fun _ _ ↦ Or.inr hα.le)
      exact (hbase.rpow_const fun u hu ↦ Or.inl
        (sub_rpow_pos_of_mul_lt_one hα hβ_pos.le (Real.sqrt_nonneg |u|) hu).ne').congr
        fun u _ ↦ hyperelasticSecant_of_nonneg hα (Real.sqrt_nonneg |u|)
  have hy_mem : ‖y‖ ^ 2 ∈ U := by
    simpa [U, abs_of_nonneg (sq_nonneg ‖y‖), Real.sqrt_sq (norm_nonneg y)] using hy
  have huIcc_sub : uIcc 0 (‖y‖ ^ 2) ⊆ U := by
    rw [uIcc_of_le (sq_nonneg ‖y‖)]
    intro u hu
    change β * Real.sqrt |u| < 1
    rw [abs_of_nonneg hu.1]
    have hsqrt_le : Real.sqrt u ≤ ‖y‖ := by
      simpa [Real.sqrt_sq (norm_nonneg y)] using Real.sqrt_le_sqrt hu.2
    exact (mul_le_mul_of_nonneg_left hsqrt_le hβ).trans_lt hy
  have hd_int := intervalIntegral.integral_hasDerivAt_right
    (hk_cont.mono huIcc_sub).intervalIntegrable
    (hk_cont.stronglyMeasurableAtFilter hU_open (‖y‖ ^ 2) hy_mem)
    (hk_cont.continuousAt (hU_open.mem_nhds hy_mem))
  have hd_comp := HasDerivAt.comp_hasFDerivAt y hd_int (hasStrictFDerivAt_norm_sq y).hasFDerivAt
  have hfun_eq : radialStoredEnergy α β =
      ((fun u ↦ ∫ x in (0 : ℝ)..u, k x) ∘ fun z : V ↦ ‖z‖ ^ 2) :=
    funext fun z ↦ radialEnergyProfile_eq_sq_integral α β ‖z‖
  have hclm_eq : k (‖y‖ ^ 2) • (2 • innerSL ℝ y) = innerSL ℝ (radialStressMap α β y) := by
    ext v
    simp only [smul_apply, smul_eq_mul, coe_innerSL_apply, radialStressMap_def,
      real_inner_smul_left, k, abs_of_nonneg (sq_nonneg ‖y‖), Real.sqrt_sq (norm_nonneg y)]
    ring
  rwa [← hfun_eq, hclm_eq] at hd_comp

/-- Strict convexity of `radialStoredEnergy α β` on `{y : V | β * ‖y‖ < 1}` for $\alpha > 0$ and
$\beta \ge 0$. -/
theorem strictConvexOn_radialStoredEnergy {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) :
    StrictConvexOn ℝ {y : V | β * ‖y‖ < 1} (radialStoredEnergy α β) := by
  have hconv : Convex ℝ {y : V | β * ‖y‖ < 1} := by
    intro y₁ hy₁ y₂ hy₂ a b ha hb hab
    change β * ‖y₁‖ < 1 at hy₁
    change β * ‖y₂‖ < 1 at hy₂
    change β * ‖a • y₁ + b • y₂‖ < 1
    have htri : ‖a • y₁ + b • y₂‖ ≤ a * ‖y₁‖ + b * ‖y₂‖ := by
      calc ‖a • y₁ + b • y₂‖ ≤ ‖a • y₁‖ + ‖b • y₂‖ := norm_add_le _ _
        _ = a * ‖y₁‖ + b * ‖y₂‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have hmul : β * ‖a • y₁ + b • y₂‖ ≤ a * (β * ‖y₁‖) + b * (β * ‖y₂‖) := by
      linarith [mul_le_mul_of_nonneg_left htri hβ]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; linarith
    · nlinarith
  refine ⟨hconv, fun y₁ hy₁ y₂ hy₂ hne a b ha hb hab ↦ ?_⟩
  let γ : ℝ → V := fun t ↦ y₁ + t • (y₂ - y₁)
  let φ : ℝ → ℝ := radialStoredEnergy α β ∘ γ
  have hγ_eq : ∀ t : ℝ, γ t = (1 - t) • y₁ + t • y₂ := fun t ↦ by
    dsimp only [γ]; rw [sub_smul, one_smul, smul_sub]; abel
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ {y : V | β * ‖y‖ < 1} := fun t ht ↦ by
    rw [hγ_eq t]; exact hconv hy₁ hy₂ (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hd_γ : ∀ t : ℝ, HasDerivAt γ (y₂ - y₁) t := fun t ↦ by
    have hd : HasDerivAt γ ((1 : ℝ) • (y₂ - y₁)) t :=
      ((hasDerivAt_id' t).smul_const (y₂ - y₁)).const_add y₁
    rwa [one_smul] at hd
  have hd_φ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ ⟪radialStressMap α β (γ t), y₂ - y₁⟫_ℝ t :=
    fun t ht ↦ (hasFDerivAt_radialStoredEnergy hα hβ (hγ_mem t ht)).comp_hasDerivAt t (hd_γ t)
  have hφ'_mono : StrictMonoOn (deriv φ) (interior (Icc (0 : ℝ) 1)) := by
    rw [interior_Icc]
    intro t₁ ht₁ t₂ ht₂ hlt
    have ht₁_m := Ioo_subset_Icc_self ht₁
    have ht₂_m := Ioo_subset_Icc_self ht₂
    rw [(hd_φ t₁ ht₁_m).deriv, (hd_φ t₂ ht₂_m).deriv]
    have hγ_diff : γ t₂ - γ t₁ = (t₂ - t₁) • (y₂ - y₁) := by
      dsimp only [γ]; rw [sub_smul]; abel
    have hsm := norm_sub_sq_le_inner_radialStressMap hα hβ (hγ_mem t₂ ht₂_m) (hγ_mem t₁ ht₁_m)
    have hpos_t : 0 < t₂ - t₁ := sub_pos.mpr hlt
    have hpos_sq : 0 < ‖γ t₂ - γ t₁‖ ^ 2 := by
      rw [hγ_diff, norm_smul, Real.norm_of_nonneg hpos_t.le]
      exact sq_pos_of_pos (mul_pos hpos_t (norm_sub_pos_iff.mpr hne.symm))
    have hinner_pos : 0 < ⟪radialStressMap α β (γ t₂) - radialStressMap α β (γ t₁),
        (t₂ - t₁) • (y₂ - y₁)⟫_ℝ := hγ_diff ▸ hpos_sq.trans_le hsm
    rw [real_inner_smul_right, inner_sub_left] at hinner_pos
    linarith [pos_of_mul_pos_right hinner_pos hpos_t.le]
  have hφ_conv := hφ'_mono.strictConvexOn_of_deriv (convex_Icc 0 1)
    (fun t ht ↦ (hd_φ t ht).continuousAt.continuousWithinAt)
  have h01 := hφ_conv.2 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_ne_one ha hb hab
  have hγb : γ b = a • y₁ + b • y₂ := by rw [hγ_eq b, (by linarith : a = 1 - b)]
  simpa [φ, γ, hγb, smul_eq_mul] using h01

end StoredEnergyInnerProductSpace

/-! ### Asymptotic limits and strict parametric monotonicity -/

/-- Limit `strainWeight α β r → 1` as $\beta \to 0^+$ for $\alpha > 0$. -/
theorem tendsto_strainWeight_beta_zero {α : ℝ} (hα : 0 < α) (r : ℝ) :
    Tendsto (fun β ↦ strainWeight α β r) (𝓝[>] 0) (𝓝 1) := by
  have hcont : ContinuousAt (fun β : ℝ ↦ (1 + (β * |r|) ^ α) ^ (-(1 / α))) 0 :=
    (continuousAt_const.add
      ((continuousAt_id.mul continuousAt_const).rpow_const (Or.inr hα.le))).rpow_const
      (Or.inl (by simp [Real.zero_rpow hα.ne']))
  have hval : (1 + ((0 : ℝ) * |r|) ^ α) ^ (-(1 / α)) = 1 := by simp [Real.zero_rpow hα.ne']
  refine ((hval ▸ hcont.tendsto).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with β (_ : 0 < β)
  rw [← strainWeight_abs, strainWeight_of_nonneg hα (abs_nonneg r)]

/-- Limit `hyperelasticSecant α β s → 1` as $\beta \to 0^+$ for $\alpha > 0$. -/
theorem tendsto_hyperelasticSecant_beta_zero {α : ℝ} (hα : 0 < α) (s : ℝ) :
    Tendsto (fun β ↦ hyperelasticSecant α β s) (𝓝[>] 0) (𝓝 1) := by
  have hcont : ContinuousAt (fun β : ℝ ↦ (1 - (β * |s|) ^ α) ^ (-(1 / α))) 0 :=
    (continuousAt_const.sub
      ((continuousAt_id.mul continuousAt_const).rpow_const (Or.inr hα.le))).rpow_const
      (Or.inl (by simp [Real.zero_rpow hα.ne']))
  have hval : (1 - ((0 : ℝ) * |s|) ^ α) ^ (-(1 / α)) = 1 := by simp [Real.zero_rpow hα.ne']
  refine ((hval ▸ hcont.tendsto).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with β (_ : 0 < β)
  rw [← hyperelasticSecant_abs, hyperelasticSecant_of_nonneg hα (abs_nonneg s)]

/-- Limit `strainWeight α β r → (max 1 (β * |r|))⁻¹` as $\alpha \to +\infty$ for $\beta > 0$. -/
theorem tendsto_strainWeight_alpha_atTop {β : ℝ} (hβ : 0 < β) (r : ℝ) :
    Tendsto (fun α ↦ strainWeight α β r) atTop (𝓝 ((max 1 (β * |r|))⁻¹)) := by
  let t : ℝ := β * |r|
  let m : ℝ := max 1 t
  have ht_nn : 0 ≤ t := mul_nonneg hβ.le (abs_nonneg r)
  have hm_ge : 1 ≤ m := le_max_left 1 t
  have hm_pos : 0 < m := zero_lt_one.trans_le hm_ge
  have hexp_lim : Tendsto (fun α : ℝ ↦ -(1 / α)) atTop (𝓝 0) := by
    simpa [one_div] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).neg
  have hlow_lim : Tendsto (fun α : ℝ ↦ (2 : ℝ) ^ (-(1 / α)) * m⁻¹) atTop (𝓝 m⁻¹) := by
    simpa using (tendsto_const_nhds.rpow hexp_lim (Or.inl two_ne_zero)).mul_const m⁻¹
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
    rw [← strainWeight_abs, strainWeight_of_nonneg hα (abs_nonneg r)]
    have h1_le_m := Real.one_le_rpow hm_ge hα.le
    have ht_le_m := Real.rpow_le_rpow ht_nn (le_max_right 1 t) hα.le
    have hu_pos : 0 < 1 + t ^ α := by linarith [Real.rpow_nonneg ht_nn α]
    have hstep := Real.rpow_le_rpow_of_nonpos hu_pos (by linarith : 1 + t ^ α ≤ 2 * m ^ α)
      (neg_nonpos.mpr (div_nonneg zero_le_one hα.le))
    rwa [Real.mul_rpow zero_le_two (Real.rpow_nonneg hm_pos.le α), ← Real.rpow_mul hm_pos.le,
      mul_neg, mul_one_div_cancel hα.ne', Real.rpow_neg_one] at hstep
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
    rw [← strainWeight_abs, strainWeight_of_nonneg hα (abs_nonneg r)]
    have hm_le_u : m ^ α ≤ 1 + t ^ α := by
      rcases le_total t 1 with hle | hge
      · have hm1 : m = 1 := max_eq_left hle
        rw [hm1, Real.one_rpow]; linarith [Real.rpow_nonneg ht_nn α]
      · have hmt : m = t := max_eq_right hge
        rw [hmt]; linarith
    have hstep := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hm_pos α) hm_le_u
      (neg_nonpos.mpr (div_nonneg zero_le_one hα.le))
    rwa [← Real.rpow_mul hm_pos.le, mul_neg, mul_one_div_cancel hα.ne', Real.rpow_neg_one] at hstep

/-- Limit `hyperelasticSecant α β s → 1` as $\alpha \to +\infty$ when $\beta s < 1$. -/
theorem tendsto_hyperelasticSecant_alpha_atTop {β s : ℝ} (hβ : 0 ≤ β) (hs : 0 ≤ s)
    (hbs : β * s < 1) :
    Tendsto (fun α ↦ hyperelasticSecant α β s) atTop (𝓝 1) := by
  have hpow_zero : Tendsto (fun α : ℝ ↦ (β * s) ^ α) atTop (𝓝 0) := by
    rcases eq_or_lt_of_le (mul_nonneg hβ hs) with h0 | hpos
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
      rw [← h0, Real.zero_rpow hα.ne']
    · refine (Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg (Real.log_neg hpos hbs) tendsto_id)).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with α _
      exact (Real.rpow_def_of_pos hpos α).symm
  have hbase_lim : Tendsto (fun α : ℝ ↦ 1 - (β * s) ^ α) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hpow_zero
  have hexp_lim : Tendsto (fun α : ℝ ↦ -(1 / α)) atTop (𝓝 0) := by
    simpa [one_div] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).neg
  have hrpow_lim : Tendsto (fun α : ℝ ↦ (1 - (β * s) ^ α) ^ (-(1 / α))) atTop (𝓝 1) := by
    simpa using hbase_lim.rpow hexp_lim (Or.inl one_ne_zero)
  refine hrpow_lim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
  exact (hyperelasticSecant_of_nonneg hα hs).symm

/-- Strict antitonicity of `strainWeight α β r` in $\beta \ge 0$ for $\alpha > 0$ and $r > 0$. -/
theorem strainWeight_lt_of_beta_lt {α β₁ β₂ r : ℝ} (hα : 0 < α) (hr : 0 < r) (hβ₁ : 0 ≤ β₁)
    (hβ : β₁ < β₂) :
    strainWeight α β₂ r < strainWeight α β₁ r := by
  rw [strainWeight_of_nonneg hα hr.le, strainWeight_of_nonneg hα hr.le]
  have hb₁_nn : 0 ≤ β₁ * r := mul_nonneg hβ₁ hr.le
  have hpow_lt := Real.rpow_lt_rpow hb₁_nn (mul_lt_mul_of_pos_right hβ hr) hα
  exact Real.rpow_lt_rpow_of_neg (by linarith [Real.rpow_nonneg hb₁_nn α]) (by linarith)
    (neg_neg_of_pos (div_pos one_pos hα))

/-- Strict monotonicity of `strainWeight α β r` in $\alpha > 0$ for $\beta > 0$ and $r > 0$. -/
theorem strainWeight_lt_of_alpha_lt {α₁ α₂ β r : ℝ} (hβ : 0 < β) (hr : 0 < r)
    (hα₁ : 0 < α₁) (hα : α₁ < α₂) :
    strainWeight α₁ β r < strainWeight α₂ β r := by
  have hα₂ : 0 < α₂ := hα₁.trans hα
  rw [strainWeight_of_nonneg hα₁ hr.le, strainWeight_of_nonneg hα₂ hr.le]
  let t : ℝ := β * r
  have ht_pos : 0 < t := mul_pos hβ hr
  let u₁ : ℝ := 1 + t ^ α₁
  have hu₁_gt : 1 < u₁ := by linarith [Real.rpow_pos_of_pos ht_pos α₁]
  have hu₁_pos : 0 < u₁ := zero_lt_one.trans hu₁_gt
  let S : ℝ := u₁ ^ (1 / α₁)
  have hS_gt : 1 < S := by
    simpa [S] using Real.rpow_lt_rpow zero_le_one hu₁_gt (div_pos one_pos hα₁)
  have hS_pos : 0 < S := zero_lt_one.trans hS_gt
  have hS_pow : S ^ α₁ = u₁ := by
    dsimp only [S]; rw [← Real.rpow_mul hu₁_pos.le, one_div_mul_cancel hα₁.ne', Real.rpow_one]
  have ht_lt_S : t < S := by
    have hstep := Real.rpow_lt_rpow (Real.rpow_nonneg ht_pos.le α₁)
      (by dsimp only [u₁]; linarith : t ^ α₁ < u₁) (div_pos one_pos hα₁)
    rwa [← Real.rpow_mul ht_pos.le, mul_one_div_cancel hα₁.ne', Real.rpow_one] at hstep
  have ha_lt := Real.rpow_lt_rpow_of_exponent_gt (div_pos one_pos hS_pos)
    ((div_lt_one hS_pos).mpr hS_gt) hα
  have hb_lt := Real.rpow_lt_rpow_of_exponent_gt (div_pos ht_pos hS_pos)
    ((div_lt_one hS_pos).mpr ht_lt_S) hα
  have hsum_α₁ : (1 / S) ^ α₁ + (t / S) ^ α₁ = 1 := by
    rw [Real.div_rpow zero_le_one hS_pos.le, Real.div_rpow ht_pos.le hS_pos.le, Real.one_rpow,
      ← add_div, hS_pow, div_self hu₁_pos.ne']
  have hsum_α₂ : (1 / S) ^ α₂ + (t / S) ^ α₂ = (1 + t ^ α₂) / S ^ α₂ := by
    rw [Real.div_rpow zero_le_one hS_pos.le, Real.div_rpow ht_pos.le hS_pos.le, Real.one_rpow,
      add_div]
  have hu₂_lt : 1 + t ^ α₂ < S ^ α₂ :=
    (div_lt_one (Real.rpow_pos_of_pos hS_pos α₂)).mp (by linarith)
  have hfinal := Real.rpow_lt_rpow_of_neg (by linarith [Real.rpow_pos_of_pos ht_pos α₂])
    hu₂_lt (neg_neg_of_pos (div_pos one_pos hα₂))
  have hS_inv : (S ^ α₂) ^ (-(1 / α₂)) = u₁ ^ (-(1 / α₁)) := by
    rw [← Real.rpow_mul hS_pos.le, mul_neg, mul_one_div_cancel hα₂.ne']
    dsimp only [S]
    rw [← Real.rpow_mul hu₁_pos.le, mul_neg_one]
  rwa [hS_inv] at hfinal

section AsymptoticNormedSpace
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Linear-elastic limit `radialStrainMap α β x → x` as $\beta \to 0^+$ for $\alpha > 0$. -/
theorem tendsto_radialStrainMap_beta_zero {α : ℝ} (hα : 0 < α) (x : V) :
    Tendsto (fun β ↦ radialStrainMap α β x) (𝓝[>] 0) (𝓝 x) := by
  simpa [radialStrainMap_def] using (tendsto_strainWeight_beta_zero hα ‖x‖).smul_const x

/-- Linear-elastic limit `radialStressMap α β y → y` as $\beta \to 0^+$ for $\alpha > 0$. -/
theorem tendsto_radialStressMap_beta_zero {α : ℝ} (hα : 0 < α) (y : V) :
    Tendsto (fun β ↦ radialStressMap α β y) (𝓝[>] 0) (𝓝 y) := by
  simpa [radialStressMap_def] using (tendsto_hyperelasticSecant_beta_zero hα ‖y‖).smul_const y

/-- Exact $\alpha \to +\infty$ limit `radialStrainMap α β x → (max 1 (β * ‖x‖))⁻¹ • x`
for $\beta > 0$. -/
theorem tendsto_radialStrainMap_alpha_atTop {β : ℝ} (hβ : 0 < β) (x : V) :
    Tendsto (fun α ↦ radialStrainMap α β x) atTop (𝓝 ((max 1 (β * ‖x‖))⁻¹ • x)) := by
  have hw := tendsto_strainWeight_alpha_atTop hβ ‖x‖
  rw [abs_of_nonneg (norm_nonneg x)] at hw
  exact hw.smul_const x

/-- For $\beta > 0$, `radialStrainMap α β x → x` as $\alpha \to +\infty$ iff $\beta \|x\| \le 1$. -/
theorem tendsto_radialStrainMap_alpha_atTop_self_iff {β : ℝ} (hβ : 0 < β) (x : V) :
    Tendsto (fun α ↦ radialStrainMap α β x) atTop (𝓝 x) ↔ β * ‖x‖ ≤ 1 := by
  have hlim := tendsto_radialStrainMap_alpha_atTop hβ x
  refine ⟨fun hself ↦ ?_, fun hle ↦ by simpa [max_eq_left hle] using hlim⟩
  have heq : (max 1 (β * ‖x‖))⁻¹ • x = x := tendsto_nhds_unique hlim hself
  by_contra! hgt
  have hx_ne : x ≠ 0 :=
    norm_pos_iff.mp (pos_of_mul_pos_right (zero_lt_one.trans hgt) hβ.le)
  rw [max_eq_right hgt.le] at heq
  have hinv_eq : (β * ‖x‖)⁻¹ = 1 := smul_left_injective ℝ hx_ne (heq.trans (one_smul ℝ x).symm)
  linarith [inv_lt_one_of_one_lt₀ hgt]

/-- Sub-limiting $\alpha \to +\infty$ limit `radialStressMap α β y → y` for $\beta \|y\| < 1$. -/
theorem tendsto_radialStressMap_alpha_atTop {β : ℝ} (hβ : 0 ≤ β) {y : V} (hy : β * ‖y‖ < 1) :
    Tendsto (fun α ↦ radialStressMap α β y) atTop (𝓝 y) := by
  simpa [radialStressMap_def] using
    (tendsto_hyperelasticSecant_alpha_atTop hβ (norm_nonneg y) hy).smul_const y

/-- Strict decrease of `‖radialStrainMap α β x‖` in $\beta \ge 0$ for $\alpha > 0$ and $x \ne 0$. -/
theorem norm_radialStrainMap_lt_of_beta_lt {α β₁ β₂ : ℝ} (hα : 0 < α) {x : V} (hx : x ≠ 0)
    (hβ₁ : 0 ≤ β₁) (hβ : β₁ < β₂) :
    ‖radialStrainMap α β₂ x‖ < ‖radialStrainMap α β₁ x‖ := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [norm_radialStrainMap hα (hβ₁.trans hβ.le), norm_radialStrainMap hα hβ₁]
  exact mul_lt_mul_of_pos_left (strainWeight_lt_of_beta_lt hα hx_pos hβ₁ hβ) hx_pos

/-- Strict increase of `‖radialStrainMap α β x‖` in $\alpha > 0$ for $\beta > 0$ and $x \ne 0$. -/
theorem norm_radialStrainMap_lt_of_alpha_lt {α₁ α₂ β : ℝ} (hβ : 0 < β) {x : V} (hx : x ≠ 0)
    (hα₁ : 0 < α₁) (hα : α₁ < α₂) :
    ‖radialStrainMap α₁ β x‖ < ‖radialStrainMap α₂ β x‖ := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [norm_radialStrainMap hα₁ hβ.le, norm_radialStrainMap (hα₁.trans hα) hβ.le]
  exact mul_lt_mul_of_pos_left (strainWeight_lt_of_alpha_lt hβ hx_pos hα₁ hα) hx_pos

end AsymptoticNormedSpace

section AsymptoticInnerProductSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Strict decrease of `(1 / 2) * ⟪x, radialStrainMap α β x⟫_ℝ` in $\beta \ge 0$ for $\alpha > 0$
and $x \ne 0$. -/
theorem half_inner_radialStrainMap_lt_of_beta_lt {α β₁ β₂ : ℝ} (hα : 0 < α) {x : V} (hx : x ≠ 0)
    (hβ₁ : 0 ≤ β₁) (hβ : β₁ < β₂) :
    (1 / 2 : ℝ) * ⟪x, radialStrainMap α β₂ x⟫_ℝ <
      (1 / 2 : ℝ) * ⟪x, radialStrainMap α β₁ x⟫_ℝ := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [radialStrainMap_def, radialStrainMap_def, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  exact mul_lt_mul_of_pos_left
    (mul_lt_mul_of_pos_right (strainWeight_lt_of_beta_lt hα hx_pos hβ₁ hβ) (sq_pos_of_pos hx_pos))
    (by norm_num)

/-- Strict increase of `(1 / 2) * ⟪x, radialStrainMap α β x⟫_ℝ` in $\alpha > 0$ for $\beta > 0$
and $x \ne 0$. -/
theorem half_inner_radialStrainMap_lt_of_alpha_lt {α₁ α₂ β : ℝ} (hβ : 0 < β) {x : V} (hx : x ≠ 0)
    (hα₁ : 0 < α₁) (hα : α₁ < α₂) :
    (1 / 2 : ℝ) * ⟪x, radialStrainMap α₁ β x⟫_ℝ <
      (1 / 2 : ℝ) * ⟪x, radialStrainMap α₂ β x⟫_ℝ := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [radialStrainMap_def, radialStrainMap_def, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  exact mul_lt_mul_of_pos_left
    (mul_lt_mul_of_pos_right (strainWeight_lt_of_alpha_lt hβ hx_pos hα₁ hα) (sq_pos_of_pos hx_pos))
    (by norm_num)

end AsymptoticInnerProductSpace

end Papers.arxiv_2508_07175

end
