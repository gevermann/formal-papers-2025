module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masato Kimura, Hirotaka Kuma, Yikan Liu,
   Kazunori Matsui, Masahiro Yamamoto, Zhenxing Yang, "Threshold dynamics in time-delay systems:
   polynomial β-control in a pressing process and connections to blow-up", arXiv:2508.07268,
   https://arxiv.org/abs/2508.07268. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Dimensional and Nondimensional Delay Differential Equations for Polynomial $\beta$-Control

This module formalizes the polynomial $\beta$-control velocity law, the dimensional time-delay
pressing model, the nondimensionalized delay differential equation, and their exact scaling
equivalence from Sections 2 and 3.1 of Kimura et al. (`arXiv:2508.07268`).

## Main declarations

- `pressVelocity`: the generalized polynomial $\beta$-control velocity law $V(X)$.
- `IsVelocityEquationSol` and `IsDimensionalPressSol`: solution predicates for the dimensional
  pressing system and its integrated initial-history formulation, together with their equivalence
  `isVelocityEquationSol_iff_isDimensionalPressSol`.
- `IsNondimSol`: solution predicate for the nondimensionalized delay differential equation
  $u'(t) = w_0 |1 - u(t - 1)|^\beta$ on $(1, \infty)$ with $u(t) = w_0 t$ on $[0, 1]$.
- `nondimOfDim`, `dimOfNondim`, and `isDimensionalPressSol_iff_isNondimSol`: the scaling
  correspondence between dimensional and nondimensional trajectories.

## Source correspondence

- `\eqref{old_press}` (`pressVelocity`)
- `\eqref{vel_sys}`--`\eqref{x_ini}` (`IsVelocityEquationSol`)
- `\eqref{sys_general}` (`IsDimensionalPressSol`, `isVelocityEquationSol_iff_isDimensionalPressSol`)
- `\eqref{def_normalize}`--`\eqref{sys_normalize}` (`nondimOfDim`, `dimOfNondim`, `IsNondimSol`,
  `isDimensionalPressSol_iff_isNondimSol`)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_07268

open Set

/-- Generalized polynomial $\beta$-control velocity law
$V(X) = v_0 \lvert (\ell - X) / \ell \rvert^\beta$. -/
@[expose] noncomputable def pressVelocity (v₀ l β X : ℝ) : ℝ :=
  v₀ * |(l - X) / l| ^ β

lemma pressVelocity_def (v₀ l β X : ℝ) :
    pressVelocity v₀ l β X = v₀ * |(l - X) / l| ^ β :=
  rfl

@[simp]
lemma pressVelocity_zero (v₀ : ℝ) {l : ℝ} (β : ℝ) (hl : l ≠ 0) :
    pressVelocity v₀ l β 0 = v₀ := by
  simp [pressVelocity_def, div_self hl]

lemma pressVelocity_nonneg {v₀ : ℝ} (hv₀ : 0 ≤ v₀) (l β X : ℝ) :
    0 ≤ pressVelocity v₀ l β X := by
  rw [pressVelocity_def]
  exact mul_nonneg hv₀ (Real.rpow_nonneg (abs_nonneg _) _)

/-- Predicate asserting that $x \in C^1([0, \infty))$ solves the dimensional pressing system
with initial history $x(t) = v_0 t$ on $[0, \tau]$ and delayed velocity
$x'(t) = V(x(t - \tau))$ for $t > \tau$. -/
@[expose] def IsDimensionalPressSol (v₀ l τ β : ℝ) (x : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 x (Ici 0) ∧
    (∀ t ∈ Icc 0 τ, x t = v₀ * t) ∧
    (∀ t > τ, HasDerivAt x (pressVelocity v₀ l β (x (t - τ))) t)

lemma isDimensionalPressSol_iff (v₀ l τ β : ℝ) (x : ℝ → ℝ) :
    IsDimensionalPressSol v₀ l τ β x ↔
      ContDiffOn ℝ 1 x (Ici 0) ∧
        (∀ t ∈ Icc 0 τ, x t = v₀ * t) ∧
        (∀ t > τ, HasDerivAt x (pressVelocity v₀ l β (x (t - τ))) t) :=
  Iff.rfl

/-- Predicate asserting that $x \in C^1([0, \infty))$ satisfies the piecewise velocity equation
with $x'(t) = v_0$ on $[0, \tau]$, $x'(t) = V(x(t - \tau))$ for $t > \tau$, and $x(0) = 0$. -/
@[expose] def IsVelocityEquationSol (v₀ l τ β : ℝ) (x : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 x (Ici 0) ∧
    x 0 = 0 ∧
    HasDerivWithinAt x v₀ (Ici 0) 0 ∧
    (∀ t ∈ Ioc 0 τ, HasDerivAt x v₀ t) ∧
    (∀ t > τ, HasDerivAt x (pressVelocity v₀ l β (x (t - τ))) t)

lemma isVelocityEquationSol_iff (v₀ l τ β : ℝ) (x : ℝ → ℝ) :
    IsVelocityEquationSol v₀ l τ β x ↔
      ContDiffOn ℝ 1 x (Ici 0) ∧
        x 0 = 0 ∧
        HasDerivWithinAt x v₀ (Ici 0) 0 ∧
        (∀ t ∈ Ioc 0 τ, HasDerivAt x v₀ t) ∧
        (∀ t > τ, HasDerivAt x (pressVelocity v₀ l β (x (t - τ))) t) :=
  Iff.rfl

/-- Equivalence between the piecewise velocity ODE formulation and the initial-history DDE
formulation on $[0, \infty)$ for $\tau > 0$. -/
theorem isVelocityEquationSol_iff_isDimensionalPressSol
    {v₀ l τ β : ℝ} (hτ : 0 < τ) (x : ℝ → ℝ) :
    IsVelocityEquationSol v₀ l τ β x ↔ IsDimensionalPressSol v₀ l τ β x := by
  constructor
  · rintro ⟨hc1, hx0, _, hlin, hdelay⟩
    refine ⟨hc1, fun t ht ↦ ?_, hdelay⟩
    rcases eq_or_lt_of_le ht.1 with rfl | htpos
    · simp [hx0]
    · have hcont : ContinuousOn (fun s ↦ x s - v₀ * s) (Icc 0 t) :=
        (hc1.continuousOn.mono Icc_subset_Ici_self).sub
          (continuous_const.mul continuous_id').continuousOn
      have hdiff : ∀ s ∈ Ioo 0 t, HasDerivAt (fun r ↦ x r - v₀ * r) 0 s := by
        intro s hs
        have h1 := hlin s ⟨hs.1, hs.2.le.trans ht.2⟩
        have h2 : HasDerivAt (fun r : ℝ ↦ v₀ * r) v₀ s := by
          simpa using (hasDerivAt_id s).const_mul v₀
        convert h1.sub h2 using 1
        ring
      rcases exists_hasDerivAt_eq_slope (fun r ↦ x r - v₀ * r) (fun _ ↦ 0) htpos hcont hdiff with
        ⟨_, _, hc⟩
      have hsub0 : x t - v₀ * t - (x 0 - v₀ * 0) = 0 := by
        have hmul := (div_eq_iff (sub_ne_zero.mpr htpos.ne')).mp hc.symm
        linarith
      linarith
  · rintro ⟨hc1, hlin, hdelay⟩
    refine ⟨hc1, ?_, ?_, fun t ht ↦ ?_, hdelay⟩
    · simpa using hlin 0 ⟨le_rfl, hτ.le⟩
    · have hlin_deriv : HasDerivWithinAt (fun t : ℝ ↦ v₀ * t) v₀ (Ici 0) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul v₀).hasDerivWithinAt
      refine hlin_deriv.congr_of_eventuallyEq_of_mem ?_ (by simp)
      filter_upwards [Icc_mem_nhdsGE hτ] with t ht
      exact hlin t ht
    · have hlin_deriv : HasDerivAt (fun s : ℝ ↦ v₀ * s) v₀ t := by
        simpa using (hasDerivAt_id t).const_mul v₀
      rcases lt_or_eq_of_le ht.2 with htlt | ht_eq
      · refine hlin_deriv.congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds ht.1 htlt] with s hs
        exact hlin s ⟨hs.1.le, hs.2.le⟩
      · subst ht_eq
        have hd1 : DifferentiableAt ℝ x t :=
          (hc1.differentiableOn one_ne_zero).differentiableAt (Ici_mem_nhds ht.1)
        have hleft : HasDerivWithinAt x v₀ (Iio t) t := by
          refine hlin_deriv.hasDerivWithinAt.congr_of_eventuallyEq ?_
            (by simpa using hlin t ⟨ht.1.le, le_rfl⟩)
          filter_upwards [Ioo_mem_nhdsLT ht.1] with s hs
          exact hlin s ⟨hs.1.le, hs.2.le⟩
        have h1 : HasDerivWithinAt x (deriv x t) (Iio t) t :=
          hd1.hasDerivAt.hasDerivWithinAt
        have heq : deriv x t = v₀ :=
          (uniqueDiffWithinAt_Iio t).eq_deriv _ h1 hleft
        exact heq ▸ hd1.hasDerivAt

/-- Predicate asserting that $u \in C^1([0, \infty))$ solves the nondimensionalized delay
differential equation $u'(t) = w_0 \lvert 1 - u(t - 1) \rvert^\beta$ for $t > 1$ with
initial history $u(t) = w_0 t$ on $[0, 1]$. -/
@[expose] def IsNondimSol (β w₀ : ℝ) (u : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 u (Ici 0) ∧
    (∀ t ∈ Icc 0 1, u t = w₀ * t) ∧
    (∀ t > 1, HasDerivAt u (w₀ * |1 - u (t - 1)| ^ β) t)

lemma isNondimSol_iff (β w₀ : ℝ) (u : ℝ → ℝ) :
    IsNondimSol β w₀ u ↔
      ContDiffOn ℝ 1 u (Ici 0) ∧
        (∀ t ∈ Icc 0 1, u t = w₀ * t) ∧
        (∀ t > 1, HasDerivAt u (w₀ * |1 - u (t - 1)| ^ β) t) :=
  Iff.rfl

theorem IsNondimSol.contDiffOn {β w₀ : ℝ} {u : ℝ → ℝ} (hu : IsNondimSol β w₀ u) :
    ContDiffOn ℝ 1 u (Ici 0) :=
  hu.1

theorem IsNondimSol.continuousOn {β w₀ : ℝ} {u : ℝ → ℝ} (hu : IsNondimSol β w₀ u) :
    ContinuousOn u (Ici 0) :=
  hu.1.continuousOn

theorem IsNondimSol.eq_linear {β w₀ : ℝ} {u : ℝ → ℝ} (hu : IsNondimSol β w₀ u)
    {t : ℝ} (ht : t ∈ Icc 0 1) : u t = w₀ * t :=
  hu.2.1 t ht

theorem IsNondimSol.hasDerivAt_of_gt {β w₀ : ℝ} {u : ℝ → ℝ} (hu : IsNondimSol β w₀ u)
    {t : ℝ} (ht : 1 < t) : HasDerivAt u (w₀ * |1 - u (t - 1)| ^ β) t :=
  hu.2.2 t ht

theorem IsNondimSol.at_zero {β w₀ : ℝ} {u : ℝ → ℝ} (hu : IsNondimSol β w₀ u) :
    u 0 = 0 := by
  simpa using hu.eq_linear ⟨le_rfl, zero_le_one⟩

theorem IsNondimSol.at_one {β w₀ : ℝ} {u : ℝ → ℝ} (hu : IsNondimSol β w₀ u) :
    u 1 = w₀ := by
  simpa using hu.eq_linear ⟨zero_le_one, le_rfl⟩

theorem IsNondimSol.hasDerivAt_one {β w₀ : ℝ} {u : ℝ → ℝ} (hu : IsNondimSol β w₀ u) :
    HasDerivAt u w₀ 1 := by
  have hd1 : DifferentiableAt ℝ u 1 :=
    (hu.contDiffOn.differentiableOn one_ne_zero).differentiableAt (Ici_mem_nhds zero_lt_one)
  have hlin : HasDerivWithinAt (fun t : ℝ ↦ w₀ * t) w₀ (Iio 1) 1 := by
    simpa using ((hasDerivAt_id (1 : ℝ)).const_mul w₀).hasDerivWithinAt
  have hleft : HasDerivWithinAt u w₀ (Iio 1) 1 := by
    refine hlin.congr_of_eventuallyEq ?_ (by simpa using hu.at_one)
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs
    exact hu.eq_linear ⟨hs.1.le, hs.2.le⟩
  have h1 : HasDerivWithinAt u (deriv u 1) (Iio 1) 1 := hd1.hasDerivAt.hasDerivWithinAt
  have heq : deriv u 1 = w₀ :=
    (uniqueDiffWithinAt_Iio 1).eq_deriv _ h1 hleft
  exact heq ▸ hd1.hasDerivAt

theorem IsNondimSol.hasDerivWithinAt_Ici {β w₀ : ℝ} {u : ℝ → ℝ} (hu : IsNondimSol β w₀ u)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt u (if t ≤ 1 then w₀ else w₀ * |1 - u (t - 1)| ^ β) (Ici 0) t := by
  split_ifs with ht1
  · rcases lt_or_eq_of_le ht1 with htlt | rfl
    · have hlin : HasDerivWithinAt (fun s : ℝ ↦ w₀ * s) w₀ (Ici 0) t := by
        simpa using ((hasDerivAt_id t).const_mul w₀).hasDerivWithinAt
      refine hlin.congr_of_eventuallyEq_of_mem ?_ ht
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds htlt),
        self_mem_nhdsWithin] with s hs1 hs0
      exact hu.eq_linear ⟨hs0, hs1⟩
    · exact hu.hasDerivAt_one.hasDerivWithinAt
  · push Not at ht1
    exact (hu.hasDerivAt_of_gt ht1).hasDerivWithinAt

/-- When $w_0 \ge 0$, every solution $u$ of the nondimensional system is non-decreasing
on $[0, \infty)$. -/
theorem IsNondimSol.monotoneOn {β w₀ : ℝ} {u : ℝ → ℝ} (hu : IsNondimSol β w₀ u) (hw₀ : 0 ≤ w₀) :
    MonotoneOn u (Ici 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hu.continuousOn
    ((hu.contDiffOn.differentiableOn one_ne_zero).mono interior_subset) fun t ht ↦ ?_
  rw [interior_Ici] at ht
  by_cases ht1 : t ≤ 1
  · have h : HasDerivWithinAt u w₀ (Ici 0) t := by
      simpa [ht1] using hu.hasDerivWithinAt_Ici ht.le
    rw [(h.hasDerivAt (Ici_mem_nhds ht)).deriv]
    exact hw₀
  · push Not at ht1
    rw [(hu.hasDerivAt_of_gt ht1).deriv]
    exact mul_nonneg hw₀ (Real.rpow_nonneg (abs_nonneg _) _)

/-- Nondimensionalization map $u(s) = x(\tau s) / \ell$. -/
@[expose] noncomputable def nondimOfDim (l τ : ℝ) (x : ℝ → ℝ) (s : ℝ) : ℝ :=
  x (τ * s) / l

lemma nondimOfDim_def (l τ : ℝ) (x : ℝ → ℝ) (s : ℝ) :
    nondimOfDim l τ x s = x (τ * s) / l :=
  rfl

/-- Inverse scaling map $x(t) = \ell \, u(t / \tau)$. -/
@[expose] noncomputable def dimOfNondim (l τ : ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  l * u (t / τ)

lemma dimOfNondim_def (l τ : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    dimOfNondim l τ u t = l * u (t / τ) :=
  rfl

@[simp]
lemma nondimOfDim_dimOfNondim {l τ : ℝ} (hl : l ≠ 0) (hτ : τ ≠ 0) (u : ℝ → ℝ) :
    nondimOfDim l τ (dimOfNondim l τ u) = u := by
  ext s
  simp [nondimOfDim_def, dimOfNondim_def, mul_div_cancel_left₀ _ hτ, mul_div_cancel_left₀ _ hl]

@[simp]
lemma dimOfNondim_nondimOfDim {l τ : ℝ} (hl : l ≠ 0) (hτ : τ ≠ 0) (x : ℝ → ℝ) :
    dimOfNondim l τ (nondimOfDim l τ x) = x := by
  ext t
  simp [nondimOfDim_def, dimOfNondim_def, mul_div_cancel₀ _ hτ, mul_div_cancel₀ _ hl]

/-- Scaling a dimensional solution $x$ yields a solution $u(s) = x(\tau s)/\ell$ of the
nondimensional system with $w_0 = \tau v_0 / \ell$. -/
theorem isNondimSol_nondimOfDim {v₀ l τ β : ℝ} (hl : 0 < l) (hτ : 0 < τ)
    {x : ℝ → ℝ} (hx : IsDimensionalPressSol v₀ l τ β x) :
    IsNondimSol β (τ * v₀ / l) (nondimOfDim l τ x) := by
  refine ⟨?_, ?_, ?_⟩
  · have hmul : ContDiffOn ℝ 1 (fun s : ℝ ↦ τ * s) (Ici 0) :=
      (contDiff_const.mul contDiff_id).contDiffOn
    have hcomp : ContDiffOn ℝ 1 (x ∘ fun s : ℝ ↦ τ * s) (Ici 0) :=
      hx.1.comp hmul fun s hs ↦ mul_nonneg hτ.le hs
    exact hcomp.div_const l
  · intro s hs
    have hts : τ * s ∈ Icc 0 τ :=
      ⟨mul_nonneg hτ.le hs.1, mul_le_of_le_one_right hτ.le hs.2⟩
    rw [nondimOfDim_def, hx.2.1 _ hts]
    ring
  · intro s hs
    have hts : τ < τ * s := lt_mul_of_one_lt_right hτ hs
    have hd1 : HasDerivAt (fun r : ℝ ↦ τ * r) τ s := by
      simpa using (hasDerivAt_id s).const_mul τ
    have hd2 : HasDerivAt (fun r : ℝ ↦ x (τ * r) / l)
        (pressVelocity v₀ l β (x (τ * s - τ)) * τ / l) s :=
      ((hx.2.2 (τ * s) hts).comp s hd1).div_const l
    change HasDerivAt (fun r : ℝ ↦ x (τ * r) / l) _ s
    convert hd2 using 1
    rw [pressVelocity_def, nondimOfDim_def]
    have hsub : τ * s - τ = τ * (s - 1) := by ring
    have harg : (l - x (τ * (s - 1))) / l = 1 - x (τ * (s - 1)) / l := by
      field_simp [hl.ne']
    rw [hsub, harg]
    ring

/-- Scaling a nondimensional solution $u$ yields a solution $x(t) = \ell \, u(t/\tau)$ of the
dimensional system with $v_0 = \ell w_0 / \tau$. -/
theorem isDimensionalPressSol_dimOfNondim {w₀ l τ β : ℝ} (hl : 0 < l) (hτ : 0 < τ)
    {u : ℝ → ℝ} (hu : IsNondimSol β w₀ u) :
    IsDimensionalPressSol (l * w₀ / τ) l τ β (dimOfNondim l τ u) := by
  refine ⟨?_, ?_, ?_⟩
  · have hdiv : ContDiffOn ℝ 1 (fun t : ℝ ↦ t / τ) (Ici 0) :=
      (contDiff_id.div_const τ).contDiffOn
    have hcomp : ContDiffOn ℝ 1 (u ∘ fun t : ℝ ↦ t / τ) (Ici 0) :=
      hu.1.comp hdiv fun t hs ↦ div_nonneg hs hτ.le
    exact contDiffOn_const.mul hcomp
  · intro t ht
    have hst : t / τ ∈ Icc 0 1 :=
      ⟨div_nonneg ht.1 hτ.le, (div_le_one hτ).mpr ht.2⟩
    rw [dimOfNondim_def, hu.2.1 _ hst]
    ring
  · intro t ht
    have hst : 1 < t / τ := (one_lt_div hτ).mpr ht
    have hd1 : HasDerivAt (fun r : ℝ ↦ r / τ) (1 / τ) t := by
      simpa using (hasDerivAt_id t).div_const τ
    have hd2 : HasDerivAt (fun r : ℝ ↦ l * u (r / τ))
        (l * (w₀ * |1 - u (t / τ - 1)| ^ β * (1 / τ))) t :=
      ((hu.2.2 (t / τ) hst).comp t hd1).const_mul l
    change HasDerivAt (fun r : ℝ ↦ l * u (r / τ)) _ t
    convert hd2 using 1
    rw [pressVelocity_def, dimOfNondim_def]
    have hsub : (t - τ) / τ = t / τ - 1 := by field_simp [hτ.ne']
    have harg : (l - l * u (t / τ - 1)) / l = 1 - u (t / τ - 1) := by
      field_simp [hl.ne']
    rw [hsub, harg]
    ring

/-- Exact equivalence between dimensional and nondimensional solutions under scaling. -/
theorem isDimensionalPressSol_iff_isNondimSol
    {v₀ l τ β : ℝ} (hl : 0 < l) (hτ : 0 < τ) (x : ℝ → ℝ) :
    IsDimensionalPressSol v₀ l τ β x ↔ IsNondimSol β (τ * v₀ / l) (nondimOfDim l τ x) := by
  constructor
  · exact isNondimSol_nondimOfDim hl hτ
  · intro hu
    have hx := isDimensionalPressSol_dimOfNondim hl hτ hu
    have hv : l * (τ * v₀ / l) / τ = v₀ := by field_simp [hl.ne', hτ.ne']
    rw [hv, dimOfNondim_nondimOfDim hl.ne' hτ.ne'] at hx
    exact hx

end Papers.arxiv_2508_07268
