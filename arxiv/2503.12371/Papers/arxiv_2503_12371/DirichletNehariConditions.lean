module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Stan, "Localization of critical
   points in annular conical sets via the method of Nehari manifold", arXiv:2503.12371,
   https://arxiv.org/abs/2503.12371. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_12371.DirichletFunctional

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Structural Hypotheses `(H1)`–`(H4)` and Radial Derivative Formulas for the Dirichlet BVP

This module defines the weight constants $\tilde{A}, \tilde{B}, \tilde{C}$ and structural
conditions `(H1)`–`(H4)` (`main.tex`, lines 505–546) of Andrei Stan, *"Localization of critical
points in annular conical sets via the method of Nehari manifold"* (`arXiv:2503.12371v1`), and
establishes the radial derivative identities and endpoint sign bounds `\eqref{capete}`
(`main.tex`, lines 550–603) for the Dirichlet energy functional
$$E(u) = \frac{1}{2}|u|_{H_0^1}^2 - \int_0^1 F(u(t)) g(t)\,dt.$$

## Main declarations

- `Papers.«arxiv-2503.12371».dirichletWeightNormL2`,
  `Papers.«arxiv-2503.12371».dirichletWeightIntLeft`,
  `Papers.«arxiv-2503.12371».dirichletWeightIntMid`.
- `Papers.«arxiv-2503.12371».SatisfiesDirichletH1`,
  `Papers.«arxiv-2503.12371».SatisfiesDirichletH2`,
  `Papers.«arxiv-2503.12371».SatisfiesDirichletH3`,
  `Papers.«arxiv-2503.12371».SatisfiesDirichletH4`.
- `Papers.«arxiv-2503.12371».hasDerivAt_radial_dirichletEnergy`,
  `Papers.«arxiv-2503.12371».radial_deriv_endpoint_signs_dirichletEnergy`.

## Source correspondence

Read against `main.tex` (`arXiv:2503.12371v1`, Section 3):
- Lines 505–546 (`(H1)`–`(H4)`): `dirichletWeightNormL2`, `dirichletWeightIntLeft`,
  `dirichletWeightIntMid`, `SatisfiesDirichletH1`–`SatisfiesDirichletH4`.
- Lines 550–603 (`\eqref{capete}`): `hasDerivAt_radial_dirichletEnergy`,
  `radial_deriv_endpoint_signs_dirichletEnergy`.

-/

public section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2503_12371

/-! ### Weight constants $\tilde{A}, \tilde{B}, \tilde{C}$ and hypotheses `(H1)`–`(H4)` -/

section Hypotheses

noncomputable section

/-- Weight norm constant $\tilde{A} = \left(\int_0^1 g^2(t)\,dt\right)^{1/2}$ (`main.tex`,
line 507). -/
@[expose] def dirichletWeightNormL2 (g : ℝ → ℝ) : ℝ :=
  Real.sqrt (∫ t in Ioo (0 : ℝ) 1, (g t) ^ 2)

theorem dirichletWeightNormL2_def (g : ℝ → ℝ) :
    dirichletWeightNormL2 g = Real.sqrt (∫ t in Ioo (0 : ℝ) 1, (g t) ^ 2) := rfl

theorem dirichletWeightNormL2_nonneg (g : ℝ → ℝ) : 0 ≤ dirichletWeightNormL2 g :=
  Real.sqrt_nonneg _

theorem dirichletWeightNormL2_sq (g : ℝ → ℝ)
    (hnonneg : 0 ≤ ∫ t in Ioo (0 : ℝ) 1, (g t) ^ 2 :=
      setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _) :
    (dirichletWeightNormL2 g) ^ 2 = ∫ t in Ioo (0 : ℝ) 1, (g t) ^ 2 :=
  Real.sq_sqrt hnonneg

/-- Left subinterval weight integral $\tilde{B} = \int_0^\beta g(t)\,dt$ (`main.tex`,
line 507). -/
@[expose] def dirichletWeightIntLeft (g : ℝ → ℝ) (β : ℝ) : ℝ :=
  ∫ t in Ioo (0 : ℝ) β, g t

theorem dirichletWeightIntLeft_def (g : ℝ → ℝ) (β : ℝ) :
    dirichletWeightIntLeft g β = ∫ t in Ioo (0 : ℝ) β, g t := rfl

/-- Middle subinterval weight integral $\tilde{C} = \int_\beta^{1/2} g(t)\,dt$ (`main.tex`,
line 507). -/
@[expose] def dirichletWeightIntMid (g : ℝ → ℝ) (β : ℝ) : ℝ :=
  ∫ t in Ioo β (1 / 2), g t

theorem dirichletWeightIntMid_def (g : ℝ → ℝ) (β : ℝ) :
    dirichletWeightIntMid g β = ∫ t in Ioo β (1 / 2), g t := rfl

/-- Hypothesis `(H1)` (`main.tex`, lines 511–514): $\tilde{A} > 0$, $\tilde{C} > 0$,
$f(r)/r < \pi/\tilde{A}$, and $f(R\phi(\beta))/R > 1/(2\phi(\beta)\tilde{C})$. -/
@[expose] def SatisfiesDirichletH1 (f g : ℝ → ℝ) (r R β : ℝ) : Prop :=
  0 < dirichletWeightNormL2 g ∧
  0 < dirichletWeightIntMid g β ∧
  f r / r < Real.pi / dirichletWeightNormL2 g ∧
  1 / (2 * harnackWeight β * dirichletWeightIntMid g β) < f (R * harnackWeight β) / R

theorem satisfiesDirichletH1_def (f g : ℝ → ℝ) (r R β : ℝ) :
    SatisfiesDirichletH1 f g r R β =
      (0 < dirichletWeightNormL2 g ∧
      0 < dirichletWeightIntMid g β ∧
      f r / r < Real.pi / dirichletWeightNormL2 g ∧
      1 / (2 * harnackWeight β * dirichletWeightIntMid g β) < f (R * harnackWeight β) / R) := rfl

@[simp, grind =] theorem satisfiesDirichletH1_iff {f g : ℝ → ℝ} {r R β : ℝ} :
    SatisfiesDirichletH1 f g r R β ↔
      0 < dirichletWeightNormL2 g ∧
      0 < dirichletWeightIntMid g β ∧
      f r / r < Real.pi / dirichletWeightNormL2 g ∧
      1 / (2 * harnackWeight β * dirichletWeightIntMid g β) < f (R * harnackWeight β) / R :=
  Iff.rfl

/-- Hypothesis `(H2)` (`main.tex`, lines 519–521): there exists $\theta \in C([0, R])$ positive on
$(0, R]$ such that $t f'(t) - f(t) \ge \theta(t)$ for all $t \in [0, R]$. -/
@[expose] def SatisfiesDirichletH2 (f : ℝ → ℝ) (R : ℝ) : Prop :=
  ∃ θ : ℝ → ℝ, ContinuousOn θ (Icc 0 R) ∧ (∀ t ∈ Ioc 0 R, 0 < θ t) ∧
    ∀ t ∈ Icc 0 R, θ t ≤ t * deriv f t - f t

theorem satisfiesDirichletH2_def (f : ℝ → ℝ) (R : ℝ) :
    SatisfiesDirichletH2 f R =
      (∃ θ : ℝ → ℝ, ContinuousOn θ (Icc 0 R) ∧ (∀ t ∈ Ioc 0 R, 0 < θ t) ∧
        ∀ t ∈ Icc 0 R, θ t ≤ t * deriv f t - f t) := rfl

/-- Hypothesis `(H3)` (`main.tex`, lines 524–531): there exist $\mu > 1$ and $\lambda > 0$ such
that $t f'(t) - \mu f(t) \ge 0$ and $f'(t) \ge \lambda$ on $[r\phi(\beta), R]$, and
$\tilde{B} f(r\phi(\beta)) < \lambda \tilde{C} (1 - 1/\mu) r\phi(\beta)$. -/
@[expose] def SatisfiesDirichletH3 (f g : ℝ → ℝ) (r R β : ℝ) : Prop :=
  ∃ μ > (1 : ℝ), ∃ lam > (0 : ℝ),
    (∀ t ∈ Icc (r * harnackWeight β) R, μ * f t ≤ t * deriv f t ∧ lam ≤ deriv f t) ∧
    dirichletWeightIntLeft g β * f (r * harnackWeight β) <
      lam * dirichletWeightIntMid g β * (1 - 1 / μ) * (r * harnackWeight β)

theorem satisfiesDirichletH3_def (f g : ℝ → ℝ) (r R β : ℝ) :
    SatisfiesDirichletH3 f g r R β =
      (∃ μ > (1 : ℝ), ∃ lam > (0 : ℝ),
        (∀ t ∈ Icc (r * harnackWeight β) R, μ * f t ≤ t * deriv f t ∧ lam ≤ deriv f t) ∧
        dirichletWeightIntLeft g β * f (r * harnackWeight β) <
          lam * dirichletWeightIntMid g β * (1 - 1 / μ) * (r * harnackWeight β)) := rfl

/-- Hypothesis `(H4)` (`main.tex`, lines 534–545): $g(t) = 0$ on $[0, \beta]$, $f$ is $C^2$ on
$[r\phi(\beta), R]$ with $f''(t) \ge M > 0$, and there exists
$\tilde{\theta} \in C([r\phi(\beta), R])$ strictly positive such that
$t f'(t) - f(t) \ge \tilde{\theta}(t)$ on $[r\phi(\beta), R]$. -/
@[expose] def SatisfiesDirichletH4 (f g : ℝ → ℝ) (r R β : ℝ) : Prop :=
  (∀ t ∈ Icc (0 : ℝ) β, g t = 0) ∧
  ContDiffOn ℝ 2 f (Icc (r * harnackWeight β) R) ∧
  (∃ M > (0 : ℝ), ∀ t ∈ Icc (r * harnackWeight β) R, M ≤ deriv (deriv f) t) ∧
  (∃ θTilde : ℝ → ℝ, ContinuousOn θTilde (Icc (r * harnackWeight β) R) ∧
    (∀ t ∈ Icc (r * harnackWeight β) R, 0 < θTilde t) ∧
    ∀ t ∈ Icc (r * harnackWeight β) R, θTilde t ≤ t * deriv f t - f t)

theorem satisfiesDirichletH4_def (f g : ℝ → ℝ) (r R β : ℝ) :
    SatisfiesDirichletH4 f g r R β =
      ((∀ t ∈ Icc (0 : ℝ) β, g t = 0) ∧
      ContDiffOn ℝ 2 f (Icc (r * harnackWeight β) R) ∧
      (∃ M > (0 : ℝ), ∀ t ∈ Icc (r * harnackWeight β) R, M ≤ deriv (deriv f) t) ∧
      (∃ θTilde : ℝ → ℝ, ContinuousOn θTilde (Icc (r * harnackWeight β) R) ∧
        (∀ t ∈ Icc (r * harnackWeight β) R, 0 < θTilde t) ∧
        ∀ t ∈ Icc (r * harnackWeight β) R, θTilde t ≤ t * deriv f t - f t)) := rfl

end

end Hypotheses

/-! ### Helper integral identities on $(0, 1)$, $(0, 1/2)$, $(0, \beta)$, and $(\beta, 1/2)$ -/

section IntegralHelpers

noncomputable section

theorem harnackWeight_pos_of_mem_Ioo {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) (1 / 4)) :
    0 < harnackWeight β := by
  rw [harnackWeight_def]
  have h1 : 0 < 1 - 2 * β := by linarith [hβ.2]
  exact mul_pos hβ.1 h1

theorem harnackWeight_lt_one_of_mem_Ioo {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) (1 / 4)) :
    harnackWeight β < 1 := by
  rw [harnackWeight_def]
  nlinarith [hβ.1, hβ.2]

theorem integral_Ioo_zero_one_eq_two_mul_half {ψ : ℝ → ℝ}
    (hint : IntegrableOn ψ (Ioo (0 : ℝ) 1))
    (hsymm : ∀ t ∈ Icc (0 : ℝ) (1 / 2), ψ t = ψ (1 - t)) :
    ∫ t in Ioo (0 : ℝ) 1, ψ t = 2 * ∫ t in Ioo (0 : ℝ) (1 / 2), ψ t := by
  have hi01 : IntervalIntegrable ψ volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hint
  have hi0h : IntervalIntegrable ψ volume 0 (1 / 2) :=
    hi01.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le zero_le_one]; norm_num))
  have hih1 : IntervalIntegrable ψ volume (1 / 2) 1 :=
    hi01.mono_set (uIcc_subset_uIcc_right (by rw [uIcc_of_le zero_le_one]; norm_num))
  have hsp := intervalIntegral.integral_add_adjacent_intervals hi0h hih1
  have hcomp := intervalIntegral.integral_comp_sub_left ψ (1 : ℝ) (a := 0) (b := 1 / 2)
  have hsub1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hsub0 : (1 : ℝ) - 0 = 1 := by norm_num
  rw [hsub1, hsub0] at hcomp
  have hcongr : ∫ x in (0 : ℝ)..(1 / 2), ψ (1 - x) = ∫ x in (0 : ℝ)..(1 / 2), ψ x := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le (by norm_num)] at hx
    exact (hsymm x hx).symm
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_of_le zero_le_one,
    ← integral_Ioc_eq_integral_Ioo, ← integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  linarith

theorem integral_Ioo_zero_half_eq_add {ψ : ℝ → ℝ}
    (hint : IntegrableOn ψ (Ioo (0 : ℝ) (1 / 2))) {β : ℝ} (hβ0 : 0 < β) (hβh : β < 1 / 2) :
    ∫ t in Ioo (0 : ℝ) (1 / 2), ψ t =
      (∫ t in Ioo (0 : ℝ) β, ψ t) + ∫ t in Ioo β (1 / 2), ψ t := by
  have hi0h : IntervalIntegrable ψ volume 0 (1 / 2) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mpr hint
  have hi0b : IntervalIntegrable ψ volume 0 β :=
    hi0h.mono_set (uIcc_subset_uIcc_left
      (by rw [uIcc_of_le (by norm_num)]; exact ⟨hβ0.le, hβh.le⟩))
  have hibh : IntervalIntegrable ψ volume β (1 / 2) :=
    hi0h.mono_set (uIcc_subset_uIcc_right
      (by rw [uIcc_of_le (by norm_num)]; exact ⟨hβ0.le, hβh.le⟩))
  have hsp := intervalIntegral.integral_add_adjacent_intervals hi0b hibh
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ← integral_Ioc_eq_integral_Ioo, ← integral_of_le hβ0.le,
    ← integral_Ioc_eq_integral_Ioo, ← integral_of_le hβh.le]
  exact hsp.symm

theorem integrableOn_rhs_unit_mul_val {f g : ℝ → ℝ} (h : IsDirichletProblemData f g)
    (v : DirH01) (σ : ℝ) :
    IntegrableOn (fun t : ℝ ↦
        f (σ * v.val (projIcc 0 1 zero_le_one t)) * g t * v.val (projIcc 0 1 zero_le_one t))
      (Ioo (0 : ℝ) 1) := by
  have hc : Continuous (fun t : ℝ ↦
      f (σ * v.val (projIcc 0 1 zero_le_one t)) * v.val (projIcc 0 1 zero_le_one t)) :=
    (h.continuous_f.comp (continuous_const.mul (v.val.continuous.comp continuous_projIcc))).mul
      (v.val.continuous.comp continuous_projIcc)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  have hrew : (fun t : ℝ ↦
      f (σ * v.val (projIcc 0 1 zero_le_one t)) * g t * v.val (projIcc 0 1 zero_le_one t)) =
      fun t : ℝ ↦
        (f (σ * v.val (projIcc 0 1 zero_le_one t)) * v.val (projIcc 0 1 zero_le_one t)) * g t := by
    ext t; ring
  rw [hrew]
  refine h.integrableOn_g.bdd_mul (c := max |C| 0) hc.aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [Real.norm_eq_abs]
  exact ((hC t (Ioo_subset_Icc_self ht)).trans (le_abs_self C)).trans (le_max_left _ _)

theorem integrableOn_deriv_rhs_unit_mul_val_sq {f g : ℝ → ℝ} (h : IsDirichletProblemData f g)
    (v : DirH01) (σ : ℝ) :
    IntegrableOn (fun t : ℝ ↦
        deriv f (σ * v.val (projIcc 0 1 zero_le_one t)) * g t *
          (v.val (projIcc 0 1 zero_le_one t)) ^ 2)
      (Ioo (0 : ℝ) 1) := by
  have hc : Continuous (fun t : ℝ ↦
      deriv f (σ * v.val (projIcc 0 1 zero_le_one t)) *
        (v.val (projIcc 0 1 zero_le_one t)) ^ 2) :=
    (h.continuous_deriv_f.comp
      (continuous_const.mul (v.val.continuous.comp continuous_projIcc))).mul
      ((v.val.continuous.comp continuous_projIcc).pow 2)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  have hrew : (fun t : ℝ ↦
      deriv f (σ * v.val (projIcc 0 1 zero_le_one t)) * g t *
        (v.val (projIcc 0 1 zero_le_one t)) ^ 2) =
      fun t : ℝ ↦
        (deriv f (σ * v.val (projIcc 0 1 zero_le_one t)) *
          (v.val (projIcc 0 1 zero_le_one t)) ^ 2) * g t := by
    ext t; ring
  rw [hrew]
  refine h.integrableOn_g.bdd_mul (c := max |C| 0) hc.aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [Real.norm_eq_abs]
  exact ((hC t (Ioo_subset_Icc_self ht)).trans (le_abs_self C)).trans (le_max_left _ _)

private lemma integrableOn_g_mul_val {f g : ℝ → ℝ} (h : IsDirichletProblemData f g) (v : DirH01) :
    IntegrableOn (fun t : ℝ ↦ g t * v.val (projIcc 0 1 zero_le_one t)) (Ioo (0 : ℝ) 1) := by
  have hc : Continuous (fun t : ℝ ↦ v.val (projIcc 0 1 zero_le_one t)) :=
    v.val.continuous.comp continuous_projIcc
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  have hrew : (fun t : ℝ ↦ g t * v.val (projIcc 0 1 zero_le_one t)) =
      fun t : ℝ ↦ v.val (projIcc 0 1 zero_le_one t) * g t := by
    ext t; ring
  rw [hrew]
  refine h.integrableOn_g.bdd_mul (c := max |C| 0) hc.aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [Real.norm_eq_abs]
  exact ((hC t (Ioo_subset_Icc_self ht)).trans (le_abs_self C)).trans (le_max_left _ _)

private lemma integral_g_mul_val_le {f g : ℝ → ℝ} (h : IsDirichletProblemData f g) (v : DirH01) :
    ∫ t in Ioo (0 : ℝ) 1, g t * v.val (projIcc 0 1 zero_le_one t) ≤
      dirichletWeightNormL2 g * (1 / Real.pi) * ‖v‖ := by
  let gLp : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) := h.memLp_g.toLp g
  have hinner_eq : ⟪gLp, v.valueLp⟫_ℝ =
      ∫ t in Ioo (0 : ℝ) 1, g t * v.val (projIcc 0 1 zero_le_one t) := by
    rw [L2.inner_def]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp h.memLp_g.coeFn_toLp,
      (ae_restrict_iff' measurableSet_Ioo).mp (DirH01.valueLp_ae_eq_val v)] with t hg hv hmem
    rw [hg hmem, hv hmem, RCLike.inner_apply, conj_trivial, mul_comm]
  have hg_sq : ‖gLp‖ ^ 2 = ∫ t in Ioo (0 : ℝ) 1, (g t) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp h.memLp_g.coeFn_toLp] with t hg hmem
    rw [hg hmem, RCLike.inner_apply, conj_trivial, sq]
  have hg_norm : ‖gLp‖ = dirichletWeightNormL2 g := by
    rw [dirichletWeightNormL2_def, ← hg_sq, Real.sqrt_sq (norm_nonneg gLp)]
  have hv_norm : ‖v.valueLp‖ ≤ (1 / Real.pi) * ‖v‖ := by
    have h1 : ‖v.valueLp‖ ^ 2 ≤ ((1 / Real.pi) * ‖v‖) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      have hin : ⟪v.valueLp, v.valueLp⟫_ℝ =
          ∫ t in Ioo (0 : ℝ) 1, (v.val (projIcc 0 1 zero_le_one t)) ^ 2 := by
        rw [L2.inner_def]
        refine setIntegral_congr_ae measurableSet_Ioo ?_
        filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp (DirH01.valueLp_ae_eq_val v)] with
          t hv hmem
        rw [hv hmem, RCLike.inner_apply, conj_trivial, sq]
      rw [hin]
      calc
        ∫ t in Ioo (0 : ℝ) 1, (v.val (projIcc 0 1 zero_le_one t)) ^ 2 ≤
            (1 / Real.pi ^ 2) * ‖v‖ ^ 2 := DirH01.wirtinger_ineq v
        _ = ((1 / Real.pi) * ‖v‖) ^ 2 := by ring
    have hrhs_nn : 0 ≤ (1 / Real.pi) * ‖v‖ := by positivity
    nlinarith [norm_nonneg v.valueLp, hrhs_nn]
  calc
    ∫ t in Ioo (0 : ℝ) 1, g t * v.val (projIcc 0 1 zero_le_one t) = ⟪gLp, v.valueLp⟫_ℝ :=
      hinner_eq.symm
    _ ≤ ‖gLp‖ * ‖v.valueLp‖ := real_inner_le_norm gLp v.valueLp
    _ ≤ dirichletWeightNormL2 g * ((1 / Real.pi) * ‖v‖) := by
      rw [hg_norm]
      exact mul_le_mul_of_nonneg_left hv_norm (dirichletWeightNormL2_nonneg g)
    _ = dirichletWeightNormL2 g * (1 / Real.pi) * ‖v‖ := by ring

theorem val_ge_harnackWeight_of_unit_cone {v : DirH01} (hvK : v ∈ dirichletCone)
    (hv1 : ‖v‖ = 1) {β t : ℝ} (hβ : β ∈ Ioo (0 : ℝ) (1 / 4))
    (ht : t ∈ Icc β (1 / 2)) :
    harnackWeight β ≤ v.val (projIcc 0 1 zero_le_one t) := by
  have hβ_half : β ∈ Icc (0 : ℝ) (1 / 2) := ⟨hβ.1.le, by linarith [hβ.2]⟩
  have ht_half : t ∈ Icc (0 : ℝ) (1 / 2) := ⟨hβ.1.le.trans ht.1, ht.2⟩
  have hharnack : harnackWeight β ≤ v.val (projIcc 0 1 zero_le_one β) := by
    simpa [hv1] using (hvK.2 β hβ_half).2
  exact hharnack.trans (hvK.1 hβ_half ht_half ht.1)

end

end IntegralHelpers

/-! ### Radial derivative formulas and endpoint signs `\eqref{capete}` -/

section RadialDerivatives

noncomputable section

/-- Radial derivative along `dirichletEnergy f g`:
`HasDerivAt (fun τ ↦ dirichletEnergy f g (τ • u))`
`(τ * ‖u‖ ^ 2 - ∫_0^1 f(τ u(t)) g(t) u(t) dt) τ`. -/
theorem hasDerivAt_radial_dirichletEnergy {f g : ℝ → ℝ} (h : IsDirichletProblemData f g)
    (u : DirH01) (τ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ dirichletEnergy f g (s • u))
      (τ * ‖u‖ ^ 2 - ∫ t in Ioo (0 : ℝ) 1,
        f (τ * u.val (projIcc 0 1 zero_le_one t)) * g t *
          u.val (projIcc 0 1 zero_le_one t)) τ := by
  have hline : HasDerivAt (fun s : ℝ ↦ s • u) ((1 : ℝ) • u) τ :=
    (hasDerivAt_id' τ).smul_const u
  rw [one_smul] at hline
  have hcomp := (hasFDerivAt_dirichletEnergy h (τ • u)).comp_hasDerivAt τ hline
  refine hcomp.congr_deriv ?_
  simp only [innerSL_apply_apply, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
    real_inner_self_eq_norm_sq, inner_dirichletOp_eq_integral h (τ • u) u]
  have hint_eq : ∫ s in Ioo (0 : ℝ) 1,
      g s * f ((τ • u).val (projIcc 0 1 zero_le_one s)) * u.val (projIcc 0 1 zero_le_one s) =
      ∫ t in Ioo (0 : ℝ) 1,
        f (τ * u.val (projIcc 0 1 zero_le_one t)) * g t * u.val (projIcc 0 1 zero_le_one t) := by
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards with t _
    simp only [DirH01.val_smul, ContinuousMap.smul_apply, smul_eq_mul]
    ring
  rw [hint_eq]

/-- Boundary fiber derivative signs `\eqref{capete}` (`main.tex`, lines 560–594):
`deriv (fun τ ↦ dirichletEnergy f g (τ • u)) (r / ‖u‖) > 0` and
`deriv (fun τ ↦ dirichletEnergy f g (τ • u)) (R / ‖u‖) < 0` for `u ∈ dirichletCone \ {0}`. -/
theorem radial_deriv_endpoint_signs_dirichletEnergy {f g : ℝ → ℝ}
    (h : IsDirichletProblemData f g) {r R β : ℝ} (hr : 0 < r) (hrR : r < R)
    (hβ : β ∈ Ioo (0 : ℝ) (1 / 4)) (hH1 : SatisfiesDirichletH1 f g r R β)
    {u : DirH01} (hu : u ∈ dirichletCone \ {0}) :
    0 < deriv (fun τ : ℝ ↦ dirichletEnergy f g (τ • u)) (r / ‖u‖) ∧
    deriv (fun τ : ℝ ↦ dirichletEnergy f g (τ • u)) (R / ‖u‖) < 0 := by
  have huK : u ∈ dirichletCone := hu.1
  have hu0 : u ≠ 0 := hu.2
  have hunorm : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  have hR_pos : 0 < R := hr.trans hrR
  let v : DirH01 := ‖u‖⁻¹ • u
  have hvK : v ∈ dirichletCone :=
    (isNondegenerateCone_dirichletCone.isAlgebraicCone).smul_mem (inv_nonneg.mpr hunorm.le) huK
  have hv1 : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hunorm.le), inv_mul_cancel₀ hunorm.ne']
  have hv_nonneg : ∀ t : ℝ, 0 ≤ v.val (projIcc 0 1 zero_le_one t) := fun t ↦
    val_nonneg_of_mem_dirichletCone hvK _
  have hv_le_one : ∀ t : ℝ, v.val (projIcc 0 1 zero_le_one t) ≤ 1 := fun t ↦ by
    have hb := DirH01.abs_val_le v (projIcc 0 1 zero_le_one t)
    rw [hv1] at hb
    exact (le_abs_self _).trans hb
  have hderiv_scaled : ∀ {σ : ℝ}, σ ≠ 0 →
      deriv (fun τ : ℝ ↦ dirichletEnergy f g (τ • u)) (σ / ‖u‖) =
        σ * ‖u‖ * (1 - ∫ t in Ioo (0 : ℝ) 1,
          (f (σ * v.val (projIcc 0 1 zero_le_one t)) / σ) *
            g t * v.val (projIcc 0 1 zero_le_one t)) := by
    intro σ hσ0
    rw [(hasDerivAt_radial_dirichletEnergy h u (σ / ‖u‖)).deriv]
    have hval_scale : ∀ t : ℝ,
        (σ / ‖u‖) * u.val (projIcc 0 1 zero_le_one t) =
          σ * v.val (projIcc 0 1 zero_le_one t) := fun t ↦ by
      simp only [v, DirH01.val_smul, ContinuousMap.smul_apply, smul_eq_mul]
      field_simp [hunorm.ne']
    have hint_eq : ∫ t in Ioo (0 : ℝ) 1,
        f ((σ / ‖u‖) * u.val (projIcc 0 1 zero_le_one t)) *
          g t * u.val (projIcc 0 1 zero_le_one t) =
        (σ * ‖u‖) * ∫ t in Ioo (0 : ℝ) 1,
          (f (σ * v.val (projIcc 0 1 zero_le_one t)) / σ) *
            g t * v.val (projIcc 0 1 zero_le_one t) := by
      rw [← MeasureTheory.integral_const_mul]
      refine setIntegral_congr_ae measurableSet_Ioo ?_
      filter_upwards with t _
      rw [hval_scale t]
      simp only [v, DirH01.val_smul, ContinuousMap.smul_apply, smul_eq_mul]
      field_simp [hσ0, hunorm.ne']
    rw [hint_eq]
    have hnorm_eq : (σ / ‖u‖) * ‖u‖ ^ 2 = σ * ‖u‖ := by field_simp [hunorm.ne']
    rw [hnorm_eq]
    ring
  obtain ⟨hA_pos, hC_pos, hH1_left, hH1_right⟩ := hH1
  refine ⟨?_, ?_⟩
  · rw [hderiv_scaled hr.ne']
    refine mul_pos (mul_pos hr hunorm) (sub_pos.mpr ?_)
    have hint_mono : ∫ t in Ioo (0 : ℝ) 1,
        (f (r * v.val (projIcc 0 1 zero_le_one t)) / r) *
          g t * v.val (projIcc 0 1 zero_le_one t) ≤
        ∫ t in Ioo (0 : ℝ) 1, (f r / r) * (g t * v.val (projIcc 0 1 zero_le_one t)) := by
      refine setIntegral_mono_on
        ((integrableOn_rhs_unit_mul_val h v r).div_const r |>.congr
          (Filter.Eventually.of_forall fun t ↦ by ring))
        ((integrableOn_g_mul_val h v).const_mul (f r / r)) measurableSet_Ioo fun t ht ↦ ?_
      have hg_nn := h.nonneg_g (Ioo_subset_Icc_self ht)
      have hv_nn := hv_nonneg t
      have hrv_nn : 0 ≤ r * v.val (projIcc 0 1 zero_le_one t) := mul_nonneg hr.le hv_nn
      have hrv_le : r * v.val (projIcc 0 1 zero_le_one t) ≤ r :=
        mul_le_of_le_one_right hr.le (hv_le_one t)
      have hf_le : f (r * v.val (projIcc 0 1 zero_le_one t)) ≤ f r :=
        h.monotoneOn_f hrv_nn hr.le hrv_le
      have hdiv_le : f (r * v.val (projIcc 0 1 zero_le_one t)) / r ≤ f r / r :=
        div_le_div_of_nonneg_right hf_le hr.le
      calc
        (f (r * v.val (projIcc 0 1 zero_le_one t)) / r) *
            g t * v.val (projIcc 0 1 zero_le_one t) =
          (f (r * v.val (projIcc 0 1 zero_le_one t)) / r) *
            (g t * v.val (projIcc 0 1 zero_le_one t)) := by ring
        _ ≤ (f r / r) * (g t * v.val (projIcc 0 1 zero_le_one t)) :=
          mul_le_mul_of_nonneg_right hdiv_le (mul_nonneg hg_nn hv_nn)
    have hfr_nn : 0 ≤ f r / r := div_nonneg (h.nonneg_f hr.le) hr.le
    calc
      ∫ t in Ioo (0 : ℝ) 1,
          (f (r * v.val (projIcc 0 1 zero_le_one t)) / r) *
            g t * v.val (projIcc 0 1 zero_le_one t) ≤
        (f r / r) * ∫ t in Ioo (0 : ℝ) 1, g t * v.val (projIcc 0 1 zero_le_one t) := by
          rw [← MeasureTheory.integral_const_mul]; exact hint_mono
      _ ≤ (f r / r) * (dirichletWeightNormL2 g * (1 / Real.pi) * ‖v‖) :=
          mul_le_mul_of_nonneg_left (integral_g_mul_val_le h v) hfr_nn
      _ = (f r / r) * (dirichletWeightNormL2 g / Real.pi) := by
          rw [hv1]; ring
      _ < (Real.pi / dirichletWeightNormL2 g) * (dirichletWeightNormL2 g / Real.pi) :=
          mul_lt_mul_of_pos_right hH1_left (div_pos hA_pos Real.pi_pos)
      _ = 1 := by field_simp [hA_pos.ne', Real.pi_pos.ne']
  · rw [hderiv_scaled hR_pos.ne']
    refine mul_neg_of_pos_of_neg (mul_pos hR_pos hunorm) (sub_neg.mpr ?_)
    let ψ : ℝ → ℝ := fun t ↦
      (f (R * v.val (projIcc 0 1 zero_le_one t)) / R) *
        g t * v.val (projIcc 0 1 zero_le_one t)
    have hψ_int : IntegrableOn ψ (Ioo (0 : ℝ) 1) :=
      ((integrableOn_rhs_unit_mul_val h v R).div_const R).congr
        (Filter.Eventually.of_forall fun t ↦ by dsimp only [ψ]; ring)
    have hψ_sym : ∀ t ∈ Icc (0 : ℝ) (1 / 2), ψ t = ψ (1 - t) := by
      intro t ht
      dsimp only [ψ]
      rw [h.symm_g ht, (hvK.2 t ht).1]
    have hhalf_eq := integral_Ioo_zero_one_eq_two_mul_half hψ_int hψ_sym
    have hβ_pos : 0 < β := hβ.1
    have hβ_half : β < 1 / 2 := by linarith [hβ.2]
    have hsplit := integral_Ioo_zero_half_eq_add
      (hψ_int.mono_set (Ioo_subset_Ioo le_rfl (by norm_num))) hβ_pos hβ_half
    have hleft_nn : 0 ≤ ∫ t in Ioo (0 : ℝ) β, ψ t := by
      refine setIntegral_nonneg measurableSet_Ioo fun t ht ↦ ?_
      have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le.trans (by linarith [hβ.2])⟩
      exact mul_nonneg (mul_nonneg
        (div_nonneg (h.nonneg_f (mul_nonneg hR_pos.le (hv_nonneg t))) hR_pos.le)
        (h.nonneg_g ht01)) (hv_nonneg t)
    have hφ_pos : 0 < harnackWeight β := harnackWeight_pos_of_mem_Ioo hβ
    have hmid_ge : 2 * harnackWeight β * dirichletWeightIntMid g β *
        (f (R * harnackWeight β) / R) ≤ 2 * ∫ t in Ioo β (1 / 2), ψ t := by
      have hconst : 2 * harnackWeight β * dirichletWeightIntMid g β *
          (f (R * harnackWeight β) / R) =
          ∫ t in Ioo β (1 / 2),
            (2 * harnackWeight β * (f (R * harnackWeight β) / R)) * g t := by
        rw [MeasureTheory.integral_const_mul, dirichletWeightIntMid_def]
        ring
      rw [hconst, ← MeasureTheory.integral_const_mul]
      refine setIntegral_mono_on
        ((h.integrableOn_g.mono_set (Ioo_subset_Ioo hβ.1.le (by norm_num))).const_mul _)
        ((hψ_int.mono_set (Ioo_subset_Ioo hβ.1.le (by norm_num))).const_mul 2)
        measurableSet_Ioo fun t ht ↦ ?_
      have ht_half : t ∈ Icc β (1 / 2) := Ioo_subset_Icc_self ht
      have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨hβ.1.le.trans ht.1.le, ht.2.le.trans (by norm_num)⟩
      have hv_ge := val_ge_harnackWeight_of_unit_cone hvK hv1 hβ ht_half
      have hf_ge : f (R * harnackWeight β) ≤ f (R * v.val (projIcc 0 1 zero_le_one t)) :=
        h.monotoneOn_f (mul_nonneg hR_pos.le hφ_pos.le) (mul_nonneg hR_pos.le (hv_nonneg t))
          (mul_le_mul_of_nonneg_left hv_ge hR_pos.le)
      have hdiv_ge : f (R * harnackWeight β) / R ≤
          f (R * v.val (projIcc 0 1 zero_le_one t)) / R :=
        div_le_div_of_nonneg_right hf_ge hR_pos.le
      have hprod_ge : harnackWeight β * (f (R * harnackWeight β) / R) ≤
          (f (R * v.val (projIcc 0 1 zero_le_one t)) / R) *
            v.val (projIcc 0 1 zero_le_one t) := by
        calc
          harnackWeight β * (f (R * harnackWeight β) / R) ≤
              v.val (projIcc 0 1 zero_le_one t) * (f (R * harnackWeight β) / R) :=
            mul_le_mul_of_nonneg_right hv_ge
              (div_nonneg (h.nonneg_f (mul_nonneg hR_pos.le hφ_pos.le)) hR_pos.le)
          _ ≤ v.val (projIcc 0 1 zero_le_one t) *
              (f (R * v.val (projIcc 0 1 zero_le_one t)) / R) :=
            mul_le_mul_of_nonneg_left hdiv_ge (hv_nonneg t)
          _ = (f (R * v.val (projIcc 0 1 zero_le_one t)) / R) *
              v.val (projIcc 0 1 zero_le_one t) := by ring
      have hg_mul := mul_le_mul_of_nonneg_right hprod_ge (h.nonneg_g ht01)
      dsimp only [ψ]
      linarith [show 2 * harnackWeight β * (f (R * harnackWeight β) / R) * g t =
          2 * (harnackWeight β * (f (R * harnackWeight β) / R) * g t) by ring,
        show 2 * ((f (R * v.val (projIcc 0 1 zero_le_one t)) / R) * g t *
          v.val (projIcc 0 1 zero_le_one t)) =
          2 * ((f (R * v.val (projIcc 0 1 zero_le_one t)) / R) *
            v.val (projIcc 0 1 zero_le_one t) * g t) by ring]
    have h1_lt : 1 < 2 * harnackWeight β * dirichletWeightIntMid g β *
        (f (R * harnackWeight β) / R) := by
      have hden_pos : 0 < 2 * harnackWeight β * dirichletWeightIntMid g β := by positivity
      have hm := (div_lt_iff₀' hden_pos).mp hH1_right
      linarith
    have htotal_eq : ∫ t in Ioo (0 : ℝ) 1,
        (f (R * v.val (projIcc 0 1 zero_le_one t)) / R) *
          g t * v.val (projIcc 0 1 zero_le_one t) =
        2 * ((∫ t in Ioo (0 : ℝ) β, ψ t) + ∫ t in Ioo β (1 / 2), ψ t) := by
      change ∫ t in Ioo (0 : ℝ) 1, ψ t = _
      rw [hhalf_eq, hsplit]
    linarith

theorem hasDerivAt_scaled_rhs_integral {f g : ℝ → ℝ} (h : IsDirichletProblemData f g)
    (v : DirH01) (σ : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ ∫ t in Ioo (0 : ℝ) 1,
        f (s * v.val (projIcc 0 1 zero_le_one t)) * g t * v.val (projIcc 0 1 zero_le_one t))
      (∫ t in Ioo (0 : ℝ) 1,
        deriv f (σ * v.val (projIcc 0 1 zero_le_one t)) * g t *
          (v.val (projIcc 0 1 zero_le_one t)) ^ 2) σ := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  set Ig : ℝ := ∫ t in Ioo (0 : ℝ) 1, g t
  have hIg_nn : 0 ≤ Ig := setIntegral_nonneg measurableSet_Ioo fun t ht ↦
    h.nonneg_g (Ioo_subset_Icc_self ht)
  set Mv : ℝ := ‖v‖ + 1
  have hMv_pos : 0 < Mv := by positivity
  set Cg : ℝ := Ig * Mv ^ 3 + 1
  have hCg : 0 < Cg := by positivity
  set B : ℝ := (|σ| + 1) * Mv
  have huc : UniformContinuousOn (deriv f) (Icc (-B) B) :=
    isCompact_Icc.uniformContinuousOn_of_continuous h.continuous_deriv_f.continuousOn
  obtain ⟨δ₀, hδ₀, hmod⟩ := Metric.uniformContinuousOn_iff.mp huc (c / Cg) (div_pos hc hCg)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min one_pos (div_pos hδ₀ hMv_pos))] with k hk
  rw [mem_ball_zero_iff, Real.norm_eq_abs] at hk
  have hk1 : |k| < 1 := lt_of_lt_of_le hk (min_le_left _ _)
  have hkδ : |k| * Mv < δ₀ := (lt_div_iff₀ hMv_pos).mp (lt_of_lt_of_le hk (min_le_right _ _))
  have hint_sub1 := MeasureTheory.integral_sub (integrableOn_rhs_unit_mul_val h v (σ + k))
    (integrableOn_rhs_unit_mul_val h v σ)
  have hint_sub2 := MeasureTheory.integral_sub
    ((integrableOn_rhs_unit_mul_val h v (σ + k)).sub (integrableOn_rhs_unit_mul_val h v σ))
    ((integrableOn_deriv_rhs_unit_mul_val_sq h v σ).const_mul k)
  simp only [Pi.sub_apply] at hint_sub2
  have hdiff_eq :
      (∫ t in Ioo (0 : ℝ) 1,
        f ((σ + k) * v.val (projIcc 0 1 zero_le_one t)) * g t * v.val (projIcc 0 1 zero_le_one t)) -
      (∫ t in Ioo (0 : ℝ) 1,
        f (σ * v.val (projIcc 0 1 zero_le_one t)) * g t * v.val (projIcc 0 1 zero_le_one t)) -
      k • (∫ t in Ioo (0 : ℝ) 1,
        deriv f (σ * v.val (projIcc 0 1 zero_le_one t)) * g t *
          (v.val (projIcc 0 1 zero_le_one t)) ^ 2) =
      ∫ t in Ioo (0 : ℝ) 1,
        ((f ((σ + k) * v.val (projIcc 0 1 zero_le_one t)) *
            g t * v.val (projIcc 0 1 zero_le_one t) -
          f (σ * v.val (projIcc 0 1 zero_le_one t)) * g t * v.val (projIcc 0 1 zero_le_one t)) -
          k * (deriv f (σ * v.val (projIcc 0 1 zero_le_one t)) * g t *
            (v.val (projIcc 0 1 zero_le_one t)) ^ 2)) := by
    rw [smul_eq_mul, ← hint_sub1, ← MeasureTheory.integral_const_mul, ← hint_sub2]
  rw [hdiff_eq, Real.norm_eq_abs, Real.norm_eq_abs]
  have hMv_ge_one : 1 ≤ Mv := by dsimp only [Mv]; linarith [norm_nonneg v]
  have hpt : ∀ t ∈ Ioo (0 : ℝ) 1,
      |(f ((σ + k) * v.val (projIcc 0 1 zero_le_one t)) * g t * v.val (projIcc 0 1 zero_le_one t) -
        f (σ * v.val (projIcc 0 1 zero_le_one t)) * g t * v.val (projIcc 0 1 zero_le_one t)) -
        k * (deriv f (σ * v.val (projIcc 0 1 zero_le_one t)) * g t *
          (v.val (projIcc 0 1 zero_le_one t)) ^ 2)| ≤
        ((c / Cg) * |k| * Mv ^ 3) * g t := by
    intro t ht
    set vt : ℝ := v.val (projIcc 0 1 zero_le_one t)
    set x₀ : ℝ := σ * vt
    set δx : ℝ := k * vt
    have hvt_le : |vt| ≤ Mv := by linarith [DirH01.abs_val_le v (projIcc 0 1 zero_le_one t)]
    have hfac : (f ((σ + k) * vt) * g t * vt - f x₀ * g t * vt) -
        k * (deriv f x₀ * g t * vt ^ 2) =
        g t * vt * (f (x₀ + δx) - f x₀ - deriv f x₀ * δx) := by
      have harg : (σ + k) * vt = x₀ + δx := by dsimp only [x₀, δx]; ring
      rw [harg]; dsimp only [δx]; ring
    have hmvt : |f (x₀ + δx) - f x₀ - deriv f x₀ * δx| ≤ (c / Cg) * |δx| := by
      have hderiv_sub : ∀ s : ℝ, HasDerivAt (fun r ↦ f r - deriv f x₀ * r)
          (deriv f s - deriv f x₀) s := fun s ↦
        (h.differentiable_f s).hasDerivAt.sub
          (((hasDerivAt_id' s).const_mul (deriv f x₀)).congr_deriv (mul_one _))
      have hbnd : ∀ s ∈ segment ℝ x₀ (x₀ + δx), ‖deriv f s - deriv f x₀‖ ≤ c / Cg := by
        intro s hs
        rw [segment_eq_uIcc] at hs
        have hs_dist : dist s x₀ ≤ |δx| := by
          rw [Real.dist_eq]
          rcases le_total x₀ (x₀ + δx) with hle' | hge'
          · rw [uIcc_of_le hle'] at hs
            rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]
            linarith [hs.2, le_abs_self δx]
          · rw [uIcc_of_ge hge'] at hs
            rw [abs_of_nonpos (sub_nonpos.mpr hs.2)]
            have := neg_le_abs δx
            linarith [hs.1]
        have hx₀_abs : |x₀| ≤ |σ| * Mv := by
          dsimp only [x₀]; rw [abs_mul]
          exact mul_le_mul_of_nonneg_left hvt_le (abs_nonneg σ)
        have hδx_abs : |δx| ≤ |k| * Mv := by
          dsimp only [δx]; rw [abs_mul]
          exact mul_le_mul_of_nonneg_left hvt_le (abs_nonneg k)
        have hx₀_mem : x₀ ∈ Icc (-B) B := by
          have : |x₀| ≤ B := by dsimp only [B]; nlinarith [abs_nonneg σ, hMv_pos]
          exact ⟨by linarith [neg_le_abs x₀], by linarith [le_abs_self x₀]⟩
        have hs_mem : s ∈ Icc (-B) B := by
          have habs_s : |s| ≤ B := by
            have htri := abs_add_le (s - x₀) x₀
            rw [sub_add_cancel] at htri
            rw [Real.dist_eq] at hs_dist
            dsimp only [B]
            nlinarith [abs_nonneg σ, abs_nonneg k, hMv_pos]
          exact ⟨by linarith [neg_le_abs s], by linarith [le_abs_self s]⟩
        have hdist_lt : dist s x₀ < δ₀ := hs_dist.trans_lt (hδx_abs.trans_lt hkδ)
        simpa only [Real.norm_eq_abs, Real.dist_eq] using (hmod s hs_mem x₀ hx₀_mem hdist_lt).le
      have hseg := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun s _ ↦ (hderiv_sub s).hasDerivWithinAt) hbnd (convex_segment x₀ (x₀ + δx))
        (left_mem_segment ℝ x₀ (x₀ + δx)) (right_mem_segment ℝ x₀ (x₀ + δx))
      simp only [Real.norm_eq_abs, add_sub_cancel_left] at hseg
      have heq : (f (x₀ + δx) - deriv f x₀ * (x₀ + δx)) - (f x₀ - deriv f x₀ * x₀) =
          f (x₀ + δx) - f x₀ - deriv f x₀ * δx := by ring
      rwa [heq] at hseg
    have hg_nn := h.nonneg_g (Ioo_subset_Icc_self ht)
    change |(f ((σ + k) * vt) * g t * vt - f x₀ * g t * vt) -
        k * (deriv f x₀ * g t * vt ^ 2)| ≤ ((c / Cg) * |k| * Mv ^ 3) * g t
    rw [hfac, abs_mul, abs_mul, abs_of_nonneg hg_nn]
    have hδx_le : |δx| ≤ |k| * Mv := by
      dsimp only [δx]; rw [abs_mul]; exact mul_le_mul_of_nonneg_left hvt_le (abs_nonneg k)
    have h1 : g t * |vt| ≤ g t * Mv := mul_le_mul_of_nonneg_left hvt_le hg_nn
    have h2 : g t * |vt| * |f (x₀ + δx) - f x₀ - deriv f x₀ * δx| ≤
        g t * Mv * ((c / Cg) * |δx|) :=
      mul_le_mul h1 hmvt (abs_nonneg _) (mul_nonneg hg_nn hMv_pos.le)
    have h3 : g t * Mv * ((c / Cg) * |δx|) ≤ g t * Mv * ((c / Cg) * (|k| * Mv)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hδx_le (div_nonneg hc.le hCg.le))
        (mul_nonneg hg_nn hMv_pos.le)
    have h4 : g t * Mv * ((c / Cg) * (|k| * Mv)) ≤ ((c / Cg) * |k| * Mv ^ 3) * g t := by
      have : g t * Mv * ((c / Cg) * (|k| * Mv)) = ((c / Cg) * |k| * Mv ^ 2) * g t := by ring
      rw [this]
      refine mul_le_mul_of_nonneg_right ?_ hg_nn
      have hsq : Mv ^ 2 ≤ Mv ^ 3 := by nlinarith
      exact mul_le_mul_of_nonneg_left hsq (mul_nonneg (div_nonneg hc.le hCg.le) (abs_nonneg k))
    exact h2.trans (h3.trans h4)
  have hint_abs : IntegrableOn
      (fun t : ℝ ↦
        |(f ((σ + k) * v.val (projIcc 0 1 zero_le_one t)) *
            g t * v.val (projIcc 0 1 zero_le_one t) -
          f (σ * v.val (projIcc 0 1 zero_le_one t)) * g t * v.val (projIcc 0 1 zero_le_one t)) -
          k * (deriv f (σ * v.val (projIcc 0 1 zero_le_one t)) * g t *
            (v.val (projIcc 0 1 zero_le_one t)) ^ 2)|) (Ioo (0 : ℝ) 1) :=
    (((integrableOn_rhs_unit_mul_val h v (σ + k)).sub
      (integrableOn_rhs_unit_mul_val h v σ)).sub
      ((integrableOn_deriv_rhs_unit_mul_val_sq h v σ).const_mul k)).norm.congr
      (Filter.Eventually.of_forall fun _ ↦ Real.norm_eq_abs _)
  calc
    |∫ t in Ioo (0 : ℝ) 1,
        ((f ((σ + k) * v.val (projIcc 0 1 zero_le_one t)) *
            g t * v.val (projIcc 0 1 zero_le_one t) -
          f (σ * v.val (projIcc 0 1 zero_le_one t)) * g t * v.val (projIcc 0 1 zero_le_one t)) -
          k * (deriv f (σ * v.val (projIcc 0 1 zero_le_one t)) * g t *
            (v.val (projIcc 0 1 zero_le_one t)) ^ 2))| ≤
      ∫ t in Ioo (0 : ℝ) 1,
        |(f ((σ + k) * v.val (projIcc 0 1 zero_le_one t)) *
            g t * v.val (projIcc 0 1 zero_le_one t) -
          f (σ * v.val (projIcc 0 1 zero_le_one t)) * g t * v.val (projIcc 0 1 zero_le_one t)) -
          k * (deriv f (σ * v.val (projIcc 0 1 zero_le_one t)) * g t *
            (v.val (projIcc 0 1 zero_le_one t)) ^ 2)| :=
      abs_integral_le_integral_abs
    _ ≤ ∫ t in Ioo (0 : ℝ) 1, (((c / Cg) * |k| * Mv ^ 3) * g t) :=
      setIntegral_mono_on hint_abs (h.integrableOn_g.const_mul _) measurableSet_Ioo hpt
    _ = ((c / Cg) * |k| * Mv ^ 3) * Ig := by
      rw [MeasureTheory.integral_const_mul]
    _ = (c / Cg) * (Ig * Mv ^ 3) * |k| := by ring
    _ ≤ (c / Cg) * Cg * |k| := by
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg k)
      exact mul_le_mul_of_nonneg_left (by dsimp only [Cg]; linarith) (div_nonneg hc.le hCg.le)
    _ = c * |k| := by field_simp [hCg.ne']

theorem hasDerivAt_h_scaled {f g : ℝ → ℝ} (h : IsDirichletProblemData f g)
    (v : DirH01) {σ : ℝ} (hσ : σ ≠ 0) :
    HasDerivAt
      (fun s : ℝ ↦ 1 - ∫ t in Ioo (0 : ℝ) 1,
        (f (s * v.val (projIcc 0 1 zero_le_one t)) / s) *
          g t * v.val (projIcc 0 1 zero_le_one t))
      ((1 / σ ^ 2) * ∫ t in Ioo (0 : ℝ) 1,
        (f (σ * v.val (projIcc 0 1 zero_le_one t)) -
          deriv f (σ * v.val (projIcc 0 1 zero_le_one t)) *
            (σ * v.val (projIcc 0 1 zero_le_one t))) *
          g t * v.val (projIcc 0 1 zero_le_one t)) σ := by
  let I_fun : ℝ → ℝ := fun s ↦ ∫ t in Ioo (0 : ℝ) 1,
    f (s * v.val (projIcc 0 1 zero_le_one t)) * g t * v.val (projIcc 0 1 zero_le_one t)
  have hI_deriv := hasDerivAt_scaled_rhs_integral h v σ
  have hquot : HasDerivAt (fun s : ℝ ↦ 1 - I_fun s / s)
      (0 - ((∫ t in Ioo (0 : ℝ) 1,
          deriv f (σ * v.val (projIcc 0 1 zero_le_one t)) * g t *
            (v.val (projIcc 0 1 zero_le_one t)) ^ 2) * σ - I_fun σ * 1) / σ ^ 2) σ :=
    (hasDerivAt_const σ (1 : ℝ)).sub (hI_deriv.div (hasDerivAt_id' σ) hσ)
  have hfun_eq : (fun s : ℝ ↦ 1 - I_fun s / s) =
      fun s : ℝ ↦ 1 - ∫ t in Ioo (0 : ℝ) 1,
        (f (s * v.val (projIcc 0 1 zero_le_one t)) / s) *
          g t * v.val (projIcc 0 1 zero_le_one t) := by
    ext s
    dsimp only [I_fun]
    rw [← MeasureTheory.integral_div]
    congr 1
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards with t _
    ring
  rw [hfun_eq] at hquot
  refine hquot.congr_deriv ?_
  have hint_sub := MeasureTheory.integral_sub (integrableOn_rhs_unit_mul_val h v σ)
    ((integrableOn_deriv_rhs_unit_mul_val_sq h v σ).const_mul σ)
  dsimp only [I_fun]
  have hrew : ∫ t in Ioo (0 : ℝ) 1,
      (f (σ * v.val (projIcc 0 1 zero_le_one t)) -
        deriv f (σ * v.val (projIcc 0 1 zero_le_one t)) *
          (σ * v.val (projIcc 0 1 zero_le_one t))) *
        g t * v.val (projIcc 0 1 zero_le_one t) =
      (∫ t in Ioo (0 : ℝ) 1,
        f (σ * v.val (projIcc 0 1 zero_le_one t)) * g t * v.val (projIcc 0 1 zero_le_one t)) -
      σ * ∫ t in Ioo (0 : ℝ) 1,
        deriv f (σ * v.val (projIcc 0 1 zero_le_one t)) * g t *
          (v.val (projIcc 0 1 zero_le_one t)) ^ 2 := by
    rw [← MeasureTheory.integral_const_mul, ← hint_sub]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards with t _
    ring
  rw [hrew]
  field_simp [hσ]
  ring

end

end RadialDerivatives

end Papers.arxiv_2503_12371
