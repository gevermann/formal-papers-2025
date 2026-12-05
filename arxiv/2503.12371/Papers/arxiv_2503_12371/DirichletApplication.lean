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

public import Papers.arxiv_2503_12371.DirichletFiberAnalysis

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Localization and Multiplicity for the One-Dimensional Semilinear Dirichlet BVP

This module completes the formalization of Section 3 (`\ref{teorema aplicatie}`, `main.tex`,
lines 658–725) of Andrei Stan, *"Localization of critical points in annular conical sets via the
method of Nehari manifold"* (`arXiv:2503.12371v1`), for the Dirichlet boundary value problem
$$-u''(t) = g(t) f(u(t)) \quad \text{on } [0, 1], \qquad u(0) = u(1) = 0.$$

1. **Conditions `(h2)`, `(h3)`, and `(h4)` (`main.tex`, lines 658–690)**:
   - `bddBelow_dirichletEnergy_annularNehariManifold`: `(h2)` boundedness below of $E$ on
     $\mathcal{N}$;
   - `exists_secondDerivForm_unit_bound_dirichletEnergy`: `(h3)` uniform upper bound on
     $|E''(u)(w_1, w_2)|$ for $u \in \mathcal{N}$ and $|w_1|_{H_0^1} = |w_2|_{H_0^1} = 1$;
   - `exists_secondDerivForm_diag_lower_bound_dirichletEnergy`: `(h4)` uniform positive lower
     bound $|E''(u)(u, u)| \ge C_2 > 0$ for $u \in \mathcal{N}$ under `(H1)` and
     `(H2) ∨ (H3) ∨ (H4)`.
2. **Main BVP localization theorem (`exists_solution_dirichletBVP`, `\ref{teorema aplicatie}`)**:
   Existence of a weak solution $u^* \in K$ with $r < |u^*|_{H_0^1} < R$ minimizing $E$ on
   $\mathcal{N}$.
3. **Power nonlinearity example and multiplicity remarks (`main.tex`, lines 704–725)**:
   - Power nonlinearity $f(t) = a t^p$ ($a > 0$, $p > 1$) with $g \equiv 1$ under
     `\eqref{cond exemplu}` (`powerNonlinearity`, `power_satisfiesDirichletH1_H2`,
     `exists_solution_power_dirichletBVP`, `exists_concrete_power_dirichletBVP`);
   - Remark `(i)`: impossibility of two disjoint shells $(r_1, R_1), (r_2, R_2)$ simultaneously
     satisfying `(H1)` when `(H2)` holds on $[0, R_2]$
     (`not_satisfiesDirichletH1_pair_of_satisfiesDirichletH2`);
   - Remark `(ii)`: multiplicity of solutions across $m$ disjoint shells $(r_i, R_i)$
     (`exists_multiplicity_dirichletBVP`).

## Main declarations

- `Papers.«arxiv-2503.12371».bddBelow_dirichletEnergy_annularNehariManifold`,
  `Papers.«arxiv-2503.12371».exists_secondDerivForm_unit_bound_dirichletEnergy`,
  `Papers.«arxiv-2503.12371».exists_secondDerivForm_diag_lower_bound_dirichletEnergy`.
- `Papers.«arxiv-2503.12371».exists_solution_dirichletBVP`.
- `Papers.«arxiv-2503.12371».powerNonlinearity`,
  `Papers.«arxiv-2503.12371».isDirichletProblemData_powerNonlinearity`,
  `Papers.«arxiv-2503.12371».power_satisfiesDirichletH1_H2`,
  `Papers.«arxiv-2503.12371».exists_solution_power_dirichletBVP`,
  `Papers.«arxiv-2503.12371».exists_concrete_power_dirichletBVP`,
  `Papers.«arxiv-2503.12371».not_satisfiesDirichletH1_pair_of_satisfiesDirichletH2`,
  `Papers.«arxiv-2503.12371».exists_multiplicity_dirichletBVP`.

## Source correspondence

Read against `main.tex` (`arXiv:2503.12371v1`, Section 3):
- Lines 658–690 (`(h2)`–`(h4)` verification):
  `bddBelow_dirichletEnergy_annularNehariManifold`,
  `exists_secondDerivForm_unit_bound_dirichletEnergy`,
  `exists_secondDerivForm_diag_lower_bound_dirichletEnergy`.
- Lines 693–701 (`Theorem \ref{teorema aplicatie}`): `exists_solution_dirichletBVP`.
- Lines 704–725 (Remarks `(i)` and `(ii)`): `powerNonlinearity`, `power_satisfiesDirichletH1_H2`,
  `exists_solution_power_dirichletBVP`, `not_satisfiesDirichletH1_pair_of_satisfiesDirichletH2`,
  `exists_multiplicity_dirichletBVP`.

-/

public section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2503_12371

/-! ### Verification of Nehari conditions `(h2)`, `(h3)`, and `(h4)` -/

section NehariBounds

noncomputable section

private lemma norm_le_of_mem_annularNehariManifold {E : DirH01 → ℝ} {K : Set DirH01} {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) {u : DirH01} (hu : u ∈ annularNehariManifold E K r R) :
    ‖u‖ ≤ R := by
  obtain ⟨v, hv, rfl⟩ := hu
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv.2
  rw [nehariScale_def]
  split_ifs with hex
  · obtain ⟨hs_mem, _, _⟩ := hex.2.choose_spec
    have hs_nn : 0 ≤ hex.2.choose := (div_nonneg hr.le hv_pos.le).trans hs_mem.1.le
    rw [norm_smul, Real.norm_of_nonneg hs_nn]
    exact (mul_le_mul_of_nonneg_right hs_mem.2.le hv_pos.le).trans
      (div_mul_cancel₀ R hv_pos.ne').le
  · simp only [zero_smul, norm_zero]
    exact (hr.trans hrR).le

/-- Condition `(h2)` (`BddBelow ((dirichletEnergy f g) '' annularNehariManifold ...)`)
(`main.tex`, line 548). -/
theorem bddBelow_dirichletEnergy_annularNehariManifold {f g : ℝ → ℝ}
    (h : IsDirichletProblemData f g) {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    BddBelow ((dirichletEnergy f g) ''
      annularNehariManifold (dirichletEnergy f g) dirichletCone r R) := by
  have hR_pos : 0 < R := hr.trans hrR
  have hF_diff : Differentiable ℝ (dirichletPrimitive f) :=
    fun ξ ↦ (hasDerivAt_dirichletPrimitive h.continuous_f ξ).differentiableAt
  obtain ⟨CF, hCF⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
    hF_diff.continuous.continuousOn
  set M₀ : ℝ := max |CF| 0
  have hM₀_nn : 0 ≤ M₀ := le_max_right _ _
  refine ⟨-(M₀ * ∫ t in Ioo (0 : ℝ) 1, g t), ?_⟩
  rintro _ ⟨u, hu_mem, rfl⟩
  have hu_le_R : ‖u‖ ≤ R := norm_le_of_mem_annularNehariManifold hr hrR hu_mem
  have hint_le : ∫ t in Ioo (0 : ℝ) 1,
      dirichletPrimitive f (u.val (projIcc 0 1 zero_le_one t)) * g t ≤
      M₀ * ∫ t in Ioo (0 : ℝ) 1, g t := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_mono_on
      (by
        have hF_cont : Continuous (fun t : ℝ ↦
            dirichletPrimitive f (u.val (projIcc 0 1 zero_le_one t))) :=
          hF_diff.continuous.comp (u.val.continuous.comp continuous_projIcc)
        obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
          hF_cont.continuousOn
        refine h.integrableOn_g.bdd_mul (c := max |C| 0) hF_cont.aestronglyMeasurable.restrict ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        rw [Real.norm_eq_abs]
        exact ((hC t (Ioo_subset_Icc_self ht)).trans (le_abs_self C)).trans (le_max_left _ _))
      (h.integrableOn_g.const_mul M₀) measurableSet_Ioo fun t ht ↦ ?_
    have hg_nn := h.nonneg_g (Ioo_subset_Icc_self ht)
    have hval_mem : u.val (projIcc 0 1 zero_le_one t) ∈ Icc (-R) R := by
      have hb : |u.val (projIcc 0 1 zero_le_one t)| ≤ R :=
        (DirH01.abs_val_le u _).trans hu_le_R
      exact ⟨by linarith [neg_le_abs (u.val (projIcc 0 1 zero_le_one t))],
        by linarith [le_abs_self (u.val (projIcc 0 1 zero_le_one t))]⟩
    have hF_le : dirichletPrimitive f (u.val (projIcc 0 1 zero_le_one t)) ≤ M₀ :=
      ((le_abs_self _).trans ((hCF _ hval_mem).trans (le_abs_self CF))).trans (le_max_left _ _)
    exact mul_le_mul_of_nonneg_right hF_le hg_nn
  rw [dirichletEnergy_def]
  have hnorm_nn : 0 ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2 := by positivity
  linarith

/-- Condition `(h3)` (`∃ C₁ > 0, ∀ u ∈ 𝒩, ∀ w₁ w₂, ‖w₁‖ = 1 → ‖w₂‖ = 1 → |E''(u)(w₁, w₂)| ≤ C₁`)
(`main.tex`, line 548). -/
theorem exists_secondDerivForm_unit_bound_dirichletEnergy {f g : ℝ → ℝ}
    (h : IsDirichletProblemData f g) {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    ∃ C₁ > (0 : ℝ),
      ∀ u ∈ annularNehariManifold (dirichletEnergy f g) dirichletCone r R,
      ∀ w₁ w₂ : DirH01, ‖w₁‖ = 1 → ‖w₂‖ = 1 →
        |secondDerivForm (dirichletEnergy f g) u w₁ w₂| ≤ C₁ := by
  have hR_pos : 0 < R := hr.trans hrR
  obtain ⟨Cf', hCf'⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
    h.continuous_deriv_f.continuousOn
  set M₁ : ℝ := max |Cf'| 0
  have hM₁_nn : 0 ≤ M₁ := le_max_right _ _
  set Ig : ℝ := ∫ t in Ioo (0 : ℝ) 1, g t
  have hIg_nn : 0 ≤ Ig := setIntegral_nonneg measurableSet_Ioo fun t ht ↦
    h.nonneg_g (Ioo_subset_Icc_self ht)
  refine ⟨1 + M₁ * Ig, by positivity, fun u hu_mem w₁ w₂ hw₁ hw₂ ↦ ?_⟩
  have hu_le_R : ‖u‖ ≤ R := norm_le_of_mem_annularNehariManifold hr hrR hu_mem
  rw [secondDerivForm_dirichletEnergy h u w₁ w₂]
  have hint_le : |∫ t in Ioo (0 : ℝ) 1,
      deriv f (u.val (projIcc 0 1 zero_le_one t)) * g t *
        w₁.val (projIcc 0 1 zero_le_one t) * w₂.val (projIcc 0 1 zero_le_one t)| ≤
      M₁ * Ig := by
    calc
      |∫ t in Ioo (0 : ℝ) 1,
          deriv f (u.val (projIcc 0 1 zero_le_one t)) * g t *
            w₁.val (projIcc 0 1 zero_le_one t) * w₂.val (projIcc 0 1 zero_le_one t)| ≤
        ∫ t in Ioo (0 : ℝ) 1,
          |deriv f (u.val (projIcc 0 1 zero_le_one t)) * g t *
            w₁.val (projIcc 0 1 zero_le_one t) * w₂.val (projIcc 0 1 zero_le_one t)| :=
        abs_integral_le_integral_abs
      _ ≤ ∫ t in Ioo (0 : ℝ) 1, (M₁ * g t) := by
        refine setIntegral_mono_on
          (by
            have hc : Continuous (fun t : ℝ ↦
                deriv f (u.val (projIcc 0 1 zero_le_one t)) *
                  w₁.val (projIcc 0 1 zero_le_one t) * w₂.val (projIcc 0 1 zero_le_one t)) :=
              ((h.continuous_deriv_f.comp (u.val.continuous.comp continuous_projIcc)).mul
                (w₁.val.continuous.comp continuous_projIcc)).mul
                (w₂.val.continuous.comp continuous_projIcc)
            obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
              hc.continuousOn
            have hrew : (fun t : ℝ ↦
                |deriv f (u.val (projIcc 0 1 zero_le_one t)) * g t *
                  w₁.val (projIcc 0 1 zero_le_one t) * w₂.val (projIcc 0 1 zero_le_one t)|) =
                fun t : ℝ ↦
                  |deriv f (u.val (projIcc 0 1 zero_le_one t)) *
                    w₁.val (projIcc 0 1 zero_le_one t) * w₂.val (projIcc 0 1 zero_le_one t)| *
                    |g t| := by
              ext t
              simp only [abs_mul]
              ring
            rw [hrew]
            refine h.integrableOn_g.norm.bdd_mul (c := max |C| 0)
              hc.norm.aestronglyMeasurable.restrict ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
            rw [Real.norm_eq_abs, abs_abs]
            exact ((hC t (Ioo_subset_Icc_self ht)).trans (le_abs_self C)).trans (le_max_left _ _))
          (h.integrableOn_g.const_mul M₁) measurableSet_Ioo fun t ht ↦ ?_
        have hg_nn := h.nonneg_g (Ioo_subset_Icc_self ht)
        have hval_mem : u.val (projIcc 0 1 zero_le_one t) ∈ Icc (-R) R := by
          have hb : |u.val (projIcc 0 1 zero_le_one t)| ≤ R :=
            (DirH01.abs_val_le u _).trans hu_le_R
          exact ⟨by linarith [neg_le_abs (u.val (projIcc 0 1 zero_le_one t))],
            by linarith [le_abs_self (u.val (projIcc 0 1 zero_le_one t))]⟩
        have hd_le : |deriv f (u.val (projIcc 0 1 zero_le_one t))| ≤ M₁ :=
          ((hCf' _ hval_mem).trans (le_abs_self Cf')).trans (le_max_left _ _)
        have hw1_le : |w₁.val (projIcc 0 1 zero_le_one t)| ≤ 1 := by
          simpa [hw₁] using DirH01.abs_val_le w₁ (projIcc 0 1 zero_le_one t)
        have hw2_le : |w₂.val (projIcc 0 1 zero_le_one t)| ≤ 1 := by
          simpa [hw₂] using DirH01.abs_val_le w₂ (projIcc 0 1 zero_le_one t)
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hg_nn]
        have h1 : |deriv f (u.val (projIcc 0 1 zero_le_one t))| * g t ≤ M₁ * g t :=
          mul_le_mul_of_nonneg_right hd_le hg_nn
        have h2 : |deriv f (u.val (projIcc 0 1 zero_le_one t))| * g t *
            |w₁.val (projIcc 0 1 zero_le_one t)| ≤ M₁ * g t := by
          simpa using mul_le_mul h1 hw1_le (abs_nonneg _) (mul_nonneg hM₁_nn hg_nn)
        simpa using mul_le_mul h2 hw2_le (abs_nonneg _) (mul_nonneg hM₁_nn hg_nn)
      _ = M₁ * Ig := by rw [MeasureTheory.integral_const_mul]
  have htri := abs_sub_le ⟪w₁, w₂⟫_ℝ 0
    (∫ t in Ioo (0 : ℝ) 1,
      deriv f (u.val (projIcc 0 1 zero_le_one t)) * g t *
        w₁.val (projIcc 0 1 zero_le_one t) * w₂.val (projIcc 0 1 zero_le_one t))
  rw [sub_zero, zero_sub, abs_neg] at htri
  have hcs : |⟪w₁, w₂⟫_ℝ| ≤ 1 := by
    calc
      |⟪w₁, w₂⟫_ℝ| ≤ ‖w₁‖ * ‖w₂‖ := abs_real_inner_le_norm w₁ w₂
      _ = 1 := by rw [hw₁, hw₂]; ring
  linarith

/-- Condition `(h4)` (`∃ C₂ > 0, ∀ u ∈ 𝒩, C₂ ≤ |E''(u)(u, u)|`) under `(H1)` and
`(H2) ∨ (H3) ∨ (H4)` (`main.tex`, lines 658–690). -/
theorem exists_secondDerivForm_diag_lower_bound_dirichletEnergy {f g : ℝ → ℝ}
    (h : IsDirichletProblemData f g) {r R β : ℝ} (hr : 0 < r) (hrR : r < R)
    (hβ : β ∈ Ioo (0 : ℝ) (1 / 4)) (hH1 : SatisfiesDirichletH1 f g r R β)
    (hH234 : SatisfiesDirichletH2 f R ∨ SatisfiesDirichletH3 f g r R β ∨
      SatisfiesDirichletH4 f g r R β) :
    ∃ C₂ > (0 : ℝ),
      ∀ u ∈ annularNehariManifold (dirichletEnergy f g) dirichletCone r R,
        C₂ ≤ |secondDerivForm (dirichletEnergy f g) u u u| := by
  have hh1 := hasAnnularFiberSignChange_dirichletEnergy h hr hrR hβ hH1 hH234
  rw [annularNehariManifold_eq_shell isNondegenerateCone_dirichletCone.isAlgebraicCone hr
    (differentiable_fderiv_dirichletEnergy h).continuous hh1]
  have hφ_pos : 0 < harnackWeight β := harnackWeight_pos_of_mem_Ioo hβ
  have hφ_lt_one : harnackWeight β < 1 := harnackWeight_lt_one_of_mem_Ioo hβ
  have hC_pos : 0 < dirichletWeightIntMid g β := hH1.2.1
  have hrφ_le_R : r * harnackWeight β ≤ R :=
    (mul_le_of_le_one_right hr.le hφ_lt_one.le).trans hrR.le
  have hdiag_formula : ∀ u ∈ annularNehariShell (dirichletEnergy f g) dirichletCone r R,
      secondDerivForm (dirichletEnergy f g) u u u =
        ∫ t in Ioo (0 : ℝ) 1,
          (f (u.val (projIcc 0 1 zero_le_one t)) -
            deriv f (u.val (projIcc 0 1 zero_le_one t)) * u.val (projIcc 0 1 zero_le_one t)) *
            g t * u.val (projIcc 0 1 zero_le_one t) := by
    intro u hu_mem
    have hgrad_orth : ⟪gradient (dirichletEnergy f g) u, u⟫_ℝ = 0 := hu_mem.2
    rw [gradient_dirichletEnergy h u, inner_sub_left, real_inner_self_eq_norm_sq,
      inner_dirichletOp_eq_integral h u u, sub_eq_zero] at hgrad_orth
    rw [secondDerivForm_dirichletEnergy h u u u, real_inner_self_eq_norm_sq, hgrad_orth]
    have hint1 : IntegrableOn (fun t : ℝ ↦
        g t * f (u.val (projIcc 0 1 zero_le_one t)) * u.val (projIcc 0 1 zero_le_one t))
        (Ioo (0 : ℝ) 1) := by
      have h1 := integrableOn_rhs_unit_mul_val h u 1
      refine h1.congr (Filter.Eventually.of_forall fun t ↦ ?_)
      simp only [one_mul]; ring
    have hint2 : IntegrableOn (fun t : ℝ ↦
        deriv f (u.val (projIcc 0 1 zero_le_one t)) * g t *
          u.val (projIcc 0 1 zero_le_one t) * u.val (projIcc 0 1 zero_le_one t))
        (Ioo (0 : ℝ) 1) := by
      have h2 := integrableOn_deriv_rhs_unit_mul_val_sq h u 1
      refine h2.congr (Filter.Eventually.of_forall fun t ↦ ?_)
      simp only [one_mul]; ring
    rw [← MeasureTheory.integral_sub hint1 hint2]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards with t _
    ring
  have h_u_bounds : ∀ u ∈ annularNehariShell (dirichletEnergy f g) dirichletCone r R,
      u ∈ dirichletCone ∧ r ≤ ‖u‖ ∧ ‖u‖ ≤ R ∧
      (∀ t : ℝ, 0 ≤ u.val (projIcc 0 1 zero_le_one t)) ∧
      (∀ t : ℝ, u.val (projIcc 0 1 zero_le_one t) ≤ R) ∧
      (∀ t ∈ Icc β (1 / 2), r * harnackWeight β ≤ u.val (projIcc 0 1 zero_le_one t)) := by
    intro u hu_mem
    obtain ⟨⟨huK, _⟩, hr_le, hR_le⟩ := mem_annularCone_iff.mp hu_mem.1
    refine ⟨huK, hr_le, hR_le, fun t ↦ val_nonneg_of_mem_dirichletCone huK _, fun t ↦ ?_,
      fun t ht ↦ ?_⟩
    · have hb : |u.val (projIcc 0 1 zero_le_one t)| ≤ R := (DirH01.abs_val_le u _).trans hR_le
      exact (le_abs_self _).trans hb
    · have hβ_half : β ∈ Icc (0 : ℝ) (1 / 2) := ⟨hβ.1.le, by linarith [hβ.2]⟩
      have ht_half : t ∈ Icc (0 : ℝ) (1 / 2) := ⟨hβ.1.le.trans ht.1, ht.2⟩
      have hharnack : harnackWeight β * ‖u‖ ≤ u.val (projIcc 0 1 zero_le_one β) :=
        (huK.2 β hβ_half).2
      have hmono : u.val (projIcc 0 1 zero_le_one β) ≤ u.val (projIcc 0 1 zero_le_one t) :=
        huK.1 hβ_half ht_half ht.1
      calc
        r * harnackWeight β = harnackWeight β * r := by ring
        _ ≤ harnackWeight β * ‖u‖ := mul_le_mul_of_nonneg_left hr_le hφ_pos.le
        _ ≤ u.val (projIcc 0 1 zero_le_one t) := hharnack.trans hmono
  rcases hH234 with ⟨θ, hθ_cont, hθ_pos, hθ_le⟩ | ⟨μ, hμ, lam, hlam, hAR, hB_lt⟩ |
      ⟨hg_zero, _, _, ⟨θTilde, hθT_cont, hθT_pos, hθT_le⟩⟩
  · -- Case (H2)
    obtain ⟨ξ₀, hξ₀_mem, hξ₀_min⟩ :=
      (isCompact_Icc (a := r * harnackWeight β) (b := R)).exists_isMinOn
        ⟨r * harnackWeight β, le_rfl, hrφ_le_R⟩
        (hθ_cont.mono (Icc_subset_Icc_left (mul_nonneg hr.le hφ_pos.le)))
    have hm_pos : 0 < θ ξ₀ := hθ_pos ξ₀ ⟨(mul_pos hr hφ_pos).trans_le hξ₀_mem.1, hξ₀_mem.2⟩
    set C₂ : ℝ := 2 * dirichletWeightIntMid g β * r * harnackWeight β * θ ξ₀
    refine ⟨C₂, by positivity, fun u hu_mem ↦ ?_⟩
    obtain ⟨huK, _, _, hu_nn, hu_le_R, hu_ge_mid⟩ := h_u_bounds u hu_mem
    let ψ : ℝ → ℝ := fun t ↦
      (f (u.val (projIcc 0 1 zero_le_one t)) -
        deriv f (u.val (projIcc 0 1 zero_le_one t)) * u.val (projIcc 0 1 zero_le_one t)) *
        g t * u.val (projIcc 0 1 zero_le_one t)
    have hψ_int : IntegrableOn ψ (Ioo (0 : ℝ) 1) := by
      have h1 := integrableOn_rhs_unit_mul_val h u 1
      have h2 := integrableOn_deriv_rhs_unit_mul_val_sq h u 1
      refine (h1.sub h2).congr (Filter.Eventually.of_forall fun t ↦ ?_)
      simp only [Pi.sub_apply]; dsimp only [ψ]; simp only [one_mul]; ring
    have hψ_sym : ∀ t ∈ Icc (0 : ℝ) (1 / 2), ψ t = ψ (1 - t) := by
      intro t ht; dsimp only [ψ]; rw [h.symm_g ht, (huK.2 t ht).1]
    have hhalf := integral_Ioo_zero_one_eq_two_mul_half hψ_int hψ_sym
    have hsplit := integral_Ioo_zero_half_eq_add
      (hψ_int.mono_set (Ioo_subset_Ioo le_rfl (by norm_num))) hβ.1 (by linarith [hβ.2])
    have hleft_np : ∫ t in Ioo (0 : ℝ) β, ψ t ≤ 0 := by
      refine setIntegral_nonpos measurableSet_Ioo fun t ht ↦ ?_
      have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le.trans (by linarith [hβ.2])⟩
      have humem : u.val (projIcc 0 1 zero_le_one t) ∈ Icc 0 R := ⟨hu_nn t, hu_le_R t⟩
      have hθ_nn : 0 ≤ θ (u.val (projIcc 0 1 zero_le_one t)) := by
        rcases eq_or_lt_of_le humem.1 with h0 | hpos
        · have hR_pos : 0 < R := hr.trans hrR
          have hlim : ContinuousWithinAt θ (Ioi 0) 0 :=
            ((hθ_cont 0 ⟨le_rfl, hR_pos.le⟩).mono Ioc_subset_Icc_self).mono_left
              (nhdsWithin_le_of_mem (Ioc_mem_nhdsGT hR_pos))
          have hge := ge_of_tendsto hlim
            (Filter.eventually_of_mem (Ioc_mem_nhdsGT hR_pos) fun x hx ↦ (hθ_pos x hx).le)
          rw [← h0]; exact hge
        · exact (hθ_pos _ ⟨hpos, humem.2⟩).le
      have hdiff_np : f (u.val (projIcc 0 1 zero_le_one t)) -
          deriv f (u.val (projIcc 0 1 zero_le_one t)) * u.val (projIcc 0 1 zero_le_one t) ≤ 0 := by
        linarith [hθ_le _ humem]
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hdiff_np (h.nonneg_g ht01)) (hu_nn t)
    have hmid_ub : ∫ t in Ioo β (1 / 2), ψ t ≤
        (-θ ξ₀ * (r * harnackWeight β)) * dirichletWeightIntMid g β := by
      rw [dirichletWeightIntMid_def, ← MeasureTheory.integral_const_mul]
      refine setIntegral_mono_on (hψ_int.mono_set (Ioo_subset_Ioo hβ.1.le (by norm_num)))
        ((h.integrableOn_g.mono_set (Ioo_subset_Ioo hβ.1.le (by norm_num))).const_mul _)
        measurableSet_Ioo fun t ht ↦ ?_
      have ht_half : t ∈ Icc β (1 / 2) := Ioo_subset_Icc_self ht
      have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨hβ.1.le.trans ht.1.le, ht.2.le.trans (by norm_num)⟩
      have huge := hu_ge_mid t ht_half
      have humem : u.val (projIcc 0 1 zero_le_one t) ∈ Icc (r * harnackWeight β) R :=
        ⟨huge, hu_le_R t⟩
      have hu0R : u.val (projIcc 0 1 zero_le_one t) ∈ Icc 0 R := ⟨hu_nn t, hu_le_R t⟩
      have hθ_ge : θ ξ₀ ≤ θ (u.val (projIcc 0 1 zero_le_one t)) := hξ₀_min humem
      have hdiff_le : f (u.val (projIcc 0 1 zero_le_one t)) -
          deriv f (u.val (projIcc 0 1 zero_le_one t)) *
            u.val (projIcc 0 1 zero_le_one t) ≤ -θ ξ₀ := by
        linarith [hθ_le _ hu0R]
      have h1 : (f (u.val (projIcc 0 1 zero_le_one t)) -
          deriv f (u.val (projIcc 0 1 zero_le_one t)) *
            u.val (projIcc 0 1 zero_le_one t)) *
          u.val (projIcc 0 1 zero_le_one t) ≤ (-θ ξ₀) * (r * harnackWeight β) := by
        calc
          (f (u.val (projIcc 0 1 zero_le_one t)) -
              deriv f (u.val (projIcc 0 1 zero_le_one t)) *
                u.val (projIcc 0 1 zero_le_one t)) *
              u.val (projIcc 0 1 zero_le_one t) ≤
            (-θ ξ₀) * u.val (projIcc 0 1 zero_le_one t) :=
            mul_le_mul_of_nonneg_right hdiff_le (hu_nn t)
          _ ≤ (-θ ξ₀) * (r * harnackWeight β) :=
            mul_le_mul_of_nonpos_left huge (by linarith [hm_pos])
      have hg_mul := mul_le_mul_of_nonneg_right h1 (h.nonneg_g ht01)
      dsimp only [ψ]
      linarith [show (-θ ξ₀ * (r * harnackWeight β)) * g t =
          (-θ ξ₀) * (r * harnackWeight β) * g t by ring,
        show (f (u.val (projIcc 0 1 zero_le_one t)) -
          deriv f (u.val (projIcc 0 1 zero_le_one t)) *
            u.val (projIcc 0 1 zero_le_one t)) * g t *
          u.val (projIcc 0 1 zero_le_one t) =
          (f (u.val (projIcc 0 1 zero_le_one t)) -
            deriv f (u.val (projIcc 0 1 zero_le_one t)) *
              u.val (projIcc 0 1 zero_le_one t)) *
            u.val (projIcc 0 1 zero_le_one t) * g t by ring]
    have hsec_le : secondDerivForm (dirichletEnergy f g) u u u ≤ -C₂ := by
      rw [hdiag_formula u hu_mem]
      change ∫ t in Ioo (0 : ℝ) 1, ψ t ≤ -C₂
      rw [hhalf, hsplit]
      dsimp only [C₂]
      linarith
    exact le_trans (by linarith) (neg_le_abs _)
  · -- Case (H3)
    set C₂ : ℝ := 2 * r * harnackWeight β *
      (lam * dirichletWeightIntMid g β * (1 - 1 / μ) * (r * harnackWeight β) -
        dirichletWeightIntLeft g β * f (r * harnackWeight β))
    have hB_pos : 0 < lam * dirichletWeightIntMid g β * (1 - 1 / μ) * (r * harnackWeight β) -
        dirichletWeightIntLeft g β * f (r * harnackWeight β) := sub_pos.mpr hB_lt
    have hC₂_pos : 0 < C₂ := by dsimp only [C₂]; positivity
    refine ⟨C₂, hC₂_pos, fun u hu_mem ↦ ?_⟩
    obtain ⟨huK, _, _, hu_nn, hu_le_R, hu_ge_mid⟩ := h_u_bounds u hu_mem
    let ψ : ℝ → ℝ := fun t ↦
      (f (u.val (projIcc 0 1 zero_le_one t)) -
        deriv f (u.val (projIcc 0 1 zero_le_one t)) * u.val (projIcc 0 1 zero_le_one t)) *
        g t * u.val (projIcc 0 1 zero_le_one t)
    have hψ_int : IntegrableOn ψ (Ioo (0 : ℝ) 1) := by
      have h1 := integrableOn_rhs_unit_mul_val h u 1
      have h2 := integrableOn_deriv_rhs_unit_mul_val_sq h u 1
      refine (h1.sub h2).congr (Filter.Eventually.of_forall fun t ↦ ?_)
      simp only [Pi.sub_apply]; dsimp only [ψ]; simp only [one_mul]; ring
    have hψ_sym : ∀ t ∈ Icc (0 : ℝ) (1 / 2), ψ t = ψ (1 - t) := by
      intro t ht; dsimp only [ψ]; rw [h.symm_g ht, (huK.2 t ht).1]
    have hhalf := integral_Ioo_zero_one_eq_two_mul_half hψ_int hψ_sym
    have hsplit := integral_Ioo_zero_half_eq_add
      (hψ_int.mono_set (Ioo_subset_Ioo le_rfl (by norm_num))) hβ.1 (by linarith [hβ.2])
    have hderiv_nn : ∀ x : ℝ, 0 ≤ x → 0 ≤ deriv f x := by
      intro x hx
      have hlim : Tendsto (fun t : ℝ ↦ t⁻¹ • (f (x + t) - f x)) (𝓝[>] 0) (𝓝 (deriv f x)) :=
        (h.differentiable_f x).hasDerivAt.tendsto_slope_zero.mono_left
          (nhdsWithin_mono 0 fun _ (ht : 0 < _) ↦ ne_of_gt ht)
      refine ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ ?_)
      rw [smul_eq_mul, inv_mul_eq_div]
      have hxt : x + t ∈ Ici (0 : ℝ) := by change (0 : ℝ) ≤ x + t; linarith
      exact div_nonneg (sub_nonneg.mpr (h.monotoneOn_f hx hxt (by linarith))) ht.le
    have hleft_ub : ∫ t in Ioo (0 : ℝ) β, ψ t ≤
        dirichletWeightIntLeft g β * f (r * harnackWeight β) * (r * harnackWeight β) := by
      rw [dirichletWeightIntLeft_def, mul_assoc, ← MeasureTheory.integral_mul_const]
      refine setIntegral_mono_on (hψ_int.mono_set (Ioo_subset_Ioo le_rfl (by linarith [hβ.2])))
        ((h.integrableOn_g.mono_set (Ioo_subset_Ioo le_rfl (by linarith [hβ.2]))).mul_const _)
        measurableSet_Ioo fun t ht ↦ ?_
      have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le.trans (by linarith [hβ.2])⟩
      have hg_nn := h.nonneg_g ht01
      rcases le_total (u.val (projIcc 0 1 zero_le_one t)) (r * harnackWeight β) with hle_r | hge_r
      · have hd_nn := hderiv_nn _ (hu_nn t)
        have hf_le : f (u.val (projIcc 0 1 zero_le_one t)) ≤ f (r * harnackWeight β) :=
          h.monotoneOn_f (hu_nn t) (mul_nonneg hr.le hφ_pos.le) hle_r
        have h1 : f (u.val (projIcc 0 1 zero_le_one t)) -
            deriv f (u.val (projIcc 0 1 zero_le_one t)) * u.val (projIcc 0 1 zero_le_one t) ≤
            f (r * harnackWeight β) := by nlinarith [hu_nn t]
        have h2 : (f (u.val (projIcc 0 1 zero_le_one t)) -
            deriv f (u.val (projIcc 0 1 zero_le_one t)) * u.val (projIcc 0 1 zero_le_one t)) *
            u.val (projIcc 0 1 zero_le_one t) ≤
            f (r * harnackWeight β) * (r * harnackWeight β) := by
          calc
            (f (u.val (projIcc 0 1 zero_le_one t)) -
                deriv f (u.val (projIcc 0 1 zero_le_one t)) * u.val (projIcc 0 1 zero_le_one t)) *
                u.val (projIcc 0 1 zero_le_one t) ≤
              f (r * harnackWeight β) * u.val (projIcc 0 1 zero_le_one t) :=
              mul_le_mul_of_nonneg_right h1 (hu_nn t)
            _ ≤ f (r * harnackWeight β) * (r * harnackWeight β) :=
              mul_le_mul_of_nonneg_left hle_r (h.nonneg_f (mul_nonneg hr.le hφ_pos.le))
        have hg_mul := mul_le_mul_of_nonneg_right h2 hg_nn
        dsimp only [ψ]
        linarith [show f (r * harnackWeight β) * (r * harnackWeight β) * g t =
            (f (r * harnackWeight β) * (r * harnackWeight β)) * g t by ring,
          show (f (u.val (projIcc 0 1 zero_le_one t)) -
            deriv f (u.val (projIcc 0 1 zero_le_one t)) * u.val (projIcc 0 1 zero_le_one t)) *
            g t * u.val (projIcc 0 1 zero_le_one t) =
            (f (u.val (projIcc 0 1 zero_le_one t)) -
              deriv f (u.val (projIcc 0 1 zero_le_one t)) * u.val (projIcc 0 1 zero_le_one t)) *
              u.val (projIcc 0 1 zero_le_one t) * g t by ring]
      · obtain ⟨hAR1, _⟩ := hAR _ ⟨hge_r, hu_le_R t⟩
        have hf_nn : 0 ≤ f (u.val (projIcc 0 1 zero_le_one t)) := h.nonneg_f (hu_nn t)
        have hdiff_np : f (u.val (projIcc 0 1 zero_le_one t)) -
            deriv f (u.val (projIcc 0 1 zero_le_one t)) *
              u.val (projIcc 0 1 zero_le_one t) ≤ 0 := by
          nlinarith
        have hψ_np : ψ t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg hdiff_np hg_nn) (hu_nn t)
        have hrhs_nn : 0 ≤ (f (r * harnackWeight β) * (r * harnackWeight β)) * g t :=
          mul_nonneg (mul_nonneg (h.nonneg_f (mul_nonneg hr.le hφ_pos.le))
            (mul_nonneg hr.le hφ_pos.le)) hg_nn
        linarith
    have h1_sub_inv_pos : 0 < 1 - 1 / μ := sub_pos.mpr ((div_lt_one (zero_lt_one.trans hμ)).mpr hμ)
    have hmid_ub : ∫ t in Ioo β (1 / 2), ψ t ≤
        -(lam * dirichletWeightIntMid g β * (1 - 1 / μ) * (r * harnackWeight β) ^ 2) := by
      have hub : ∫ t in Ioo β (1 / 2), ψ t ≤
          ∫ t in Ioo β (1 / 2),
            (-(lam * (1 - 1 / μ) * (r * harnackWeight β) ^ 2)) * g t := by
        refine setIntegral_mono_on (hψ_int.mono_set (Ioo_subset_Ioo hβ.1.le (by norm_num)))
          ((h.integrableOn_g.mono_set (Ioo_subset_Ioo hβ.1.le (by norm_num))).const_mul _)
          measurableSet_Ioo fun t ht ↦ ?_
        have ht_half : t ∈ Icc β (1 / 2) := Ioo_subset_Icc_self ht
        have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨hβ.1.le.trans ht.1.le, ht.2.le.trans (by norm_num)⟩
        have huge := hu_ge_mid t ht_half
        obtain ⟨hAR1, hAR2⟩ := hAR _ ⟨huge, hu_le_R t⟩
        have h1 : f (u.val (projIcc 0 1 zero_le_one t)) -
            deriv f (u.val (projIcc 0 1 zero_le_one t)) * u.val (projIcc 0 1 zero_le_one t) ≤
            -(1 - 1 / μ) * (deriv f (u.val (projIcc 0 1 zero_le_one t)) *
              u.val (projIcc 0 1 zero_le_one t)) := by
          have hdiv : f (u.val (projIcc 0 1 zero_le_one t)) ≤
              (1 / μ) * (deriv f (u.val (projIcc 0 1 zero_le_one t)) *
                u.val (projIcc 0 1 zero_le_one t)) := by
            rw [one_div, inv_mul_eq_div, le_div_iff₀' (zero_lt_one.trans hμ)]
            linarith
          linarith
        have hsq_ge : (r * harnackWeight β) ^ 2 ≤ (u.val (projIcc 0 1 zero_le_one t)) ^ 2 := by
          nlinarith [mul_nonneg hr.le hφ_pos.le]
        have h2 : (f (u.val (projIcc 0 1 zero_le_one t)) -
            deriv f (u.val (projIcc 0 1 zero_le_one t)) * u.val (projIcc 0 1 zero_le_one t)) *
            u.val (projIcc 0 1 zero_le_one t) ≤
            -(lam * (1 - 1 / μ) * (r * harnackWeight β) ^ 2) := by
          have hmul1 := mul_le_mul_of_nonneg_right h1 (hu_nn t)
          have hprod : lam * (r * harnackWeight β) ^ 2 ≤
              deriv f (u.val (projIcc 0 1 zero_le_one t)) *
                (u.val (projIcc 0 1 zero_le_one t)) ^ 2 := by
            nlinarith [sq_nonneg (r * harnackWeight β), hAR2, hlam]
          nlinarith [h1_sub_inv_pos]
        have hg_mul := mul_le_mul_of_nonneg_right h2 (h.nonneg_g ht01)
        dsimp only [ψ]
        linarith [show -(lam * (1 - 1 / μ) * (r * harnackWeight β) ^ 2) * g t =
            (-(lam * (1 - 1 / μ) * (r * harnackWeight β) ^ 2)) * g t by ring,
          show (f (u.val (projIcc 0 1 zero_le_one t)) -
            deriv f (u.val (projIcc 0 1 zero_le_one t)) * u.val (projIcc 0 1 zero_le_one t)) *
            g t * u.val (projIcc 0 1 zero_le_one t) =
            (f (u.val (projIcc 0 1 zero_le_one t)) -
              deriv f (u.val (projIcc 0 1 zero_le_one t)) * u.val (projIcc 0 1 zero_le_one t)) *
              u.val (projIcc 0 1 zero_le_one t) * g t by ring]
      calc
        ∫ t in Ioo β (1 / 2), ψ t ≤
            ∫ t in Ioo β (1 / 2), (-(lam * (1 - 1 / μ) * (r * harnackWeight β) ^ 2)) * g t := hub
        _ = (-(lam * (1 - 1 / μ) * (r * harnackWeight β) ^ 2)) * dirichletWeightIntMid g β := by
          rw [MeasureTheory.integral_const_mul, dirichletWeightIntMid_def]
        _ = -(lam * dirichletWeightIntMid g β * (1 - 1 / μ) * (r * harnackWeight β) ^ 2) := by ring
    have hsec_le : secondDerivForm (dirichletEnergy f g) u u u ≤ -C₂ := by
      rw [hdiag_formula u hu_mem]
      change ∫ t in Ioo (0 : ℝ) 1, ψ t ≤ -C₂
      rw [hhalf, hsplit]
      dsimp only [C₂]
      linarith [show 2 * (dirichletWeightIntLeft g β * f (r * harnackWeight β) *
          (r * harnackWeight β) +
          -(lam * dirichletWeightIntMid g β * (1 - 1 / μ) * (r * harnackWeight β) ^ 2)) =
        -(2 * r * harnackWeight β *
          (lam * dirichletWeightIntMid g β * (1 - 1 / μ) * (r * harnackWeight β) -
            dirichletWeightIntLeft g β * f (r * harnackWeight β))) by ring]
    exact le_trans (by linarith) (neg_le_abs _)
  · -- Case (H4)
    obtain ⟨ξ₀, hξ₀_mem, hξ₀_min⟩ :=
      (isCompact_Icc (a := r * harnackWeight β) (b := R)).exists_isMinOn
        ⟨r * harnackWeight β, le_rfl, hrφ_le_R⟩ hθT_cont
    have hm_pos : 0 < θTilde ξ₀ := hθT_pos ξ₀ hξ₀_mem
    set C₂ : ℝ := 2 * dirichletWeightIntMid g β * r * harnackWeight β * θTilde ξ₀
    refine ⟨C₂, by positivity, fun u hu_mem ↦ ?_⟩
    obtain ⟨huK, _, _, _, hu_le_R, hu_ge_mid⟩ := h_u_bounds u hu_mem
    let ψ : ℝ → ℝ := fun t ↦
      (f (u.val (projIcc 0 1 zero_le_one t)) -
        deriv f (u.val (projIcc 0 1 zero_le_one t)) * u.val (projIcc 0 1 zero_le_one t)) *
        g t * u.val (projIcc 0 1 zero_le_one t)
    have hψ_int : IntegrableOn ψ (Ioo (0 : ℝ) 1) := by
      have h1 := integrableOn_rhs_unit_mul_val h u 1
      have h2 := integrableOn_deriv_rhs_unit_mul_val_sq h u 1
      refine (h1.sub h2).congr (Filter.Eventually.of_forall fun t ↦ ?_)
      simp only [Pi.sub_apply]; dsimp only [ψ]; simp only [one_mul]; ring
    have hψ_sym : ∀ t ∈ Icc (0 : ℝ) (1 / 2), ψ t = ψ (1 - t) := by
      intro t ht; dsimp only [ψ]; rw [h.symm_g ht, (huK.2 t ht).1]
    have hhalf := integral_Ioo_zero_one_eq_two_mul_half hψ_int hψ_sym
    have hsplit := integral_Ioo_zero_half_eq_add
      (hψ_int.mono_set (Ioo_subset_Ioo le_rfl (by norm_num))) hβ.1 (by linarith [hβ.2])
    have hleft_zero : ∫ t in Ioo (0 : ℝ) β, ψ t = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
      dsimp only [ψ]; rw [hg_zero t (Ioo_subset_Icc_self ht)]; ring
    have hmid_ub : ∫ t in Ioo β (1 / 2), ψ t ≤
        (-θTilde ξ₀ * (r * harnackWeight β)) * dirichletWeightIntMid g β := by
      rw [dirichletWeightIntMid_def, ← MeasureTheory.integral_const_mul]
      refine setIntegral_mono_on (hψ_int.mono_set (Ioo_subset_Ioo hβ.1.le (by norm_num)))
        ((h.integrableOn_g.mono_set (Ioo_subset_Ioo hβ.1.le (by norm_num))).const_mul _)
        measurableSet_Ioo fun t ht ↦ ?_
      have ht_half : t ∈ Icc β (1 / 2) := Ioo_subset_Icc_self ht
      have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨hβ.1.le.trans ht.1.le, ht.2.le.trans (by norm_num)⟩
      have huge := hu_ge_mid t ht_half
      have humem : u.val (projIcc 0 1 zero_le_one t) ∈ Icc (r * harnackWeight β) R :=
        ⟨huge, hu_le_R t⟩
      have hθ_ge : θTilde ξ₀ ≤ θTilde (u.val (projIcc 0 1 zero_le_one t)) := hξ₀_min humem
      have hdiff_le : f (u.val (projIcc 0 1 zero_le_one t)) -
          deriv f (u.val (projIcc 0 1 zero_le_one t)) *
            u.val (projIcc 0 1 zero_le_one t) ≤ -θTilde ξ₀ := by
        linarith [hθT_le _ humem]
      have h1 : (f (u.val (projIcc 0 1 zero_le_one t)) -
          deriv f (u.val (projIcc 0 1 zero_le_one t)) *
            u.val (projIcc 0 1 zero_le_one t)) *
          u.val (projIcc 0 1 zero_le_one t) ≤ (-θTilde ξ₀) * (r * harnackWeight β) := by
        calc
          (f (u.val (projIcc 0 1 zero_le_one t)) -
              deriv f (u.val (projIcc 0 1 zero_le_one t)) *
                u.val (projIcc 0 1 zero_le_one t)) *
              u.val (projIcc 0 1 zero_le_one t) ≤
            (-θTilde ξ₀) * u.val (projIcc 0 1 zero_le_one t) :=
            mul_le_mul_of_nonneg_right hdiff_le (val_nonneg_of_mem_dirichletCone huK _)
          _ ≤ (-θTilde ξ₀) * (r * harnackWeight β) :=
            mul_le_mul_of_nonpos_left huge (by linarith [hm_pos])
      have hg_mul := mul_le_mul_of_nonneg_right h1 (h.nonneg_g ht01)
      dsimp only [ψ]
      linarith [show (-θTilde ξ₀ * (r * harnackWeight β)) * g t =
          (-θTilde ξ₀) * (r * harnackWeight β) * g t by ring,
        show (f (u.val (projIcc 0 1 zero_le_one t)) -
          deriv f (u.val (projIcc 0 1 zero_le_one t)) *
            u.val (projIcc 0 1 zero_le_one t)) * g t *
          u.val (projIcc 0 1 zero_le_one t) =
          (f (u.val (projIcc 0 1 zero_le_one t)) -
            deriv f (u.val (projIcc 0 1 zero_le_one t)) *
              u.val (projIcc 0 1 zero_le_one t)) *
            u.val (projIcc 0 1 zero_le_one t) * g t by ring]
    have hsec_le : secondDerivForm (dirichletEnergy f g) u u u ≤ -C₂ := by
      rw [hdiag_formula u hu_mem]
      change ∫ t in Ioo (0 : ℝ) 1, ψ t ≤ -C₂
      rw [hhalf, hsplit, hleft_zero, zero_add]
      dsimp only [C₂]
      linarith
    exact le_trans (by linarith) (neg_le_abs _)

end

end NehariBounds

/-! ### Main BVP localization theorem, power example, and multiplicity remarks -/

section MainApplicationAndRemarks

noncomputable section

/-- **Main Application Theorem (`Theorem \ref{teorema aplicatie}`, `main.tex`, lines 693–701)**:
Under standing data `IsDirichletProblemData f g`, `0 < r < R`, `β ∈ (0, 1/4)`, `(H1)`, and any
one of `(H2)`, `(H3)`, or `(H4)`, the Dirichlet boundary value problem
$-u''(t) = g(t) f(u(t))$, $u(0) = u(1) = 0$ possesses a weak solution $u^* \in K$ with
$r < |u^*|_{H_0^1} < R$ minimizing $E$ over the annular conical Nehari manifold $\mathcal{N}$. -/
theorem exists_solution_dirichletBVP {f g : ℝ → ℝ} (h : IsDirichletProblemData f g)
    {r R β : ℝ} (hr : 0 < r) (hrR : r < R) (hβ : β ∈ Ioo (0 : ℝ) (1 / 4))
    (hH1 : SatisfiesDirichletH1 f g r R β)
    (hH234 : SatisfiesDirichletH2 f R ∨ SatisfiesDirichletH3 f g r R β ∨
      SatisfiesDirichletH4 f g r R β) :
    ∃ uStar ∈ dirichletCone,
      IsWeakDirichletSol f g uStar ∧
      uStar ∈ annularNehariManifold (dirichletEnergy f g) dirichletCone r R ∧
      dirichletEnergy f g uStar =
        sInf ((dirichletEnergy f g) ''
          annularNehariManifold (dirichletEnergy f g) dirichletCone r R) ∧
      r < ‖uStar‖ ∧ ‖uStar‖ < R := by
  have hN_inv : MapsTo (fixedPointOp (dirichletEnergy f g)) dirichletCone dirichletCone := by
    intro u hu
    rw [fixedPointOp_dirichletEnergy h u]
    exact mapsTo_dirichletOp_dirichletCone h hu
  have hN_comp : IsCompletelyContinuous (fixedPointOp (dirichletEnergy f g)) := by
    have heq : fixedPointOp (dirichletEnergy f g) = dirichletOp f g :=
      funext (fixedPointOp_dirichletEnergy h)
    rw [heq]
    exact isCompletelyContinuous_dirichletOp h
  have hh1 := hasAnnularFiberSignChange_dirichletEnergy h hr hrR hβ hH1 hH234
  have hh2 := bddBelow_dirichletEnergy_annularNehariManifold h hr hrR
  have hh3 := exists_secondDerivForm_unit_bound_dirichletEnergy h hr hrR
  have hh4 := exists_secondDerivForm_diag_lower_bound_dirichletEnergy h hr hrR hβ hH1 hH234
  obtain ⟨uStar, huStar_mem, hE_eq, hgrad_eq, _, hr_lt, hR_gt⟩ :=
    exists_criticalPoint_annularNehariManifold hr hrR isNondegenerateCone_dirichletCone
      (differentiable_dirichletEnergy h) (differentiable_fderiv_dirichletEnergy h)
      hN_inv hN_comp hh1 hh2 hh3 hh4
  have huStarK : uStar ∈ dirichletCone :=
    (mem_diff_zero_of_mem_annularNehariManifold isNondegenerateCone_dirichletCone.isAlgebraicCone
      hr hh1 huStar_mem).1
  exact ⟨uStar, huStarK, (isWeakDirichletSol_iff_gradient_eq_zero h uStar).mpr hgrad_eq,
    huStar_mem, hE_eq, hr_lt, hR_gt⟩

/-- Power nonlinearity $f(t) = a t^p$ for $t \ge 0$ (extended by $0$ on $t < 0$, which is $C^1$ on
$\mathbb{R}$ whenever $p > 1$) (`main.tex`, line 711). -/
@[expose] def powerNonlinearity (a p : ℝ) (t : ℝ) : ℝ :=
  if 0 ≤ t then a * t ^ p else 0

theorem powerNonlinearity_of_nonneg {a p t : ℝ} (ht : 0 ≤ t) :
    powerNonlinearity a p t = a * t ^ p := by
  simp [powerNonlinearity, ht]

theorem hasDerivAt_powerNonlinearity {a p : ℝ} (hp : 1 < p) (t : ℝ) :
    HasDerivAt (powerNonlinearity a p) (if 0 ≤ t then a * p * t ^ (p - 1) else 0) t := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hpm1_pos : 0 < p - 1 := sub_pos.mpr hp
  rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
  · have hnot : ¬ (0 : ℝ) ≤ t := not_le.mpr ht_neg
    simp only [hnot, ↓reduceIte]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds ht_neg] with s hs
    simp [powerNonlinearity, not_le.mpr hs]
  · simp only [le_rfl, ↓reduceIte, Real.zero_rpow hpm1_pos.ne', mul_zero]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hslope : ∀ s : ℝ, s ≠ 0 →
        s⁻¹ • (powerNonlinearity a p s - powerNonlinearity a p 0) =
          if 0 ≤ s then a * s ^ (p - 1) else 0 := by
      intro s hs
      simp only [powerNonlinearity, le_rfl, ↓reduceIte, Real.zero_rpow hp0.ne', mul_zero,
        sub_zero, smul_eq_mul]
      split_ifs with hs0
      · have hs_pos : 0 < s := lt_of_le_of_ne hs0 hs.symm
        have hrpow : s ^ p = s * s ^ (p - 1) := by
          conv_lhs => rw [show p = 1 + (p - 1) by ring]
          rw [Real.rpow_add hs_pos, Real.rpow_one]
        rw [hrpow]
        field_simp [hs]
      · simp
    have hlim_pos : Tendsto (fun s : ℝ ↦ a * s ^ (p - 1)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h1 : Tendsto (fun s : ℝ ↦ s ^ (p - 1)) (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℝ) ^ (p - 1))) :=
        (Real.continuous_rpow_const hpm1_pos.le).continuousWithinAt
      rw [Real.zero_rpow hpm1_pos.ne'] at h1
      simpa using h1.const_mul a
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim_pos ε hε
    refine ⟨δ, hδ_pos, fun {s} hs_ne hs_dist ↦ ?_⟩
    rw [zero_add, hslope s hs_ne]
    split_ifs with hs0
    · exact hδ (lt_of_le_of_ne hs0 (Ne.symm hs_ne)) hs_dist
    · simpa [Real.dist_eq] using hε
  · simp only [ht_pos.le, ↓reduceIte]
    have h1 : HasDerivAt (fun s : ℝ ↦ a * s ^ p) (a * (p * t ^ (p - 1))) t :=
      (Real.hasDerivAt_rpow_const (Or.inl ht_pos.ne')).const_mul a
    refine (h1.congr_deriv (by ring)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht_pos] with s hs
    simp [powerNonlinearity, le_of_lt hs]

/-- For `a > 0` and `p > 1`, `(powerNonlinearity a p, fun _ ↦ 1)` satisfies all standing
problem-data hypotheses `IsDirichletProblemData`. -/
theorem isDirichletProblemData_powerNonlinearity {a p : ℝ} (ha : 0 < a) (hp : 1 < p) :
    IsDirichletProblemData (powerNonlinearity a p) (fun _ ↦ 1) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hpm1_pos : 0 < p - 1 := sub_pos.mpr hp
  have hderiv_eq : deriv (powerNonlinearity a p) =
      fun t : ℝ ↦ if 0 ≤ t then a * p * t ^ (p - 1) else 0 :=
    funext fun t ↦ (hasDerivAt_powerNonlinearity hp t).deriv
  have hderiv_cont : Continuous (deriv (powerNonlinearity a p)) := by
    rw [hderiv_eq]
    have h1 : Continuous (fun t : ℝ ↦ a * p * t ^ (p - 1)) :=
      continuous_const.mul (Real.continuous_rpow_const hpm1_pos.le)
    refine Continuous.if_le h1 continuous_const continuous_const continuous_id fun t ht ↦ ?_
    rw [← ht, Real.zero_rpow hpm1_pos.ne', mul_zero]
  refine ⟨?_, ?_, ?_, ⟨1, fun _ _ ↦ by norm_num⟩, fun _ _ ↦ zero_le_one,
    fun _ _ _ _ _ ↦ le_rfl, fun _ _ ↦ rfl⟩
  · rw [contDiff_one_iff_deriv]
    exact ⟨fun t ↦ (hasDerivAt_powerNonlinearity hp t).differentiableAt, hderiv_cont⟩
  · intro x hx y hy hxy
    rw [powerNonlinearity_of_nonneg hx, powerNonlinearity_of_nonneg hy]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx hxy hp0.le) ha.le
  · intro x hx
    rw [powerNonlinearity_of_nonneg hx]
    exact mul_nonneg ha.le (Real.rpow_nonneg hx p)

/-- Remark `(i)` (`\eqref{cond exemplu}`, `main.tex`, lines 707–714):
For $a > 0$, $p > 1$, $g \equiv 1$, $\beta \in (0, 1/4)$, and $0 < r < R$ satisfying
$a < \pi / r^{p-1}$ and $a > 1 / (R^{p-1} \beta^{p+1} (1 - 2\beta)^{p+2})$,
the power nonlinearity $f(t) = a t^p$ satisfies both `(H1)` and `(H2)`. -/
theorem power_satisfiesDirichletH1_H2 {a p r R β : ℝ} (ha : 0 < a) (hp : 1 < p)
    (hr : 0 < r) (hrR : r < R) (hβ : β ∈ Ioo (0 : ℝ) (1 / 4))
    (ha_upper : a < Real.pi / r ^ (p - 1))
    (ha_lower : 1 / (R ^ (p - 1) * β ^ (p + 1) * (1 - 2 * β) ^ (p + 2)) < a) :
    SatisfiesDirichletH1 (powerNonlinearity a p) (fun _ ↦ 1) r R β ∧
    SatisfiesDirichletH2 (powerNonlinearity a p) R := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hR_pos : 0 < R := hr.trans hrR
  have hβ_half : β < 1 / 2 := by linarith [hβ.2]
  have h1m2β : 0 < 1 - 2 * β := by linarith [hβ.2]
  have hφ_pos : 0 < harnackWeight β := harnackWeight_pos_of_mem_Ioo hβ
  have hA_eq : dirichletWeightNormL2 (fun _ : ℝ ↦ (1 : ℝ)) = 1 := by
    rw [dirichletWeightNormL2_def, setIntegral_const, Measure.real_def, Real.volume_Ioo]
    norm_num
  have hC_eq : dirichletWeightIntMid (fun _ : ℝ ↦ (1 : ℝ)) β = 1 / 2 - β := by
    rw [dirichletWeightIntMid_def, setIntegral_const, Measure.real_def,
      Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
    norm_num
  have hC_pos : 0 < dirichletWeightIntMid (fun _ : ℝ ↦ (1 : ℝ)) β := by linarith
  refine ⟨⟨by linarith, hC_pos, ?_, ?_⟩, ?_⟩
  · rw [hA_eq, div_one, powerNonlinearity_of_nonneg hr.le]
    have hrp : r ^ p = r * r ^ (p - 1) := by
      conv_lhs => rw [show p = 1 + (p - 1) by ring]
      rw [Real.rpow_add hr, Real.rpow_one]
    have hdiv_r : a * r ^ p / r = a * r ^ (p - 1) := by
      rw [hrp]; field_simp [hr.ne']
    have hlt_r : a * r ^ (p - 1) < Real.pi :=
      (lt_div_iff₀ (Real.rpow_pos_of_pos hr (p - 1))).mp ha_upper
    linarith
  · rw [hC_eq, powerNonlinearity_of_nonneg (mul_nonneg hR_pos.le hφ_pos.le)]
    have hden_eq : 2 * harnackWeight β * (1 / 2 - β) = β * (1 - 2 * β) ^ 2 := by
      rw [harnackWeight_def]; ring
    rw [hden_eq]
    have hRφ_rpow : (R * harnackWeight β) ^ p =
        R * (R ^ (p - 1) * β ^ p * (1 - 2 * β) ^ p) := by
      rw [Real.mul_rpow hR_pos.le hφ_pos.le, harnackWeight_def,
        Real.mul_rpow hβ.1.le h1m2β.le]
      have hRp : R ^ p = R * R ^ (p - 1) := by
        conv_lhs => rw [show p = 1 + (p - 1) by ring]
        rw [Real.rpow_add hR_pos, Real.rpow_one]
      rw [hRp]
      ring
    have hdiv_R : a * (R * harnackWeight β) ^ p / R =
        a * (R ^ (p - 1) * β ^ p * (1 - 2 * β) ^ p) := by
      rw [hRφ_rpow]; field_simp [hR_pos.ne']
    rw [hdiv_R]
    have hβ_add : β ^ (p + 1) = β * β ^ p := by
      conv_lhs => rw [show p + 1 = 1 + p by ring]
      rw [Real.rpow_add hβ.1, Real.rpow_one]
    have h1m_add : (1 - 2 * β) ^ (p + 2) = (1 - 2 * β) ^ 2 * (1 - 2 * β) ^ p := by
      conv_lhs => rw [show p + 2 = 2 + p by ring]
      rw [Real.rpow_add h1m2β]
      norm_cast
    have hden_pos : 0 < R ^ (p - 1) * β ^ (p + 1) * (1 - 2 * β) ^ (p + 2) :=
      mul_pos (mul_pos (Real.rpow_pos_of_pos hR_pos _) (Real.rpow_pos_of_pos hβ.1 _))
        (Real.rpow_pos_of_pos h1m2β _)
    have hm := (div_lt_iff₀ hden_pos).mp ha_lower
    rw [hβ_add, h1m_add] at hm
    have hsmall_pos : 0 < β * (1 - 2 * β) ^ 2 := mul_pos hβ.1 (sq_pos_of_pos h1m2β)
    rw [div_lt_iff₀' hsmall_pos]
    linarith [show β * (1 - 2 * β) ^ 2 * (a * (R ^ (p - 1) * β ^ p * (1 - 2 * β) ^ p)) =
      a * (R ^ (p - 1) * (β * β ^ p) * ((1 - 2 * β) ^ 2 * (1 - 2 * β) ^ p)) by ring]
  · refine ⟨fun t : ℝ ↦ a * (p - 1) * t ^ p,
      (continuous_const.mul (Real.continuous_rpow_const hp0.le)).continuousOn,
      fun t ht ↦ mul_pos (mul_pos ha (sub_pos.mpr hp)) (Real.rpow_pos_of_pos ht.1 p),
      fun t ht ↦ ?_⟩
    have hderiv_eq : deriv (powerNonlinearity a p) t = a * p * t ^ (p - 1) := by
      simp [(hasDerivAt_powerNonlinearity hp t).deriv, ht.1]
    rw [hderiv_eq, powerNonlinearity_of_nonneg ht.1]
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp [Real.zero_rpow hp0.ne']
    · have htp : t ^ p = t * t ^ (p - 1) := by
        conv_lhs => rw [show p = 1 + (p - 1) by ring]
        rw [Real.rpow_add ht_pos, Real.rpow_one]
      have hid : t * (a * p * t ^ (p - 1)) - a * t ^ p = a * (p - 1) * t ^ p := by
        rw [htp]; ring
      linarith

/-- For $r \ge 1$, the exact condition $a < \pi / r^p$ of `\eqref{cond exemplu}` implies
$a < \pi / r^{p-1}$ and hence `(H1)` and `(H2)`. -/
theorem power_satisfiesDirichletH1_H2_of_r_ge_one {a p r R β : ℝ} (ha : 0 < a) (hp : 1 < p)
    (hr1 : 1 ≤ r) (hrR : r < R) (hβ : β ∈ Ioo (0 : ℝ) (1 / 4))
    (ha_upper : a < Real.pi / r ^ p)
    (ha_lower : 1 / (R ^ (p - 1) * β ^ (p + 1) * (1 - 2 * β) ^ (p + 2)) < a) :
    SatisfiesDirichletH1 (powerNonlinearity a p) (fun _ ↦ 1) r R β ∧
    SatisfiesDirichletH2 (powerNonlinearity a p) R := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr1
  have hrp_ge : r ^ (p - 1) ≤ r ^ p := Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)
  have hdiv_le : Real.pi / r ^ p ≤ Real.pi / r ^ (p - 1) :=
    div_le_div_of_nonneg_left Real.pi_pos.le (Real.rpow_pos_of_pos hr_pos (p - 1)) hrp_ge
  exact power_satisfiesDirichletH1_H2 ha hp hr_pos hrR hβ (ha_upper.trans_le hdiv_le) ha_lower

/-- Existence of a positive symmetric solution in `(r, R)` for the power Dirichlet problem
$-u''(t) = a u(t)^p$, $u(0) = u(1) = 0$ under `\eqref{cond exemplu}` (`main.tex`, lines 707–714). -/
theorem exists_solution_power_dirichletBVP {a p r R β : ℝ} (ha : 0 < a) (hp : 1 < p)
    (hr : 0 < r) (hrR : r < R) (hβ : β ∈ Ioo (0 : ℝ) (1 / 4))
    (ha_upper : a < Real.pi / r ^ (p - 1))
    (ha_lower : 1 / (R ^ (p - 1) * β ^ (p + 1) * (1 - 2 * β) ^ (p + 2)) < a) :
    ∃ uStar ∈ dirichletCone,
      IsWeakDirichletSol (powerNonlinearity a p) (fun _ ↦ 1) uStar ∧
      r < ‖uStar‖ ∧ ‖uStar‖ < R := by
  obtain ⟨hH1, hH2⟩ := power_satisfiesDirichletH1_H2 ha hp hr hrR hβ ha_upper ha_lower
  obtain ⟨uStar, huK, hsol, _, _, hr_lt, hR_gt⟩ :=
    exists_solution_dirichletBVP (isDirichletProblemData_powerNonlinearity ha hp)
      hr hrR hβ hH1 (Or.inl hH2)
  exact ⟨uStar, huK, hsol, hr_lt, hR_gt⟩

/-- Concrete non-vacuity witness for `exists_solution_dirichletBVP`: for $f(t) = t^2$ ($a = 1$,
$p = 2$), $g \equiv 1$, $\beta = 1/8$, $r = 1$, and $R = 2000$, there exists a weak solution
$u^* \in K$ with $1 < |u^*|_{H_0^1} < 2000$. -/
theorem exists_concrete_power_dirichletBVP :
    ∃ uStar ∈ dirichletCone,
      IsWeakDirichletSol (powerNonlinearity 1 2) (fun _ ↦ 1) uStar ∧
      (1 : ℝ) < ‖uStar‖ ∧ ‖uStar‖ < 2000 := by
  refine exists_solution_power_dirichletBVP (a := 1) (p := 2) (r := 1) (R := 2000)
    (β := 1 / 8) zero_lt_one one_lt_two zero_lt_one (by norm_num) ⟨by norm_num, by norm_num⟩ ?_ ?_
  · rw [show (2 : ℝ) - 1 = (1 : ℕ) by norm_num, Real.rpow_natCast]
    norm_num
    exact lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) Real.two_le_pi
  · rw [show (2 : ℝ) - 1 = (1 : ℕ) by norm_num,
      show (2 : ℝ) + 1 = (3 : ℕ) by norm_num,
      show (2 : ℝ) + 2 = (4 : ℕ) by norm_num,
      Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast]
    norm_num

/-- **Remark `(i)` Non-Multiplicity under `(H2)` (`main.tex`, lines 715–719)**:
If `(H2)` holds on $[0, R_2]$, then no two disjoint shells $(r_1, R_1)$ and $(r_2, R_2)$ with
$0 < r_1 < R_1 < r_2 < R_2$ can simultaneously satisfy `(H1)`. -/
theorem not_satisfiesDirichletH1_pair_of_satisfiesDirichletH2 {f g : ℝ → ℝ}
    (h : IsDirichletProblemData f g) {r₁ R₁ r₂ R₂ β₁ β₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₁R₁ : r₁ < R₁) (hR₁r₂ : R₁ < r₂) (hr₂R₂ : r₂ < R₂)
    (hβ₁ : β₁ ∈ Ioo (0 : ℝ) (1 / 4))
    (hH2 : SatisfiesDirichletH2 f R₂) :
    ¬ (SatisfiesDirichletH1 f g r₁ R₁ β₁ ∧ SatisfiesDirichletH1 f g r₂ R₂ β₂) := by
  rintro ⟨⟨hA_pos, _, _, hH1_R₁⟩, ⟨_, _, hH1_r₂, _⟩⟩
  obtain ⟨θ, _, hθ_pos, hθ_le⟩ := hH2
  have hR₁_pos : 0 < R₁ := hr₁.trans hr₁R₁
  have hr₂_pos : 0 < r₂ := hR₁_pos.trans hR₁r₂
  have hR₂_pos : 0 < R₂ := hr₂_pos.trans hr₂R₂
  have hφ_pos : 0 < harnackWeight β₁ := harnackWeight_pos_of_mem_Ioo hβ₁
  have hφ_lt_one : harnackWeight β₁ < 1 := harnackWeight_lt_one_of_mem_Ioo hβ₁
  have hratio_mono : StrictMonoOn (fun ξ : ℝ ↦ f ξ / ξ) (Ioc 0 R₂) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioc 0 R₂)
      (h.continuous_f.continuousOn.div continuousOn_id fun x hx ↦ hx.1.ne') fun x hx ↦ ?_
    rw [interior_Ioc] at hx
    have hderiv : HasDerivAt (fun ξ : ℝ ↦ f ξ / ξ)
        ((deriv f x * x - f x * 1) / x ^ 2) x := by
      have hmul : HasDerivAt (fun ξ : ℝ ↦ f ξ * ξ⁻¹)
          (deriv f x * x⁻¹ + f x * (-((x ^ 2)⁻¹))) x :=
        ((h.differentiable_f x).hasDerivAt).mul (hasDerivAt_inv hx.1.ne')
      refine (hmul.congr_deriv ?_).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun ξ ↦ div_eq_mul_inv (f ξ) ξ)
      field_simp [hx.1.ne']
      ring
    rw [hderiv.deriv]
    have hnum : 0 < deriv f x * x - f x * 1 := by
      have h1 := hθ_pos x ⟨hx.1, hx.2.le⟩
      have h2 := hθ_le x ⟨hx.1.le, hx.2.le⟩
      linarith
    exact div_pos hnum (sq_pos_of_pos hx.1)
  have hf_R₁_le : f (R₁ * harnackWeight β₁) ≤ f R₁ :=
    h.monotoneOn_f (mul_nonneg hR₁_pos.le hφ_pos.le) hR₁_pos.le
      (mul_le_of_le_one_right hR₁_pos.le hφ_lt_one.le)
  have h1 : f (R₁ * harnackWeight β₁) / R₁ ≤ f R₁ / R₁ :=
    div_le_div_of_nonneg_right hf_R₁_le hR₁_pos.le
  have h2 : f R₁ / R₁ < f r₂ / r₂ :=
    hratio_mono ⟨hR₁_pos, (hR₁r₂.trans hr₂R₂).le⟩ ⟨hr₂_pos, hr₂R₂.le⟩ hR₁r₂
  have hden_pos : 0 < 2 * harnackWeight β₁ * dirichletWeightIntMid g β₁ := by positivity
  have h_one_lt : 1 < 2 * harnackWeight β₁ * dirichletWeightIntMid g β₁ *
      (f (R₁ * harnackWeight β₁) / R₁) := by
    have hm := (div_lt_iff₀' hden_pos).mp hH1_R₁
    linarith
  have h_le_one : 2 * harnackWeight β₁ * dirichletWeightIntMid g β₁ *
      (f (R₁ * harnackWeight β₁) / R₁) ≤ 1 := by
    have hA_le_pi : dirichletWeightNormL2 g * (f r₂ / r₂) < Real.pi := by
      have hm := (lt_div_iff₀ hA_pos).mp hH1_r₂
      linarith
    have hprod_le : 2 * harnackWeight β₁ * dirichletWeightIntMid g β₁ ≤
        dirichletWeightNormL2 g / Real.pi := by
      have hφ_le_eighth : harnackWeight β₁ ≤ 1 / 8 := by
        rw [harnackWeight_def]
        nlinarith [sq_nonneg (β₁ - 1 / 4), hβ₁.1, hβ₁.2]
      have hC_le_half : dirichletWeightIntMid g β₁ ≤ ∫ t in Ioo (0 : ℝ) (1 / 2), g t := by
        rw [dirichletWeightIntMid_def]
        exact setIntegral_mono_set
          (h.integrableOn_g.mono_set (Ioo_subset_Ioo le_rfl (by norm_num)))
          (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦
            h.nonneg_g ⟨ht.1.le, ht.2.le.trans (by norm_num)⟩)
          (Eventually.of_forall (Ioo_subset_Ioo hβ₁.1.le le_rfl))
      have hhalf_eq : ∫ t in Ioo (0 : ℝ) 1, g t = 2 * ∫ t in Ioo (0 : ℝ) (1 / 2), g t :=
        integral_Ioo_zero_one_eq_two_mul_half h.integrableOn_g fun t ht ↦ h.symm_g ht
      have hIg_le_A : ∫ t in Ioo (0 : ℝ) 1, g t ≤ dirichletWeightNormL2 g := by
        let gLp : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) := h.memLp_g.toLp g
        let oneLp : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
          (memLp_const (1 : ℝ)).toLp (fun _ ↦ 1)
        have hin : ⟪gLp, oneLp⟫_ℝ = ∫ t in Ioo (0 : ℝ) 1, g t := by
          rw [L2.inner_def]
          refine setIntegral_congr_ae measurableSet_Ioo ?_
          filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp h.memLp_g.coeFn_toLp,
            (ae_restrict_iff' measurableSet_Ioo).mp (memLp_const (1 : ℝ)).coeFn_toLp] with
            t hg h1t hmem
          rw [hg hmem, h1t hmem, RCLike.inner_apply, conj_trivial, one_mul]
        have hg_norm : ‖gLp‖ = dirichletWeightNormL2 g := by
          have hsq : ‖gLp‖ ^ 2 = ∫ t in Ioo (0 : ℝ) 1, (g t) ^ 2 := by
            rw [← real_inner_self_eq_norm_sq, L2.inner_def]
            refine setIntegral_congr_ae measurableSet_Ioo ?_
            filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp h.memLp_g.coeFn_toLp] with
              t hg hmem
            rw [hg hmem, RCLike.inner_apply, conj_trivial]; ring
          rw [← Real.sqrt_sq (norm_nonneg gLp), hsq, dirichletWeightNormL2_def]
        have hone_norm : ‖oneLp‖ ≤ 1 := by
          have h1 : ‖oneLp‖ ^ 2 ≤ 1 ^ 2 := by
            rw [← real_inner_self_eq_norm_sq, L2.inner_def]
            have hint_eq : ∫ t in Ioo (0 : ℝ) 1, ⟪oneLp t, oneLp t⟫_ℝ =
                ∫ t in Ioo (0 : ℝ) 1, (1 : ℝ) := by
              refine setIntegral_congr_ae measurableSet_Ioo ?_
              filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp
                (memLp_const (1 : ℝ)).coeFn_toLp] with t h1t hmem
              rw [h1t hmem, RCLike.inner_apply, conj_trivial]; norm_num
            rw [hint_eq, setIntegral_const, Measure.real_def, Real.volume_Ioo]
            norm_num
          nlinarith [norm_nonneg oneLp]
        calc
          ∫ t in Ioo (0 : ℝ) 1, g t = ⟪gLp, oneLp⟫_ℝ := hin.symm
          _ ≤ ‖gLp‖ * ‖oneLp‖ := real_inner_le_norm gLp oneLp
          _ ≤ dirichletWeightNormL2 g * 1 := by
            rw [hg_norm]; exact mul_le_mul_of_nonneg_left hone_norm (dirichletWeightNormL2_nonneg g)
          _ = dirichletWeightNormL2 g := mul_one _
      have hpi_lt_8 : Real.pi < 8 := lt_of_le_of_lt Real.pi_le_four (by norm_num)
      have hdiv_ge : dirichletWeightNormL2 g / 8 ≤ dirichletWeightNormL2 g / Real.pi :=
        div_le_div_of_nonneg_left hA_pos.le Real.pi_pos hpi_lt_8.le
      nlinarith [hφ_pos]
    have hfr₂_nn : 0 ≤ f r₂ / r₂ := div_nonneg (h.nonneg_f hr₂_pos.le) hr₂_pos.le
    calc
      2 * harnackWeight β₁ * dirichletWeightIntMid g β₁ *
          (f (R₁ * harnackWeight β₁) / R₁) ≤
        (dirichletWeightNormL2 g / Real.pi) * (f r₂ / r₂) :=
          mul_le_mul hprod_le (h1.trans h2.le)
            (div_nonneg (h.nonneg_f (mul_nonneg hR₁_pos.le hφ_pos.le)) hR₁_pos.le)
            (div_nonneg hA_pos.le Real.pi_pos.le)
      _ = (dirichletWeightNormL2 g * (f r₂ / r₂)) / Real.pi := by ring
      _ ≤ Real.pi / Real.pi := div_le_div_of_nonneg_right hA_le_pi.le Real.pi_pos.le
      _ = 1 := div_self Real.pi_pos.ne'
  linarith

/-- **Remark `(ii)` Multiplicity across Separated Annular Shells (`main.tex`, lines 720–725)**:
Given $m$ pairwise separated annular intervals $0 < r_i < R_i$ ($R_i < r_j$ for $i < j$) and
parameters $\beta_i \in (0, 1/4)$ satisfying `(H1)` and `(H2) ∨ (H3) ∨ (H4)` on each shell
$(r_i, R_i)$, the Dirichlet BVP admits $m$ distinct solutions $u^*_0, \dots, u^*_{m-1} \in K$
with strictly increasing norms $r_i < |u^*_i|_{H_0^1} < R_i$. -/
theorem exists_multiplicity_dirichletBVP {f g : ℝ → ℝ} (h : IsDirichletProblemData f g)
    {m : ℕ} {rSeq RSeq βSeq : Fin m → ℝ}
    (hrR : ∀ i : Fin m, 0 < rSeq i ∧ rSeq i < RSeq i)
    (hsep : ∀ i j : Fin m, i < j → RSeq i < rSeq j)
    (hβ : ∀ i : Fin m, βSeq i ∈ Ioo (0 : ℝ) (1 / 4))
    (hH1 : ∀ i : Fin m, SatisfiesDirichletH1 f g (rSeq i) (RSeq i) (βSeq i))
    (hH234 : ∀ i : Fin m, SatisfiesDirichletH2 f (RSeq i) ∨
      SatisfiesDirichletH3 f g (rSeq i) (RSeq i) (βSeq i) ∨
      SatisfiesDirichletH4 f g (rSeq i) (RSeq i) (βSeq i)) :
    ∃ uStar : Fin m → DirH01,
      (∀ i : Fin m, uStar i ∈ dirichletCone ∧ IsWeakDirichletSol f g (uStar i) ∧
        rSeq i < ‖uStar i‖ ∧ ‖uStar i‖ < RSeq i) ∧
      (∀ i j : Fin m, i < j → ‖uStar i‖ < ‖uStar j‖) ∧
      Function.Injective uStar := by
  choose uStar huStar using fun i : Fin m ↦
    exists_solution_dirichletBVP h (hrR i).1 (hrR i).2 (hβ i) (hH1 i) (hH234 i)
  have hnorm_mono : ∀ i j : Fin m, i < j → ‖uStar i‖ < ‖uStar j‖ := fun i j hij ↦
    lt_trans (lt_trans (huStar i).2.2.2.2.2 (hsep i j hij)) (huStar j).2.2.2.2.1
  refine ⟨uStar, fun i ↦ ⟨(huStar i).1, (huStar i).2.1,
    (huStar i).2.2.2.2.1, (huStar i).2.2.2.2.2⟩, hnorm_mono, ?_⟩
  intro i j heq
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact absurd (congrArg norm heq) (hnorm_mono i j hij).ne
  · rfl
  · exact absurd (congrArg norm heq) (hnorm_mono j i hji).ne'

end

end MainApplicationAndRemarks

end Papers.arxiv_2503_12371
