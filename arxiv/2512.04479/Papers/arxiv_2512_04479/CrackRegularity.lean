module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnav Gupta, "Irreversibility condition and
   stability of equilibria in the inverse-deformation approach to fracture", arXiv:2512.04479 (v2),
   https://arxiv.org/abs/2512.04479. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2512_04479.GlobalRegularity

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Interval
import Mathlib.Topology.Connected.Basic

/-!
# Interior `C⁴` Regularity, Radon–Nikodym Measure Density, and Crack-Face Jump

Interior regularity and interface jump analysis (`arXiv:2512.04479v2`, `1D_Dissipation.tex`,
Section 2.2) under standard Lean axioms for equilibrium inverse deformations
$h \in \mathcal{K} \subset H^2(0, \lambda)$:

1. **Proposition 2.2 (`\label{propc4}`, `\eqref{prop1}`)**: On every open connected subset
   $G \subseteq \mathcal{G}_h$, the equilibrium measure $\mu$ vanishes identically, the third
   derivative satisfies $\varepsilon^2 h'''(y) = S^*(h'(y)) - C_1$, $h$ upgrades to $C^4(G)$, and
   $h$ solves the fourth-order Euler–Lagrange ODE $\varepsilon^2 h^{(4)}(y) - \mathcal{M}^*(h'(y))
   h''(y) = 0$.
2. **Broken-interval measure density and Theorem 2.1 (`\label{jprop}`, `\eqref{jc}`)**:
   On every open subinterval $(a, b) \subseteq \mathcal{B}_h$, $h'' = h''' = 0$ and $\mu$ has
   constant Radon–Nikodym density $S^*(0) - C_1 \ge 0$. Under `HasNondegenerateCracks`, Grönwall
   uniqueness for the linearized second-order ODE (`\eqref{PLTeq}`, `\eqref{PLTbc}`) proves
   $C_1 < S^*(0)$, establishing the jump discontinuity $\varepsilon^2 \llbracket h'''
   \rrbracket(y_c) = -\llbracket d\mu / dy \rrbracket(y_c) \ne 0$ at every crack face
   $y_c \in \mathcal{C}_h$ for any $C^2$ inverse potential $W^*$ (alongside auxiliary broken-set
   first-variation and $S^*(0) \ne 0$ / $S^*(0) = \gamma > 0$ positivity corollaries via
   `invStress_zero_eq_gamma`).

## Main definitions

* `Papers.arxiv_2512_04479.measureDensity` (with `measureDensity_def`,
  `measureDensity_of_mem_brokenSet`, `measureDensity_of_mem_goodSet`,
  `measureDensity_of_notMem_brokenSet`): piecewise-constant Radon–Nikodym density $d\mu / dy$.

## Main results

* `Papers.arxiv_2512_04479.measure_eq_zero_of_subset_goodSet`,
  `Papers.arxiv_2512_04479.measureReal_Icc_eq_zero_of_subset_goodSet`,
  `Papers.arxiv_2512_04479.measureReal_Iic_eq_on_preconnected_goodSet`,
  `Papers.arxiv_2512_04479.iteratedDeriv_three_eq_on_goodSet`,
  `Papers.arxiv_2512_04479.contDiffOn_four_goodSet_of_isMeasureEquilibrium`,
  `Papers.arxiv_2512_04479.contDiffOn_four_goodSet_of_isEquilibrium`,
  `Papers.arxiv_2512_04479.iteratedDeriv_four_ode_on_goodSet`.
* `Papers.arxiv_2512_04479.iteratedDeriv_two_eq_zero_of_subset_brokenSet`,
  `Papers.arxiv_2512_04479.iteratedDeriv_three_eq_zero_of_subset_brokenSet`,
  `Papers.arxiv_2512_04479.measureReal_Ioc_eq_of_subset_brokenSet`,
  `Papers.arxiv_2512_04479.measure_restrict_Ioo_eq_of_subset_brokenSet`,
  `Papers.arxiv_2512_04479.duBoisReymondConst_le_invStress_zero_of_subset_brokenSet`,
  `Papers.arxiv_2512_04479.withDensity_measureDensity_eq`,
  `Papers.arxiv_2512_04479.duBoisReymondConst_lt_invStress_zero`,
  `Papers.arxiv_2512_04479.tendsto_iteratedDeriv_three_and_measureDensity_of_right_broken`,
  `Papers.arxiv_2512_04479.tendsto_iteratedDeriv_three_and_measureDensity_of_left_broken`,
  `Papers.arxiv_2512_04479.jumpAt_iteratedDeriv_three_eq_neg_jumpAt_measureDensity`,
  `Papers.arxiv_2512_04479.jumpAt_iteratedDeriv_three_ne_zero`,
  `Papers.arxiv_2512_04479.jumpAt_measureDensity_ne_zero`,
  `Papers.arxiv_2512_04479.firstVariation_eq_sub_duBoisReymondConst_mul_integral_brokenSet`,
  `Papers.arxiv_2512_04479.invStress_zero_mul_integral_brokenSet_ne_zero`,
  `Papers.arxiv_2512_04479.invStress_zero_mul_integral_brokenSet_pos_of_isBrittlePotential`.

## Source correspondence

* `1D_Dissipation.tex` (Section 2.2, lines 250–357, containing
  Proposition 2.1 `\label{propEL}`, Proposition 2.2 `\label{propc4}`, and Theorem 2.1
  `\label{jprop}`):
  * Proposition 2.2 (`\label{propc4}`, `\eqref{prop1}`, `\eqref{th3dev2}`, lines 301–314):
    `measure_eq_zero_of_subset_goodSet`, `iteratedDeriv_three_eq_on_goodSet`,
    `contDiffOn_four_goodSet_of_isMeasureEquilibrium`, `contDiffOn_four_goodSet_of_isEquilibrium`,
    `iteratedDeriv_four_ode_on_goodSet`.
  * Broken-set measure density and Theorem 2.1 (`\label{jprop}`, `\eqref{jc}`, `\eqref{nu_temp}`,
    `\eqref{PLTeq}`, `\eqref{PLTbc}`, lines 317–356): `measureReal_Ioc_eq_of_subset_brokenSet`,
    `measure_restrict_Ioo_eq_of_subset_brokenSet`, `measureDensity`,
    `withDensity_measureDensity_eq`, `duBoisReymondConst_lt_invStress_zero`,
    `tendsto_iteratedDeriv_three_and_measureDensity_of_right_broken`,
    `tendsto_iteratedDeriv_three_and_measureDensity_of_left_broken`,
    `jumpAt_iteratedDeriv_three_eq_neg_jumpAt_measureDensity`,
    `jumpAt_iteratedDeriv_three_ne_zero`, `jumpAt_measureDensity_ne_zero`, plus auxiliary
    broken-set first-variation and `S*(0)` positivity corollaries
    `firstVariation_eq_sub_duBoisReymondConst_mul_integral_brokenSet`,
    `invStress_zero_mul_integral_brokenSet_ne_zero`, and
    `invStress_zero_mul_integral_brokenSet_pos_of_isBrittlePotential`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal Interval Topology

namespace Papers.arxiv_2512_04479

section CrackRegularity

variable {lam : ℝ}

/-! ### 1. Interior `C⁴` Regularity and Fourth-Order ODE on `goodSet` (Proposition 2.2) -/

private lemma goodSet_subset_Icc (hlam : 0 < lam) (h : BarH2 lam) :
    goodSet hlam h ⊆ Icc 0 lam := fun _ hy ↦ ((mem_goodSet_iff hlam h _).1 hy).1

private lemma hasDerivAt_invDefStrain_of_contDiffOn_two {ε : ℝ} (hε : 0 < ε) {W_star : ℝ → ℝ}
    (hWs : ContDiff ℝ 2 W_star) (hlam : 0 < lam) {h : BarH2 lam} {μ : Measure ℝ}
    (hm : IsMeasureEquilibrium ε W_star hlam h μ) {y : ℝ} (hy : y ∈ Ioo 0 lam) :
    HasDerivAt (invDefStrain hlam h) (iteratedDeriv 2 (invDefVal hlam h) y) y := by
  have hc2_Ioo : ContDiffOn ℝ 2 (invDefVal hlam h) (Ioo 0 lam) :=
    (contDiffOn_two_Icc_of_isMeasureEquilibrium hε hWs hlam hm).mono Ioo_subset_Icc_self
  have hc1_d : ContDiffOn ℝ 1 (deriv (invDefVal hlam h)) (Ioo 0 lam) :=
    hc2_Ioo.deriv_of_isOpen isOpen_Ioo (m := 1) le_rfl
  have hc1_strain : ContDiffOn ℝ 1 (invDefStrain hlam h) (Ioo 0 lam) :=
    hc1_d.congr fun t ht ↦ (hasDerivAt_invDefVal hlam h ht).deriv.symm
  have hnhds : deriv (invDefVal hlam h) =ᶠ[𝓝 y] invDefStrain hlam h :=
    Filter.eventuallyEq_of_mem (Ioo_mem_nhds hy.1 hy.2) fun t ht ↦
      (hasDerivAt_invDefVal hlam h ht).deriv
  have hd_strain : DifferentiableAt ℝ (invDefStrain hlam h) y :=
    (hc1_strain.contDiffAt (Ioo_mem_nhds hy.1 hy.2)).differentiableAt one_ne_zero
  have heq_d2 : iteratedDeriv 2 (invDefVal hlam h) y = deriv (invDefStrain hlam h) y := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hnhds.deriv_eq]
  rw [heq_d2]
  exact hd_strain.hasDerivAt

/-- Any subset `G ⊆ goodSet hlam h` has `μ G = 0` for a measure equilibrium `(h, μ)`. -/
theorem measure_eq_zero_of_subset_goodSet {ε : ℝ} {W_star : ℝ → ℝ} {hlam : 0 < lam}
    {h : BarH2 lam} {μ : Measure ℝ} (hm : IsMeasureEquilibrium ε W_star hlam h μ)
    {G : Set ℝ} (hG : G ⊆ goodSet hlam h) : μ G = 0 := by
  obtain ⟨-, -, -, hμ_supp, -⟩ := (isMeasureEquilibrium_def ε W_star hlam h μ).1 hm
  refine measure_mono_null (fun y hy ↦ ?_) Measure.measure_compl_support
  exact fun hsupp ↦ (disjoint_left.mp (disjoint_brokenSet_goodSet hlam h) (hμ_supp hsupp)) (hG hy)

/-- Any closed interval `[a, b] ⊆ goodSet hlam h` has `μ.real (Icc a b) = 0`. -/
theorem measureReal_Icc_eq_zero_of_subset_goodSet {ε : ℝ} {W_star : ℝ → ℝ} {hlam : 0 < lam}
    {h : BarH2 lam} {μ : Measure ℝ} (hm : IsMeasureEquilibrium ε W_star hlam h μ)
    {G : Set ℝ} (hG : G ⊆ goodSet hlam h) {a b : ℝ} (hab : Icc a b ⊆ G) :
    μ.real (Icc a b) = 0 := by
  simp [Measure.real, measure_eq_zero_of_subset_goodSet hm (hab.trans hG)]

/-- On any preconnected subset `G ⊆ goodSet hlam h`, the cumulative measure `y ↦ μ.real (Iic y)`
is constant. -/
theorem measureReal_Iic_eq_on_preconnected_goodSet {ε : ℝ} {W_star : ℝ → ℝ} {hlam : 0 < lam}
    {h : BarH2 lam} {μ : Measure ℝ} (hm : IsMeasureEquilibrium ε W_star hlam h μ)
    {G : Set ℝ} (hG_sub : G ⊆ goodSet hlam h) (hG_conn : IsPreconnected G)
    {x y : ℝ} (hx : x ∈ G) (hy : y ∈ G) :
    μ.real (Iic y) = μ.real (Iic x) := by
  obtain ⟨-, hμ_fin, -, -, -⟩ := (isMeasureEquilibrium_def ε W_star hlam h μ).1 hm
  have _ : IsFiniteMeasure μ := hμ_fin
  wlog hxy : x ≤ y generalizing x y
  · exact (this hy hx (le_of_not_ge hxy)).symm
  have hIcc_sub : Icc x y ⊆ G := hG_conn.Icc_subset hx hy
  have hIoc_zero : μ.real (Ioc x y) = 0 := by
    have h0 : μ (Ioc x y) = 0 :=
      measure_mono_null (Ioc_subset_Icc_self.trans (hIcc_sub.trans hG_sub))
        (measure_eq_zero_of_subset_goodSet hm Subset.rfl)
    simp [Measure.real, h0]
  have hu : Iic y = Iic x ∪ Ioc x y := (Iic_union_Ioc_eq_Iic hxy).symm
  have hdisj : Disjoint (Iic x) (Ioc x y) :=
    Set.disjoint_left.2 fun _ hz1 hz2 ↦ hz2.1.not_ge hz1
  rw [hu, measureReal_union hdisj measurableSet_Ioc, hIoc_zero, add_zero]

/-- **Third-derivative Euler–Lagrange identity on open connected subsets of `goodSet`**
(`\eqref{th3dev2}`): `ε ^ 2 * h'''(y) = S*(h'(y)) - C₁` for all `y ∈ G`. -/
theorem iteratedDeriv_three_eq_on_goodSet {ε : ℝ} (hε : 0 < ε) {W_star : ℝ → ℝ}
    (hWs : ContDiff ℝ 2 W_star) (hlam : 0 < lam) {h : BarH2 lam} {μ : Measure ℝ}
    (hm : IsMeasureEquilibrium ε W_star hlam h μ) {G : Set ℝ}
    (hG_sub : G ⊆ goodSet hlam h) (hG_open : IsOpen G) (hG_conn : IsPreconnected G)
    {y : ℝ} (hy : y ∈ G) :
    ε ^ 2 * iteratedDeriv 3 (invDefVal hlam h) y =
      invStress W_star (invDefStrain hlam h y) - duBoisReymondConst W_star hlam h μ := by
  have hG_Ioo : G ⊆ Ioo 0 lam := by
    rw [← interior_Icc]
    exact hG_open.subset_interior_iff.2 (hG_sub.trans (goodSet_subset_Icc hlam h))
  let S : ℝ → ℝ := fun t ↦ invStress W_star (invDefStrain hlam h t)
  have hS_cont : Continuous S := (continuous_invStress hWs).comp (continuous_invDefStrain hlam h)
  let C₁ : ℝ := duBoisReymondConst W_star hlam h μ
  let rhs : ℝ → ℝ := fun t ↦ (∫ ξ in (0 : ℝ)..t, S ξ) - C₁ * t - μ.real (Iic y)
  have hev : (fun t ↦ ε ^ 2 * iteratedDeriv 2 (invDefVal hlam h) t) =ᶠ[𝓝 y] rhs := by
    filter_upwards [hG_open.mem_nhds hy] with t ht
    have htIoo := hG_Ioo ht
    have hEL := integrated_eulerLagrange_Icc_of_isMeasureEquilibrium hε hWs hlam hm
      (Ioo_subset_Icc_self htIoo)
    rw [← iteratedDeriv_two_eq_iteratedDerivWithin_Icc hlam h htIoo,
      measureReal_Iic_eq_on_preconnected_goodSet hm hG_sub hG_conn hy ht] at hEL
    exact hEL
  have hd_rhs : HasDerivAt rhs (S y - C₁) y := by
    have h1 := intervalIntegral.integral_hasDerivAt_right (hS_cont.intervalIntegrable 0 y)
      (hS_cont.stronglyMeasurableAtFilter volume (𝓝 y)) hS_cont.continuousAt
    have h2 : HasDerivAt (fun t : ℝ ↦ C₁ * t) C₁ y := by
      simpa [mul_one] using (hasDerivAt_id y).const_mul C₁
    exact ((h1.sub h2).sub_const (μ.real (Iic y)))
  have hd_lhs : HasDerivAt (fun t ↦ ε ^ 2 * iteratedDeriv 2 (invDefVal hlam h) t) (S y - C₁) y :=
    hd_rhs.congr_of_eventuallyEq hev
  have hε2_ne : ε ^ 2 ≠ 0 := (sq_pos_of_pos hε).ne'
  have hd2 : HasDerivAt (iteratedDeriv 2 (invDefVal hlam h)) ((ε ^ 2)⁻¹ * (S y - C₁)) y := by
    have hmul := hd_lhs.const_mul (ε ^ 2)⁻¹
    refine hmul.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
    simp [inv_mul_cancel_left₀ hε2_ne]
  have hd3 : iteratedDeriv 3 (invDefVal hlam h) y = (ε ^ 2)⁻¹ * (S y - C₁) := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, hd2.deriv]
  rw [hd3, mul_inv_cancel_left₀ hε2_ne]

/-- **Proposition 2.2 (interior `C⁴` regularity)**: on any open connected subset
`G ⊆ goodSet hlam h`, the equilibrium inverse deformation `invDefVal hlam h` is `C⁴`. -/
theorem contDiffOn_four_goodSet_of_isMeasureEquilibrium {ε : ℝ} (hε : 0 < ε) {W_star : ℝ → ℝ}
    (hWs : ContDiff ℝ 2 W_star) (hlam : 0 < lam) {h : BarH2 lam} {μ : Measure ℝ}
    (hm : IsMeasureEquilibrium ε W_star hlam h μ) {G : Set ℝ}
    (hG_sub : G ⊆ goodSet hlam h) (hG_open : IsOpen G) (hG_conn : IsPreconnected G) :
    ContDiffOn ℝ 4 (invDefVal hlam h) G := by
  have hG_Ioo : G ⊆ Ioo 0 lam := by
    rw [← interior_Icc]
    exact hG_open.subset_interior_iff.2 (hG_sub.trans (goodSet_subset_Icc hlam h))
  have hc2 : ContDiffOn ℝ 2 (invDefVal hlam h) G :=
    (contDiffOn_two_Icc_of_isMeasureEquilibrium hε hWs hlam hm).mono
      (hG_Ioo.trans Ioo_subset_Icc_self)
  have hc1_d1 : ContDiffOn ℝ 1 (deriv (invDefVal hlam h)) G :=
    hc2.deriv_of_isOpen hG_open (m := 1) le_rfl
  have hstrain_c1 : ContDiffOn ℝ 1 (invDefStrain hlam h) G :=
    hc1_d1.congr fun t ht ↦ (hasDerivAt_invDefVal hlam h (hG_Ioo ht)).deriv.symm
  have hS'_c1 : ContDiff ℝ 1 (invStress W_star) := by
    rw [invStress_def W_star]
    exact ContDiff.deriv' (n := 1) hWs
  let R : ℝ → ℝ := fun t ↦
    (ε ^ 2)⁻¹ * (invStress W_star (invDefStrain hlam h t) - duBoisReymondConst W_star hlam h μ)
  have hR_c1 : ContDiffOn ℝ 1 R G :=
    contDiffOn_const.mul ((hS'_c1.comp_contDiffOn hstrain_c1).sub contDiffOn_const)
  have hd3_c1 : ContDiffOn ℝ 1 (iteratedDeriv 3 (invDefVal hlam h)) G := by
    refine hR_c1.congr fun t ht ↦ ?_
    have hid := iteratedDeriv_three_eq_on_goodSet hε hWs hlam hm hG_sub hG_open hG_conn ht
    dsimp [R]
    rw [← hid, inv_mul_cancel_left₀ (sq_pos_of_pos hε).ne']
  have hdiff_0 : DifferentiableOn ℝ (invDefVal hlam h) G := hc2.differentiableOn (by norm_num)
  have hdiff_1 : DifferentiableOn ℝ (deriv (invDefVal hlam h)) G :=
    hc1_d1.differentiableOn one_ne_zero
  have hdiff_2 : DifferentiableOn ℝ (iteratedDeriv 2 (invDefVal hlam h)) G := by
    intro y hy
    let S : ℝ → ℝ := fun t ↦ invStress W_star (invDefStrain hlam h t)
    have hS_cont : Continuous S := (continuous_invStress hWs).comp (continuous_invDefStrain hlam h)
    let C₁ : ℝ := duBoisReymondConst W_star hlam h μ
    let rhs : ℝ → ℝ := fun t ↦ (∫ ξ in (0 : ℝ)..t, S ξ) - C₁ * t - μ.real (Iic y)
    have hev : (fun t ↦ ε ^ 2 * iteratedDeriv 2 (invDefVal hlam h) t) =ᶠ[𝓝 y] rhs := by
      filter_upwards [hG_open.mem_nhds hy] with t ht
      have htIoo := hG_Ioo ht
      have hEL := integrated_eulerLagrange_Icc_of_isMeasureEquilibrium hε hWs hlam hm
        (Ioo_subset_Icc_self htIoo)
      rw [← iteratedDeriv_two_eq_iteratedDerivWithin_Icc hlam h htIoo,
        measureReal_Iic_eq_on_preconnected_goodSet hm hG_sub hG_conn hy ht] at hEL
      exact hEL
    have hd_rhs : HasDerivAt rhs (S y - C₁) y := by
      have h1 := intervalIntegral.integral_hasDerivAt_right (hS_cont.intervalIntegrable 0 y)
        (hS_cont.stronglyMeasurableAtFilter volume (𝓝 y)) hS_cont.continuousAt
      have h2 : HasDerivAt (fun t : ℝ ↦ C₁ * t) C₁ y := by
        simpa [mul_one] using (hasDerivAt_id y).const_mul C₁
      exact (h1.sub h2).sub_const (μ.real (Iic y))
    have hε2_ne : ε ^ 2 ≠ 0 := (sq_pos_of_pos hε).ne'
    have hd2 : HasDerivAt (iteratedDeriv 2 (invDefVal hlam h)) ((ε ^ 2)⁻¹ * (S y - C₁)) y := by
      have hmul := (hd_rhs.congr_of_eventuallyEq hev).const_mul (ε ^ 2)⁻¹
      refine hmul.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
      simp [inv_mul_cancel_left₀ hε2_ne]
    exact hd2.differentiableAt.differentiableWithinAt
  have hcd2_d2 : ContDiffOn ℝ 2 (iteratedDeriv 2 (invDefVal hlam h)) G := by
    rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hG_open]
    refine ⟨hdiff_2, by simp, ?_⟩
    rw [(iteratedDeriv_succ (n := 2)).symm]
    exact hd3_c1
  have hcd3_d1 : ContDiffOn ℝ 3 (deriv (invDefVal hlam h)) G := by
    rw [show (3 : ℕ∞ω) = 2 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hG_open]
    refine ⟨hdiff_1, by simp, ?_⟩
    have heq : deriv (deriv (invDefVal hlam h)) = iteratedDeriv 2 (invDefVal hlam h) :=
      (congrArg deriv iteratedDeriv_one.symm).trans (iteratedDeriv_succ (n := 1)).symm
    rw [heq]
    exact hcd2_d2
  rw [show (4 : ℕ∞ω) = 3 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hG_open]
  exact ⟨hdiff_0, by simp, hcd3_d1⟩

/-- **Proposition 2.2 (`C⁴` regularity for variational equilibria)**: on any open connected subset
`G ⊆ goodSet hlam h`, every variational equilibrium `h` is `C⁴`. -/
theorem contDiffOn_four_goodSet_of_isEquilibrium {ε : ℝ} (hε : 0 < ε) {W_star : ℝ → ℝ}
    (hWs : ContDiff ℝ 2 W_star) (hlam : 0 < lam) {h : BarH2 lam}
    (heq : IsEquilibrium ε W_star hlam h) {G : Set ℝ}
    (hG_sub : G ⊆ goodSet hlam h) (hG_open : IsOpen G) (hG_conn : IsPreconnected G) :
    ContDiffOn ℝ 4 (invDefVal hlam h) G := by
  obtain ⟨μ, hm⟩ := (isEquilibrium_iff_exists_measureEquilibrium ε hWs hlam h).1 heq
  exact contDiffOn_four_goodSet_of_isMeasureEquilibrium hε hWs hlam hm hG_sub hG_open hG_conn

/-- **Proposition 2.2 (fourth-order Euler–Lagrange ODE `\eqref{prop1}`)**: for every `y ∈ G`,
`ε ^ 2 * h^{(4)}(y) - M*(h'(y)) * h''(y) = 0`. -/
theorem iteratedDeriv_four_ode_on_goodSet {ε : ℝ} (hε : 0 < ε) {W_star : ℝ → ℝ}
    (hWs : ContDiff ℝ 2 W_star) (hlam : 0 < lam) {h : BarH2 lam} {μ : Measure ℝ}
    (hm : IsMeasureEquilibrium ε W_star hlam h μ) {G : Set ℝ}
    (hG_sub : G ⊆ goodSet hlam h) (hG_open : IsOpen G) (hG_conn : IsPreconnected G)
    {y : ℝ} (hy : y ∈ G) :
    ε ^ 2 * iteratedDeriv 4 (invDefVal hlam h) y -
      invModulus W_star (invDefStrain hlam h y) * iteratedDeriv 2 (invDefVal hlam h) y = 0 := by
  have hG_Ioo : G ⊆ Ioo 0 lam := by
    rw [← interior_Icc]
    exact hG_open.subset_interior_iff.2 (hG_sub.trans (goodSet_subset_Icc hlam h))
  have hc4 := contDiffOn_four_goodSet_of_isMeasureEquilibrium hε hWs hlam hm hG_sub hG_open hG_conn
  have hdiff3 : DifferentiableAt ℝ (iteratedDeriv 3 (invDefVal hlam h)) y := by
    have hcd1 : ContDiffOn ℝ 1 (iteratedDeriv 3 (invDefVal hlam h)) G := by
      have h1 := hc4.deriv_of_isOpen hG_open (m := 3) le_rfl
      have h2 := h1.deriv_of_isOpen hG_open (m := 2) le_rfl
      have h3 := h2.deriv_of_isOpen hG_open (m := 1) le_rfl
      have heq3 : deriv (deriv (deriv (invDefVal hlam h))) =
          iteratedDeriv 3 (invDefVal hlam h) := by
        ext t
        rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_succ,
          iteratedDeriv_one]
      rwa [heq3] at h3
    exact (hcd1.contDiffAt (hG_open.mem_nhds hy)).differentiableAt one_ne_zero
  have hd_lhs : HasDerivAt (fun t ↦ ε ^ 2 * iteratedDeriv 3 (invDefVal hlam h) t)
      (ε ^ 2 * iteratedDeriv 4 (invDefVal hlam h) y) y := by
    have hmul := hdiff3.hasDerivAt.const_mul (ε ^ 2)
    have h4 : iteratedDeriv 4 (invDefVal hlam h) y =
        deriv (iteratedDeriv 3 (invDefVal hlam h)) y := by
      rw [show (4 : ℕ) = 3 + 1 from rfl, iteratedDeriv_succ]
    rwa [h4]
  have hd_strain := hasDerivAt_invDefStrain_of_contDiffOn_two hε hWs hlam hm (hG_Ioo hy)
  have hd_rhs : HasDerivAt
      (fun t ↦ invStress W_star (invDefStrain hlam h t) - duBoisReymondConst W_star hlam h μ)
      (invModulus W_star (invDefStrain hlam h y) * iteratedDeriv 2 (invDefVal hlam h) y) y :=
    ((hasDerivAt_invStress_invModulus hWs (invDefStrain hlam h y)).comp y hd_strain).sub_const _
  have hev : (fun t ↦ ε ^ 2 * iteratedDeriv 3 (invDefVal hlam h) t) =ᶠ[𝓝 y]
      fun t ↦ invStress W_star (invDefStrain hlam h t) - duBoisReymondConst W_star hlam h μ := by
    filter_upwards [hG_open.mem_nhds hy] with t ht
    exact iteratedDeriv_three_eq_on_goodSet hε hWs hlam hm hG_sub hG_open hG_conn ht
  have heq_deriv := (hd_lhs.congr_of_eventuallyEq hev.symm).unique hd_rhs
  linarith

/-! ### 2. Broken-Interval Measure Density, `C₁ < S*(0)`, and Jump Discontinuity (Theorem 2.1) -/

private lemma mem_Ioo_zero_lam_of_subset_Icc {a b y : ℝ} (hsub : Ioo a b ⊆ Icc 0 lam)
    (hy : y ∈ Ioo a b) : y ∈ Ioo 0 lam := by
  have hz₁ : (a + y) / 2 ∈ Ioo a b := ⟨by linarith [hy.1], by linarith [hy.1, hy.2]⟩
  have hz₂ : (y + b) / 2 ∈ Ioo a b := ⟨by linarith [hy.1, hy.2], by linarith [hy.2]⟩
  exact ⟨lt_of_le_of_lt (hsub hz₁).1 (by linarith [hy.1]),
    lt_of_lt_of_le (by linarith [hy.2]) (hsub hz₂).2⟩

/-- On any open subinterval `Ioo a b ⊆ brokenSet hlam h`, the second derivative
`iteratedDeriv 2 (invDefVal hlam h)` vanishes identically. -/
theorem iteratedDeriv_two_eq_zero_of_subset_brokenSet (hlam : 0 < lam) {h : BarH2 lam}
    {a b : ℝ} (hab : Ioo a b ⊆ brokenSet hlam h) {y : ℝ} (hy : y ∈ Ioo a b) :
    iteratedDeriv 2 (invDefVal hlam h) y = 0 := by
  have hy_Ioo : y ∈ Ioo 0 lam :=
    mem_Ioo_zero_lam_of_subset_Icc (hab.trans (brokenSet_subset_Icc hlam h)) hy
  have hnhds1 : deriv (invDefVal hlam h) =ᶠ[𝓝 y] invDefStrain hlam h :=
    Filter.eventuallyEq_of_mem (Ioo_mem_nhds hy_Ioo.1 hy_Ioo.2) fun t ht ↦
      (hasDerivAt_invDefVal hlam h ht).deriv
  have hnhds2 : invDefStrain hlam h =ᶠ[𝓝 y] fun _ ↦ 0 :=
    Filter.eventuallyEq_of_mem (Ioo_mem_nhds hy.1 hy.2) fun t ht ↦
      ((mem_brokenSet_iff hlam h t).1 (hab ht)).2
  rw [iteratedDeriv_succ, iteratedDeriv_one, (hnhds1.trans hnhds2).deriv_eq, deriv_const]

/-- On any open subinterval `Ioo a b ⊆ brokenSet hlam h`, the third derivative
`iteratedDeriv 3 (invDefVal hlam h)` vanishes identically. -/
theorem iteratedDeriv_three_eq_zero_of_subset_brokenSet (hlam : 0 < lam) {h : BarH2 lam}
    {a b : ℝ} (hab : Ioo a b ⊆ brokenSet hlam h) {y : ℝ} (hy : y ∈ Ioo a b) :
    iteratedDeriv 3 (invDefVal hlam h) y = 0 := by
  have hnhds : iteratedDeriv 2 (invDefVal hlam h) =ᶠ[𝓝 y] fun _ ↦ 0 :=
    Filter.eventuallyEq_of_mem (Ioo_mem_nhds hy.1 hy.2) fun t ht ↦
      iteratedDeriv_two_eq_zero_of_subset_brokenSet hlam hab ht
  rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, hnhds.deriv_eq, deriv_const]

/-- On any open subinterval `Ioo a b ⊆ brokenSet hlam h`,
`μ.real (Ioc u v) = (S*(0) - C₁) * (v - u)` for all `a < u ≤ v < b`. -/
theorem measureReal_Ioc_eq_of_subset_brokenSet {ε : ℝ} (hε : 0 < ε) {W_star : ℝ → ℝ}
    (hWs : ContDiff ℝ 2 W_star) (hlam : 0 < lam) {h : BarH2 lam} {μ : Measure ℝ}
    (hm : IsMeasureEquilibrium ε W_star hlam h μ) {a b u v : ℝ}
    (hab : Ioo a b ⊆ brokenSet hlam h) (hau : a < u) (huv : u ≤ v) (hvb : v < b) :
    μ.real (Ioc u v) =
      (invStress W_star 0 - duBoisReymondConst W_star hlam h μ) * (v - u) := by
  obtain ⟨-, hμ_fin, -, -, -⟩ := (isMeasureEquilibrium_def ε W_star hlam h μ).1 hm
  have _ : IsFiniteMeasure μ := hμ_fin
  have hu_mem : u ∈ Ioo a b := ⟨hau, huv.trans_lt hvb⟩
  have hv_mem : v ∈ Ioo a b := ⟨hau.trans_le huv, hvb⟩
  have hIoo_sub : Ioo a b ⊆ Icc 0 lam := hab.trans (brokenSet_subset_Icc hlam h)
  have hu_Ioo : u ∈ Ioo 0 lam := mem_Ioo_zero_lam_of_subset_Icc hIoo_sub hu_mem
  have hv_Ioo : v ∈ Ioo 0 lam := mem_Ioo_zero_lam_of_subset_Icc hIoo_sub hv_mem
  let S : ℝ → ℝ := fun ξ ↦ invStress W_star (invDefStrain hlam h ξ)
  have hS_cont : Continuous S := (continuous_invStress hWs).comp (continuous_invDefStrain hlam h)
  let C₁ := duBoisReymondConst W_star hlam h μ
  have hEL_u := integrated_eulerLagrange_Icc_of_isMeasureEquilibrium hε hWs hlam hm
    (Ioo_subset_Icc_self hu_Ioo)
  have hEL_v := integrated_eulerLagrange_Icc_of_isMeasureEquilibrium hε hWs hlam hm
    (Ioo_subset_Icc_self hv_Ioo)
  rw [← iteratedDeriv_two_eq_iteratedDerivWithin_Icc hlam h hu_Ioo,
    iteratedDeriv_two_eq_zero_of_subset_brokenSet hlam hab hu_mem, mul_zero] at hEL_u
  rw [← iteratedDeriv_two_eq_iteratedDerivWithin_Icc hlam h hv_Ioo,
    iteratedDeriv_two_eq_zero_of_subset_brokenSet hlam hab hv_mem, mul_zero] at hEL_v
  have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hS_cont.intervalIntegrable 0 u) (hS_cont.intervalIntegrable u v)
  have hint_uv : ∫ ξ in u..v, S ξ = invStress W_star 0 * (v - u) := by
    have hcongr : ∫ ξ in u..v, S ξ = ∫ _ in u..v, invStress W_star 0 := by
      refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
      rw [uIcc_of_le huv] at hξ
      have hξ_mem : ξ ∈ Ioo a b := ⟨hau.trans_le hξ.1, hξ.2.trans_lt hvb⟩
      dsimp [S]
      rw [((mem_brokenSet_iff hlam h ξ).1 (hab hξ_mem)).2]
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  have hu_split : Iic v = Iic u ∪ Ioc u v := (Iic_union_Ioc_eq_Iic huv).symm
  have hdisj : Disjoint (Iic u) (Ioc u v) :=
    Set.disjoint_left.2 fun _ hz1 hz2 ↦ hz2.1.not_ge hz1
  rw [hu_split, measureReal_union hdisj measurableSet_Ioc] at hEL_v
  dsimp [S, C₁] at hEL_u hEL_v hadj hint_uv
  linarith

/-- On any open subinterval `Ioo a b ⊆ brokenSet hlam h`, the equilibrium measure restricts to
`ENNReal.ofReal (S*(0) - C₁) • volume.restrict (Ioo a b)`. -/
theorem measure_restrict_Ioo_eq_of_subset_brokenSet {ε : ℝ} (hε : 0 < ε) {W_star : ℝ → ℝ}
    (hWs : ContDiff ℝ 2 W_star) (hlam : 0 < lam) {h : BarH2 lam} {μ : Measure ℝ}
    (hm : IsMeasureEquilibrium ε W_star hlam h μ) {a b : ℝ}
    (hab : Ioo a b ⊆ brokenSet hlam h) :
    μ.restrict (Ioo a b) =
      ENNReal.ofReal (invStress W_star 0 - duBoisReymondConst W_star hlam h μ) •
        volume.restrict (Ioo a b) := by
  rcases le_or_gt b a with hba | hab_lt
  · rw [Ioo_eq_empty_of_le hba, Measure.restrict_empty, Measure.restrict_empty, smul_zero]
  · obtain ⟨-, hμ_fin, -, -, -⟩ := (isMeasureEquilibrium_def ε W_star hlam h μ).1 hm
    have _ : IsFiniteMeasure μ := hμ_fin
    have _ : IsFiniteMeasure (volume.restrict (Ioo a b)) := ⟨by simp⟩
    let c : ℝ := invStress W_star 0 - duBoisReymondConst W_star hlam h μ
    have hc_nonneg : 0 ≤ c := by
      let u := (2 * a + b) / 3
      let v := (a + 2 * b) / 3
      have hau : a < u := by dsimp [u]; linarith
      have huv : u < v := by dsimp [u, v]; linarith
      have hvb : v < b := by dsimp [v]; linarith
      have h1 := measureReal_Ioc_eq_of_subset_brokenSet hε hWs hlam hm hab hau huv.le hvb
      have hpos : 0 < v - u := sub_pos.2 huv
      exact nonneg_of_mul_nonneg_left (h1 ▸ measureReal_nonneg) hpos
    refine Measure.ext_of_Ioc _ _ fun u v _ ↦ ?_
    simp only [Measure.restrict_apply measurableSet_Ioc, smul_apply, smul_eq_mul]
    let u' := max a u
    let v' := min b v
    rcases le_or_gt v' u' with hvu' | huv'
    · have hemp : Ioc u v ∩ Ioo a b = ∅ := by
        ext x; simp only [mem_inter_iff, mem_Ioc, mem_Ioo, mem_empty_iff_false, iff_false, not_and]
        intro ⟨hux, hxv⟩ hax hxb
        have h1 : u' < x := max_lt hax hux
        have h2 : x ≤ v' := le_min hxb.le hxv
        linarith
      rw [hemp, measure_empty, measure_empty, mul_zero]
    · have hsub1 : Ioo u' v' ⊆ Ioc u v ∩ Ioo a b := fun x ⟨hx1, hx2⟩ ↦
        ⟨⟨(max_lt_iff.1 hx1).2, (lt_min_iff.1 hx2).2.le⟩,
         ⟨(max_lt_iff.1 hx1).1, (lt_min_iff.1 hx2).1⟩⟩
      have hsub2 : Ioc u v ∩ Ioo a b ⊆ Ioc u' v' := fun x ⟨⟨hux, hxv⟩, hax, hxb⟩ ↦
        ⟨max_lt hax hux, le_min hxb.le hxv⟩
      have hIoc_eq_Ioo_μ : μ (Ioc u' v') = μ (Ioo u' v') := by
        have hu_split : Ioc u' v' = Ioo u' v' ∪ {v'} := by
          ext x; simp only [mem_Ioc, mem_union, mem_Ioo, mem_singleton_iff]
          refine ⟨fun ⟨h1, h2⟩ ↦ (lt_or_eq_of_le h2).imp (fun hlt ↦ ⟨h1, hlt⟩) id,
            fun h ↦ ?_⟩
          rcases h with hx | rfl
          · exact ⟨hx.1, hx.2.le⟩
          · exact ⟨huv', le_rfl⟩
        have hdisj : Disjoint (Ioo u' v') ({v'} : Set ℝ) :=
          Set.disjoint_singleton_right.2 fun (hx : v' ∈ Ioo u' v') ↦ lt_irrefl v' hx.2
        rw [hu_split, measure_union hdisj (measurableSet_singleton v'),
          measure_singleton_eq_zero_of_isMeasureEquilibrium hε hWs hlam hm v', add_zero]
      have hIoc_eq_Ioo_vol : volume (Ioc u' v') = volume (Ioo u' v') := by
        rw [Real.volume_Ioc, Real.volume_Ioo]
      have hμ_sand : μ (Ioc u v ∩ Ioo a b) = μ (Ioo u' v') :=
        le_antisymm (hIoc_eq_Ioo_μ ▸ measure_mono hsub2) (measure_mono hsub1)
      have hvol_sand : volume (Ioc u v ∩ Ioo a b) = volume (Ioo u' v') :=
        le_antisymm (hIoc_eq_Ioo_vol ▸ measure_mono hsub2) (measure_mono hsub1)
      rw [hμ_sand, hvol_sand]
      have hu'_ge : a ≤ u' := le_max_left a u
      have hv'_le : v' ≤ b := min_le_left b v
      let uSeq : ℕ → ℝ := fun n ↦ u' + (v' - u') / ((n : ℝ) + 3)
      let vSeq : ℕ → ℝ := fun n ↦ v' - (v' - u') / ((n : ℝ) + 3)
      have hstep_pos : ∀ n : ℕ, 0 < (v' - u') / ((n : ℝ) + 3) := fun n ↦
        div_pos (sub_pos.2 huv') (by positivity)
      have huv_seq : ∀ n : ℕ, uSeq n ≤ vSeq n := fun n ↦ by
        have hle : (v' - u') / ((n : ℝ) + 3) ≤ (v' - u') / 3 :=
          div_le_div_of_nonneg_left (sub_nonneg.2 huv'.le) (by norm_num) (by linarith)
        dsimp [uSeq, vSeq]; linarith
      have hmono : Monotone fun n : ℕ ↦ Ioc (uSeq n) (vSeq n) := fun m n hmn ↦ by
        have hle : (v' - u') / ((n : ℝ) + 3) ≤ (v' - u') / ((m : ℝ) + 3) :=
          div_le_div_of_nonneg_left (sub_nonneg.2 huv'.le) (by positivity)
            (by exact_mod_cast Nat.add_le_add_right hmn 3)
        exact Ioc_subset_Ioc (by dsimp [uSeq]; linarith) (by dsimp [vSeq]; linarith)
      have hunion : (⋃ n : ℕ, Ioc (uSeq n) (vSeq n)) = Ioo u' v' := by
        ext x; simp only [mem_iUnion, mem_Ioc, mem_Ioo]
        refine ⟨fun ⟨n, h1, h2⟩ ↦ ⟨lt_trans (lt_add_of_pos_right u' (hstep_pos n)) h1,
          lt_of_le_of_lt h2 (sub_lt_self v' (hstep_pos n))⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
        let δ := min (x - u') (v' - x)
        have hδ : 0 < δ := lt_min (sub_pos.2 h1) (sub_pos.2 h2)
        obtain ⟨n, hn⟩ := exists_nat_gt ((v' - u') / δ)
        have hden_pos : (0 : ℝ) < (n : ℝ) + 3 := by positivity
        have hlt_δ : (v' - u') / ((n : ℝ) + 3) < δ := by
          rw [div_lt_iff₀ hden_pos]
          have h1' := (div_lt_iff₀ hδ).1 hn
          nlinarith
        refine ⟨n, ?_, ?_⟩
        · dsimp [uSeq]; linarith [min_le_left (x - u') (v' - x)]
        · dsimp [vSeq]; linarith [min_le_right (x - u') (v' - x)]
      have hlim_μ := tendsto_measure_iUnion_atTop (μ := μ) hmono
      have hlim_vol := tendsto_measure_iUnion_atTop (μ := volume) hmono
      rw [hunion] at hlim_μ hlim_vol
      have heq_n : ∀ n : ℕ, μ (Ioc (uSeq n) (vSeq n)) =
          ENNReal.ofReal c * volume (Ioc (uSeq n) (vSeq n)) := fun n ↦ by
        have hreal := measureReal_Ioc_eq_of_subset_brokenSet hε hWs hlam hm hab
          (lt_of_le_of_lt hu'_ge (lt_add_of_pos_right u' (hstep_pos n))) (huv_seq n)
          (lt_of_lt_of_le (sub_lt_self v' (hstep_pos n)) hv'_le)
        rw [← ENNReal.ofReal_toReal (measure_ne_top μ _), Real.volume_Ioc,
          ← ENNReal.ofReal_mul hc_nonneg]
        congr 1
      have hlim_rhs : Tendsto (fun n : ℕ ↦ ENNReal.ofReal c * volume (Ioc (uSeq n) (vSeq n)))
          atTop (𝓝 (ENNReal.ofReal c * volume (Ioo u' v'))) :=
        ENNReal.Tendsto.const_mul hlim_vol (Or.inr ENNReal.ofReal_ne_top)
      exact tendsto_nhds_unique hlim_μ (hlim_rhs.congr fun n ↦ (heq_n n).symm)

/-- Whenever `brokenSet hlam h` contains a nonempty open interval `(a, b)`, the global constant
satisfies `duBoisReymondConst W_star hlam h μ ≤ invStress W_star 0`. -/
theorem duBoisReymondConst_le_invStress_zero_of_subset_brokenSet {ε : ℝ} (hε : 0 < ε)
    {W_star : ℝ → ℝ} (hWs : ContDiff ℝ 2 W_star) (hlam : 0 < lam) {h : BarH2 lam}
    {μ : Measure ℝ} (hm : IsMeasureEquilibrium ε W_star hlam h μ) {a b : ℝ} (hab_lt : a < b)
    (hab : Ioo a b ⊆ brokenSet hlam h) :
    duBoisReymondConst W_star hlam h μ ≤ invStress W_star 0 := by
  obtain ⟨-, hμ_fin, -, -, -⟩ := (isMeasureEquilibrium_def ε W_star hlam h μ).1 hm
  have _ : IsFiniteMeasure μ := hμ_fin
  let u := (2 * a + b) / 3
  let v := (a + 2 * b) / 3
  have hau : a < u := by dsimp [u]; linarith
  have huv : u < v := by dsimp [u, v]; linarith
  have hvb : v < b := by dsimp [v]; linarith
  have h1 := measureReal_Ioc_eq_of_subset_brokenSet hε hWs hlam hm hab hau huv.le hvb
  have hpos : 0 < v - u := sub_pos.2 huv
  have hnn : 0 ≤ invStress W_star 0 - duBoisReymondConst W_star hlam h μ :=
    nonneg_of_mul_nonneg_left (h1 ▸ measureReal_nonneg) hpos
  linarith

/-- Piecewise-constant Radon–Nikodym density `dμ / dy` of the equilibrium measure `μ` on `[0, lam]`:
equal to `0` on `goodSet hlam h` and `S*(0) - C₁` on `brokenSet hlam h`. -/
def measureDensity (W_star : ℝ → ℝ) (hlam : 0 < lam) (h : BarH2 lam) (μ : Measure ℝ) (y : ℝ) : ℝ :=
  (brokenSet hlam h).indicator
    (fun _ ↦ invStress W_star 0 - duBoisReymondConst W_star hlam h μ) y

theorem measureDensity_def (W_star : ℝ → ℝ) (hlam : 0 < lam) (h : BarH2 lam) (μ : Measure ℝ)
    (y : ℝ) :
    measureDensity W_star hlam h μ y =
      (brokenSet hlam h).indicator
        (fun _ ↦ invStress W_star 0 - duBoisReymondConst W_star hlam h μ) y := by rfl

@[simp, grind =]
theorem measureDensity_of_mem_brokenSet (W_star : ℝ → ℝ) (hlam : 0 < lam) (h : BarH2 lam)
    (μ : Measure ℝ) {y : ℝ} (hy : y ∈ brokenSet hlam h) :
    measureDensity W_star hlam h μ y =
      invStress W_star 0 - duBoisReymondConst W_star hlam h μ := by
  rw [measureDensity_def, Set.indicator_of_mem hy]

@[simp, grind =]
theorem measureDensity_of_mem_goodSet (W_star : ℝ → ℝ) (hlam : 0 < lam) (h : BarH2 lam)
    (μ : Measure ℝ) {y : ℝ} (hy : y ∈ goodSet hlam h) :
    measureDensity W_star hlam h μ y = 0 := by
  rw [measureDensity_def,
    Set.indicator_of_notMem (disjoint_right.mp (disjoint_brokenSet_goodSet hlam h) hy)]

theorem measureDensity_of_notMem_brokenSet (W_star : ℝ → ℝ) (hlam : 0 < lam) (h : BarH2 lam)
    (μ : Measure ℝ) {y : ℝ} (hy : y ∉ brokenSet hlam h) :
    measureDensity W_star hlam h μ y = 0 := by
  rw [measureDensity_def, Set.indicator_of_notMem hy]

/-- Every point of `brokenSet hlam h \ interior (brokenSet hlam h)` is either a crack face or one
of the endpoints `0, lam`. -/
private lemma brokenSet_diff_interior_subset (hlam : 0 < lam) (h : BarH2 lam) :
    brokenSet hlam h \ interior (brokenSet hlam h) ⊆ crackFaces hlam h ∪ {0, lam} := by
  intro y ⟨hyB, hy_not_int⟩
  obtain ⟨hyIcc, hy0⟩ := (mem_brokenSet_iff hlam h y).1 hyB
  rcases eq_or_lt_of_le hyIcc.1 with rfl | hy_gt
  · exact Or.inr (Or.inl rfl)
  · rcases eq_or_lt_of_le hyIcc.2 with rfl | hy_lt
    · exact Or.inr (Or.inr rfl)
    · refine Or.inl
        ((mem_crackFaces_iff hlam h y).2 ⟨hyIcc, hy0, fun ⟨α, hα, hall⟩ ↦ hy_not_int ?_⟩)
      let δ := min α (min y (lam - y))
      have hδ : 0 < δ := lt_min hα (lt_min hy_gt (sub_pos.2 hy_lt))
      refine mem_interior.2 ⟨Ioo (y - δ) (y + δ), fun z hz ↦ ?_, isOpen_Ioo,
        ⟨by linarith, by linarith⟩⟩
      have hzIcc : z ∈ Icc 0 lam :=
        ⟨by linarith [hz.1, min_le_right α (min y (lam - y)), min_le_left y (lam - y)],
         by linarith [hz.2, min_le_right α (min y (lam - y)), min_le_right y (lam - y)]⟩
      refine (mem_brokenSet_iff hlam h z).2 ⟨hzIcc, hall z ⟨⟨?_, ?_⟩, hzIcc⟩⟩
      · linarith [hz.1, min_le_left α (min y (lam - y))]
      · linarith [hz.2, min_le_left α (min y (lam - y))]

/-- **Radon–Nikodym representation of `μ` on `[0, lam]`**: under `HasNondegenerateCracks`,
`μ` is absolutely continuous with respect to Lebesgue measure on `(0, lam)` with density
`measureDensity W_star hlam h μ`. -/
theorem withDensity_measureDensity_eq {ε : ℝ} (hε : 0 < ε) {W_star : ℝ → ℝ}
    (hWs : ContDiff ℝ 2 W_star) (hlam : 0 < lam) {h : BarH2 lam} {μ : Measure ℝ}
    (hm : IsMeasureEquilibrium ε W_star hlam h μ) (hnd : HasNondegenerateCracks hlam h) :
    (volume.restrict (Ioo 0 lam)).withDensity
      (fun y ↦ ENNReal.ofReal (measureDensity W_star hlam h μ y)) = μ := by
  obtain ⟨-, hμ_fin, -, hμ_supp, -⟩ := (isMeasureEquilibrium_def ε W_star hlam h μ).1 hm
  have _ : IsFiniteMeasure μ := hμ_fin
  let B := brokenSet hlam h
  let intB := interior B
  let bdryB := B \ intB
  have hbdry_fin : bdryB.Finite :=
    ((finite_crackFaces_of_hasNondegenerateCracks hlam hnd).union
      (Set.finite_singleton 0 |>.union (Set.finite_singleton lam))).subset
      (brokenSet_diff_interior_subset hlam h)
  have _ : NullSingletonClass μ :=
    ⟨measure_singleton_eq_zero_of_isMeasureEquilibrium hε hWs hlam hm⟩
  have hμ_bdry : μ bdryB = 0 := hbdry_fin.measure_zero μ
  have hvol_bdry : volume bdryB = 0 := hbdry_fin.measure_zero volume
  have hμ_compl : μ Bᶜ = 0 :=
    measure_mono_null (compl_subset_compl.2 hμ_supp) Measure.measure_compl_support
  let c := invStress W_star 0 - duBoisReymondConst W_star hlam h μ
  let ν := (volume.restrict (Ioo 0 lam)).withDensity
    (fun y ↦ ENNReal.ofReal (measureDensity W_star hlam h μ y))
  have hintB_sub_Ioo : intB ⊆ Ioo 0 lam := by
    rw [← interior_Icc]
    exact isOpen_interior.subset_interior_iff.2
      (interior_subset.trans (brokenSet_subset_Icc hlam h))
  -- Both `ν` and `μ` agree on `intB`.
  have hintB_eq : ν.restrict intB = μ.restrict intB := by
    have hν_intB : ν.restrict intB = ENNReal.ofReal c • volume.restrict intB := by
      refine Measure.ext fun s hs ↦ ?_
      dsimp [ν]
      rw [Measure.restrict_apply hs, withDensity_apply _ (hs.inter isOpen_interior.measurableSet),
        smul_apply, Measure.restrict_apply hs, smul_eq_mul,
        Measure.restrict_restrict_of_subset (inter_subset_right.trans hintB_sub_Ioo)]
      have hcongr : (fun y ↦ ENNReal.ofReal (measureDensity W_star hlam h μ y)) =ᵐ[
          volume.restrict (s ∩ intB)] fun _ ↦ ENNReal.ofReal c := by
        filter_upwards [ae_restrict_mem (hs.inter isOpen_interior.measurableSet)] with y hy
        rw [measureDensity_of_mem_brokenSet W_star hlam h μ (interior_subset hy.2)]
      rw [lintegral_congr_ae hcongr, lintegral_const, Measure.restrict_apply_univ]
    rw [hν_intB]
    let P := {p : ℚ × ℚ // Ioo (p.1 : ℝ) (p.2 : ℝ) ⊆ intB}
    have hcov : (⋃ p : P, Ioo (p.1.1 : ℝ) (p.1.2 : ℝ)) = intB := by
      ext y; simp only [mem_iUnion]
      refine ⟨fun ⟨p, hy⟩ ↦ p.2 hy, fun hy ↦ ?_⟩
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior y hy
      obtain ⟨q₁, hq₁_lo, hq₁_hi⟩ := exists_rat_btwn (by linarith : y - r < y)
      obtain ⟨q₂, hq₂_lo, hq₂_hi⟩ := exists_rat_btwn (by linarith : y < y + r)
      refine ⟨⟨(q₁, q₂), fun z hz ↦ hball ?_⟩, ⟨hq₁_hi, hq₂_lo⟩⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
    refine Measure.ext fun s hs ↦ ?_
    have hs_eq : s ∩ intB = ⋃ p : P, (s ∩ Ioo (p.1.1 : ℝ) (p.1.2 : ℝ)) := by
      rw [← inter_iUnion, hcov]
    rw [smul_apply, Measure.restrict_apply hs, Measure.restrict_apply hs, smul_eq_mul, hs_eq]
    have hsub_eq : ∀ {E : Set ℝ} {p : P}, MeasurableSet E →
        E ⊆ Ioo (p.1.1 : ℝ) (p.1.2 : ℝ) →
        ENNReal.ofReal c * volume E = μ E := fun {E} {p} hE hE_sub ↦ by
      have hres := measure_restrict_Ioo_eq_of_subset_brokenSet hε hWs hlam hm
        (p.2.trans interior_subset)
      have h1 := congrArg (fun m : Measure ℝ ↦ m E) hres
      simp only [Measure.restrict_apply hE, inter_eq_left.2 hE_sub, smul_apply, smul_eq_mul] at h1
      exact h1.symm
    have hpiece : ∀ t : Finset P,
        ENNReal.ofReal c * volume (⋃ p ∈ t, (s ∩ Ioo (p.1.1 : ℝ) (p.1.2 : ℝ))) =
          μ (⋃ p ∈ t, (s ∩ Ioo (p.1.1 : ℝ) (p.1.2 : ℝ))) := by
      intro t
      induction t using Finset.induction_on with
      | empty => simp
      | @insert p t _ ih =>
        rw [Finset.set_biUnion_insert]
        let A := ⋃ q ∈ t, (s ∩ Ioo (q.1.1 : ℝ) (q.1.2 : ℝ))
        let B₀ := s ∩ Ioo (p.1.1 : ℝ) (p.1.2 : ℝ)
        have hB₀_meas : MeasurableSet B₀ := hs.inter isOpen_Ioo.measurableSet
        have hB₀_eq : ENNReal.ofReal c * volume B₀ = μ B₀ :=
          hsub_eq hB₀_meas inter_subset_right
        have hAB_eq : ENNReal.ofReal c * volume (A ∩ B₀) = μ (A ∩ B₀) :=
          hsub_eq ((t.measurableSet_biUnion fun _ _ ↦ hs.inter isOpen_Ioo.measurableSet).inter
            hB₀_meas) (inter_subset_right.trans inter_subset_right)
        have hvol_ui := measure_union_add_inter (μ := volume) A hB₀_meas
        have hμ_ui := measure_union_add_inter (μ := μ) A hB₀_meas
        have hmul : ENNReal.ofReal c * (volume (A ∪ B₀) + volume (A ∩ B₀)) =
            ENNReal.ofReal c * (volume A + volume B₀) := congrArg _ hvol_ui
        rw [mul_add, mul_add] at hmul
        change ENNReal.ofReal c * volume A = μ A at ih
        rw [ih, hB₀_eq, hAB_eq, ← hμ_ui, add_comm (ENNReal.ofReal c * volume (A ∪ B₀)),
          add_comm (μ (A ∪ B₀))] at hmul
        have hsum := (ENNReal.add_right_inj (measure_ne_top μ (A ∩ B₀))).1 hmul
        rwa [union_comm] at hsum
    have hexh : ∀ m : Measure ℝ, m (⋃ p : P, (s ∩ Ioo (p.1.1 : ℝ) (p.1.2 : ℝ))) =
        ⨆ t : Finset P, m (⋃ p ∈ t, (s ∩ Ioo (p.1.1 : ℝ) (p.1.2 : ℝ))) := by
      intro m
      refine le_antisymm ?_ (iSup_le fun t ↦ measure_mono fun x hx ↦
        let ⟨p, _, hxp⟩ := mem_iUnion₂.1 hx; mem_iUnion.2 ⟨p, hxp⟩)
      let enc : Encodable P := Encodable.ofCountable P
      let fn : ℕ → Finset P := fun n ↦ (Finset.range (n + 1)).biUnion fun k ↦
        (@Encodable.decode P enc k).toFinset
      have hunion_nat : (⋃ p : P, (s ∩ Ioo (p.1.1 : ℝ) (p.1.2 : ℝ))) =
          ⋃ n : ℕ, ⋃ p ∈ fn n, (s ∩ Ioo (p.1.1 : ℝ) (p.1.2 : ℝ)) := by
        ext x
        simp only [mem_iUnion, fn, Finset.mem_biUnion, Finset.mem_range, Option.mem_toFinset]
        refine ⟨fun ⟨p, hx⟩ ↦ ⟨@Encodable.encode P enc p, p,
          ⟨@Encodable.encode P enc p, Nat.lt_succ_self _, @Encodable.encodek P enc p⟩, hx⟩,
          fun ⟨_, p, _, hx⟩ ↦ ⟨p, hx⟩⟩
      rw [hunion_nat]
      have hmono_nat : Monotone fun n : ℕ ↦
          ⋃ p ∈ fn n, (s ∩ Ioo (p.1.1 : ℝ) (p.1.2 : ℝ)) := fun m n hmn ↦
        biUnion_subset_biUnion_left fun p hp ↦ by
          obtain ⟨k, hk, hdec⟩ := Finset.mem_biUnion.1 hp
          exact Finset.mem_biUnion.2 ⟨k, Finset.mem_range.2
            (Nat.lt_of_lt_of_le (Finset.mem_range.1 hk) (Nat.add_le_add_right hmn 1)), hdec⟩
      have ht_nat := tendsto_measure_iUnion_atTop (μ := m) hmono_nat
      exact le_of_tendsto' ht_nat fun n ↦
        le_iSup (fun t : Finset P ↦ m (⋃ p ∈ t, (s ∩ Ioo (p.1.1 : ℝ) (p.1.2 : ℝ)))) (fn n)
    rw [hexh volume, hexh μ, ENNReal.mul_iSup]
    exact iSup_congr hpiece
  -- Both `ν` and `μ` vanish outside `intB`.
  have hcompl_eq : ν.restrict intBᶜ = μ.restrict intBᶜ := by
    have hμ0 : μ intBᶜ = 0 := by
      have hsub : intBᶜ ⊆ Bᶜ ∪ bdryB := fun y hy ↦
        (em (y ∈ B)).elim (fun hyB ↦ Or.inr ⟨hyB, hy⟩) Or.inl
      exact measure_mono_null hsub (measure_union_null hμ_compl hμ_bdry)
    have hν0 : ν intBᶜ = 0 := by
      dsimp [ν]
      rw [withDensity_apply _ isOpen_interior.measurableSet.compl]
      have hae_not_bdry : ∀ᵐ y ∂volume.restrict (Ioo 0 lam), y ∉ bdryB := by
        rw [ae_iff]
        have hset : {y | ¬y ∉ bdryB} = bdryB := by ext y; simp
        rw [hset, Measure.restrict_apply hbdry_fin.measurableSet]
        exact measure_mono_null inter_subset_left hvol_bdry
      have hae0 : (fun y ↦ ENNReal.ofReal (measureDensity W_star hlam h μ y)) =ᵐ[
          (volume.restrict (Ioo 0 lam)).restrict intBᶜ] fun _ ↦ (0 : ℝ≥0∞) := by
        filter_upwards [ae_restrict_of_ae hae_not_bdry,
          ae_restrict_mem isOpen_interior.measurableSet.compl] with y hy_not_bdry hy_not_int
        have hy_not_B : y ∉ B := fun hyB ↦ hy_not_bdry ⟨hyB, hy_not_int⟩
        simp [measureDensity_of_notMem_brokenSet W_star hlam h μ hy_not_B]
      rw [lintegral_congr_ae hae0, lintegral_zero]
    rw [Measure.restrict_eq_zero.2 hν0, Measure.restrict_eq_zero.2 hμ0]
  change ν = μ
  rw [← Measure.restrict_add_restrict_compl (μ := ν) isOpen_interior.measurableSet,
    ← Measure.restrict_add_restrict_compl (μ := μ) isOpen_interior.measurableSet,
    hintB_eq, hcompl_eq]

/-- **Strict inequality `C₁ < S*(0)` (Theorem 2.1 core step)**: for any equilibrium `(h, μ)` with
nondegenerate cracks and at least one crack face `y_c ∈ crackFaces hlam h`, the global constant
satisfies `duBoisReymondConst W_star hlam h μ < invStress W_star 0`. -/
theorem duBoisReymondConst_lt_invStress_zero {ε : ℝ} (hε : 0 < ε) {W_star : ℝ → ℝ}
    (hWs : ContDiff ℝ 2 W_star) (hlam : 0 < lam) {h : BarH2 lam} {μ : Measure ℝ}
    (hm : IsMeasureEquilibrium ε W_star hlam h μ) (hnd : HasNondegenerateCracks hlam h)
    (hcf : (crackFaces hlam h).Nonempty) :
    duBoisReymondConst W_star hlam h μ < invStress W_star 0 := by
  obtain ⟨hh, -, -, -, -⟩ := (isMeasureEquilibrium_def ε W_star hlam h μ).1 hm
  obtain ⟨y_c, hy_c⟩ := hcf
  obtain ⟨α, hα, -, hor⟩ := (hasNondegenerateCracks_def hlam h).1 hnd y_c hy_c
  have hle : duBoisReymondConst W_star hlam h μ ≤ invStress W_star 0 := by
    rcases hor with ⟨hBR, _⟩ | ⟨hBL, _⟩
    · exact duBoisReymondConst_le_invStress_zero_of_subset_brokenSet hε hWs hlam hm
        (by linarith : y_c < y_c + α) (Ioo_subset_Ico_self.trans hBR)
    · exact duBoisReymondConst_le_invStress_zero_of_subset_brokenSet hε hWs hlam hm
        (by linarith : y_c - α < y_c) (Ioo_subset_Ioc_self.trans hBL)
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  -- If `C₁ = S*(0)`, the Radon–Nikodym density vanishes identically, so `μ = 0`.
  have hμ_zero : μ = 0 := by
    rw [← withDensity_measureDensity_eq hε hWs hlam hm hnd]
    have hdens0 : ∀ y, ENNReal.ofReal (measureDensity W_star hlam h μ y) = 0 := fun y ↦ by
      by_cases hy : y ∈ brokenSet hlam h <;> simp [measureDensity_def, hy, heq]
    simp [hdens0]
  -- Hence `ε ^ 2 * h''(y) = ∫_0^y S*(h'(ξ)) dξ - S*(0) * y` on `(0, lam)`.
  let H : ℝ → ℝ := invDefStrain hlam h
  let K₂ : ℝ → ℝ := iteratedDeriv 2 (invDefVal hlam h)
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hε2_ne : ε ^ 2 ≠ 0 := hε2_pos.ne'
  have hd_H : ∀ y ∈ Ioo 0 lam, HasDerivAt H (K₂ y) y := fun y hy ↦
    hasDerivAt_invDefStrain_of_contDiffOn_two hε hWs hlam hm hy
  have hd_K₂ : ∀ y ∈ Ioo 0 lam,
      HasDerivAt K₂ ((ε ^ 2)⁻¹ * (invStress W_star (H y) - invStress W_star 0)) y := by
    intro y hy
    let S : ℝ → ℝ := fun t ↦ invStress W_star (H t)
    have hS_cont : Continuous S := (continuous_invStress hWs).comp (continuous_invDefStrain hlam h)
    let rhs : ℝ → ℝ := fun t ↦ (∫ ξ in (0 : ℝ)..t, S ξ) - invStress W_star 0 * t
    have hev : (fun t ↦ ε ^ 2 * K₂ t) =ᶠ[𝓝 y] rhs := by
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with t ht
      have hEL := integrated_eulerLagrange_Icc_of_isMeasureEquilibrium hε hWs hlam hm
        (Ioo_subset_Icc_self ht)
      rw [← iteratedDeriv_two_eq_iteratedDerivWithin_Icc hlam h ht, heq, hμ_zero] at hEL
      simpa [rhs, S, K₂, H] using hEL
    have hd_rhs : HasDerivAt rhs (S y - invStress W_star 0) y := by
      have h1 := intervalIntegral.integral_hasDerivAt_right (hS_cont.intervalIntegrable 0 y)
        (hS_cont.stronglyMeasurableAtFilter volume (𝓝 y)) hS_cont.continuousAt
      have h2 : HasDerivAt (fun t : ℝ ↦ invStress W_star 0 * t) (invStress W_star 0) y := by
        simpa [mul_one] using (hasDerivAt_id y).const_mul (invStress W_star 0)
      exact h1.sub h2
    have hd_lhs : HasDerivAt (fun t ↦ ε ^ 2 * K₂ t) (S y - invStress W_star 0) y :=
      hd_rhs.congr_of_eventuallyEq hev
    have hmul := hd_lhs.const_mul (ε ^ 2)⁻¹
    refine hmul.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
    simp [inv_mul_cancel_left₀ hε2_ne]
  -- Global Lipschitz bound on `invStress W_star` over the range of `H` on `[0, lam]`.
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := lam)).exists_bound_of_continuousOn
    (continuous_invDefStrain hlam h).continuousOn
  let M₀ := max |M| 0
  obtain ⟨L, hL⟩ := (isCompact_Icc (a := -M₀) (b := M₀)).exists_bound_of_continuousOn
    (continuous_invModulus hWs).continuousOn
  have hLip : ∀ y ∈ Ioo 0 lam, |invStress W_star (H y) - invStress W_star 0| ≤ |L| * |H y| := by
    intro y hy
    have hy_bd : |H y| ≤ M₀ :=
      ((hM y (Ioo_subset_Icc_self hy)).trans (le_abs_self M)).trans (le_max_left _ _)
    have hHy_mem : H y ∈ Icc (-M₀) M₀ := abs_le.1 hy_bd
    have h0_mem : (0 : ℝ) ∈ Icc (-M₀) M₀ :=
      ⟨by linarith [le_max_right |M| (0 : ℝ)], le_max_right _ _⟩
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := invStress W_star) (f' := invModulus W_star) (s := Icc (-M₀) M₀) (C := |L|)
      (fun z _ ↦ (hasDerivAt_invStress_invModulus hWs z).hasDerivWithinAt)
      (fun z hz ↦ (Real.norm_eq_abs _ ▸ hL z hz).trans (le_abs_self L))
      (convex_Icc (-M₀) M₀) h0_mem hHy_mem
    simpa [Real.norm_eq_abs] using hmv
  -- Grönwall exponential energy bound around `y_c ∈ (0, lam)`.
  let E : ℝ → ℝ := fun t ↦ H t ^ 2 + K₂ t ^ 2
  let C : ℝ := 1 + (ε ^ 2)⁻¹ * |L|
  have hC_pos : 0 < C := by positivity
  have hd_E : ∀ t ∈ Ioo 0 lam, HasDerivAt E
      (2 * H t * K₂ t + 2 * K₂ t * ((ε ^ 2)⁻¹ * (invStress W_star (H t) - invStress W_star 0))) t :=
    fun t ht ↦ ((hd_H t ht).pow 2).add ((hd_K₂ t ht).pow 2) |>.congr_deriv (by ring)
  have hE_bound : ∀ t ∈ Ioo 0 lam, |deriv E t| ≤ C * E t := by
    intro t ht
    rw [(hd_E t ht).deriv]
    have h1 : |2 * H t * K₂ t| ≤ H t ^ 2 + K₂ t ^ 2 := by
      rw [abs_mul, abs_mul, Nat.abs_ofNat]
      nlinarith [sq_nonneg (|H t| - |K₂ t|), sq_abs (H t), sq_abs (K₂ t)]
    have h2 : |2 * K₂ t * ((ε ^ 2)⁻¹ * (invStress W_star (H t) - invStress W_star 0))| ≤
        ((ε ^ 2)⁻¹ * |L|) * (H t ^ 2 + K₂ t ^ 2) := by
      rw [abs_mul, abs_mul, abs_mul, Nat.abs_ofNat, abs_of_pos (inv_pos.2 hε2_pos)]
      have hhk : 2 * |K₂ t| * |H t| ≤ H t ^ 2 + K₂ t ^ 2 := by
        nlinarith [sq_nonneg (|H t| - |K₂ t|), sq_abs (H t), sq_abs (K₂ t)]
      calc 2 * |K₂ t| * ((ε ^ 2)⁻¹ * |invStress W_star (H t) - invStress W_star 0|)
          ≤ 2 * |K₂ t| * ((ε ^ 2)⁻¹ * (|L| * |H t|)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hLip t ht) (inv_pos.2 hε2_pos).le) (by positivity)
        _ = ((ε ^ 2)⁻¹ * |L|) * (2 * |K₂ t| * |H t|) := by ring
        _ ≤ ((ε ^ 2)⁻¹ * |L|) * (H t ^ 2 + K₂ t ^ 2) :=
            mul_le_mul_of_nonneg_left hhk (by positivity)
    calc |2 * H t * K₂ t + 2 * K₂ t * ((ε ^ 2)⁻¹ * (invStress W_star (H t) - invStress W_star 0))|
        ≤ |2 * H t * K₂ t| +
            |2 * K₂ t * ((ε ^ 2)⁻¹ * (invStress W_star (H t) - invStress W_star 0))| :=
          abs_add_le _ _
      _ ≤ (H t ^ 2 + K₂ t ^ 2) + ((ε ^ 2)⁻¹ * |L|) * (H t ^ 2 + K₂ t ^ 2) := add_le_add h1 h2
      _ = C * E t := by dsimp [C, E]; ring
  have hy_c_Ioo : y_c ∈ Ioo 0 lam := crackFaces_subset_Ioo hlam hnd hy_c
  have hE_yc : E y_c = 0 := by
    have hH0 : H y_c = 0 := ((mem_crackFaces_iff hlam h y_c).1 hy_c).2.1
    have hK0 : K₂ y_c = 0 := by
      dsimp [K₂]
      rw [iteratedDeriv_two_eq_iteratedDerivWithin_Icc hlam h hy_c_Ioo]
      exact iteratedDerivWithin_two_eq_zero_of_mem_brokenSet hε hWs hlam hm.isEquilibrium
        (crackFaces_subset_brokenSet hlam h hy_c)
    simp [E, hH0, hK0]
  have hE_cont : ContinuousOn E (Ioo 0 lam) := fun t ht ↦
    (hd_E t ht).continuousAt.continuousWithinAt
  have hd_exp : ∀ (c₀ : ℝ) (t : ℝ), HasDerivAt (fun s : ℝ ↦ Real.exp (c₀ * (s - y_c)))
      (Real.exp (c₀ * (t - y_c)) * c₀) t := fun c₀ t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ c₀ * (s - y_c)) c₀ t := by
      simpa using ((hasDerivAt_id t).sub_const y_c).const_mul c₀
    exact ((Real.hasDerivAt_exp _).comp t h1).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hE_zero_Ioo : ∀ y ∈ Ioo 0 lam, E y = 0 := by
    intro y hy
    rcases le_or_gt y_c y with hy_ge | hy_lt
    · let φ : ℝ → ℝ := fun t ↦ Real.exp (-C * (t - y_c)) * E t
      have hφ_cont : ContinuousOn φ (Icc y_c y) :=
        ((Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const)))
          |>.continuousOn).mul (hE_cont.mono (Icc_subset_Ioo hy_c_Ioo.1 hy.2))
      have hφ_deriv : ∀ t ∈ interior (Icc y_c y), deriv φ t ≤ 0 := by
        intro t ht
        rw [interior_Icc] at ht
        have htIoo : t ∈ Ioo 0 lam := ⟨hy_c_Ioo.1.trans ht.1, ht.2.trans hy.2⟩
        have hd_φ : HasDerivAt φ
            (Real.exp (-C * (t - y_c)) * (deriv E t - C * E t)) t := by
          have hd_Et : HasDerivAt E (deriv E t) t := (hd_E t htIoo).differentiableAt.hasDerivAt
          exact ((hd_exp (-C) t).mul hd_Et).congr_deriv (by ring)
        rw [hd_φ.deriv]
        have hle_C : deriv E t ≤ C * E t := (abs_le.1 (hE_bound t htIoo)).2
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.2 hle_C)
      have hant := antitoneOn_of_deriv_nonpos (convex_Icc y_c y) hφ_cont
        (fun t ht ↦ by
          rw [interior_Icc] at ht
          have htIoo : t ∈ Ioo 0 lam := ⟨hy_c_Ioo.1.trans ht.1, ht.2.trans hy.2⟩
          exact ((hd_exp (-C) t).mul (hd_E t htIoo)).differentiableAt.differentiableWithinAt)
        hφ_deriv (left_mem_Icc.2 hy_ge) (right_mem_Icc.2 hy_ge) hy_ge
      have hφ_yc : φ y_c = 0 := by simp [φ, hE_yc]
      rw [hφ_yc] at hant
      have hnn : 0 ≤ φ y := mul_nonneg (Real.exp_pos _).le (by dsimp [E]; positivity)
      have hφy0 : φ y = 0 := le_antisymm hant hnn
      exact (mul_eq_zero.1 hφy0).resolve_left (Real.exp_pos _).ne'
    · let φ : ℝ → ℝ := fun t ↦ Real.exp (C * (t - y_c)) * E t
      have hφ_cont : ContinuousOn φ (Icc y y_c) :=
        ((Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const)))
          |>.continuousOn).mul (hE_cont.mono (Icc_subset_Ioo hy.1 hy_c_Ioo.2))
      have hφ_deriv : ∀ t ∈ interior (Icc y y_c), 0 ≤ deriv φ t := by
        intro t ht
        rw [interior_Icc] at ht
        have htIoo : t ∈ Ioo 0 lam := ⟨hy.1.trans ht.1, ht.2.trans hy_c_Ioo.2⟩
        have hd_φ : HasDerivAt φ
            (Real.exp (C * (t - y_c)) * (deriv E t + C * E t)) t := by
          have hd_Et : HasDerivAt E (deriv E t) t := (hd_E t htIoo).differentiableAt.hasDerivAt
          exact ((hd_exp C t).mul hd_Et).congr_deriv (by ring)
        rw [hd_φ.deriv]
        have hge_C : -(C * E t) ≤ deriv E t := (abs_le.1 (hE_bound t htIoo)).1
        exact mul_nonneg (Real.exp_pos _).le (by linarith)
      have hmon := monotoneOn_of_deriv_nonneg (convex_Icc y y_c) hφ_cont
        (fun t ht ↦ by
          rw [interior_Icc] at ht
          have htIoo : t ∈ Ioo 0 lam := ⟨hy.1.trans ht.1, ht.2.trans hy_c_Ioo.2⟩
          exact ((hd_exp C t).mul (hd_E t htIoo)).differentiableAt.differentiableWithinAt)
        hφ_deriv (left_mem_Icc.2 hy_lt.le) (right_mem_Icc.2 hy_lt.le) hy_lt.le
      have hφ_yc : φ y_c = 0 := by simp [φ, hE_yc]
      rw [hφ_yc] at hmon
      have hnn : 0 ≤ φ y := mul_nonneg (Real.exp_pos _).le (by dsimp [E]; positivity)
      have hφy0 : φ y = 0 := le_antisymm hmon hnn
      exact (mul_eq_zero.1 hφy0).resolve_left (Real.exp_pos _).ne'
  have hH_zero_Ioo : ∀ y ∈ Ioo 0 lam, H y = 0 := fun y hy ↦ by
    have h0 := hE_zero_Ioo y hy
    dsimp [E] at h0
    nlinarith [sq_nonneg (H y), sq_nonneg (K₂ y)]
  have hB_all : brokenSet hlam h = Icc 0 lam := by
    refine Subset.antisymm (brokenSet_subset_Icc hlam h) fun y hy ↦
      (mem_brokenSet_iff hlam h y).2 ⟨hy, ?_⟩
    have hcl : y ∈ closure (Ioo 0 lam) := by rwa [closure_Ioo hlam.ne]
    have himg : H y ∈ closure (H '' Ioo 0 lam) :=
      image_closure_subset_closure_image (continuous_invDefStrain hlam h) (mem_image_of_mem H hcl)
    have hsub0 : H '' Ioo 0 lam ⊆ ({0} : Set ℝ) := by
      rintro _ ⟨z, hz, rfl⟩
      exact mem_singleton_iff.2 (hH_zero_Ioo z hz)
    exact mem_singleton_iff.1 ((isClosed_singleton.closure_subset_iff.2 hsub0) himg)
  exact brokenSet_ne_Icc_of_mem_admissibleSet hlam hh hB_all

/-- One-sided limits of `h'''` and `measureDensity` at a right-broken crack face
(`[y_c, y_c + α) ⊆ brokenSet`, `(y_c - α, y_c) ⊆ goodSet`). -/
theorem tendsto_iteratedDeriv_three_and_measureDensity_of_right_broken {ε : ℝ} (hε : 0 < ε)
    {W_star : ℝ → ℝ} (hWs : ContDiff ℝ 2 W_star) (hlam : 0 < lam) {h : BarH2 lam}
    {μ : Measure ℝ} (hm : IsMeasureEquilibrium ε W_star hlam h μ) {y_c α : ℝ}
    (hy_c : y_c ∈ crackFaces hlam h) (hα : 0 < α)
    (hBR : Ico y_c (y_c + α) ⊆ brokenSet hlam h) (hGL : Ioo (y_c - α) y_c ⊆ goodSet hlam h) :
    Tendsto (iteratedDeriv 3 (invDefVal hlam h)) (𝓝[>] y_c) (𝓝 0) ∧
      Tendsto (iteratedDeriv 3 (invDefVal hlam h)) (𝓝[<] y_c)
        (𝓝 ((ε ^ 2)⁻¹ * (invStress W_star 0 - duBoisReymondConst W_star hlam h μ))) ∧
      Tendsto (measureDensity W_star hlam h μ) (𝓝[>] y_c)
        (𝓝 (invStress W_star 0 - duBoisReymondConst W_star hlam h μ)) ∧
      Tendsto (measureDensity W_star hlam h μ) (𝓝[<] y_c) (𝓝 0) := by
  have hR_nhds : Ioo y_c (y_c + α) ∈ 𝓝[>] y_c := Ioo_mem_nhdsGT (by linarith)
  have hL_nhds : Ioo (y_c - α) y_c ∈ 𝓝[<] y_c := Ioo_mem_nhdsLT (by linarith)
  have hBR_Ioo : Ioo y_c (y_c + α) ⊆ brokenSet hlam h := Ioo_subset_Ico_self.trans hBR
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hR_nhds] with y hy
    exact (iteratedDeriv_three_eq_zero_of_subset_brokenSet hlam hBR_Ioo hy).symm
  · have hlim_S : Tendsto (fun y ↦ (ε ^ 2)⁻¹ *
        (invStress W_star (invDefStrain hlam h y) - duBoisReymondConst W_star hlam h μ))
        (𝓝[<] y_c)
        (𝓝 ((ε ^ 2)⁻¹ * (invStress W_star 0 - duBoisReymondConst W_star hlam h μ))) := by
      have hc : Continuous (fun y ↦ (ε ^ 2)⁻¹ *
          (invStress W_star (invDefStrain hlam h y) - duBoisReymondConst W_star hlam h μ)) :=
        continuous_const.mul
          (((continuous_invStress hWs).comp (continuous_invDefStrain hlam h)).sub continuous_const)
      have hy_c_strain : invDefStrain hlam h y_c = 0 := ((mem_crackFaces_iff hlam h y_c).1 hy_c).2.1
      simpa [hy_c_strain] using (hc.continuousAt (x := y_c)).tendsto.mono_left nhdsWithin_le_nhds
    refine hlim_S.congr' ?_
    filter_upwards [hL_nhds] with y hy
    have hid := iteratedDeriv_three_eq_on_goodSet hε hWs hlam hm hGL isOpen_Ioo
      isPreconnected_Ioo hy
    rw [← hid, inv_mul_cancel_left₀ (sq_pos_of_pos hε).ne']
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hR_nhds] with y hy
    exact (measureDensity_of_mem_brokenSet W_star hlam h μ (hBR_Ioo hy)).symm
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hL_nhds] with y hy
    exact (measureDensity_of_mem_goodSet W_star hlam h μ (hGL hy)).symm

/-- One-sided limits of `h'''` and `measureDensity` at a left-broken crack face
(`(y_c - α, y_c] ⊆ brokenSet`, `(y_c, y_c + α) ⊆ goodSet`). -/
theorem tendsto_iteratedDeriv_three_and_measureDensity_of_left_broken {ε : ℝ} (hε : 0 < ε)
    {W_star : ℝ → ℝ} (hWs : ContDiff ℝ 2 W_star) (hlam : 0 < lam) {h : BarH2 lam}
    {μ : Measure ℝ} (hm : IsMeasureEquilibrium ε W_star hlam h μ) {y_c α : ℝ}
    (hy_c : y_c ∈ crackFaces hlam h) (hα : 0 < α)
    (hBL : Ioc (y_c - α) y_c ⊆ brokenSet hlam h) (hGR : Ioo y_c (y_c + α) ⊆ goodSet hlam h) :
    Tendsto (iteratedDeriv 3 (invDefVal hlam h)) (𝓝[>] y_c)
        (𝓝 ((ε ^ 2)⁻¹ * (invStress W_star 0 - duBoisReymondConst W_star hlam h μ))) ∧
      Tendsto (iteratedDeriv 3 (invDefVal hlam h)) (𝓝[<] y_c) (𝓝 0) ∧
      Tendsto (measureDensity W_star hlam h μ) (𝓝[>] y_c) (𝓝 0) ∧
      Tendsto (measureDensity W_star hlam h μ) (𝓝[<] y_c)
        (𝓝 (invStress W_star 0 - duBoisReymondConst W_star hlam h μ)) := by
  have hR_nhds : Ioo y_c (y_c + α) ∈ 𝓝[>] y_c := Ioo_mem_nhdsGT (by linarith)
  have hL_nhds : Ioo (y_c - α) y_c ∈ 𝓝[<] y_c := Ioo_mem_nhdsLT (by linarith)
  have hBL_Ioo : Ioo (y_c - α) y_c ⊆ brokenSet hlam h := Ioo_subset_Ioc_self.trans hBL
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hlim_S : Tendsto (fun y ↦ (ε ^ 2)⁻¹ *
        (invStress W_star (invDefStrain hlam h y) - duBoisReymondConst W_star hlam h μ))
        (𝓝[>] y_c)
        (𝓝 ((ε ^ 2)⁻¹ * (invStress W_star 0 - duBoisReymondConst W_star hlam h μ))) := by
      have hc : Continuous (fun y ↦ (ε ^ 2)⁻¹ *
          (invStress W_star (invDefStrain hlam h y) - duBoisReymondConst W_star hlam h μ)) :=
        continuous_const.mul
          (((continuous_invStress hWs).comp (continuous_invDefStrain hlam h)).sub continuous_const)
      have hy_c_strain : invDefStrain hlam h y_c = 0 := ((mem_crackFaces_iff hlam h y_c).1 hy_c).2.1
      simpa [hy_c_strain] using (hc.continuousAt (x := y_c)).tendsto.mono_left nhdsWithin_le_nhds
    refine hlim_S.congr' ?_
    filter_upwards [hR_nhds] with y hy
    have hid := iteratedDeriv_three_eq_on_goodSet hε hWs hlam hm hGR isOpen_Ioo
      isPreconnected_Ioo hy
    rw [← hid, inv_mul_cancel_left₀ (sq_pos_of_pos hε).ne']
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hL_nhds] with y hy
    exact (iteratedDeriv_three_eq_zero_of_subset_brokenSet hlam hBL_Ioo hy).symm
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hR_nhds] with y hy
    exact (measureDensity_of_mem_goodSet W_star hlam h μ (hGR hy)).symm
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hL_nhds] with y hy
    exact (measureDensity_of_mem_brokenSet W_star hlam h μ (hBL_Ioo hy)).symm

/-- **Theorem 2.1 (jump balance identity `\eqref{jc}`)**: at every nondegenerate crack face
`y_c ∈ crackFaces hlam h`, `ε ^ 2 * ⟦h'''⟧(y_c) = -⟦measureDensity W_star hlam h μ⟧(y_c)`. -/
theorem jumpAt_iteratedDeriv_three_eq_neg_jumpAt_measureDensity {ε : ℝ} (hε : 0 < ε)
    {W_star : ℝ → ℝ} (hWs : ContDiff ℝ 2 W_star) (hlam : 0 < lam) {h : BarH2 lam}
    {μ : Measure ℝ} (hm : IsMeasureEquilibrium ε W_star hlam h μ)
    (hnd : HasNondegenerateCracks hlam h) {y_c : ℝ} (hy_c : y_c ∈ crackFaces hlam h) :
    ε ^ 2 * jumpAt (iteratedDeriv 3 (invDefVal hlam h)) y_c =
      -jumpAt (measureDensity W_star hlam h μ) y_c := by
  obtain ⟨α, hα, -, hor⟩ := (hasNondegenerateCracks_def hlam h).1 hnd y_c hy_c
  have hε2_ne : ε ^ 2 ≠ 0 := (sq_pos_of_pos hε).ne'
  rcases hor with ⟨hBR, hGL⟩ | ⟨hBL, hGR⟩
  · obtain ⟨h1, h2, h3, h4⟩ :=
      tendsto_iteratedDeriv_three_and_measureDensity_of_right_broken hε hWs hlam hm hy_c hα hBR hGL
    rw [jumpAt_eq_of_tendsto h1 h2, jumpAt_eq_of_tendsto h3 h4]
    have hmul : ε ^ 2 * ((ε ^ 2)⁻¹ *
        (invStress W_star 0 - duBoisReymondConst W_star hlam h μ)) =
        invStress W_star 0 - duBoisReymondConst W_star hlam h μ :=
      mul_inv_cancel_left₀ hε2_ne _
    linarith
  · obtain ⟨h1, h2, h3, h4⟩ :=
      tendsto_iteratedDeriv_three_and_measureDensity_of_left_broken hε hWs hlam hm hy_c hα hBL hGR
    rw [jumpAt_eq_of_tendsto h1 h2, jumpAt_eq_of_tendsto h3 h4]
    have hmul : ε ^ 2 * ((ε ^ 2)⁻¹ *
        (invStress W_star 0 - duBoisReymondConst W_star hlam h μ)) =
        invStress W_star 0 - duBoisReymondConst W_star hlam h μ :=
      mul_inv_cancel_left₀ hε2_ne _
    linarith

/-- **Theorem 2.1 (nonvanishing third-derivative jump `\eqref{jc}`)**: at every nondegenerate crack
face `y_c ∈ crackFaces hlam h`, `ε ^ 2 * ⟦h'''⟧(y_c) ≠ 0`. -/
theorem jumpAt_iteratedDeriv_three_ne_zero {ε : ℝ} (hε : 0 < ε) {W_star : ℝ → ℝ}
    (hWs : ContDiff ℝ 2 W_star) (hlam : 0 < lam) {h : BarH2 lam} {μ : Measure ℝ}
    (hm : IsMeasureEquilibrium ε W_star hlam h μ) (hnd : HasNondegenerateCracks hlam h)
    {y_c : ℝ} (hy_c : y_c ∈ crackFaces hlam h) :
    ε ^ 2 * jumpAt (iteratedDeriv 3 (invDefVal hlam h)) y_c ≠ 0 := by
  have hlt : duBoisReymondConst W_star hlam h μ < invStress W_star 0 :=
    duBoisReymondConst_lt_invStress_zero hε hWs hlam hm hnd ⟨y_c, hy_c⟩
  obtain ⟨α, hα, -, hor⟩ := (hasNondegenerateCracks_def hlam h).1 hnd y_c hy_c
  have hε2_ne : ε ^ 2 ≠ 0 := (sq_pos_of_pos hε).ne'
  rcases hor with ⟨hBR, hGL⟩ | ⟨hBL, hGR⟩
  · obtain ⟨h1, h2, -, -⟩ :=
      tendsto_iteratedDeriv_three_and_measureDensity_of_right_broken hε hWs hlam hm hy_c hα hBR hGL
    rw [jumpAt_eq_of_tendsto h1 h2]
    have hmul : ε ^ 2 * ((ε ^ 2)⁻¹ *
        (invStress W_star 0 - duBoisReymondConst W_star hlam h μ)) =
        invStress W_star 0 - duBoisReymondConst W_star hlam h μ :=
      mul_inv_cancel_left₀ hε2_ne _
    linarith
  · obtain ⟨h1, h2, -, -⟩ :=
      tendsto_iteratedDeriv_three_and_measureDensity_of_left_broken hε hWs hlam hm hy_c hα hBL hGR
    rw [jumpAt_eq_of_tendsto h1 h2]
    have hmul : ε ^ 2 * ((ε ^ 2)⁻¹ *
        (invStress W_star 0 - duBoisReymondConst W_star hlam h μ)) =
        invStress W_star 0 - duBoisReymondConst W_star hlam h μ :=
      mul_inv_cancel_left₀ hε2_ne _
    linarith

/-- **Theorem 2.1 (nonvanishing measure-density jump `\eqref{jc}`)**: at every nondegenerate crack
face `y_c ∈ crackFaces hlam h`, `⟦measureDensity W_star hlam h μ⟧(y_c) ≠ 0`. -/
theorem jumpAt_measureDensity_ne_zero {ε : ℝ} (hε : 0 < ε) {W_star : ℝ → ℝ}
    (hWs : ContDiff ℝ 2 W_star) (hlam : 0 < lam) {h : BarH2 lam} {μ : Measure ℝ}
    (hm : IsMeasureEquilibrium ε W_star hlam h μ) (hnd : HasNondegenerateCracks hlam h)
    {y_c : ℝ} (hy_c : y_c ∈ crackFaces hlam h) :
    jumpAt (measureDensity W_star hlam h μ) y_c ≠ 0 := by
  intro h0
  have hbal := jumpAt_iteratedDeriv_three_eq_neg_jumpAt_measureDensity hε hWs hlam hm hnd hy_c
  rw [h0, neg_zero] at hbal
  exact jumpAt_iteratedDeriv_three_ne_zero hε hWs hlam hm hnd hy_c hbal

/-- **Broken-set first-variation identity (supporting Theorem 2.1 `\label{jprop}`)**: for any
test function `ψ ∈ testSubmodule hlam`,
`firstVariation ε W_star hlam h ψ = (S*(0) - C₁) * ∫ y in brokenSet hlam h, ψ'(y) dy`.
Assuming `h'''` continuous at `y_c` gives `S*(0) = C₁` and `μ = 0`; v2 Theorem 2.1 rules this
out via ODE uniqueness for `\eqref{PLTeq}`–`\eqref{PLTbc}` (formalized in
`duBoisReymondConst_lt_invStress_zero` via Grönwall uniqueness), yielding `C₁ < S*(0)`. -/
theorem firstVariation_eq_sub_duBoisReymondConst_mul_integral_brokenSet {ε : ℝ} (hε : 0 < ε)
    {W_star : ℝ → ℝ} (hWs : ContDiff ℝ 2 W_star) (hlam : 0 < lam) {h : BarH2 lam}
    {μ : Measure ℝ} (hm : IsMeasureEquilibrium ε W_star hlam h μ)
    (hnd : HasNondegenerateCracks hlam h) {ψ : BarH2 lam}
    (hψ : ψ ∈ testSubmodule hlam) :
    firstVariation ε W_star hlam h ψ =
      (invStress W_star 0 - duBoisReymondConst W_star hlam h μ) *
        ∫ y in brokenSet hlam h, invDefStrain hlam ψ y := by
  obtain ⟨-, hμ_fin, -, -, hEL⟩ := (isMeasureEquilibrium_def ε W_star hlam h μ).1 hm
  have _ : IsFiniteMeasure μ := hμ_fin
  have hEL_ψ := hEL ψ hψ
  rw [← withDensity_measureDensity_eq hε hWs hlam hm hnd] at hEL_ψ
  have hB_meas : MeasurableSet (brokenSet hlam h) := measurableSet_brokenSet hlam h
  have hmeas_dens : Measurable (fun y ↦ ENNReal.ofReal (measureDensity W_star hlam h μ y)) := by
    refine ENNReal.measurable_ofReal.comp ?_
    rw [show measureDensity W_star hlam h μ = (brokenSet hlam h).indicator
        (fun _ ↦ invStress W_star 0 - duBoisReymondConst W_star hlam h μ) from
      funext (measureDensity_def W_star hlam h μ)]
    exact measurable_const.indicator hB_meas
  let B := brokenSet hlam h
  let intB := interior B
  let bdryB := B \ intB
  have hbdry_fin : bdryB.Finite :=
    ((finite_crackFaces_of_hasNondegenerateCracks hlam hnd).union
      (Set.finite_singleton 0 |>.union (Set.finite_singleton lam))).subset
      (brokenSet_diff_interior_subset hlam h)
  have hvol_bdry : volume bdryB = 0 := hbdry_fin.measure_zero volume
  rcases Set.eq_empty_or_nonempty intB with hint_empty | ⟨y₀, hy₀⟩
  · have hB_fin : B.Finite := by
      have hB_eq : B = bdryB := by simp [bdryB, hint_empty]
      rwa [hB_eq]
    have hvol_B : volume B = 0 := hB_fin.measure_zero volume
    have hμ_B : μ B = 0 := by
      have _ : NullSingletonClass μ :=
        ⟨measure_singleton_eq_zero_of_isMeasureEquilibrium hε hWs hlam hm⟩
      exact hB_fin.measure_zero μ
    have hLHS : ∫ y in B, invDefStrain hlam ψ y ∂μ = 0 := by
      rw [Measure.restrict_eq_zero.2 hμ_B, integral_zero_measure]
    have hRHS : ∫ y in B, invDefStrain hlam ψ y = 0 := by
      rw [Measure.restrict_eq_zero.2 hvol_B, integral_zero_measure]
    rw [hEL ψ hψ, hLHS, hRHS, mul_zero]
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior y₀ hy₀
    have hIoo_sub : Ioo (y₀ - r) (y₀ + r) ⊆ B := fun z hz ↦
      interior_subset (hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [hz.1], by linarith [hz.2]⟩))
    have hc_nonneg : 0 ≤ invStress W_star 0 - duBoisReymondConst W_star hlam h μ :=
      sub_nonneg.2 (duBoisReymondConst_le_invStress_zero_of_subset_brokenSet hε hWs hlam hm
        (by linarith : y₀ - r < y₀ + r) hIoo_sub)
    have hlt_top : ∀ᵐ y ∂(volume.restrict (Ioo 0 lam)).restrict B,
        ENNReal.ofReal (measureDensity W_star hlam h μ y) < (⊤ : ℝ≥0∞) :=
      Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
    rw [setIntegral_withDensity_eq_setIntegral_toReal_smul hmeas_dens hlt_top
      (invDefStrain hlam ψ) hB_meas] at hEL_ψ
    have hintB_sub : intB ⊆ Ioo 0 lam := by
      rw [← interior_Icc]
      exact isOpen_interior.subset_interior_iff.2
        (interior_subset.trans (brokenSet_subset_Icc hlam h))
    have hB_ae_Ioo : B =ᵐ[volume] B ∩ Ioo 0 lam := by
      have hdiff : B \ (B ∩ Ioo 0 lam) ⊆ bdryB := fun y ⟨hyB, hy⟩ ↦
        ⟨hyB, fun hyint ↦ hy ⟨hyB, hintB_sub hyint⟩⟩
      exact ae_eq_set.2 ⟨measure_mono_null hdiff hvol_bdry,
        by rw [Set.sdiff_eq_empty.2 inter_subset_left, measure_empty]⟩
    have hcongr : ∫ y in B,
        (ENNReal.ofReal (measureDensity W_star hlam h μ y)).toReal • invDefStrain hlam ψ y
        ∂(volume.restrict (Ioo 0 lam)) =
        ∫ y in B, (invStress W_star 0 - duBoisReymondConst W_star hlam h μ) *
          invDefStrain hlam ψ y := by
      have hres_eq : (volume.restrict (Ioo 0 lam)).restrict B = volume.restrict B := by
        rw [Measure.restrict_restrict hB_meas]
        exact Measure.restrict_congr_set hB_ae_Ioo.symm
      change ∫ y, (ENNReal.ofReal (measureDensity W_star hlam h μ y)).toReal •
          invDefStrain hlam ψ y ∂((volume.restrict (Ioo 0 lam)).restrict B) = _
      rw [hres_eq]
      refine setIntegral_congr_fun hB_meas fun y hy ↦ ?_
      rw [measureDensity_of_mem_brokenSet W_star hlam h μ hy,
        ENNReal.toReal_ofReal hc_nonneg, smul_eq_mul]
    rw [hEL_ψ, hcongr, MeasureTheory.integral_const_mul]

/-- **Auxiliary `S*(0) ≠ 0` nonvanishing corollary**: whenever `S*(0) ≠ 0` and
`0 < ∫_{B_h} ψ'(y) dy`, the product `S*(0) * ∫_{B_h} ψ'(y) dy` is nonzero. -/
theorem invStress_zero_mul_integral_brokenSet_ne_zero {W_star : ℝ → ℝ} {hlam : 0 < lam}
    {h ψ : BarH2 lam} (hS0 : invStress W_star 0 ≠ 0)
    (hint_pos : 0 < ∫ y in brokenSet hlam h, invDefStrain hlam ψ y) :
    invStress W_star 0 * ∫ y in brokenSet hlam h, invDefStrain hlam ψ y ≠ 0 :=
  mul_ne_zero hS0 hint_pos.ne'

/-- **Brittle-potential specialization (`S*(0) = γ > 0`)**: for any brittle potential `W` with
surface-energy asymptote `γ > 0` (`IsBrittlePotential W γ`) and smooth inverse potential `W_star`
(`IsSmoothInversePotential W W_star`), `0 < S*(0) * ∫_{B_h} ψ'(y) dy` whenever
`0 < ∫_{B_h} ψ'(y) dy`. -/
theorem invStress_zero_mul_integral_brokenSet_pos_of_isBrittlePotential {W W_star : ℝ → ℝ}
    {γ : ℝ} (hW : IsBrittlePotential W γ) (hWs : IsSmoothInversePotential W W_star)
    {hlam : 0 < lam} {h ψ : BarH2 lam}
    (hint_pos : 0 < ∫ y in brokenSet hlam h, invDefStrain hlam ψ y) :
    0 < invStress W_star 0 * ∫ y in brokenSet hlam h, invDefStrain hlam ψ y := by
  obtain ⟨hγ, -, -, hW_top, -⟩ := (isBrittlePotential_def W γ).1 hW
  rw [invStress_zero_eq_gamma hWs hW_top]
  exact mul_pos hγ hint_pos

end CrackRegularity

end Papers.arxiv_2512_04479

end
