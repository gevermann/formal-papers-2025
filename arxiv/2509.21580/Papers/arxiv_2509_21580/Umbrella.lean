/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Hadjisavvas, Felipe Lara,
   "Characterizations of Strongly Quasiconvex Functions", arXiv:2509.21580,
   https://arxiv.org/abs/2509.21580. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_21580.FirstOrder
public import Papers.arxiv_2509_21580.VncCounterexample
public import Papers.arxiv_2509_21580.VncRepaired
public import Papers.arxiv_2509_21580.ZerothOrder

/-!
# Characterizations of Strongly Quasiconvex Functions

Complete Lean 4 formalization (under standard Lean axioms) of:

* Nicolas Hadjisavvas and Felipe Lara, *Characterizations of Strongly Quasiconvex Functions*,
  `arXiv:2509.21580v1` (2025), https://arxiv.org/abs/2509.21580 (dedicated to the public domain
  under CC0 1.0 Universal, https://creativecommons.org/publicdomain/zero/1.0/).

All normed-space definitions and theorems are formalized on arbitrary real normed spaces
`[NormedAddCommGroup X] [NormedSpace ℝ X]` without finite-dimensionality or inner-product
restrictions, using extended-real directional Dini derivatives (`upperDiniDeriv`, `lowerDiniDeriv`
valued in `EReal`) and canonical continuous-linear Gâteaux derivatives (`gateauxDeriv ℝ`).

## Main declarations

* `arrow_enthoven_gateaux`, `arrow_enthoven_fderiv`: 1-to-1 recalls of the Arrow–Enthoven
  first-order characterization (`\eqref{char:AE}`) of quasiconvexity on open convex sets.
* `strongQuasiconvexOn_iff_segment_norm`: 1-to-1 recall of the equivalent segment formulation
  `\eqref{r:new-form}` of strong quasiconvexity.
* `StrongQuasiconvexOn.mul_norm_sq_le_lowerDiniDeriv`,
  `strongQuasiconvexOn_half_of_le_lowerDiniDeriv`: nonsmooth lower directional Dini derivative
  necessary (`γ`, without continuity) and sufficient (`γ / 2`, under segment continuity)
  conditions for strong quasiconvexity on open convex subsets of real normed spaces.
* `StrongQuasiconvexOn.mul_norm_sq_le_gateauxDeriv_on`,
  `strongQuasiconvexOn_half_of_le_gateauxDeriv`: Gâteaux-differentiable necessary (`γ`) and
  sufficient (`γ / 2`) characterizations of strong quasiconvexity on open convex sets (deducing
  segment continuity automatically from `GateauxDifferentiableOn`).
* `StrongQuasiconvexOn.mul_norm_sq_le_fderiv_on`, `strongQuasiconvexOn_half_of_le_fderiv`:
  Fréchet-differentiable specializations via `fderiv ℝ`.
* `strongQuasiconvexOn_l2BoundedRationalPotential_ball`,
  `quadratic_growth_l2BoundedRationalPotential_ball`,
  `l2BoundedRationalPotential_intended_domain_summary`: infinite-dimensional non-convex smooth
  benchmark `x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2)` on the open unit ball of `lp (fun _ : ℕ ↦ ℝ) 2`,
  instantiating the first-order Gâteaux characterization (`γ = 1 / 2` → modulus `1 / 4`) and the
  sharpened quadratic growth bound (`1 / 16 * ‖y‖ ^ 2`).

## Source correspondence

Read against `Had-Lara-2025.tex` (`arXiv:2509.21580v1`):

* **Section 1 — Introduction**:
  - Equation `\eqref{char:AE}` (Arrow–Enthoven characterization, lines 120–126):
    `arrow_enthoven_gateaux`, `arrow_enthoven_fderiv` (recalling
    `quasiconvexOn_iff_gateauxDeriv_nonneg`, `quasiconvexOn_iff_fderiv_nonneg` from
    `PaperLib.Analysis.Convex.StrongQuasiconvex`).
  - Equation `\eqref{intro}` (differentiable strong quasiconvexity conditions, lines 136–144):
    `StrongQuasiconvexOn.mul_norm_sq_le_fderiv_on`, `strongQuasiconvexOn_half_of_le_fderiv`.
  - Lemma 1 (quoted from Vladimirov–Nesterov–Chekanov `[12, p. 22]`, lines 154–168):
    disproved as printed in `Papers.arxiv_2509_21580.VncCounterexample`
    (`vnc_lemma_1_counterexample`, `not_vladimirov_nesterov_chekanov_lemma_printed`,
    `not_vladimirov_nesterov_chekanov_lemma_printed_of_differentiableAt`) and proved in repaired
    form in `Papers.arxiv_2509_21580.VncRepaired` (`vladimirov_nesterov_chekanov_lemma`,
    `vladimirov_nesterov_chekanov_lemma_of_forall`, `vladimirov_nesterov_chekanov_lemma_witness`).
  - Example 2 (counterexample to the quasiconvexity step under `g(u) ≥ g(a)`, lines 173–185):
    `vncExampleKappa`, `vncExampleG`, `vnc_example_2`, `not_quasiconvexOn_vncExampleG`
    (`Papers.arxiv_2509_21580.VncCounterexample`).
* **Section 2 — Preliminaries**:
  - One-dimensional and directional Dini derivatives (lines 199–215):
    `Real.upperRightDini`, `Real.lowerRightDini` (`PaperLib.Analysis.Real.DiniDeriv`),
    `lowerDiniDeriv` (`PaperLib.Analysis.Convex.LowerDiniSubgradient`),
    `upperDiniDeriv` (`PaperLib.Analysis.Convex.StrongQuasiconvex`).
  - Theorem 3 (`\label{Saks}`, Saks' Dini recovery theorem, lines 221–229):
    `saks_dini_recovery` (recalling
    `Real.intervalIntegral_le_sub_of_continuousOn_of_le_upperRightDini` from
    `PaperLib.Analysis.Convex.StrongQuasiconvex`) and directional-segment form
    `le_sub_of_segment_le_upperDiniDeriv` (`Papers.arxiv_2509_21580.FirstOrder`).
  - Strong quasiconvexity `\eqref{r:str-qcx}` and segment form `\eqref{r:new-form}` (lines
    235–250): `StrongQuasiconvexOn`, `strongQuasiconvexOn_iff`, `strongQuasiconvexOn_iff_segment`
    (`PaperLib.Analysis.Convex.StrongQuasiconvex`), and `strongQuasiconvexOn_iff_segment_norm`.
* **Section 3 — Main Results**:
  - Theorem 4 (`\label{Th:Charact1}`, `\eqref{no-integral}`, `\eqref{no-integral1}`, lines
    264–277) and Remark 5 (lines 390–393): `norm_sq_sub_segment_norm_sq`,
    `StrongQuasiconvexOn.le_sub_of_le_on_segment`,
    `StrongQuasiconvexOn.le_sub_norm_sq_diff_of_le_on_segment`,
    `strongQuasiconvexOn_half_of_le_sub_on_segment`,
    `strongQuasiconvexOn_half_of_le_sub_norm_sq_diff_on_segment`,
    `strongQuasiconvexOn_jumpStrongQuasiconvex_and_not_lowerSemicontinuousOn`
    (`Papers.arxiv_2509_21580.ZerothOrder`).
  - Theorem 6 (`\label{theo:2}`, `\eqref{r:Dini-neces}`, lines 398–416) and Remark 7 (lines
    475–478):
    - Part `(a)`: `le_lowerDiniDeriv_of_le_sub_on_segment`,
      `strictQuasiconvexOn_of_le_lowerDiniDeriv`, `le_sub_on_segment_of_le_lowerDiniDeriv`,
      `le_sub_on_segment_iff_le_lowerDiniDeriv` (`Papers.arxiv_2509_21580.FirstOrder`).
    - Part `(b)`: `StrongQuasiconvexOn.mul_norm_sq_le_lowerDiniDeriv`,
      `strongQuasiconvexOn_half_of_le_lowerDiniDeriv`.
  - Corollary 8 (`\label{Gateaux}`, `\eqref{basic'}`, lines 483–493):
    `StrongQuasiconvexOn.mul_norm_sq_le_gateauxDeriv_on`,
    `strongQuasiconvexOn_half_of_le_gateauxDeriv`.
  - Corollary 9 (`\label{strong_min}`, `\eqref{qgp:improve}`, lines 500–507):
    `StrongQuasiconvexOn.add_quarter_mul_norm_sq_le_of_isMinOn`,
    `StrongQuasiconvexOn.lt_of_isMinOn_of_ne` (`Papers.arxiv_2509_21580.ZerothOrder`).

## Formalization notes

All original definitions, theorems, corollaries, and examples of Hadjisavvas and Lara in Sections
2 and 3 (and Example 2 in Section 1) hold as stated. In Section 1 (`Had-Lara-2025.tex`, lines
154–168), Lemma 1 quotes the historical auxiliary lemma of Vladimirov, Nesterov, and Chekanov
`[12, p. 22]` while noting that its published argument requires amendment; as printed there,
restricting the differential hypothesis `(3)` to `g(u) ≥ g(a)` (together with writing `λ ∈ ]0, a[`
rather than `λ ∈ ]0, 1[`) does not imply the integral bound even for `a = 1`
(`vnc_lemma_1_counterexample`). Replacing `g(u) ≥ g(a)` with the sublevel comparison `g(u) ≥ g(v)`
and `λ ∈ ]0, 1[` yields a true theorem for arbitrary absolutely continuous `g` and nonnegative
integrable `κ` (`vladimirov_nesterov_chekanov_lemma` in
`Papers.arxiv_2509_21580.VncRepaired`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2509_21580

open Set
open scoped ENNReal

section PreliminaryRecalls

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Arrow–Enthoven characterization** (Section 1, `\eqref{char:AE}`, Gâteaux form): a
Gâteaux-differentiable function `h` on an open convex subset `C` of a real normed space `X` is
quasiconvex if and only if `h x ≤ h y` implies `0 ≤ gateauxDeriv ℝ h y (y - x)` for all
`x, y ∈ C`. -/
theorem arrow_enthoven_gateaux {C : Set X} {h : X → ℝ}
    (hC_open : IsOpen C) (hC_conv : Convex ℝ C) (hh : GateauxDifferentiableOn ℝ h C) :
    QuasiconvexOn ℝ C h ↔ ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C →
      h x ≤ h y → 0 ≤ gateauxDeriv ℝ h y (y - x) :=
  quasiconvexOn_iff_gateauxDeriv_nonneg hC_open hC_conv hh

/-- **Arrow–Enthoven characterization** (Section 1, `\eqref{char:AE}`, Fréchet form): a
Fréchet-differentiable function `h` on an open convex subset `C` of a real normed space `X` is
quasiconvex if and only if `h x ≤ h y` implies `0 ≤ fderiv ℝ h y (y - x)` for all
`x, y ∈ C`. -/
theorem arrow_enthoven_fderiv {C : Set X} {h : X → ℝ}
    (hC_open : IsOpen C) (hC_conv : Convex ℝ C) (hh : DifferentiableOn ℝ h C) :
    QuasiconvexOn ℝ C h ↔ ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C →
      h x ≤ h y → 0 ≤ fderiv ℝ h y (y - x) :=
  quasiconvexOn_iff_fderiv_nonneg hC_open hC_conv hh

/-- **Equivalent segment characterization of strong quasiconvexity** (Section 2,
`\eqref{r:new-form}`): `h` is `γ`-strongly quasiconvex on `C` if and only if `C` is convex and
`h x ≤ h y` implies `h z + γ / 2 * ‖z - x‖ * ‖y - z‖ ≤ h y` for all `x, y ∈ C` and
`z ∈ segment ℝ x y`. -/
theorem strongQuasiconvexOn_iff_segment_norm {C : Set X} {γ : ℝ} {h : X → ℝ} :
    StrongQuasiconvexOn C γ h ↔ Convex ℝ C ∧ ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C →
      ∀ ⦃z⦄, z ∈ segment ℝ x y → h x ≤ h y → h z + γ / 2 * ‖z - x‖ * ‖y - z‖ ≤ h y :=
  strongQuasiconvexOn_iff_segment

end PreliminaryRecalls

section UnifyingCharacterizations

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Nonsmooth first-order necessary condition for strong quasiconvexity**: if `h : X → ℝ` is
`γ`-strongly quasiconvex with `γ > 0` on an open subset `C` of a real normed space `X` (without
requiring continuity or lower semicontinuity of `h`), then for every `x, y ∈ C` satisfying
`h x ≤ h y`, `((γ / 2 * ‖y - x‖ ^ 2 : ℝ) : EReal) ≤ lowerDiniDeriv h y (y - x)`. -/
theorem StrongQuasiconvexOn.mul_norm_sq_le_lowerDiniDeriv {C : Set X} {γ : ℝ} {h : X → ℝ}
    (hC_open : IsOpen C) (hh : StrongQuasiconvexOn C γ h) (hγ : 0 < γ)
    {x y : X} (hx : x ∈ C) (hy : y ∈ C) (hxy : h x ≤ h y) :
    ((γ / 2 * ‖y - x‖ ^ 2 : ℝ) : EReal) ≤ lowerDiniDeriv h y (y - x) :=
  le_lowerDiniDeriv_of_le_sub_on_segment hC_open
    (fun _ hu _ hv _ ht0 ht1 huz ↦
      StrongQuasiconvexOn.le_sub_of_le_on_segment hh hγ hu hv ht0 ht1 huz)
    hx hy hxy

/-- **Nonsmooth first-order sufficient condition for strong quasiconvexity**: if `C` is an open
convex subset of a real normed space `X`, `0 < γ`, `h : X → ℝ` is continuous along closed line
segments in `C`, and `((γ / 2 * ‖y - x‖ ^ 2 : ℝ) : EReal) ≤ lowerDiniDeriv h y (y - x)` whenever
`x, y ∈ C` satisfy `h x ≤ h y`, then `h` is `(γ / 2)`-strongly quasiconvex on `C`. -/
theorem strongQuasiconvexOn_half_of_le_lowerDiniDeriv {C : Set X} {γ : ℝ} {h : X → ℝ}
    (hC_open : IsOpen C) (hC_conv : Convex ℝ C) (hγ : 0 < γ)
    (hcont : ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ContinuousOn h (segment ℝ x y))
    (hdini : ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → h x ≤ h y →
      ((γ / 2 * ‖y - x‖ ^ 2 : ℝ) : EReal) ≤ lowerDiniDeriv h y (y - x)) :
    StrongQuasiconvexOn C (γ / 2) h :=
  strongQuasiconvexOn_half_of_le_sub_on_segment hC_conv hγ hcont
    fun _ hx _ hy _ ht0 ht1 hxz ↦
      le_sub_on_segment_of_le_lowerDiniDeriv hC_open hC_conv hγ hcont hdini hx hy ht0 ht1 hxz

/-- **Gâteaux-differentiable necessary condition for strong quasiconvexity**: if `h : X → ℝ` is
Gâteaux differentiable on an open subset `C` of a real normed space `X` and `γ`-strongly
quasiconvex on `C` with `γ > 0`, then `γ / 2 * ‖y - x‖ ^ 2 ≤ gateauxDeriv ℝ h y (y - x)` for all
`x, y ∈ C` satisfying `h x ≤ h y`. -/
theorem StrongQuasiconvexOn.mul_norm_sq_le_gateauxDeriv_on {C : Set X} {γ : ℝ} {h : X → ℝ}
    (hC_open : IsOpen C) (hh_diff : GateauxDifferentiableOn ℝ h C)
    (hh : StrongQuasiconvexOn C γ h) (hγ : 0 < γ)
    {x y : X} (hx : x ∈ C) (hy : y ∈ C) (hxy : h x ≤ h y) :
    γ / 2 * ‖y - x‖ ^ 2 ≤ gateauxDeriv ℝ h y (y - x) := by
  have hd : GateauxDifferentiableAt ℝ h y :=
    (hC_open.gateauxDifferentiableOn_iff.mp hh_diff) y hy
  have hdini := StrongQuasiconvexOn.mul_norm_sq_le_lowerDiniDeriv hC_open hh hγ hx hy hxy
  rw [hd.hasGateauxDerivAt.lowerDiniDeriv_eq, EReal.coe_le_coe_iff] at hdini
  exact hdini

/-- **Gâteaux-differentiable sufficient condition for strong quasiconvexity**: if `h : X → ℝ` is
Gâteaux differentiable on an open convex subset `C` of a real normed space `X`, `0 < γ`, and
`γ / 2 * ‖y - x‖ ^ 2 ≤ gateauxDeriv ℝ h y (y - x)` for all `x, y ∈ C` satisfying `h x ≤ h y`, then
`h` is `(γ / 2)`-strongly quasiconvex on `C`. -/
theorem strongQuasiconvexOn_half_of_le_gateauxDeriv {C : Set X} {γ : ℝ} {h : X → ℝ}
    (hC_open : IsOpen C) (hC_conv : Convex ℝ C) (hγ : 0 < γ)
    (hh_diff : GateauxDifferentiableOn ℝ h C)
    (hgrad : ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → h x ≤ h y →
      γ / 2 * ‖y - x‖ ^ 2 ≤ gateauxDeriv ℝ h y (y - x)) :
    StrongQuasiconvexOn C (γ / 2) h := by
  refine strongQuasiconvexOn_half_of_le_lowerDiniDeriv hC_open hC_conv hγ
    (fun _ hx _ hy ↦ hh_diff.continuousOn_segment hC_conv hx hy)
    fun x hx y hy hxy ↦ ?_
  have hd : GateauxDifferentiableAt ℝ h y :=
    (hC_open.gateauxDifferentiableOn_iff.mp hh_diff) y hy
  rw [hd.hasGateauxDerivAt.lowerDiniDeriv_eq, EReal.coe_le_coe_iff]
  exact hgrad hx hy hxy

/-- **Fréchet-differentiable necessary condition for strong quasiconvexity**: if `h : X → ℝ` is
Fréchet differentiable on an open subset `C` of a real normed space `X` and `γ`-strongly
quasiconvex on `C` with `γ > 0`, then `γ / 2 * ‖y - x‖ ^ 2 ≤ fderiv ℝ h y (y - x)` for all
`x, y ∈ C` satisfying `h x ≤ h y`. -/
theorem StrongQuasiconvexOn.mul_norm_sq_le_fderiv_on {C : Set X} {γ : ℝ} {h : X → ℝ}
    (hC_open : IsOpen C) (hh_diff : DifferentiableOn ℝ h C)
    (hh : StrongQuasiconvexOn C γ h) (hγ : 0 < γ)
    {x y : X} (hx : x ∈ C) (hy : y ∈ C) (hxy : h x ≤ h y) :
    γ / 2 * ‖y - x‖ ^ 2 ≤ fderiv ℝ h y (y - x) := by
  have hy_diff : DifferentiableAt ℝ h y := (hh_diff y hy).differentiableAt (hC_open.mem_nhds hy)
  rw [← hy_diff.gateauxDeriv_eq_fderiv]
  exact StrongQuasiconvexOn.mul_norm_sq_le_gateauxDeriv_on
    hC_open hh_diff.gateauxDifferentiableOn hh hγ hx hy hxy

/-- **Fréchet-differentiable sufficient condition for strong quasiconvexity**: if `h : X → ℝ` is
Fréchet differentiable on an open convex subset `C` of a real normed space `X`, `0 < γ`, and
`γ / 2 * ‖y - x‖ ^ 2 ≤ fderiv ℝ h y (y - x)` for all `x, y ∈ C` satisfying `h x ≤ h y`, then `h`
is `(γ / 2)`-strongly quasiconvex on `C`. -/
theorem strongQuasiconvexOn_half_of_le_fderiv {C : Set X} {γ : ℝ} {h : X → ℝ}
    (hC_open : IsOpen C) (hC_conv : Convex ℝ C) (hγ : 0 < γ)
    (hh_diff : DifferentiableOn ℝ h C)
    (hgrad : ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → h x ≤ h y →
      γ / 2 * ‖y - x‖ ^ 2 ≤ fderiv ℝ h y (y - x)) :
    StrongQuasiconvexOn C (γ / 2) h := by
  refine strongQuasiconvexOn_half_of_le_gateauxDeriv hC_open hC_conv hγ
    hh_diff.gateauxDifferentiableOn fun x hx y hy hxy ↦ ?_
  have hy_diff : DifferentiableAt ℝ h y := (hh_diff y hy).differentiableAt (hC_open.mem_nhds hy)
  rw [hy_diff.gateauxDeriv_eq_fderiv]
  exact hgrad hx hy hxy

end UnifyingCharacterizations

section InfiniteDimensionalBenchmark

/-- By the Gâteaux sufficient condition with `γ = 1 / 2`, the non-convex potential
`x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2)` is `(1 / 4)`-strongly quasiconvex on the open unit ball of
`lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem strongQuasiconvexOn_l2BoundedRationalPotential_ball :
    StrongQuasiconvexOn (Metric.ball (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) (1 / 4)
      l2BoundedRationalPotential := by
  have hquarter : (1 / 4 : ℝ) = (1 / 2 : ℝ) / 2 := by norm_num
  rw [hquarter]
  exact strongQuasiconvexOn_half_of_le_gateauxDeriv Metric.isOpen_ball (convex_ball 0 1)
    (by norm_num : (0 : ℝ) < 1 / 2) gateauxDifferentiableOn_l2BoundedRationalPotential_ball
    fun x hx y hy hxy ↦ gateauxDeriv_condition_l2BoundedRationalPotential_ball x hx y hy hxy

/-- Sharpened quadratic growth bound `(1 / 16) * ‖y‖ ^ 2 ≤ l2BoundedRationalPotential y` on the
open unit ball of `lp (fun _ : ℕ ↦ ℝ) 2` around the unique minimizer `0`. -/
theorem quadratic_growth_l2BoundedRationalPotential_ball {y : lp (fun _ : ℕ ↦ ℝ) 2}
    (hy : y ∈ Metric.ball 0 1) :
    (1 / 16 : ℝ) * ‖y‖ ^ 2 ≤ l2BoundedRationalPotential y := by
  have hqg :=
    StrongQuasiconvexOn.add_quarter_mul_norm_sq_le_of_isMinOn
      strongQuasiconvexOn_l2BoundedRationalPotential_ball
      (by norm_num : (0 : ℝ) < 1 / 4) mem_ball_and_isMinOn_l2BoundedRationalPotential_zero.1
      mem_ball_and_isMinOn_l2BoundedRationalPotential_zero.2 hy
  rw [l2BoundedRationalPotential_zero, zero_add, sub_zero] at hqg
  linarith

/-- Joint intended-domain non-vacuity summary on the infinite-dimensional real Hilbert space
`lp (fun _ : ℕ ↦ ℝ) 2`: the open unit ball `Metric.ball 0 1` and smooth potential
`l2BoundedRationalPotential` simultaneously inhabit all hypotheses and conclusions of the Gâteaux,
lower directional Dini, zeroth-order, and quadratic growth theorems while failing `ConvexOn`. -/
theorem l2BoundedRationalPotential_intended_domain_summary :
    ¬ Module.Finite ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      IsOpen (Metric.ball (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) ∧
      Convex ℝ (Metric.ball (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) ∧
      GateauxDifferentiableOn ℝ l2BoundedRationalPotential
        (Metric.ball (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) ∧
      ¬ ConvexOn ℝ (Metric.ball (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) l2BoundedRationalPotential ∧
      StrongQuasiconvexOn (Metric.ball (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) (1 / 4)
        l2BoundedRationalPotential ∧
      ∀ y ∈ Metric.ball (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1,
        (1 / 16 : ℝ) * ‖y‖ ^ 2 ≤ l2BoundedRationalPotential y :=
  ⟨not_module_finite_lp_two, Metric.isOpen_ball, convex_ball 0 1,
    gateauxDifferentiableOn_l2BoundedRationalPotential_ball,
    not_convexOn_l2BoundedRationalPotential_ball,
    strongQuasiconvexOn_l2BoundedRationalPotential_ball,
    fun _ hy ↦ quadratic_growth_l2BoundedRationalPotential_ball hy⟩

end InfiniteDimensionalBenchmark

end Papers.arxiv_2509_21580
