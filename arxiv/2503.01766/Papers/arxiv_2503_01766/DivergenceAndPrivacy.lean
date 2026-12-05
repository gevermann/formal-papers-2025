module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentio Iverson, Gautam Kamath, Argyris
   Mouzakis, "Optimal Differentially Private Sampling of Unbounded Gaussians", arXiv:2503.01766
   (v1), https://arxiv.org/abs/2503.01766v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.DifferentialPrivacy.Indistinguishability
public import PaperLib.InformationTheory.FDivergence.Basic
public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.RadonNikodym

/-!
# $f$-Divergences, Hockey-Stick Divergence, and Differential Privacy Foundations

This module formalizes the probability, divergence, and differential privacy foundations of
`arXiv:2503.01766v1` (Sections 2.1–2.2 and Appendix B.3) under standard Lean axioms:

1. **$f$-divergences and normalized total variation distance**: the Csiszár $f$-divergence
   `InformationTheory.fDiv`, the total variation generator $f(x) = \frac{1}{2}|x - 1|$, and the
   normalized total variation distance `dTV` taking values in $[0, 1]$ with symmetry,
   nonnegativity, unit upper bound, triangle inequality, and `InformationTheory.fDiv` bridge.
2. **Hockey-Stick divergence and generator equivalences**: the Hockey-Stick generators
   $f_\gamma(x) = \max\{x - \gamma, 0\}$ and
   $\tilde{f}_\gamma(x) = \frac{1}{2}|x - \gamma| - \frac{1}{2}(\gamma - 1)$, the measure-theoretic
   Hockey-Stick divergence `hockeyStickDiv γ P Q` defined as $\sup_S (P(S) - \gamma Q(S))$, its
   Radon--Nikodym integral and $L^1$ density representations, its bridge to
   `InformationTheory.fDiv`, its reduction to `dTV` at $\gamma = 1$ ($\varepsilon = 0$), and its
   equivalence with `InformationTheory.IsApproxIndistinguishable`.
3. **Differential privacy, conditional differential privacy, and composition with halting**:
   $(\varepsilon, \delta)$-differential privacy (`InformationTheory.IsDifferentiallyPrivate`),
   pure $\varepsilon$-differential privacy (`IsPureDifferentiallyPrivate`), the Hockey-Stick
   divergence characterization of $(\varepsilon, \delta)$-DP, $(\varepsilon, \delta)$-DP under a
   dataset condition $\Psi$ (`IsDPWorkedUnderCondition`), and the composition theorem for
   mechanisms that halt under $\neg \Psi$ (`composition_halting_add`, `composition_halting`).
4. **Data-processing inequality, joint convexity, and weak triangle inequality**: data-processing
   inequalities and invertibility equalities for `InformationTheory.fDiv`, `hockeyStickDiv`, and
   `dTV`; joint convexity under both finite convex combinations and integral mixtures over a
   probability measure; and the weak triangle inequality for Hockey-Stick divergence.

## Main declarations

- `Papers.arxiv_2503_01766.tvGenerator`, `Papers.arxiv_2503_01766.dTV`,
  `Papers.arxiv_2503_01766.dTV_symm`, `Papers.arxiv_2503_01766.dTV_nonneg`,
  `Papers.arxiv_2503_01766.dTV_le_one`, `Papers.arxiv_2503_01766.dTV_triangle`,
  `Papers.arxiv_2503_01766.fDiv_tvGenerator_eq_ofReal_dTV`.
- `Papers.arxiv_2503_01766.hockeyStickGenerator`,
  `Papers.arxiv_2503_01766.hockeyStickAbsGenerator`,
  `Papers.arxiv_2503_01766.hockeyStickDiv`,
  `Papers.arxiv_2503_01766.hockeyStickDiv_eq_integral_max_rnDeriv`,
  `Papers.arxiv_2503_01766.hockeyStickDiv_eq_half_integral_abs_rnDeriv`,
  `Papers.arxiv_2503_01766.fDiv_hockeyStickGenerator_eq_ofReal`,
  `Papers.arxiv_2503_01766.hockeyStickDiv_exp_le_iff`,
  `Papers.arxiv_2503_01766.isApproxIndistinguishable_iff_hockeyStickDiv_le`,
  `Papers.arxiv_2503_01766.hockeyStickDiv_one_eq_dTV`.
- `Papers.arxiv_2503_01766.IsPureDifferentiallyPrivate`,
  `Papers.arxiv_2503_01766.isDifferentiallyPrivate_iff_hockeyStickDiv_le`,
  `Papers.arxiv_2503_01766.IsDPWorkedUnderCondition`,
  `Papers.arxiv_2503_01766.composeWithHalting`,
  `Papers.arxiv_2503_01766.composition_halting_add`,
  `Papers.arxiv_2503_01766.composition_halting`.
- `Papers.arxiv_2503_01766.fDiv_dpi_map`, `Papers.arxiv_2503_01766.fDiv_dpi_kernel`,
  `Papers.arxiv_2503_01766.hockeyStickDiv_map_le`,
  `Papers.arxiv_2503_01766.hockeyStickDiv_comp_le`,
  `Papers.arxiv_2503_01766.fDiv_comp_le_lintegral`,
  `Papers.arxiv_2503_01766.fDiv_convex_combination_le`,
  `Papers.arxiv_2503_01766.hockeyStickDiv_convex_combination_le`,
  `Papers.arxiv_2503_01766.hockeyStickDiv_comp_le_integral`,
  `Papers.arxiv_2503_01766.hockeyStickDiv_mul_le`,
  `Papers.arxiv_2503_01766.hockeyStickDiv_exp_add_le`.

## Source correspondence

- `prelim.tex`:
  - Definition 2.1 (`def:f_div`): `InformationTheory.fDiv`, `tvGenerator`, `dTV`,
    `fDiv_tvGenerator_eq_ofReal_dTV`, `dTV_symm`, `dTV_nonneg`, `dTV_le_one`, `dTV_triangle`.
  - Definition 2.2 (`def:hs_div`): `hockeyStickGenerator`, `hockeyStickAbsGenerator`,
    `hockeyStickDiv`, `hockeyStickDiv_eq_integral_max_rnDeriv`,
    `hockeyStickDiv_eq_half_integral_abs_rnDeriv`, `hockeyStickDiv_eq_integral_rnDeriv_of_ac`,
    `hockeyStickDiv_eq_half_integral_abs_sub_of_ac`.
  - Remark 2.3 (`rem:hs_div_equiv`): `hockeyStickGenerator_eq_add_linear`,
    `fDiv_hockeyStickGenerator_eq_ofReal`, `fDiv_hockeyStickAbsGenerator_eq_ofReal`,
    `fDiv_hockeyStickGenerator_eq_fDiv_hockeyStickAbsGenerator`, `hockeyStickDiv_exp_le_iff`,
    `isApproxIndistinguishable_iff_hockeyStickDiv_le`, `hockeyStickDiv_one_eq_dTV`,
    `hockeyStickDiv_exp_zero_eq_dTV`.
  - Definition 2.4 (`def:dp`): `InformationTheory.IsDifferentiallyPrivate`,
    `isDifferentiallyPrivate_iff_forall_adjacent_event`.
  - Remark 2.5 (`rem:pure_dp`): `IsPureDifferentiallyPrivate`,
    `isPureDifferentiallyPrivate_iff_forall_adjacent_event`.
  - Remark 2.6 (`rem:dp_hs`): `isDifferentiallyPrivate_iff_hockeyStickDiv_le`,
    `isPureDifferentiallyPrivate_iff_hockeyStickDiv_le`.
  - Definition 2.7 (`def:dp_under_condition`): `IsDPWorkedUnderCondition`, `IsDPUnderCondition`,
    `isDPWorkedUnderCondition_iff_forall_event`,
    `isDPWorkedUnderCondition_iff_hockeyStickDiv_le`.
  - Lemma 2.8 (`lem:composition_halting`): `composeWithHalting`, `composition_halting_add`,
    `composition_halting`, `composition_halting_kernel`.
- `prob_facts.tex`:
  - Fact B.11 (lines 131–139): `fDiv_dpi_map`, `fDiv_dpi_map_eq_of_leftInverse`,
    `fDiv_dpi_measurableEquiv`, `fDiv_dpi_kernel`, `hockeyStickDiv_map_le`,
    `hockeyStickDiv_map_eq_of_leftInverse`, `hockeyStickDiv_map_measurableEquiv`,
    `hockeyStickDiv_comp_le`.
  - Fact B.12 (lines 141–149): `fDiv_compProd_right`, `fDiv_comp_le_lintegral`,
    `fDiv_convex_combination_le`, `hockeyStickDiv_smul_add_le`,
    `hockeyStickDiv_convex_combination_le`, `hockeyStickDiv_comp_le_integral`,
    `dTV_convex_combination_le`.
  - Lemma B.13 (lines 158–165): `hockeyStickDiv_mul_le`,
    `hockeyStickDiv_mul_le_of_ge_one`, `hockeyStickDiv_exp_add_le`,
    `hockeyStickDiv_exp_le_two_mul_add`.

## Formalization Notes

None.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2503_01766

/-! ### Section 1: $f$-Divergence and Normalized Total Variation Distance -/

section TotalVariation

variable {α : Type*} [MeasurableSpace α]

/-- Convex generator $f(x) = \frac{1}{2}|x - 1|$ of the normalized total variation distance. -/
noncomputable def tvGenerator (x : ℝ) : ℝ := |x - 1| / 2

/-- Definitional unfolding of `tvGenerator`. -/
lemma tvGenerator_def (x : ℝ) : tvGenerator x = |x - 1| / 2 := by rfl

/-- Evaluation of `tvGenerator` at $x = 1$. -/
@[simp, grind =]
lemma tvGenerator_one : tvGenerator 1 = 0 := by simp [tvGenerator]

/-- Nonnegativity of `tvGenerator`. -/
lemma tvGenerator_nonneg (x : ℝ) : 0 ≤ tvGenerator x := by rw [tvGenerator_def]; positivity

/-- Convexity of `tvGenerator` on $(0, \infty)$. -/
theorem convexOn_tvGenerator : ConvexOn ℝ (Set.Ioi (0 : ℝ)) tvGenerator := by
  refine ⟨convex_Ioi (0 : ℝ), fun x _ y _ u v hu hv huv ↦ ?_⟩
  simp only [tvGenerator, smul_eq_mul]
  have htri : |u * x + v * y - 1| ≤ u * |x - 1| + v * |y - 1| := by
    rw [show u * x + v * y - 1 = u * (x - 1) + v * (y - 1) by linarith]
    exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv])
  linarith

/-- Normalized total variation distance $\mathrm{d}_{\mathrm{TV}}(P, Q) \in [0, 1]$ between finite
measures $P$ and $Q$, defined as half of `MeasureTheory.tvDist P Q`. -/
noncomputable def dTV (P Q : Measure α) : ℝ := MeasureTheory.tvDist P Q / 2

/-- Definitional unfolding of `dTV`. -/
lemma dTV_def (P Q : Measure α) : dTV P Q = MeasureTheory.tvDist P Q / 2 := by rfl

/-- Self total variation distance vanishes. -/
@[simp, grind =]
theorem dTV_self (P : Measure α) : dTV P P = 0 := by simp [dTV]

/-- Symmetry of normalized total variation distance. -/
theorem dTV_symm (P Q : Measure α) : dTV P Q = dTV Q P := by
  rw [dTV_def, dTV_def, MeasureTheory.tvDist_comm]

/-- Nonnegativity of normalized total variation distance. -/
theorem dTV_nonneg (P Q : Measure α) : 0 ≤ dTV P Q :=
  div_nonneg MeasureTheory.tvDist_nonneg zero_le_two

/-- Unit upper bound for probability measures: $\mathrm{d}_{\mathrm{TV}}(P, Q) \le 1$. -/
theorem dTV_le_one (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    dTV P Q ≤ 1 := by
  rw [dTV_def, div_le_iff₀ zero_lt_two]
  simpa [probReal_univ, one_add_one_eq_two] using MeasureTheory.tvDist_le_add (μ := P) (ν := Q)

/-- Triangle inequality for normalized total variation distance. -/
theorem dTV_triangle (P Q R : Measure α) [IsFiniteMeasure Q] :
    dTV P R ≤ dTV P Q + dTV Q R := by
  rw [dTV_def, dTV_def, dTV_def, ← add_div]
  exact div_le_div_of_nonneg_right (MeasureTheory.tvDist_triangle P Q R) zero_le_two

/-- For finite measures $P, Q$, $\mathrm{d}_{\mathrm{TV}}(P, Q) = 0$ if and only if $P = Q$. -/
@[simp, grind =]
theorem dTV_eq_zero_iff (P Q : Measure α) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    dTV P Q = 0 ↔ P = Q := by
  rw [dTV_def, div_eq_zero_iff, MeasureTheory.tvDist_eq_zero_iff]; simp

/-- The $f$-divergence generated by `tvGenerator` ($f(x) = \frac{1}{2}|x - 1|$) equals
`ENNReal.ofReal (dTV P Q)` for probability measures $P \ll Q$. -/
theorem fDiv_tvGenerator_eq_ofReal_dTV {P Q : Measure α}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q) :
    fDiv tvGenerator P Q = ENNReal.ofReal (dTV P Q) :=
  InformationTheory.fDiv_abs_sub_one_div_two hPQ

/-- For probability measures $P, Q$, $\mathrm{d}_{\mathrm{TV}}(P, Q) \le c$ ($c \ge 0$) if and only
if $P.\mathrm{real}(S) - Q.\mathrm{real}(S) \le c$ for every measurable event $S$. -/
theorem dTV_le_iff {P Q : Measure α} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {c : ℝ} (hc : 0 ≤ c) :
    dTV P Q ≤ c ↔ ∀ S : Set α, MeasurableSet S → P.real S - Q.real S ≤ c := by
  rw [dTV_def, div_le_iff₀' zero_lt_two]
  have hetv : MeasureTheory.tvDist P Q ≤ 2 * c ↔
      MeasureTheory.etvDist P Q ≤ 2 * ENNReal.ofReal c := by
    rw [MeasureTheory.tvDist, ← ENNReal.ofReal_le_ofReal_iff (mul_nonneg zero_le_two hc),
      ENNReal.ofReal_toReal (MeasureTheory.etvDist_ne_top P Q),
      ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  rw [hetv, MeasureTheory.etvDist_le_two_mul_iff (by simp)]
  refine forall_congr' fun S ↦ imp_congr_right fun _ ↦ ?_
  rw [sub_le_iff_le_add']
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have htr := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top Q S, ENNReal.ofReal_ne_top⟩) h
    simpa [Measure.real, ENNReal.toReal_add (measure_ne_top Q S) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hc] using htr
  · have hof := ENNReal.ofReal_le_ofReal h
    rwa [ENNReal.ofReal_add measureReal_nonneg hc, ofReal_measureReal, ofReal_measureReal] at hof

/-- For probability measures $P, Q$ and any measurable set $S$,
$P.\mathrm{real}(S) - Q.\mathrm{real}(S) \le \mathrm{d}_{\mathrm{TV}}(P, Q)$. -/
theorem measureReal_sub_le_dTV (P Q : Measure α)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {S : Set α} (hS : MeasurableSet S) :
    P.real S - Q.real S ≤ dTV P Q :=
  (dTV_le_iff (dTV_nonneg P Q)).mp le_rfl S hS

end TotalVariation

/-! ### Section 2: Hockey-Stick Divergence and Generator Equivalences -/

section HockeyStickDivergence

variable {α : Type*} [MeasurableSpace α]

/-- Standard generator $f_\gamma(x) = \max\{x - \gamma, 0\}$ of the Hockey-Stick divergence. -/
def hockeyStickGenerator (γ x : ℝ) : ℝ := max (x - γ) 0

/-- Definitional unfolding of `hockeyStickGenerator`. -/
lemma hockeyStickGenerator_def (γ x : ℝ) : hockeyStickGenerator γ x = max (x - γ) 0 := by rfl

/-- Nonnegativity of `hockeyStickGenerator`. -/
lemma hockeyStickGenerator_nonneg (γ x : ℝ) : 0 ≤ hockeyStickGenerator γ x :=
  le_max_right (x - γ) 0

/-- When $\gamma \ge 1$, `hockeyStickGenerator γ 1 = 0`. -/
@[simp, grind =]
lemma hockeyStickGenerator_one {γ : ℝ} (hγ : 1 ≤ γ) : hockeyStickGenerator γ 1 = 0 :=
  max_eq_right (sub_nonpos.mpr hγ)

/-- Continuity of `hockeyStickGenerator γ`. -/
lemma continuous_hockeyStickGenerator (γ : ℝ) : Continuous (hockeyStickGenerator γ) := by
  unfold hockeyStickGenerator; fun_prop

/-- Convexity of `hockeyStickGenerator γ` on $(0, \infty)$. -/
theorem convexOn_hockeyStickGenerator (γ : ℝ) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (hockeyStickGenerator γ) := by
  refine ⟨convex_Ioi (0 : ℝ), fun x _ y _ u v hu hv huv ↦ ?_⟩
  simp only [hockeyStickGenerator, smul_eq_mul]
  refine max_le ?_
    (add_nonneg (mul_nonneg hu (le_max_right _ _)) (mul_nonneg hv (le_max_right _ _)))
  have hx : u * (x - γ) ≤ u * max (x - γ) 0 := mul_le_mul_of_nonneg_left (le_max_left _ _) hu
  have hy : v * (y - γ) ≤ v * max (y - γ) 0 := mul_le_mul_of_nonneg_left (le_max_left _ _) hv
  have hlin : u * x + v * y - γ = u * (x - γ) + v * (y - γ) := by linear_combination γ * huv
  linarith

/-- Alternative $L^1$ generator $\tilde{f}_\gamma(x) = \frac{1}{2}|x - \gamma| -
\frac{1}{2}(\gamma - 1)$ of the Hockey-Stick divergence. -/
noncomputable def hockeyStickAbsGenerator (γ x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * |x - γ| - (1 / 2 : ℝ) * (γ - 1)

/-- Definitional unfolding of `hockeyStickAbsGenerator`. -/
lemma hockeyStickAbsGenerator_def (γ x : ℝ) :
    hockeyStickAbsGenerator γ x = (1 / 2 : ℝ) * |x - γ| - (1 / 2 : ℝ) * (γ - 1) := by rfl

/-- When $\gamma \ge 1$, `hockeyStickAbsGenerator γ 1 = 0`. -/
@[simp, grind =]
lemma hockeyStickAbsGenerator_one {γ : ℝ} (hγ : 1 ≤ γ) : hockeyStickAbsGenerator γ 1 = 0 := by
  rw [hockeyStickAbsGenerator_def, abs_of_nonpos (sub_nonpos.mpr hγ)]; ring

/-- The two Hockey-Stick generators $f_\gamma$ and $\tilde{f}_\gamma$ differ by the affine multiple
$\frac{1}{2}(x - 1)$: $f_\gamma(x) = \tilde{f}_\gamma(x) + \frac{1}{2}(x - 1)$. -/
theorem hockeyStickGenerator_eq_add_linear (γ x : ℝ) :
    hockeyStickGenerator γ x = hockeyStickAbsGenerator γ x + (1 / 2 : ℝ) * (x - 1) := by
  rw [hockeyStickGenerator_def, hockeyStickAbsGenerator_def]
  rcases le_total (x - γ) 0 with hle | hge
  · rw [max_eq_right hle, abs_of_nonpos hle]; ring
  · rw [max_eq_left hge, abs_of_nonneg hge]; ring

/-- At $\gamma = 1$, `hockeyStickAbsGenerator 1` coincides with `tvGenerator`. -/
@[simp, grind =]
theorem hockeyStickAbsGenerator_one_eq_tvGenerator (x : ℝ) :
    hockeyStickAbsGenerator 1 x = tvGenerator x := by
  rw [hockeyStickAbsGenerator_def, tvGenerator_def]; ring

/-- Convexity of `hockeyStickAbsGenerator γ` on $(0, \infty)$. -/
theorem convexOn_hockeyStickAbsGenerator (γ : ℝ) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (hockeyStickAbsGenerator γ) := by
  refine ⟨convex_Ioi (0 : ℝ), fun x _ y _ u v hu hv huv ↦ ?_⟩
  simp only [hockeyStickAbsGenerator, smul_eq_mul]
  have htri : |u * x + v * y - γ| ≤ u * |x - γ| + v * |y - γ| := by
    rw [show u * x + v * y - γ = u * (x - γ) + v * (y - γ) by linear_combination γ * huv]
    exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv])
  have hconst : (1 / 2 : ℝ) * (γ - 1) =
      u * ((1 / 2 : ℝ) * (γ - 1)) + v * ((1 / 2 : ℝ) * (γ - 1)) := by
    linear_combination -((1 / 2 : ℝ) * (γ - 1)) * huv
  linarith

/-- The Hockey-Stick divergence $D_\gamma(P \Vert Q) = \sup_{S} (P(S) - \gamma Q(S))$ over all
measurable events $S \subseteq \alpha$, valued in `ℝ`. -/
noncomputable def hockeyStickDiv (γ : ℝ) (P Q : Measure α) : ℝ :=
  ⨆ S : {S : Set α // MeasurableSet S}, (P.real S.1 - γ * Q.real S.1)

/-- Definitional unfolding of `hockeyStickDiv`. -/
lemma hockeyStickDiv_def (γ : ℝ) (P Q : Measure α) :
    hockeyStickDiv γ P Q =
      ⨆ S : {S : Set α // MeasurableSet S}, (P.real S.1 - γ * Q.real S.1) := by rfl

private instance nonempty_measurableSet_subtype : Nonempty {S : Set α // MeasurableSet S} :=
  ⟨⟨∅, MeasurableSet.empty⟩⟩

private lemma bddAbove_hockeyStickDiv_of_finite (γ : ℝ) (P Q : Measure α)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    BddAbove (Set.range fun S : {S : Set α // MeasurableSet S} ↦ P.real S.1 - γ * Q.real S.1) := by
  refine ⟨P.real Set.univ + |γ| * Q.real Set.univ, ?_⟩
  rintro _ ⟨S, rfl⟩
  have hPS : P.real S.1 ≤ P.real Set.univ := measureReal_mono (Set.subset_univ S.1)
  have hQS : Q.real S.1 ≤ Q.real Set.univ := measureReal_mono (Set.subset_univ S.1)
  have hγQ : -(γ * Q.real S.1) ≤ |γ| * Q.real Set.univ := by
    calc
      -(γ * Q.real S.1) ≤ |γ * Q.real S.1| := neg_le_abs _
      _ = |γ| * Q.real S.1 := by rw [abs_mul, abs_of_nonneg measureReal_nonneg]
      _ ≤ |γ| * Q.real Set.univ := mul_le_mul_of_nonneg_left hQS (abs_nonneg γ)
  linarith

/-- For any finite measures $P, Q$ and measurable event $S \subseteq \alpha$,
$P.\mathrm{real}(S) - \gamma Q.\mathrm{real}(S) \le D_\gamma(P \Vert Q)$. -/
theorem measureReal_sub_mul_le_hockeyStickDiv (γ : ℝ) (P Q : Measure α)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] {S : Set α} (hS : MeasurableSet S) :
    P.real S - γ * Q.real S ≤ hockeyStickDiv γ P Q :=
  le_ciSup (bddAbove_hockeyStickDiv_of_finite γ P Q) ⟨S, hS⟩

/-- Upper-bound criterion for `hockeyStickDiv`: if $P.\mathrm{real}(S) - \gamma Q.\mathrm{real}(S)
\le \delta$ for every measurable set $S$, then $D_\gamma(P \Vert Q) \le \delta$. -/
theorem hockeyStickDiv_le_of_forall_le {γ δ : ℝ} {P Q : Measure α}
    (h : ∀ S : Set α, MeasurableSet S → P.real S - γ * Q.real S ≤ δ) :
    hockeyStickDiv γ P Q ≤ δ :=
  ciSup_le fun S ↦ h S.1 S.2

/-- Exact eventwise characterization of $D_\gamma(P \Vert Q) \le \delta$ for finite measures
$P, Q$. -/
theorem hockeyStickDiv_le_iff (γ δ : ℝ) (P Q : Measure α)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    hockeyStickDiv γ P Q ≤ δ ↔
      ∀ S : Set α, MeasurableSet S → P.real S ≤ γ * Q.real S + δ := by
  rw [hockeyStickDiv_def, ciSup_le_iff (bddAbove_hockeyStickDiv_of_finite γ P Q)]
  refine ⟨fun h S hS ↦ sub_le_iff_le_add'.mp (h ⟨S, hS⟩),
    fun h S ↦ sub_le_iff_le_add'.mpr (h S.1 S.2)⟩

/-- Nonnegativity of the Hockey-Stick divergence $D_\gamma(P \Vert Q) \ge 0$ for finite measures
$P, Q$. -/
theorem hockeyStickDiv_nonneg (γ : ℝ) (P Q : Measure α)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    0 ≤ hockeyStickDiv γ P Q := by
  simpa using measureReal_sub_mul_le_hockeyStickDiv γ P Q MeasurableSet.empty

/-- For a probability measure $P$, finite measure $Q$, and $\gamma \ge 0$,
$D_\gamma(P \Vert Q) \le 1$. -/
theorem hockeyStickDiv_le_one {γ : ℝ} (hγ : 0 ≤ γ) (P Q : Measure α)
    [IsProbabilityMeasure P] :
    hockeyStickDiv γ P Q ≤ 1 := by
  refine hockeyStickDiv_le_of_forall_le fun S _ ↦ ?_
  have hPS : P.real S ≤ 1 := (measureReal_mono (Set.subset_univ S)).trans_eq probReal_univ
  have hγQ : 0 ≤ γ * Q.real S := mul_nonneg hγ measureReal_nonneg
  linarith

/-- When $\gamma \ge 1$, the self Hockey-Stick divergence $D_\gamma(P \Vert P)$ vanishes. -/
@[simp, grind =]
theorem hockeyStickDiv_self_of_ge_one {γ : ℝ} (hγ : 1 ≤ γ) (P : Measure α)
    [IsFiniteMeasure P] :
    hockeyStickDiv γ P P = 0 := by
  refine le_antisymm (hockeyStickDiv_le_of_forall_le fun S _ ↦ ?_) (hockeyStickDiv_nonneg γ P P)
  have hle : P.real S ≤ γ * P.real S := le_mul_of_one_le_left measureReal_nonneg hγ
  linarith

/-- Antitonicity of $D_\gamma(P \Vert Q)$ in the threshold parameter $\gamma$. -/
theorem hockeyStickDiv_anti_left {γ₁ γ₂ : ℝ} (hγ : γ₁ ≤ γ₂) (P Q : Measure α)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    hockeyStickDiv γ₂ P Q ≤ hockeyStickDiv γ₁ P Q := by
  refine hockeyStickDiv_le_of_forall_le fun S hS ↦ ?_
  have hle : γ₁ * Q.real S ≤ γ₂ * Q.real S := mul_le_mul_of_nonneg_right hγ measureReal_nonneg
  linarith [measureReal_sub_mul_le_hockeyStickDiv γ₁ P Q hS]

/-- Two-indexed supremum representation of `hockeyStickDiv`. -/
theorem hockeyStickDiv_eq_iSup (γ : ℝ) (P Q : Measure α)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    hockeyStickDiv γ P Q = ⨆ (S : Set α) (_ : MeasurableSet S), (P.real S - γ * Q.real S) := by
  have h_inner_eq : ∀ {S : Set α}, MeasurableSet S →
      (⨆ (_ : MeasurableSet S), (P.real S - γ * Q.real S)) = P.real S - γ * Q.real S :=
    fun {S} hS ↦ by
      have : Nonempty (MeasurableSet S) := ⟨hS⟩
      exact le_antisymm (ciSup_le fun _ ↦ le_rfl)
        (le_ciSup ⟨P.real S - γ * Q.real S, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩ hS)
  have hbdd_outer : BddAbove
      (Set.range fun S : Set α ↦ ⨆ (_ : MeasurableSet S), (P.real S - γ * Q.real S)) := by
    refine ⟨hockeyStickDiv γ P Q, ?_⟩
    rintro _ ⟨S, rfl⟩
    dsimp only
    by_cases hS : MeasurableSet S
    · rw [h_inner_eq hS]; exact measureReal_sub_mul_le_hockeyStickDiv γ P Q hS
    · have : IsEmpty (MeasurableSet S) := ⟨hS⟩
      rw [Real.iSup_of_isEmpty]; exact hockeyStickDiv_nonneg γ P Q
  apply le_antisymm
  · refine hockeyStickDiv_le_of_forall_le fun S hS ↦ ?_
    rw [← h_inner_eq hS]; exact le_ciSup hbdd_outer S
  · refine ciSup_le fun S ↦ ?_
    by_cases hS : MeasurableSet S
    · rw [h_inner_eq hS]; exact measureReal_sub_mul_le_hockeyStickDiv γ P Q hS
    · have : IsEmpty (MeasurableSet S) := ⟨hS⟩
      rw [Real.iSup_of_isEmpty]; exact hockeyStickDiv_nonneg γ P Q

private lemma measureReal_eq_setIntegral_rnDeriv {P μ : Measure α}
    [IsFiniteMeasure P] [SigmaFinite μ] (hPμ : P ≪ μ) {S : Set α} (hS : MeasurableSet S) :
    P.real S = ∫ x in S, (P.rnDeriv μ x).toReal ∂μ := by
  have h := MeasureTheory.setIntegral_toReal_rnDeriv_mul hPμ (f := fun _ ↦ (1 : ℝ)) hS
  simpa [mul_one, setIntegral_one_eq_measureReal] using h.symm

/-- **Radon--Nikodym integral representation of Hockey-Stick divergence**: for any finite measures
$P, Q$ dominated by a $\sigma$-finite measure $\mu$ ($P \ll \mu$ and $Q \ll \mu$) and any
$\gamma \in \mathbb{R}$,
$$D_\gamma(P \Vert Q) = \int \max\Bigl(\frac{dP}{d\mu}(x) - \gamma \frac{dQ}{d\mu}(x), 0\Bigr)\,
d\mu(x).$$ -/
theorem hockeyStickDiv_eq_integral_max_rnDeriv (γ : ℝ) {P Q μ : Measure α}
    [IsFiniteMeasure P] [IsFiniteMeasure Q] [SigmaFinite μ]
    (hPμ : P ≪ μ) (hQμ : Q ≪ μ) :
    hockeyStickDiv γ P Q =
      ∫ x, max ((P.rnDeriv μ x).toReal - γ * (Q.rnDeriv μ x).toReal) 0 ∂μ := by
  set p : α → ℝ := fun x ↦ (P.rnDeriv μ x).toReal
  set q : α → ℝ := fun x ↦ (Q.rnDeriv μ x).toReal
  have hp_meas : Measurable p := (P.measurable_rnDeriv μ).ennreal_toReal
  have hq_meas : Measurable q := (Q.measurable_rnDeriv μ).ennreal_toReal
  have hp_int : Integrable p μ := Measure.integrable_toReal_rnDeriv
  have hq_int : Integrable q μ := Measure.integrable_toReal_rnDeriv
  have hdiff_int : Integrable (fun x ↦ p x - γ * q x) μ := hp_int.sub (hq_int.const_mul γ)
  have hmax_int : Integrable (fun x ↦ max (p x - γ * q x) 0) μ :=
    hdiff_int.sup (integrable_zero α ℝ μ)
  have h_sub_eq : ∀ {S : Set α}, MeasurableSet S →
      P.real S - γ * Q.real S = ∫ x in S, (p x - γ * q x) ∂μ := fun {S} hS ↦ by
    rw [measureReal_eq_setIntegral_rnDeriv hPμ hS, measureReal_eq_setIntegral_rnDeriv hQμ hS,
      ← integral_const_mul, ← integral_sub hp_int.integrableOn (hq_int.const_mul γ).integrableOn]
  apply le_antisymm
  · refine hockeyStickDiv_le_of_forall_le fun S hS ↦ ?_
    rw [h_sub_eq hS]
    calc
      ∫ x in S, (p x - γ * q x) ∂μ ≤ ∫ x in S, max (p x - γ * q x) 0 ∂μ :=
        setIntegral_mono_on hdiff_int.integrableOn hmax_int.integrableOn hS
          fun x _ ↦ le_max_left _ _
      _ ≤ ∫ x, max (p x - γ * q x) 0 ∂μ :=
        setIntegral_le_integral hmax_int (ae_of_all _ fun _ ↦ le_max_right _ _)
  · let Sstar : Set α := {x | 0 ≤ p x - γ * q x}
    have hSstar : MeasurableSet Sstar :=
      measurableSet_le measurable_const (hp_meas.sub (measurable_const.mul hq_meas))
    have h_ind : (fun x ↦ max (p x - γ * q x) 0) = Sstar.indicator (fun x ↦ p x - γ * q x) := by
      ext x
      by_cases hx : x ∈ Sstar
      · rw [Set.indicator_of_mem hx, max_eq_left hx]
      · rw [Set.indicator_of_notMem hx, max_eq_right (le_of_not_ge hx)]
    rw [h_ind, integral_indicator hSstar, ← h_sub_eq hSstar]
    exact measureReal_sub_mul_le_hockeyStickDiv γ P Q hSstar

/-- **$L^1$ density characterization of Hockey-Stick divergence**: for probability measures $P, Q$
dominated by a $\sigma$-finite measure $\mu$ ($P \ll \mu$ and $Q \ll \mu$) and any
$\gamma \in \mathbb{R}$,
$$D_\gamma(P \Vert Q) = \frac{1}{2} \int \Bigl|\frac{dP}{d\mu}(x) - \gamma \frac{dQ}{d\mu}(x)\Bigr|
\, d\mu(x) - \frac{1}{2}(\gamma - 1).$$ -/
theorem hockeyStickDiv_eq_half_integral_abs_rnDeriv (γ : ℝ) {P Q μ : Measure α}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [SigmaFinite μ]
    (hPμ : P ≪ μ) (hQμ : Q ≪ μ) :
    hockeyStickDiv γ P Q =
      (1 / 2 : ℝ) * ∫ x, |(P.rnDeriv μ x).toReal - γ * (Q.rnDeriv μ x).toReal| ∂μ -
        (1 / 2 : ℝ) * (γ - 1) := by
  set p : α → ℝ := fun x ↦ (P.rnDeriv μ x).toReal
  set q : α → ℝ := fun x ↦ (Q.rnDeriv μ x).toReal
  have hp_int : Integrable p μ := Measure.integrable_toReal_rnDeriv
  have hq_int : Integrable q μ := Measure.integrable_toReal_rnDeriv
  have hdiff_int : Integrable (fun x ↦ p x - γ * q x) μ := hp_int.sub (hq_int.const_mul γ)
  have hp_univ : ∫ x, p x ∂μ = 1 := by
    simpa [probReal_univ] using (measureReal_eq_setIntegral_rnDeriv hPμ MeasurableSet.univ).symm
  have hq_univ : ∫ x, q x ∂μ = 1 := by
    simpa [probReal_univ] using (measureReal_eq_setIntegral_rnDeriv hQμ MeasurableSet.univ).symm
  have h_pt : (fun x ↦ max (p x - γ * q x) 0) =
      fun x ↦ (1 / 2 : ℝ) * |p x - γ * q x| + (1 / 2 : ℝ) * (p x - γ * q x) := by
    ext x
    rcases le_total (p x - γ * q x) 0 with hle | hge
    · rw [max_eq_right hle, abs_of_nonpos hle]; ring
    · rw [max_eq_left hge, abs_of_nonneg hge]; ring
  rw [hockeyStickDiv_eq_integral_max_rnDeriv γ hPμ hQμ, h_pt,
    integral_add (hdiff_int.abs.const_mul (1 / 2)) (hdiff_int.const_mul (1 / 2)),
    integral_const_mul, integral_const_mul, integral_sub hp_int (hq_int.const_mul γ),
    integral_const_mul, hp_univ, hq_univ]
  ring

/-- When $P \ll Q$, the Hockey-Stick divergence equals the integral of
`hockeyStickGenerator γ ((P.rnDeriv Q x).toReal)` with respect to $Q$. -/
theorem hockeyStickDiv_eq_integral_rnDeriv_of_ac (γ : ℝ) {P Q : Measure α}
    [IsFiniteMeasure P] [IsFiniteMeasure Q] (hPQ : P ≪ Q) :
    hockeyStickDiv γ P Q =
      ∫ x, hockeyStickGenerator γ (P.rnDeriv Q x).toReal ∂Q := by
  rw [hockeyStickDiv_eq_integral_max_rnDeriv γ hPQ Measure.AbsolutelyContinuous.rfl]
  refine integral_congr_ae ?_
  filter_upwards [Q.rnDeriv_self] with x hx
  simp [hockeyStickGenerator, hx]

/-- When $P \ll Q$ for probability measures $P, Q$, the Hockey-Stick divergence equals the
$L^1$ formula $\frac{1}{2} \int |\frac{dP}{dQ} - \gamma|\, dQ - \frac{1}{2}(\gamma - 1)$. -/
theorem hockeyStickDiv_eq_half_integral_abs_sub_of_ac (γ : ℝ) {P Q : Measure α}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q) :
    hockeyStickDiv γ P Q =
      (1 / 2 : ℝ) * ∫ x, |(P.rnDeriv Q x).toReal - γ| ∂Q - (1 / 2 : ℝ) * (γ - 1) := by
  rw [hockeyStickDiv_eq_half_integral_abs_rnDeriv γ hPQ Measure.AbsolutelyContinuous.rfl]
  congr 2
  refine integral_congr_ae ?_
  filter_upwards [Q.rnDeriv_self] with x hx
  simp [hx]

/-- **Bridge between `InformationTheory.fDiv` and `hockeyStickDiv`**: for probability measures
$P \ll Q$ and $\gamma \ge 1$, the Csiszár $f$-divergence generated by `hockeyStickGenerator γ`
equals `ENNReal.ofReal (hockeyStickDiv γ P Q)`. -/
theorem fDiv_hockeyStickGenerator_eq_ofReal {γ : ℝ} (hγ : 1 ≤ γ) {P Q : Measure α}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q) :
    fDiv (hockeyStickGenerator γ) P Q = ENNReal.ofReal (hockeyStickDiv γ P Q) := by
  have hcont := continuous_hockeyStickGenerator γ
  have hint : Integrable (fun x ↦ hockeyStickGenerator γ (P.rnDeriv Q x).toReal) Q :=
    (Measure.integrable_toReal_rnDeriv.sub (integrable_const γ)).sup (integrable_zero α ℝ Q)
  rw [fDiv_eq_lintegral_of_nonneg (convexOn_hockeyStickGenerator γ) (hockeyStickGenerator_one hγ)
      (fun t _ ↦ hockeyStickGenerator_nonneg γ t)
      ((hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds) hPQ,
    hockeyStickDiv_eq_integral_rnDeriv_of_ac γ hPQ,
    ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun _ ↦ hockeyStickGenerator_nonneg γ _)]

/-- **Equivalence of the two Hockey-Stick generators in `InformationTheory.fDiv`**: for probability
measures $P \ll Q$ and $\gamma \ge 1$, the $f$-divergence generated by
`hockeyStickAbsGenerator γ` also equals `ENNReal.ofReal (hockeyStickDiv γ P Q)`. -/
theorem fDiv_hockeyStickAbsGenerator_eq_ofReal {γ : ℝ} (hγ : 1 ≤ γ) {P Q : Measure α}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q) :
    fDiv (hockeyStickAbsGenerator γ) P Q = ENNReal.ofReal (hockeyStickDiv γ P Q) := by
  rw [← fDiv_hockeyStickGenerator_eq_ofReal hγ hPQ]
  have ha : ∀ t > 0, (-1 / 2 : ℝ) * (t - 1) ≤ hockeyStickAbsGenerator γ t := fun t _ ↦ by
    have h := hockeyStickGenerator_nonneg γ t
    rw [hockeyStickGenerator_eq_add_linear] at h; linarith
  have hb : ∀ t > 0, (0 : ℝ) * (t - 1) ≤ hockeyStickGenerator γ t := fun t _ ↦ by
    simpa using hockeyStickGenerator_nonneg γ t
  rw [fDiv_eq_lintegral_of_subgrad (convexOn_hockeyStickAbsGenerator γ)
      (hockeyStickAbsGenerator_one hγ) ha hPQ,
    fDiv_eq_lintegral_of_subgrad (convexOn_hockeyStickGenerator γ)
      (hockeyStickGenerator_one hγ) hb hPQ]
  have hsh_pos : ∀ s > 0,
      fDivShifted (hockeyStickAbsGenerator γ) (-1 / 2) s =
        fDivShifted (hockeyStickGenerator γ) 0 s := fun s hs ↦ by
    rw [fDivShifted_of_pos _ _ hs, fDivShifted_of_pos _ _ hs, hockeyStickGenerator_eq_add_linear]
    congr 1; ring
  refine lintegral_congr fun x ↦ ?_
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := P.rnDeriv Q x)) with hx0 | hx_pos
  · rw [← hx0, fDivShifted_of_nonpos _ _ le_rfl, fDivShifted_of_nonpos _ _ le_rfl]
    refine iSup_congr fun s ↦ ?_
    have h := hsh_pos s.1 s.2.1
    rwa [fDivShifted_of_pos _ _ s.2.1, fDivShifted_of_pos _ _ s.2.1] at h
  · exact hsh_pos _ hx_pos

/-- Both Hockey-Stick generators induce the exact same $f$-divergence on all probability measures
$P, Q$ when $\gamma \ge 1$. -/
theorem fDiv_hockeyStickGenerator_eq_fDiv_hockeyStickAbsGenerator {γ : ℝ} (hγ : 1 ≤ γ)
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    fDiv (hockeyStickGenerator γ) P Q = fDiv (hockeyStickAbsGenerator γ) P Q := by
  by_cases hPQ : P ≪ Q
  · rw [fDiv_hockeyStickGenerator_eq_ofReal hγ hPQ, fDiv_hockeyStickAbsGenerator_eq_ofReal hγ hPQ]
  · rw [fDiv_of_not_ac _ hPQ, fDiv_of_not_ac _ hPQ]

/-- Tail-probability upper bound on Hockey-Stick divergence: for any finite measures $P, Q$
dominated by a $\sigma$-finite measure $\mu$ ($P \ll \mu, Q \ll \mu$) and $\gamma \ge 0$,
$$D_\gamma(P \Vert Q) \le P.\mathrm{real}\Bigl(\Bigl\{x \;\Big|\;
\frac{dP}{d\mu}(x) > \gamma \frac{dQ}{d\mu}(x)\Bigr\}\Bigr).$$ -/
theorem hockeyStickDiv_le_measureReal_rnDeriv_gt {γ : ℝ} (hγ : 0 ≤ γ) {P Q μ : Measure α}
    [IsFiniteMeasure P] [IsFiniteMeasure Q] [SigmaFinite μ]
    (hPμ : P ≪ μ) (hQμ : Q ≪ μ) :
    hockeyStickDiv γ P Q ≤
      P.real {x | γ * (Q.rnDeriv μ x).toReal < (P.rnDeriv μ x).toReal} := by
  set p : α → ℝ := fun x ↦ (P.rnDeriv μ x).toReal
  set q : α → ℝ := fun x ↦ (Q.rnDeriv μ x).toReal
  let Sgt : Set α := {x | γ * q x < p x}
  have hSgt : MeasurableSet Sgt :=
    measurableSet_lt (measurable_const.mul (Q.measurable_rnDeriv μ).ennreal_toReal)
      (P.measurable_rnDeriv μ).ennreal_toReal
  rw [hockeyStickDiv_eq_integral_max_rnDeriv γ hPμ hQμ,
    measureReal_eq_setIntegral_rnDeriv hPμ hSgt, ← integral_indicator hSgt]
  have hp_int : Integrable p μ := Measure.integrable_toReal_rnDeriv
  have hq_int : Integrable q μ := Measure.integrable_toReal_rnDeriv
  have hmax_int : Integrable (fun x ↦ max (p x - γ * q x) 0) μ :=
    (hp_int.sub (hq_int.const_mul γ)).sup (integrable_zero α ℝ μ)
  refine integral_mono hmax_int (hp_int.indicator hSgt) fun x ↦ ?_
  by_cases hx : x ∈ Sgt
  · rw [Set.indicator_of_mem hx, max_eq_left (sub_nonneg.mpr (le_of_lt hx))]
    have hγq : 0 ≤ γ * q x := mul_nonneg hγ ENNReal.toReal_nonneg
    linarith
  · rw [Set.indicator_of_notMem hx, max_eq_right (sub_nonpos.mpr (not_lt.mp hx))]

/-- **Variational test-function inequality for Hockey-Stick divergence**: for any finite measures
$P, Q$, any $\gamma \in \mathbb{R}$, and any measurable function $g : \alpha \to \mathbb{R}$ taking
values in $[0, 1]$,
$$\int g(x)\, dP(x) - \gamma \int g(x)\, dQ(x) \le D_\gamma(P \Vert Q).$$ -/
theorem integral_sub_mul_le_hockeyStickDiv (γ : ℝ) (P Q : Measure α)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] {g : α → ℝ} (hg : Measurable g)
    (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1) :
    (∫ x, g x ∂P) - γ * (∫ x, g x ∂Q) ≤ hockeyStickDiv γ P Q := by
  let μ : Measure α := P + Q
  have hPμ : P ≪ μ := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have hQμ : Q ≪ μ := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  set p : α → ℝ := fun x ↦ (P.rnDeriv μ x).toReal
  set q : α → ℝ := fun x ↦ (Q.rnDeriv μ x).toReal
  have hp_int : Integrable p μ := Measure.integrable_toReal_rnDeriv
  have hq_int : Integrable q μ := Measure.integrable_toReal_rnDeriv
  have hgP_int : Integrable g P :=
    (integrable_const (1 : ℝ)).mono' hg.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hg0 x)]; exact hg1 x)
  have hgQ_int : Integrable g Q :=
    (integrable_const (1 : ℝ)).mono' hg.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hg0 x)]; exact hg1 x)
  have hpg_int : Integrable (fun x ↦ p x * g x) μ :=
    (MeasureTheory.integrable_toReal_rnDeriv_mul_iff hPμ).mpr hgP_int
  have hqg_int : Integrable (fun x ↦ q x * g x) μ :=
    (MeasureTheory.integrable_toReal_rnDeriv_mul_iff hQμ).mpr hgQ_int
  have hmax_int : Integrable (fun x ↦ max (p x - γ * q x) 0) μ :=
    (hp_int.sub (hq_int.const_mul γ)).sup (integrable_zero α ℝ μ)
  rw [← MeasureTheory.integral_toReal_rnDeriv_mul hPμ,
    ← MeasureTheory.integral_toReal_rnDeriv_mul hQμ,
    ← integral_const_mul, ← integral_sub hpg_int (hqg_int.const_mul γ),
    hockeyStickDiv_eq_integral_max_rnDeriv γ hPμ hQμ]
  refine integral_mono (hpg_int.sub (hqg_int.const_mul γ)) hmax_int fun x ↦ ?_
  change p x * g x - γ * (q x * g x) ≤ max (p x - γ * q x) 0
  rw [show p x * g x - γ * (q x * g x) = g x * (p x - γ * q x) by ring]
  rcases le_total (p x - γ * q x) 0 with hle | hge
  · rw [max_eq_right hle]; exact mul_nonpos_of_nonneg_of_nonpos (hg0 x) hle
  · rw [max_eq_left hge]; exact mul_le_of_le_one_left hge (hg1 x)

/-- At $\gamma = e^\varepsilon$, $D_{e^\varepsilon}(P \Vert Q) \le \delta$ if and only if
$P.\mathrm{real}(S) \le e^\varepsilon Q.\mathrm{real}(S) + \delta$ for every measurable set $S$. -/
theorem hockeyStickDiv_exp_le_iff (ε δ : ℝ) (P Q : Measure α)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    hockeyStickDiv (Real.exp ε) P Q ≤ δ ↔
      ∀ S : Set α, MeasurableSet S → P.real S ≤ Real.exp ε * Q.real S + δ :=
  hockeyStickDiv_le_iff (Real.exp ε) δ P Q

/-- **Characterization of `IsApproxIndistinguishable` via Hockey-Stick divergence**: finite measures
$P$ and $Q$ are $(\varepsilon, \delta)$-indistinguishable if and only if both
$D_{e^\varepsilon}(P \Vert Q) \le \delta$ and $D_{e^\varepsilon}(Q \Vert P) \le \delta$. -/
theorem isApproxIndistinguishable_iff_hockeyStickDiv_le (ε δ : ℝ) (P Q : Measure α)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    IsApproxIndistinguishable ε δ P Q ↔
      hockeyStickDiv (Real.exp ε) P Q ≤ δ ∧ hockeyStickDiv (Real.exp ε) Q P ≤ δ := by
  rw [isApproxIndistinguishable_iff_forall, hockeyStickDiv_exp_le_iff, hockeyStickDiv_exp_le_iff]
  simp only [approxIndistinguishableReal_iff, forall_and]

/-- **Reduction of Hockey-Stick divergence to total variation distance at $\gamma = 1$**: for
probability measures $P$ and $Q$, $D_1(P \Vert Q) = \mathrm{d}_{\mathrm{TV}}(P, Q)$. -/
theorem hockeyStickDiv_one_eq_dTV (P Q : Measure α)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    hockeyStickDiv 1 P Q = dTV P Q := by
  apply le_antisymm
  · refine hockeyStickDiv_le_of_forall_le fun S hS ↦ ?_
    simpa [one_mul] using measureReal_sub_le_dTV P Q hS
  · rw [dTV_le_iff (hockeyStickDiv_nonneg 1 P Q)]
    intro S hS
    simpa [one_mul] using measureReal_sub_mul_le_hockeyStickDiv 1 P Q hS

/-- **Reduction of Hockey-Stick divergence to total variation distance at $\varepsilon = 0$**: for
probability measures $P$ and $Q$, $D_{e^0}(P \Vert Q) = \mathrm{d}_{\mathrm{TV}}(P, Q)$. -/
theorem hockeyStickDiv_exp_zero_eq_dTV (P Q : Measure α)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    hockeyStickDiv (Real.exp 0) P Q = dTV P Q := by
  rw [Real.exp_zero, hockeyStickDiv_one_eq_dTV]

end HockeyStickDivergence

/-! ### Section 3: Differential Privacy, Conditional DP, and Composition with Halting -/

section DifferentialPrivacy

variable {X Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z] {n : ℕ}

/-- Eventwise characterization of $(\varepsilon, \delta)$-differential privacy for finite-measure
mechanisms: $M$ is $(\varepsilon, \delta)$-DP if and only if for all adjacent datasets $D, D'$ and
every measurable event $S \subseteq Y$, $M(D)(S) \le e^\varepsilon M(D')(S) + \delta$. -/
theorem isDifferentiallyPrivate_iff_forall_adjacent_event
    (M : (Fin n → X) → Measure Y) [∀ D, IsFiniteMeasure (M D)] (ε δ : ℝ) :
    IsDifferentiallyPrivate M ε δ ↔
      ∀ D D' : Fin n → X, AdjacentDatasets D D' →
        ∀ S : Set Y, MeasurableSet S → (M D).real S ≤ Real.exp ε * (M D').real S + δ := by
  rw [isDifferentiallyPrivate_iff]
  refine ⟨fun h D D' hAdj S hS ↦ ((h D D' hAdj).approxIndistinguishableReal hS).1,
    fun h D D' hAdj ↦ ?_⟩
  rw [isApproxIndistinguishable_iff_forall]
  exact fun S hS ↦ ⟨h D D' hAdj S hS, h D' D hAdj.symm S hS⟩

/-- Pure $\varepsilon$-differential privacy, defined as the $\delta = 0$ special case
`InformationTheory.IsDifferentiallyPrivate M ε 0`. -/
def IsPureDifferentiallyPrivate (M : (Fin n → X) → Measure Y) (ε : ℝ) : Prop :=
  IsDifferentiallyPrivate M ε 0

/-- Definitional unfolding of `IsPureDifferentiallyPrivate`. -/
lemma isPureDifferentiallyPrivate_def (M : (Fin n → X) → Measure Y) (ε : ℝ) :
    IsPureDifferentiallyPrivate M ε = IsDifferentiallyPrivate M ε 0 := by rfl

/-- Characterization of `IsPureDifferentiallyPrivate` as `IsDifferentiallyPrivate M ε 0`. -/
@[simp, grind =]
lemma isPureDifferentiallyPrivate_iff (M : (Fin n → X) → Measure Y) (ε : ℝ) :
    IsPureDifferentiallyPrivate M ε ↔ IsDifferentiallyPrivate M ε 0 := by rfl

/-- Eventwise characterization of pure $\varepsilon$-differential privacy for finite-measure
mechanisms. -/
theorem isPureDifferentiallyPrivate_iff_forall_adjacent_event
    (M : (Fin n → X) → Measure Y) [∀ D, IsFiniteMeasure (M D)] (ε : ℝ) :
    IsPureDifferentiallyPrivate M ε ↔
      ∀ D D' : Fin n → X, AdjacentDatasets D D' →
        ∀ S : Set Y, MeasurableSet S → (M D).real S ≤ Real.exp ε * (M D').real S := by
  rw [isPureDifferentiallyPrivate_iff, isDifferentiallyPrivate_iff_forall_adjacent_event]
  simp [add_zero]

/-- **Hockey-Stick divergence characterization of $(\varepsilon, \delta)$-DP**. -/
theorem isDifferentiallyPrivate_iff_hockeyStickDiv_le
    (M : (Fin n → X) → Measure Y) [∀ D, IsFiniteMeasure (M D)] (ε δ : ℝ) :
    IsDifferentiallyPrivate M ε δ ↔
      ∀ D D' : Fin n → X, AdjacentDatasets D D' →
        hockeyStickDiv (Real.exp ε) (M D) (M D') ≤ δ := by
  rw [isDifferentiallyPrivate_iff_forall_adjacent_event]
  refine forall_congr' fun D ↦ forall_congr' fun D' ↦ imp_congr_right fun _ ↦ ?_
  exact (hockeyStickDiv_exp_le_iff ε δ (M D) (M D')).symm

/-- **Hockey-Stick divergence characterization of pure $\varepsilon$-DP**. -/
theorem isPureDifferentiallyPrivate_iff_hockeyStickDiv_le
    (M : (Fin n → X) → Measure Y) [∀ D, IsFiniteMeasure (M D)] (ε : ℝ) :
    IsPureDifferentiallyPrivate M ε ↔
      ∀ D D' : Fin n → X, AdjacentDatasets D D' →
        hockeyStickDiv (Real.exp ε) (M D) (M D') ≤ 0 :=
  isDifferentiallyPrivate_iff_hockeyStickDiv_le M ε 0

/-- **$(\varepsilon, \delta)$-differential privacy under condition $\Psi$**: for all adjacent
datasets $D, D'$ both satisfying $\Psi$, $M(D)$ and $M(D')$ are
$(\varepsilon, \delta)$-indistinguishable. -/
def IsDPWorkedUnderCondition
    (M : (Fin n → X) → Measure Y) (Ψ : (Fin n → X) → Prop) (ε δ : ℝ) : Prop :=
  ∀ D D' : Fin n → X, AdjacentDatasets D D' → Ψ D → Ψ D' →
    IsApproxIndistinguishable ε δ (M D) (M D')

/-- Abbreviation for `IsDPWorkedUnderCondition`. -/
abbrev IsDPUnderCondition
    (M : (Fin n → X) → Measure Y) (Ψ : (Fin n → X) → Prop) (ε δ : ℝ) : Prop :=
  IsDPWorkedUnderCondition M Ψ ε δ

/-- Definitional unfolding of `IsDPWorkedUnderCondition`. -/
lemma isDPWorkedUnderCondition_def
    (M : (Fin n → X) → Measure Y) (Ψ : (Fin n → X) → Prop) (ε δ : ℝ) :
    IsDPWorkedUnderCondition M Ψ ε δ =
      (∀ D D' : Fin n → X, AdjacentDatasets D D' → Ψ D → Ψ D' →
        IsApproxIndistinguishable ε δ (M D) (M D')) := by rfl

/-- Characterization of `IsDPWorkedUnderCondition`. -/
@[simp, grind =]
lemma isDPWorkedUnderCondition_iff
    (M : (Fin n → X) → Measure Y) (Ψ : (Fin n → X) → Prop) (ε δ : ℝ) :
    IsDPWorkedUnderCondition M Ψ ε δ ↔
      ∀ D D' : Fin n → X, AdjacentDatasets D D' → Ψ D → Ψ D' →
        IsApproxIndistinguishable ε δ (M D) (M D') := by rfl

/-- Eventwise characterization of `IsDPWorkedUnderCondition` for finite-measure mechanisms. -/
theorem isDPWorkedUnderCondition_iff_forall_event
    (M : (Fin n → X) → Measure Y) [∀ D, IsFiniteMeasure (M D)]
    (Ψ : (Fin n → X) → Prop) (ε δ : ℝ) :
    IsDPWorkedUnderCondition M Ψ ε δ ↔
      ∀ D D' : Fin n → X, AdjacentDatasets D D' → Ψ D → Ψ D' →
        ∀ S : Set Y, MeasurableSet S → (M D).real S ≤ Real.exp ε * (M D').real S + δ := by
  rw [isDPWorkedUnderCondition_iff]
  refine ⟨fun h D D' hAdj hΨD hΨD' S hS ↦
      ((h D D' hAdj hΨD hΨD').approxIndistinguishableReal hS).1,
    fun h D D' hAdj hΨD hΨD' ↦ ?_⟩
  rw [isApproxIndistinguishable_iff_forall]
  exact fun S hS ↦ ⟨h D D' hAdj hΨD hΨD' S hS, h D' D hAdj.symm hΨD' hΨD S hS⟩

/-- Hockey-Stick divergence characterization of `IsDPWorkedUnderCondition`. -/
theorem isDPWorkedUnderCondition_iff_hockeyStickDiv_le
    (M : (Fin n → X) → Measure Y) [∀ D, IsFiniteMeasure (M D)]
    (Ψ : (Fin n → X) → Prop) (ε δ : ℝ) :
    IsDPWorkedUnderCondition M Ψ ε δ ↔
      ∀ D D' : Fin n → X, AdjacentDatasets D D' → Ψ D → Ψ D' →
        hockeyStickDiv (Real.exp ε) (M D) (M D') ≤ δ := by
  rw [isDPWorkedUnderCondition_iff_forall_event]
  refine forall_congr' fun D ↦ forall_congr' fun D' ↦ imp_congr_right fun _ ↦
    imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  exact (hockeyStickDiv_exp_le_iff ε δ (M D) (M D')).symm

/-- Every $(\varepsilon, \delta)$-DP mechanism is $(\varepsilon, \delta)$-DP under any condition
$\Psi$. -/
theorem IsDifferentiallyPrivate.isDPWorkedUnderCondition
    {M : (Fin n → X) → Measure Y} {ε δ : ℝ} (hM : IsDifferentiallyPrivate M ε δ)
    (Ψ : (Fin n → X) → Prop) :
    IsDPWorkedUnderCondition M Ψ ε δ := by
  rw [isDPWorkedUnderCondition_iff]; rw [isDifferentiallyPrivate_iff] at hM
  exact fun D D' hAdj _ _ ↦ hM D D' hAdj

/-- $(\varepsilon, \delta)$-DP under the trivial condition `fun _ ↦ True` is equivalent to standard
$(\varepsilon, \delta)$-DP. -/
theorem isDPWorkedUnderCondition_true_iff
    (M : (Fin n → X) → Measure Y) (ε δ : ℝ) :
    IsDPWorkedUnderCondition M (fun _ ↦ True) ε δ ↔ IsDifferentiallyPrivate M ε δ := by
  simp [isDPWorkedUnderCondition_iff, isDifferentiallyPrivate_iff]

/-- Canonical measurable-space structure on `Option α` ($\alpha \cup \{\bot\}$). -/
scoped instance instMeasurableSpaceOption {α : Type*} [m : MeasurableSpace α] :
    MeasurableSpace (Option α) := m.map Option.some

private lemma measurable_option_some {α : Type*} [MeasurableSpace α] :
    Measurable (@Option.some α) := fun _ h ↦ h

private lemma measurableSet_singleton_none {α : Type*} [MeasurableSpace α] :
    MeasurableSet ({none} : Set (Option α)) := by
  change MeasurableSet (Option.some ⁻¹' ({none} : Set (Option α)))
  have h : Option.some ⁻¹' ({none} : Set (Option α)) = ∅ := by ext x; simp
  rw [h]; exact MeasurableSet.empty

private lemma measurable_optionElim {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {b : β} {f : α → β} (hf : Measurable f) :
    Measurable (fun o : Option α ↦ o.elim b f) := fun _ ht ↦ hf ht

/-- Sequential composition with halting: outputs `none` if $M_1(D) = \mathrm{none}$ and outputs
$\mathrm{some}\,y_2$ with $y_2 \sim M_2(D, y_1)$ if $M_1(D) = \mathrm{some}\,y_1$. -/
noncomputable def composeWithHalting
    (M₁ : (Fin n → X) → Measure (Option Y)) (M₂ : (Fin n → X) → Y → Measure Z)
    (D : Fin n → X) : Measure (Option Z) :=
  (M₁ D).bind fun o ↦ o.elim (Measure.dirac none) fun y₁ ↦ (M₂ D y₁).map Option.some

/-- Definitional unfolding of `composeWithHalting`. -/
lemma composeWithHalting_def
    (M₁ : (Fin n → X) → Measure (Option Y)) (M₂ : (Fin n → X) → Y → Measure Z) (D : Fin n → X) :
    composeWithHalting M₁ M₂ D =
      (M₁ D).bind fun o ↦ o.elim (Measure.dirac none) fun y₁ ↦ (M₂ D y₁).map Option.some := by rfl

private lemma measurable_composeWithHalting_step
    {M₂ : (Fin n → X) → Y → Measure Z}
    (hM₂_meas : ∀ D (E : Set Z), MeasurableSet E → Measurable (fun y ↦ M₂ D y E))
    (D : Fin n → X) :
    Measurable (fun o : Option Y ↦
      o.elim (Measure.dirac (none : Option Z)) fun y₁ ↦ (M₂ D y₁).map Option.some) := by
  refine Measure.measurable_of_measurable_coe _ fun S hS ↦ ?_
  have h_eq : (fun o : Option Y ↦
      (o.elim (Measure.dirac (none : Option Z)) fun y₁ ↦ (M₂ D y₁).map Option.some) S) =
      fun o : Option Y ↦ o.elim (S.indicator 1 (none : Option Z))
        (fun y₁ ↦ M₂ D y₁ (Option.some ⁻¹' S)) := by
    ext (⟨⟩ | y₁)
    · simp [Measure.dirac_apply' _ hS]
    · simp [Measure.map_apply measurable_option_some hS]
  rw [h_eq]; exact measurable_optionElim (hM₂_meas D (Option.some ⁻¹' S) hS)

/-- Evaluation of `composeWithHalting M₁ M₂ D` on a measurable event $S \subseteq
\mathrm{Option}\,Z$. -/
theorem composeWithHalting_apply
    {M₁ : (Fin n → X) → Measure (Option Y)} {M₂ : (Fin n → X) → Y → Measure Z}
    (hM₂_meas : ∀ D (E : Set Z), MeasurableSet E → Measurable (fun y ↦ M₂ D y E))
    (D : Fin n → X) {S : Set (Option Z)} (hS : MeasurableSet S) :
    composeWithHalting M₁ M₂ D S =
      ∫⁻ o : Option Y, (o.elim (S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (none : Option Z))
        fun y₁ ↦ M₂ D y₁ (Option.some ⁻¹' S)) ∂(M₁ D) := by
  rw [composeWithHalting_def,
    Measure.bind_apply hS (measurable_composeWithHalting_step hM₂_meas D).aemeasurable]
  refine lintegral_congr fun o ↦ ?_
  cases o with
  | none => simp [Measure.dirac_apply' _ hS]; rfl
  | some y₁ => simp [Measure.map_apply measurable_option_some hS]

/-- When $M_1(D)$ and $M_2(D, y_1)$ are probability measures, `composeWithHalting M₁ M₂ D` is a
probability measure on `Option Z`. -/
theorem isProbabilityMeasure_composeWithHalting
    {M₁ : (Fin n → X) → Measure (Option Y)} [∀ D, IsProbabilityMeasure (M₁ D)]
    {M₂ : (Fin n → X) → Y → Measure Z} [∀ D y, IsProbabilityMeasure (M₂ D y)]
    (hM₂_meas : ∀ D (E : Set Z), MeasurableSet E → Measurable (fun y ↦ M₂ D y E))
    (D : Fin n → X) : IsProbabilityMeasure (composeWithHalting M₁ M₂ D) := by
  refine ⟨?_⟩
  rw [composeWithHalting_apply hM₂_meas D MeasurableSet.univ]
  have h1 : (fun o : Option Y ↦
      o.elim ((Set.univ : Set (Option Z)).indicator (fun _ ↦ (1 : ℝ≥0∞)) (none : Option Z))
        fun y₁ ↦ M₂ D y₁ (Option.some ⁻¹' Set.univ)) = fun _ ↦ 1 := by
    ext (⟨⟩ | y₁) <;> simp
  rw [h1, lintegral_const, measure_univ, mul_one]

/-- Real-valued event probability `(composeWithHalting M₁ M₂ D).real S` as a Bochner integral over
$M_1(D)$. -/
theorem composeWithHalting_real_apply
    {M₁ : (Fin n → X) → Measure (Option Y)} [∀ D, IsProbabilityMeasure (M₁ D)]
    {M₂ : (Fin n → X) → Y → Measure Z} [∀ D y, IsProbabilityMeasure (M₂ D y)]
    (hM₂_meas : ∀ D (E : Set Z), MeasurableSet E → Measurable (fun y ↦ M₂ D y E))
    (D : Fin n → X) {S : Set (Option Z)} (hS : MeasurableSet S) :
    (composeWithHalting M₁ M₂ D).real S =
      ∫ o : Option Y, (o.elim (S.indicator (fun _ ↦ (1 : ℝ)) (none : Option Z))
        fun y₁ ↦ (M₂ D y₁).real (Option.some ⁻¹' S)) ∂(M₁ D) := by
  let f : Option Y → ℝ := fun o ↦ o.elim (S.indicator (fun _ ↦ (1 : ℝ)) (none : Option Z))
    fun y₁ ↦ (M₂ D y₁).real (Option.some ⁻¹' S)
  have hf_meas : Measurable f :=
    measurable_optionElim ((hM₂_meas D (Option.some ⁻¹' S) hS).ennreal_toReal)
  have hf_nn : ∀ o, 0 ≤ f o := by
    rintro (⟨⟩ | y₁)
    · dsimp [f]; by_cases h : (none : Option Z) ∈ S <;> simp [h]
    · exact measureReal_nonneg
  have hf_le1 : ∀ o, f o ≤ 1 := by
    rintro (⟨⟩ | y₁)
    · dsimp [f]; by_cases h : (none : Option Z) ∈ S <;> simp [h]
    · exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hf_int : Integrable f (M₁ D) :=
    (integrable_const (1 : ℝ)).mono' hf_meas.aestronglyMeasurable
      (ae_of_all _ fun o ↦ by rw [Real.norm_of_nonneg (hf_nn o)]; exact hf_le1 o)
  have h_ofReal : (fun o : Option Y ↦ ENNReal.ofReal (f o)) = fun o : Option Y ↦
      o.elim (S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (none : Option Z))
        fun y₁ ↦ M₂ D y₁ (Option.some ⁻¹' S) := by
    ext (⟨⟩ | y₁)
    · dsimp [f]; by_cases h : (none : Option Z) ∈ S <;> simp [h]
    · simp [f, ofReal_measureReal]
  have h_lint : composeWithHalting M₁ M₂ D S = ENNReal.ofReal (∫ o, f o ∂(M₁ D)) := by
    rw [composeWithHalting_apply hM₂_meas D hS, ← h_ofReal,
      ← ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ hf_nn)]
  rw [Measure.real, h_lint, ENNReal.toReal_ofReal (integral_nonneg hf_nn)]

/-- **Composition for algorithms with halting (additive $\delta_1 + \delta_2$ bound)**: let
$M_1 : (\mathrm{Fin}\,n \to X) \to \mathrm{Measure}\,(\mathrm{Option}\,Y)$ and
$M_2 : (\mathrm{Fin}\,n \to X) \to Y \to \mathrm{Measure}\,Z$ be probability-measure mechanisms, and
let $\Psi : (\mathrm{Fin}\,n \to X) \to \mathrm{Prop}$ be a condition such that whenever
$\neg \Psi(D)$, $M_1(D)$ always halts with $\mathrm{none}$ ($M_1(D)(\{\mathrm{none}\}^c) = 0$).
If $M_1$ is $(\varepsilon_1, \delta_1)$-DP and $D \mapsto M_2(D, y_1)$ is
$(\varepsilon_2, \delta_2)$-DP under condition $\Psi$ for every $y_1 \in Y$ (with
$\varepsilon_1, \varepsilon_2, \delta_1, \delta_2 \ge 0$), then `composeWithHalting M₁ M₂` is
$(\varepsilon_1 + \varepsilon_2, \delta_1 + \delta_2)$-DP. -/
theorem composition_halting_add
    {M₁ : (Fin n → X) → Measure (Option Y)} [∀ D, IsProbabilityMeasure (M₁ D)]
    {M₂ : (Fin n → X) → Y → Measure Z} [∀ D y, IsProbabilityMeasure (M₂ D y)]
    (hM₂_meas : ∀ D (E : Set Z), MeasurableSet E → Measurable (fun y ↦ M₂ D y E))
    {Ψ : (Fin n → X) → Prop} (hΨ : ∀ D, ¬ Ψ D → M₁ D {none}ᶜ = 0)
    {ε₁ δ₁ ε₂ δ₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hδ₁ : 0 ≤ δ₁) (hε₂ : 0 ≤ ε₂) (hδ₂ : 0 ≤ δ₂)
    (hM₁ : IsDifferentiallyPrivate M₁ ε₁ δ₁)
    (hM₂ : ∀ y₁ : Y, IsDPWorkedUnderCondition (fun D ↦ M₂ D y₁) Ψ ε₂ δ₂) :
    IsDifferentiallyPrivate (composeWithHalting M₁ M₂) (ε₁ + ε₂) (δ₁ + δ₂) := by
  have : ∀ D, IsProbabilityMeasure (composeWithHalting M₁ M₂ D) :=
    isProbabilityMeasure_composeWithHalting hM₂_meas
  rw [isDifferentiallyPrivate_iff_forall_adjacent_event]
  intro D D' hAdj S hS
  let bS : ℝ := S.indicator (fun _ ↦ (1 : ℝ)) (none : Option Z)
  have hbS_nn : 0 ≤ bS := by dsimp [bS]; by_cases h : (none : Option Z) ∈ S <;> simp [h]
  have hbS_le1 : bS ≤ 1 := by dsimp [bS]; by_cases h : (none : Option Z) ∈ S <;> simp [h]
  let f : (Fin n → X) → Option Y → ℝ := fun D₀ o ↦
    o.elim bS fun y₁ ↦ (M₂ D₀ y₁).real (Option.some ⁻¹' S)
  have hf_meas : ∀ D₀, Measurable (f D₀) := fun D₀ ↦
    measurable_optionElim ((hM₂_meas D₀ (Option.some ⁻¹' S) hS).ennreal_toReal)
  have hf_nn : ∀ D₀ o, 0 ≤ f D₀ o := by
    intro D₀ o; cases o with | none => exact hbS_nn | some _ => exact measureReal_nonneg
  have hf_le1 : ∀ D₀ o, f D₀ o ≤ 1 := by
    intro D₀ o; cases o with
    | none => exact hbS_le1
    | some _ => exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hf_int : ∀ D₀, Integrable (f D₀) (M₁ D₀) := fun D₀ ↦
    (integrable_const (1 : ℝ)).mono' (hf_meas D₀).aestronglyMeasurable
      (ae_of_all _ fun o ↦ by rw [Real.norm_of_nonneg (hf_nn D₀ o)]; exact hf_le1 D₀ o)
  have hM₁_dp : ∀ D₁ D₂, AdjacentDatasets D₁ D₂ → IsApproxIndistinguishable ε₁ δ₁ (M₁ D₁) (M₁ D₂) :=
    (isDifferentiallyPrivate_iff M₁ ε₁ δ₁).mp hM₁
  have h_halt_none1 : ∀ {D₀}, ¬ Ψ D₀ → (M₁ D₀).real ({none} : Set (Option Y)) = 1 := by
    intro D₀ hnotΨ
    have hcompl_real : (M₁ D₀).real ({none}ᶜ : Set (Option Y)) = 0 := by
      simp [Measure.real, hΨ D₀ hnotΨ]
    have huniv : (M₁ D₀).real ({none} ∪ {none}ᶜ : Set (Option Y)) = 1 := by
      rw [Set.union_compl_self, probReal_univ]
    rwa [measureReal_union disjoint_compl_right measurableSet_singleton_none.compl,
      hcompl_real, add_zero] at huniv
  have h_halt_integral : ∀ {D₀}, ¬ Ψ D₀ → ∫ o, f D₀ o ∂(M₁ D₀) = bS := by
    intro D₀ hnotΨ
    have hae : f D₀ =ᵐ[M₁ D₀] ({none} : Set (Option Y)).indicator (fun _ ↦ bS) := by
      rw [EventuallyEq, ae_iff]
      refine measure_mono_null (fun o ho ↦ ?_) (hΨ D₀ hnotΨ)
      intro hmem; rw [Set.mem_singleton_iff] at hmem; subst hmem; exact ho (by simp [f])
    rw [integral_congr_ae hae, integral_indicator measurableSet_singleton_none,
      setIntegral_const, smul_eq_mul, h_halt_none1 hnotΨ, one_mul]
  rw [composeWithHalting_real_apply hM₂_meas D hS, composeWithHalting_real_apply hM₂_meas D' hS]
  change ∫ o, f D o ∂(M₁ D) ≤ Real.exp (ε₁ + ε₂) * (∫ o, f D' o ∂(M₁ D')) + (δ₁ + δ₂)
  by_cases hΨD : Ψ D
  · by_cases hΨD' : Ψ D'
    · let g : Option Y → ℝ := fun o ↦ min 1 (Real.exp ε₂ * f D' o)
      have hg_meas : Measurable g := measurable_const.min (measurable_const.mul (hf_meas D'))
      have hg0 : ∀ o, 0 ≤ g o := fun o ↦
        le_min zero_le_one (mul_nonneg (Real.exp_nonneg ε₂) (hf_nn D' o))
      have hg1 : ∀ o, g o ≤ 1 := fun o ↦ min_le_left 1 _
      have hg_int : ∀ D₀, Integrable g (M₁ D₀) := fun D₀ ↦
        (integrable_const (1 : ℝ)).mono' hg_meas.aestronglyMeasurable
          (ae_of_all _ fun o ↦ by rw [Real.norm_of_nonneg (hg0 o)]; exact hg1 o)
      have hfg_le : ∀ o, f D o ≤ g o + δ₂ := by
        rintro (⟨⟩ | y₁)
        · dsimp [f, g, bS]
          by_cases hmem : (none : Option Z) ∈ S
          · simp [hmem, min_eq_left (Real.one_le_exp hε₂), hδ₂]
          · simp [hmem, hδ₂]
        · dsimp [f, g]
          have hDP₂ := ((hM₂ y₁ D D' hAdj hΨD hΨD').approxIndistinguishableReal
            (hS : MeasurableSet (Option.some ⁻¹' S))).1
          have hle1 : (M₂ D y₁).real (Option.some ⁻¹' S) ≤ 1 + δ₂ :=
            le_add_of_le_of_nonneg
              ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ) hδ₂
          rcases le_total 1 (Real.exp ε₂ * (M₂ D' y₁).real (Option.some ⁻¹' S)) with hle | hge
          · rw [min_eq_left hle]; exact hle1
          · rw [min_eq_right hge]; exact hDP₂
      have hint_fg : ∫ o, f D o ∂(M₁ D) ≤ (∫ o, g o ∂(M₁ D)) + δ₂ := by
        calc
          ∫ o, f D o ∂(M₁ D) ≤ ∫ o, (g o + δ₂) ∂(M₁ D) :=
            integral_mono (hf_int D) ((hg_int D).add (integrable_const δ₂)) hfg_le
          _ = (∫ o, g o ∂(M₁ D)) + δ₂ := by
            rw [integral_add (hg_int D) (integrable_const δ₂), integral_const,
              probReal_univ, smul_eq_mul, one_mul]
      have hM₁_hs : hockeyStickDiv (Real.exp ε₁) (M₁ D) (M₁ D') ≤ δ₁ :=
        (isDifferentiallyPrivate_iff_hockeyStickDiv_le M₁ ε₁ δ₁).mp hM₁ D D' hAdj
      have hM₁_var : (∫ o, g o ∂(M₁ D)) - Real.exp ε₁ * (∫ o, g o ∂(M₁ D')) ≤ δ₁ :=
        (integral_sub_mul_le_hockeyStickDiv (Real.exp ε₁) (M₁ D) (M₁ D') hg_meas hg0 hg1).trans
          hM₁_hs
      have hg_le_exp : ∫ o, g o ∂(M₁ D') ≤ Real.exp ε₂ * ∫ o, f D' o ∂(M₁ D') := by
        rw [← integral_const_mul]
        exact integral_mono (hg_int D') ((hf_int D').const_mul (Real.exp ε₂))
          fun o ↦ min_le_right 1 _
      have hmul_exp : Real.exp ε₁ * ∫ o, g o ∂(M₁ D') ≤
          Real.exp (ε₁ + ε₂) * ∫ o, f D' o ∂(M₁ D') := by
        rw [Real.exp_add, mul_assoc]
        exact mul_le_mul_of_nonneg_left hg_le_exp (Real.exp_nonneg ε₁)
      linarith
    · rw [h_halt_integral hΨD']
      by_cases hnone : (none : Option Z) ∈ S
      · have hbS1 : bS = 1 := by simp [bS, hnone]
        rw [hbS1]
        have hle1 : ∫ o, f D o ∂(M₁ D) ≤ 1 :=
          (integral_mono (hf_int D) (integrable_const 1) (hf_le1 D)).trans_eq (by simp)
        have hexp1 : 1 ≤ Real.exp (ε₁ + ε₂) * 1 := by
          simpa using Real.one_le_exp (add_nonneg hε₁ hε₂)
        linarith
      · have hbS0 : bS = 0 := by simp [bS, hnone]
        rw [hbS0]
        have h_le_ind : ∀ o, f D o ≤ ({none}ᶜ : Set (Option Y)).indicator (fun _ ↦ (1 : ℝ)) o := by
          rintro (⟨⟩ | y₁)
          · simp [f, hbS0]
          · rw [Set.indicator_of_mem (by simp)]; exact hf_le1 D (some y₁)
        have hint_le : ∫ o, f D o ∂(M₁ D) ≤ (M₁ D).real ({none}ᶜ : Set (Option Y)) := by
          calc
            ∫ o, f D o ∂(M₁ D) ≤
                ∫ o, ({none}ᶜ : Set (Option Y)).indicator (fun _ ↦ (1 : ℝ)) o ∂(M₁ D) :=
              integral_mono (hf_int D)
                ((integrable_const (1 : ℝ)).indicator measurableSet_singleton_none.compl) h_le_ind
            _ = (M₁ D).real ({none}ᶜ : Set (Option Y)) := by
              rw [integral_indicator measurableSet_singleton_none.compl,
                setIntegral_one_eq_measureReal]
        have hDP₁ := ((hM₁_dp D D' hAdj).approxIndistinguishableReal
          measurableSet_singleton_none.compl).1
        have hD'0 : (M₁ D').real ({none}ᶜ : Set (Option Y)) = 0 := by
          simp [Measure.real, hΨ D' hΨD']
        rw [hD'0, mul_zero, zero_add] at hDP₁
        linarith
  · rw [h_halt_integral hΨD]
    by_cases hnone : (none : Option Z) ∈ S
    · have hbS1 : bS = 1 := by simp [bS, hnone]
      rw [hbS1]
      have hDP₁ := ((hM₁_dp D D' hAdj).approxIndistinguishableReal
        measurableSet_singleton_none).1
      rw [h_halt_none1 hΨD] at hDP₁
      have h_ind_le : ∀ o, ({none} : Set (Option Y)).indicator (fun _ ↦ (1 : ℝ)) o ≤ f D' o := by
        rintro (⟨⟩ | y₁)
        · simp [f, hbS1]
        · simp [hf_nn D' (some y₁)]
      have hD'_none_le : (M₁ D').real ({none} : Set (Option Y)) ≤ ∫ o, f D' o ∂(M₁ D') := by
        rw [← setIntegral_one_eq_measureReal, ← integral_indicator measurableSet_singleton_none]
        exact integral_mono ((integrable_const (1 : ℝ)).indicator measurableSet_singleton_none)
          (hf_int D') h_ind_le
      have hexp_le : Real.exp ε₁ * (M₁ D').real ({none} : Set (Option Y)) ≤
          Real.exp (ε₁ + ε₂) * ∫ o, f D' o ∂(M₁ D') := by
        calc
          Real.exp ε₁ * (M₁ D').real ({none} : Set (Option Y))
            ≤ Real.exp ε₁ * ∫ o, f D' o ∂(M₁ D') :=
              mul_le_mul_of_nonneg_left hD'_none_le (Real.exp_nonneg ε₁)
          _ ≤ Real.exp (ε₁ + ε₂) * ∫ o, f D' o ∂(M₁ D') :=
              mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (le_add_of_nonneg_right hε₂))
                (integral_nonneg (hf_nn D'))
      linarith
    · have hbS0 : bS = 0 := by simp [bS, hnone]
      rw [hbS0]
      have hnn : 0 ≤ Real.exp (ε₁ + ε₂) * ∫ o, f D' o ∂(M₁ D') :=
        mul_nonneg (Real.exp_nonneg _) (integral_nonneg (hf_nn D'))
      linarith

/-- **Composition for algorithms with halting ($\delta_1 + e^{\varepsilon_1}\delta_2$ bound)**:
if $M_1$ is $(\varepsilon_1, \delta_1)$-DP and halts with $\mathrm{none}$ whenever $\neg \Psi(D)$,
and $D \mapsto M_2(D, y_1)$ is $(\varepsilon_2, \delta_2)$-DP under condition $\Psi$ for every
$y_1 \in Y$ (with $\varepsilon_1, \varepsilon_2, \delta_1, \delta_2 \ge 0$), then
`composeWithHalting M₁ M₂` is $(\varepsilon_1 + \varepsilon_2, \delta_1 + e^{\varepsilon_1}
\delta_2)$-DP. -/
theorem composition_halting
    {M₁ : (Fin n → X) → Measure (Option Y)} [∀ D, IsProbabilityMeasure (M₁ D)]
    {M₂ : (Fin n → X) → Y → Measure Z} [∀ D y, IsProbabilityMeasure (M₂ D y)]
    (hM₂_meas : ∀ D (E : Set Z), MeasurableSet E → Measurable (fun y ↦ M₂ D y E))
    {Ψ : (Fin n → X) → Prop} (hΨ : ∀ D, ¬ Ψ D → M₁ D {none}ᶜ = 0)
    {ε₁ δ₁ ε₂ δ₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hδ₁ : 0 ≤ δ₁) (hε₂ : 0 ≤ ε₂) (hδ₂ : 0 ≤ δ₂)
    (hM₁ : IsDifferentiallyPrivate M₁ ε₁ δ₁)
    (hM₂ : ∀ y₁ : Y, IsDPWorkedUnderCondition (fun D ↦ M₂ D y₁) Ψ ε₂ δ₂) :
    IsDifferentiallyPrivate (composeWithHalting M₁ M₂)
      (ε₁ + ε₂) (δ₁ + Real.exp ε₁ * δ₂) := by
  refine (composition_halting_add hM₂_meas hΨ hε₁ hδ₁ hε₂ hδ₂ hM₁ hM₂).mono le_rfl ?_
  have h1 : 1 * δ₂ ≤ Real.exp ε₁ * δ₂ := mul_le_mul_of_nonneg_right (Real.one_le_exp hε₁) hδ₂
  linarith

/-- Specialization of `composition_halting_add` when the second-stage mechanism is given as a family
of Markov kernels $M_2 : (\mathrm{Fin}\,n \to X) \to \mathrm{Kernel}\,Y\,Z$. -/
theorem composition_halting_kernel
    {M₁ : (Fin n → X) → Measure (Option Y)} [∀ D, IsProbabilityMeasure (M₁ D)]
    {M₂ : (Fin n → X) → Kernel Y Z} [∀ D, IsMarkovKernel (M₂ D)]
    {Ψ : (Fin n → X) → Prop} (hΨ : ∀ D, ¬ Ψ D → M₁ D {none}ᶜ = 0)
    {ε₁ δ₁ ε₂ δ₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hδ₁ : 0 ≤ δ₁) (hε₂ : 0 ≤ ε₂) (hδ₂ : 0 ≤ δ₂)
    (hM₁ : IsDifferentiallyPrivate M₁ ε₁ δ₁)
    (hM₂ : ∀ y₁ : Y, IsDPWorkedUnderCondition (fun D ↦ M₂ D y₁) Ψ ε₂ δ₂) :
    IsDifferentiallyPrivate (composeWithHalting M₁ (fun D y₁ ↦ M₂ D y₁)) (ε₁ + ε₂) (δ₁ + δ₂) :=
  composition_halting_add (fun D _ hE ↦ Kernel.measurable_coe (M₂ D) hE)
    hΨ hε₁ hδ₁ hε₂ hδ₂ hM₁ hM₂

end DifferentialPrivacy

/-! ### Section 4: Data Processing Inequality, Joint Convexity, and Weak Triangle Inequality -/

section DivergenceProperties

variable {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace ι]

private lemma isProbabilityMeasure_map_of_measurable (P : Measure α) [IsProbabilityMeasure P]
    {g : α → β} (hg : Measurable g) : IsProbabilityMeasure (P.map g) :=
  ⟨by rw [Measure.map_apply hg MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

/-- **Data-processing inequality for $f$-divergences under measurable maps**. -/
theorem fDiv_dpi_map {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {g : α → β} (hg : Measurable g) :
    fDiv f (P.map g) (Q.map g) ≤ fDiv f P Q :=
  InformationTheory.fDiv_map_le hf hf1 P Q hg

/-- **Equality in the data-processing inequality for $f$-divergences under left-invertible
measurable maps**. -/
theorem fDiv_dpi_map_eq_of_leftInverse {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {g : α → β} {g' : β → α} (hg : Measurable g) (hg' : Measurable g')
    (hinv : Function.LeftInverse g' g) :
    fDiv f (P.map g) (Q.map g) = fDiv f P Q := by
  have := isProbabilityMeasure_map_of_measurable P hg
  have := isProbabilityMeasure_map_of_measurable Q hg
  apply le_antisymm (InformationTheory.fDiv_map_le hf hf1 P Q hg)
  have hle := InformationTheory.fDiv_map_le hf hf1 (P.map g) (Q.map g) hg'
  rwa [Measure.map_map hg' hg, Measure.map_map hg' hg, hinv.comp_eq_id,
    Measure.map_id, Measure.map_id] at hle

/-- **Invariance of $f$-divergences under measurable equivalences**. -/
theorem fDiv_dpi_measurableEquiv {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (e : α ≃ᵐ β) :
    fDiv f (P.map e) (Q.map e) = fDiv f P Q :=
  fDiv_dpi_map_eq_of_leftInverse hf hf1 P Q e.measurable e.symm.measurable e.left_inv

/-- **Data-processing inequality for $f$-divergences under Markov kernels**. -/
theorem fDiv_dpi_kernel {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (κ : Kernel α β) [IsMarkovKernel κ] :
    fDiv f (κ ∘ₘ P) (κ ∘ₘ Q) ≤ fDiv f P Q :=
  InformationTheory.fDiv_comp_right_le hf hf1 P Q κ

/-- **Data-processing inequality for Hockey-Stick divergence under measurable maps**. -/
theorem hockeyStickDiv_map_le (γ : ℝ) (P Q : Measure α)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] {g : α → β} (hg : Measurable g) :
    hockeyStickDiv γ (P.map g) (Q.map g) ≤ hockeyStickDiv γ P Q := by
  refine hockeyStickDiv_le_of_forall_le fun T hT ↦ ?_
  rw [map_measureReal_apply hg hT, map_measureReal_apply hg hT]
  exact measureReal_sub_mul_le_hockeyStickDiv γ P Q (hg hT)

/-- **Equality in the data-processing inequality for Hockey-Stick divergence under left-invertible
measurable maps**. -/
theorem hockeyStickDiv_map_eq_of_leftInverse (γ : ℝ) (P Q : Measure α)
    [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {g : α → β} {g' : β → α} (hg : Measurable g) (hg' : Measurable g')
    (hinv : Function.LeftInverse g' g) :
    hockeyStickDiv γ (P.map g) (Q.map g) = hockeyStickDiv γ P Q := by
  apply le_antisymm (hockeyStickDiv_map_le γ P Q hg)
  have hle := hockeyStickDiv_map_le γ (P.map g) (Q.map g) hg'
  rwa [Measure.map_map hg' hg, Measure.map_map hg' hg, hinv.comp_eq_id,
    Measure.map_id, Measure.map_id] at hle

/-- **Invariance of Hockey-Stick divergence under measurable equivalences**. -/
theorem hockeyStickDiv_map_measurableEquiv (γ : ℝ) (P Q : Measure α)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] (e : α ≃ᵐ β) :
    hockeyStickDiv γ (P.map e) (Q.map e) = hockeyStickDiv γ P Q :=
  hockeyStickDiv_map_eq_of_leftInverse γ P Q e.measurable e.symm.measurable e.left_inv

private lemma measureReal_comp_eq_integral {P : Measure α} [IsFiniteMeasure P]
    (κ : Kernel α β) [IsMarkovKernel κ] {T : Set β} (hT : MeasurableSet T) :
    (κ ∘ₘ P).real T = ∫ x, (κ x).real T ∂P := by
  have hg_meas : Measurable (fun x ↦ (κ x).real T) := (κ.measurable_coe hT).ennreal_toReal
  have hg_nn : ∀ x, 0 ≤ (κ x).real T := fun _ ↦ measureReal_nonneg
  have hg_le1 : ∀ x, (κ x).real T ≤ 1 := fun _ ↦
    (measureReal_mono (Set.subset_univ T)).trans_eq probReal_univ
  have hg_int : Integrable (fun x ↦ (κ x).real T) P :=
    (integrable_const (1 : ℝ)).mono' hg_meas.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hg_nn x)]; exact hg_le1 x)
  have h_lint : (κ ∘ₘ P) T = ENNReal.ofReal (∫ x, (κ x).real T ∂P) := by
    rw [Measure.bind_apply hT κ.aemeasurable,
      ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ hg_nn)]
    exact lintegral_congr fun x ↦ (ofReal_measureReal (μ := κ x) (s := T)).symm
  rw [Measure.real, h_lint, ENNReal.toReal_ofReal (integral_nonneg hg_nn)]

/-- **Data-processing inequality for Hockey-Stick divergence under Markov kernels**. -/
theorem hockeyStickDiv_comp_le (γ : ℝ) (P Q : Measure α)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] (κ : Kernel α β) [IsMarkovKernel κ] :
    hockeyStickDiv γ (κ ∘ₘ P) (κ ∘ₘ Q) ≤ hockeyStickDiv γ P Q := by
  refine hockeyStickDiv_le_of_forall_le fun T hT ↦ ?_
  rw [measureReal_comp_eq_integral κ hT, measureReal_comp_eq_integral κ hT]
  exact integral_sub_mul_le_hockeyStickDiv γ P Q ((κ.measurable_coe hT).ennreal_toReal)
    (fun _ ↦ measureReal_nonneg)
    (fun _ ↦ (measureReal_mono (Set.subset_univ T)).trans_eq probReal_univ)

/-- Data-processing inequality for `dTV` under measurable maps. -/
theorem dTV_map_le (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {g : α → β} (hg : Measurable g) : dTV (P.map g) (Q.map g) ≤ dTV P Q := by
  have := isProbabilityMeasure_map_of_measurable P hg
  have := isProbabilityMeasure_map_of_measurable Q hg
  rw [← hockeyStickDiv_one_eq_dTV, ← hockeyStickDiv_one_eq_dTV]
  exact hockeyStickDiv_map_le 1 P Q hg

/-- Equality in the data-processing inequality for `dTV` under left-invertible measurable maps. -/
theorem dTV_map_eq_of_leftInverse (P Q : Measure α)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {g : α → β} {g' : β → α} (hg : Measurable g) (hg' : Measurable g')
    (hinv : Function.LeftInverse g' g) : dTV (P.map g) (Q.map g) = dTV P Q := by
  have := isProbabilityMeasure_map_of_measurable P hg
  have := isProbabilityMeasure_map_of_measurable Q hg
  rw [← hockeyStickDiv_one_eq_dTV, ← hockeyStickDiv_one_eq_dTV]
  exact hockeyStickDiv_map_eq_of_leftInverse 1 P Q hg hg' hinv

/-- Data-processing inequality for `dTV` under Markov kernels. -/
theorem dTV_comp_le (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (κ : Kernel α β) [IsMarkovKernel κ] : dTV (κ ∘ₘ P) (κ ∘ₘ Q) ≤ dTV P Q := by
  rw [← hockeyStickDiv_one_eq_dTV, ← hockeyStickDiv_one_eq_dTV]
  exact hockeyStickDiv_comp_le 1 P Q κ

/-- **Semidirect-product disintegration of $f$-divergences**. -/
theorem fDiv_compProd_right [MeasurableSpace.CountableOrCountablyGenerated ι α]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (μ : Measure ι) [IsProbabilityMeasure μ]
    (κP κQ : Kernel ι α) [IsMarkovKernel κP] [IsMarkovKernel κQ] :
    fDiv f (μ ⊗ₘ κP) (μ ⊗ₘ κQ) = ∫⁻ θ, fDiv f (κP θ) (κQ θ) ∂μ := by
  by_cases hac : ∀ᵐ θ ∂μ, κP θ ≪ κQ θ
  · have h_comp_ac : μ ⊗ₘ κP ≪ μ ⊗ₘ κQ :=
      Measure.absolutelyContinuous_compProd_right_iff.mpr hac
    rw [fDiv_of_ac f h_comp_ac]
    have hcongr : (fun p : ι × α ↦
        fDivIntegrand f (((μ ⊗ₘ κP).rnDeriv (μ ⊗ₘ κQ) p).toReal)) =ᵐ[μ ⊗ₘ κQ]
        fun p : ι × α ↦ fDivIntegrand f ((κP.rnDeriv κQ p.1 p.2).toReal) := by
      filter_upwards [rnDeriv_measure_compProd_right μ κP κQ] with p hp; rw [hp]
    have hmeas : Measurable (fun p : ι × α ↦
        fDivIntegrand f ((κP.rnDeriv κQ p.1 p.2).toReal)) :=
      (measurable_fDivIntegrand hf).comp (Kernel.measurable_rnDeriv κP κQ).ennreal_toReal
    rw [lintegral_congr_ae hcongr, Measure.lintegral_compProd hmeas]
    refine lintegral_congr_ae ?_
    filter_upwards [hac] with θ hθ
    rw [fDiv_of_ac f hθ]
    refine lintegral_congr_ae ?_
    filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ := κP) (η := κQ) (a := θ)] with x hx
    rw [hx]
  · have h_not_comp_ac : ¬ (μ ⊗ₘ κP ≪ μ ⊗ₘ κQ) :=
      mt Measure.absolutelyContinuous_compProd_right_iff.mp hac
    rw [fDiv_of_not_ac f h_not_comp_ac]; symm
    let S : Set ι := {θ | ¬ (κP θ ≪ κQ θ)}
    have hS : MeasurableSet S := (Kernel.measurableSet_absolutelyContinuous κP κQ).compl
    have hμS : μ S ≠ 0 := by rwa [ae_iff] at hac
    have h_ind_le : ∀ θ : ι, S.indicator (fun _ ↦ (⊤ : ℝ≥0∞)) θ ≤ fDiv f (κP θ) (κQ θ) := by
      intro θ; by_cases hθ : θ ∈ S
      · rw [Set.indicator_of_mem hθ, fDiv_of_not_ac f hθ]
      · simp [Set.indicator_of_notMem hθ]
    refine top_unique ?_
    calc
      ⊤ = ⊤ * μ S := (ENNReal.top_mul hμS).symm
      _ = ∫⁻ θ, S.indicator (fun _ ↦ (⊤ : ℝ≥0∞)) θ ∂μ := by
        rw [lintegral_indicator hS, lintegral_const, Measure.restrict_apply_univ]
      _ ≤ ∫⁻ θ, fDiv f (κP θ) (κQ θ) ∂μ := lintegral_mono h_ind_le

/-- **Joint convexity of $f$-divergences for integral mixtures over a probability measure**. -/
theorem fDiv_comp_le_lintegral [MeasurableSpace.CountableOrCountablyGenerated ι α]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (μ : Measure ι) [IsProbabilityMeasure μ]
    (κP κQ : Kernel ι α) [IsMarkovKernel κP] [IsMarkovKernel κQ] :
    fDiv f (κP ∘ₘ μ) (κQ ∘ₘ μ) ≤ ∫⁻ θ, fDiv f (κP θ) (κQ θ) ∂μ := by
  rw [← Measure.snd_compProd μ κP, ← Measure.snd_compProd μ κQ, Measure.snd, Measure.snd]
  exact (InformationTheory.fDiv_map_le hf hf1 (μ ⊗ₘ κP) (μ ⊗ₘ κQ) measurable_snd).trans_eq
    (fDiv_compProd_right hf μ κP κQ)

/-- **Joint convexity of $f$-divergences for binary convex combinations**. -/
theorem fDiv_convex_combination_le
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) (P₁ P₂ Q₁ Q₂ : Measure α)
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂]
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    fDiv f (ENNReal.ofReal t • P₁ + ENNReal.ofReal (1 - t) • P₂)
        (ENNReal.ofReal t • Q₁ + ENNReal.ofReal (1 - t) • Q₂) ≤
      ENNReal.ofReal t * fDiv f P₁ Q₁ + ENNReal.ofReal (1 - t) * fDiv f P₂ Q₂ := by
  let μB : Measure Bool :=
    ENNReal.ofReal t • Measure.dirac true + ENNReal.ofReal (1 - t) • Measure.dirac false
  have hμB_true : μB {true} = ENNReal.ofReal t := by
    simp [μB, Measure.dirac_apply' _ (measurableSet_singleton true)]
  have hμB_false : μB {false} = ENNReal.ofReal (1 - t) := by
    simp [μB, Measure.dirac_apply' _ (measurableSet_singleton false)]
  have : IsProbabilityMeasure μB := ⟨by
    simp only [μB, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem,
      Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_add ht0 (sub_nonneg.mpr ht1), add_sub_cancel, ENNReal.ofReal_one]⟩
  have hP_comp : Kernel.boolKernel P₂ P₁ ∘ₘ μB =
      ENNReal.ofReal t • P₁ + ENNReal.ofReal (1 - t) • P₂ := by
    rw [boolKernel_comp_measure, hμB_true, hμB_false]
  have hQ_comp : Kernel.boolKernel Q₂ Q₁ ∘ₘ μB =
      ENNReal.ofReal t • Q₁ + ENNReal.ofReal (1 - t) • Q₂ := by
    rw [boolKernel_comp_measure, hμB_true, hμB_false]
  rw [← hP_comp, ← hQ_comp]
  refine (fDiv_comp_le_lintegral hf hf1 μB
    (Kernel.boolKernel P₂ P₁) (Kernel.boolKernel Q₂ Q₁)).trans_eq ?_
  rw [lintegral_fintype, Fintype.sum_bool, hμB_true, hμB_false]
  simp [mul_comm]

/-- **Sublinearity / joint convexity of Hockey-Stick divergence under nonnegative linear
combinations**. -/
theorem hockeyStickDiv_smul_add_le (γ : ℝ) (P₁ P₂ Q₁ Q₂ : Measure α)
    [IsFiniteMeasure P₁] [IsFiniteMeasure P₂] [IsFiniteMeasure Q₁] [IsFiniteMeasure Q₂]
    {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) :
    hockeyStickDiv γ (ENNReal.ofReal w₁ • P₁ + ENNReal.ofReal w₂ • P₂)
        (ENNReal.ofReal w₁ • Q₁ + ENNReal.ofReal w₂ • Q₂) ≤
      w₁ * hockeyStickDiv γ P₁ Q₁ + w₂ * hockeyStickDiv γ P₂ Q₂ := by
  refine hockeyStickDiv_le_of_forall_le fun S hS ↦ ?_
  have hreal : ∀ (M₁ M₂ : Measure α) [IsFiniteMeasure M₁] [IsFiniteMeasure M₂],
      (ENNReal.ofReal w₁ • M₁ + ENNReal.ofReal w₂ • M₂).real S =
        w₁ * M₁.real S + w₂ * M₂.real S := fun M₁ M₂ _ _ ↦ by
    have h1 : ENNReal.ofReal w₁ * M₁ S ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top M₁ S)
    have h2 : ENNReal.ofReal w₂ * M₂ S ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top M₂ S)
    simp only [Measure.real, add_apply, smul_apply, smul_eq_mul,
      ENNReal.toReal_add h1 h2, ENNReal.toReal_mul, ENNReal.toReal_ofReal hw₁,
      ENNReal.toReal_ofReal hw₂]
  rw [hreal P₁ P₂, hreal Q₁ Q₂]
  have h1 := mul_le_mul_of_nonneg_left (measureReal_sub_mul_le_hockeyStickDiv γ P₁ Q₁ hS) hw₁
  have h2 := mul_le_mul_of_nonneg_left (measureReal_sub_mul_le_hockeyStickDiv γ P₂ Q₂ hS) hw₂
  linarith

/-- **Joint convexity of Hockey-Stick divergence for binary convex combinations**. -/
theorem hockeyStickDiv_convex_combination_le (γ : ℝ) (P₁ P₂ Q₁ Q₂ : Measure α)
    [IsFiniteMeasure P₁] [IsFiniteMeasure P₂] [IsFiniteMeasure Q₁] [IsFiniteMeasure Q₂]
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    hockeyStickDiv γ (ENNReal.ofReal t • P₁ + ENNReal.ofReal (1 - t) • P₂)
        (ENNReal.ofReal t • Q₁ + ENNReal.ofReal (1 - t) • Q₂) ≤
      t * hockeyStickDiv γ P₁ Q₁ + (1 - t) * hockeyStickDiv γ P₂ Q₂ :=
  hockeyStickDiv_smul_add_le γ P₁ P₂ Q₁ Q₂ ht0 (sub_nonneg.mpr ht1)

/-- **Joint convexity of Hockey-Stick divergence for integral mixtures over a finite measure**. -/
theorem hockeyStickDiv_comp_le_integral (γ : ℝ) (μ : Measure ι) [IsFiniteMeasure μ]
    (κP κQ : Kernel ι α) [IsMarkovKernel κP] [IsMarkovKernel κQ]
    (hint : Integrable (fun θ ↦ hockeyStickDiv γ (κP θ) (κQ θ)) μ) :
    hockeyStickDiv γ (κP ∘ₘ μ) (κQ ∘ₘ μ) ≤ ∫ θ, hockeyStickDiv γ (κP θ) (κQ θ) ∂μ := by
  refine hockeyStickDiv_le_of_forall_le fun S hS ↦ ?_
  have hP_int : Integrable (fun θ ↦ (κP θ).real S) μ :=
    (integrable_const (1 : ℝ)).mono' ((κP.measurable_coe hS).ennreal_toReal).aestronglyMeasurable
      (ae_of_all _ fun _ ↦ by
        rw [Real.norm_of_nonneg measureReal_nonneg]
        exact (measureReal_mono (Set.subset_univ S)).trans_eq probReal_univ)
  have hQ_int : Integrable (fun θ ↦ (κQ θ).real S) μ :=
    (integrable_const (1 : ℝ)).mono' ((κQ.measurable_coe hS).ennreal_toReal).aestronglyMeasurable
      (ae_of_all _ fun _ ↦ by
        rw [Real.norm_of_nonneg measureReal_nonneg]
        exact (measureReal_mono (Set.subset_univ S)).trans_eq probReal_univ)
  rw [measureReal_comp_eq_integral κP hS, measureReal_comp_eq_integral κQ hS,
    ← integral_const_mul, ← integral_sub hP_int (hQ_int.const_mul γ)]
  exact integral_mono (hP_int.sub (hQ_int.const_mul γ)) hint
    fun θ ↦ measureReal_sub_mul_le_hockeyStickDiv γ (κP θ) (κQ θ) hS

/-- **Joint convexity of normalized total variation distance `dTV` for binary convex
combinations**. -/
theorem dTV_convex_combination_le (P₁ P₂ Q₁ Q₂ : Measure α)
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂]
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    dTV (ENNReal.ofReal t • P₁ + ENNReal.ofReal (1 - t) • P₂)
        (ENNReal.ofReal t • Q₁ + ENNReal.ofReal (1 - t) • Q₂) ≤
      t * dTV P₁ Q₁ + (1 - t) * dTV P₂ Q₂ := by
  have hprob : ∀ (M₁ M₂ : Measure α) [IsProbabilityMeasure M₁] [IsProbabilityMeasure M₂],
      IsProbabilityMeasure (ENNReal.ofReal t • M₁ + ENNReal.ofReal (1 - t) • M₂) :=
    fun M₁ M₂ _ _ ↦ ⟨by
      simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
      rw [← ENNReal.ofReal_add ht0 (sub_nonneg.mpr ht1), add_sub_cancel, ENNReal.ofReal_one]⟩
  have := hprob P₁ P₂; have := hprob Q₁ Q₂
  rw [← hockeyStickDiv_one_eq_dTV, ← hockeyStickDiv_one_eq_dTV P₁ Q₁,
    ← hockeyStickDiv_one_eq_dTV P₂ Q₂]
  exact hockeyStickDiv_convex_combination_le 1 P₁ P₂ Q₁ Q₂ ht0 ht1

/-- **Weak triangle inequality for Hockey-Stick divergence (multiplicative thresholds)**. -/
theorem hockeyStickDiv_mul_le {γ₁ : ℝ} (hγ₁ : 0 ≤ γ₁) (γ₂ : ℝ)
    (P Q R : Measure α) [IsFiniteMeasure P] [IsFiniteMeasure Q] [IsFiniteMeasure R] :
    hockeyStickDiv (γ₁ * γ₂) P R ≤ hockeyStickDiv γ₁ P Q + γ₁ * hockeyStickDiv γ₂ Q R := by
  refine hockeyStickDiv_le_of_forall_le fun S hS ↦ ?_
  have hPQ := measureReal_sub_mul_le_hockeyStickDiv γ₁ P Q hS
  have hQR := mul_le_mul_of_nonneg_left (measureReal_sub_mul_le_hockeyStickDiv γ₂ Q R hS) hγ₁
  linarith

/-- Specialization of `hockeyStickDiv_mul_le` to $\gamma_1 \ge 0$ and $\gamma_2 \ge 1$. -/
theorem hockeyStickDiv_mul_le_of_ge_one {γ₁ γ₂ : ℝ} (hγ₁ : 0 ≤ γ₁) (_ : 1 ≤ γ₂)
    (P Q R : Measure α) [IsFiniteMeasure P] [IsFiniteMeasure Q] [IsFiniteMeasure R] :
    hockeyStickDiv (γ₁ * γ₂) P R ≤ hockeyStickDiv γ₁ P Q + γ₁ * hockeyStickDiv γ₂ Q R :=
  hockeyStickDiv_mul_le hγ₁ γ₂ P Q R

/-- **Weak triangle inequality for Hockey-Stick divergence (exponential thresholds)**. -/
theorem hockeyStickDiv_exp_add_le (ε₁ ε₂ : ℝ)
    (P R Q : Measure α) [IsFiniteMeasure P] [IsFiniteMeasure R] [IsFiniteMeasure Q] :
    hockeyStickDiv (Real.exp (ε₁ + ε₂)) P Q ≤
      hockeyStickDiv (Real.exp ε₁) P R + Real.exp ε₁ * hockeyStickDiv (Real.exp ε₂) R Q := by
  rw [Real.exp_add]
  exact hockeyStickDiv_mul_le (Real.exp_nonneg ε₁) (Real.exp ε₂) P R Q

/-- **Symmetric half-step Hockey-Stick weak triangle inequality** for $\varepsilon \le 1$. -/
theorem hockeyStickDiv_exp_le_two_mul_add {ε : ℝ} (hε : ε ≤ 1)
    (P R Q : Measure α) [IsFiniteMeasure P] [IsFiniteMeasure R] [IsFiniteMeasure Q] :
    hockeyStickDiv (Real.exp ε) P Q ≤
      2 * (hockeyStickDiv (Real.exp (ε / 2)) P R + hockeyStickDiv (Real.exp (ε / 2)) R Q) := by
  have hsplit : ε = ε / 2 + ε / 2 := by ring
  have htri : hockeyStickDiv (Real.exp ε) P Q ≤
      hockeyStickDiv (Real.exp (ε / 2)) P R +
        Real.exp (ε / 2) * hockeyStickDiv (Real.exp (ε / 2)) R Q := by
    conv_lhs => rw [hsplit]
    exact hockeyStickDiv_exp_add_le (ε / 2) (ε / 2) P R Q
  have hexp_half_le_two : Real.exp (ε / 2) ≤ 2 := by
    have hsq : Real.exp (ε / 2) ^ 2 ≤ (2 : ℝ) ^ 2 := by
      rw [sq, ← Real.exp_add, add_halves]
      calc
        Real.exp ε ≤ Real.exp 1 := Real.exp_le_exp.mpr hε
        _ ≤ (2 : ℝ) ^ 2 := le_of_lt (Real.exp_one_lt_d9.trans (by norm_num))
    exact nonneg_le_nonneg_of_sq_le_sq zero_le_two (by linarith)
  have hPR_nn := hockeyStickDiv_nonneg (Real.exp (ε / 2)) P R
  have hRQ_nn := hockeyStickDiv_nonneg (Real.exp (ε / 2)) R Q
  have hmul := mul_le_mul_of_nonneg_right hexp_half_le_two hRQ_nn
  linarith

end DivergenceProperties

end Papers.arxiv_2503_01766
