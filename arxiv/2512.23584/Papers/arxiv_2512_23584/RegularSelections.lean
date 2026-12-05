module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhash Chandra, Syed Abbas, "Set-Valued
   Riemann-Liouville integral and some Regular Selections", arXiv:2512.23584 (v2),
   https://arxiv.org/abs/2512.23584. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BoundedVariation.BelovChistyakov
public import PaperLib.Analysis.SpecialFunctions.CaputoLimit
public import Papers.arxiv_2512_23584.BasicProperties
public import Papers.arxiv_2512_23584.Counterexamples
public import Papers.arxiv_2512_23584.VariationAndLipschitz

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Regular Selections, Extremal Selections, and Fractional Differential Inclusion Application

Formalizes the remainder of Section 3 (`\label{Maintheorem}`, Remark 3.8, Theorem 3.9) and
the Caputo application (`New_Arxiv_Version.tex:813-882`, `899-929`) of Subhash Chandra and
Syed Abbas, *Set-valued Riemann-Liouville integral and some regular selections*
(`arXiv:2512.23584v2`), under standard Lean axioms:

- **Theorem 3.7 (`\label{Maintheorem}`, `New_Arxiv_Version.tex:813-845`) and Remark 3.8
  (`846-848`)**: Existence of continuous bounded-variation selections (`theorem_maintheorem_bv`,
  and the convexity-free version `theorem_maintheorem_bv_without_convexity`) and Lipschitz
  selections (`exists_lipschitzWith_selection_of_isHausdorffLipschitzWithOn`,
  `theorem_maintheorem_lipschitz`) of ${}_a\mathfrak{J}^\rho F$ via
  `SetValuedMap.exists_continuousOn_boundedVariationOn_selection` and
  `SetValuedMap.exists_lipschitzOnWith_selection`.
- **Theorem 3.9 (`New_Arxiv_Version.tex:850-882`)**: Extremal selections `extremalLowerSelection`
  ($g_-$) and `extremalUpperSelection` ($g_+$), explicit Riemann–Liouville envelope formulas,
  continuity (literal v2 Theorem 3.9(a) via
  `extremal_selections_continuous_of_isBoundedSetValuedOn`, the $\rho \ge 1$ integrable-boundedness
  variant `extremal_selections_continuous_of_one_le`, and the $\rho = 1/2$ sharpness witness
  `sharpness_extremal_selections_discontinuous_half`), bounded variation with variation-contraction
  bounds (`extremal_selections_bv`), and Lipschitz regularity with Lipschitz-constant bounds
  (`extremal_selections_lipschitz`).
- **Application (`New_Arxiv_Version.tex:899-929`)**: Order-$\alpha \in (1, 2)$ Caputo fractional
  derivative via canonical `MeasureTheory.caputoDerivOrder 2`, exact Volterra–Caputo inversion and
  equivalence between the differential inclusion `\eqref{CPEQN}` and integral inclusion
  `\eqref{INGEQN}` (`riemannLiouvilleIntegral_caputoDerivOrder_two`,
  `caputoDerivOrder_two_iff_riemannLiouvilleIntegral`,
  `caputo_diff_inclusion_iff_integral_inclusion`), and existence of regular selections for the
  integral inclusion operator (`application_integral_operator_regular_selection`,
  `application_integral_operator_lipschitz_selection`).
- **Joint Non-Vacuity Witness**: `nonvacuity_main_theorems` instantiating all standing hypotheses
  simultaneously on $F(t) = [t, t + 1]$ over $[0, 1]$ with $\rho = 3/2$.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_23584

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### Theorem 3.7 and Remark 3.8: Existence of Regular Selections -/

private lemma eVariationOn_Icc_eq_zero_of_not_le {a b : ℝ} (hab : ¬ a ≤ b) (g : ℝ → ℝ) :
    eVariationOn g (Icc a b) = 0 := by
  refine le_antisymm ?_ zero_le
  rw [eVariationOn]
  exact iSup_le fun ⟨_, u, _, hu_mem⟩ ↦ (hab ((hu_mem 0).1.trans (hu_mem 0).2)).elim

private lemma exists_continuousOn_bv_selection_of_hausdorff {a b : ℝ} {G : ℝ → Set ℝ}
    (hG_ne : ∀ u ∈ Icc a b, (G u).Nonempty)
    (hG_comp : ∀ u ∈ Icc a b, IsCompact (G u))
    (hG_cont : IsHausdorffContinuousOn G a b)
    (hG_bv : IsHausdorffBoundedVariationOn G a b) :
    ∃ g : ℝ → ℝ,
      IsSelectionOn G g a b ∧
      ContinuousOn g (Icc a b) ∧
      BoundedVariationOn g (Icc a b) ∧
      eVariationOn g (Icc a b) ≤ setValuedEVariationOn G (Icc a b) := by
  by_cases hab : a ≤ b
  · have ha : a ∈ Icc a b := left_mem_Icc.mpr hab
    obtain ⟨x₀, hx₀⟩ := hG_ne a ha
    have hcont_nc : ContinuousOn (toNonemptyCompactsOn G hG_ne hG_comp x₀) (Icc a b) :=
      (isHausdorffContinuousOn_iff_continuousOn hG_ne hG_comp x₀).mp hG_cont
    have hbv_nc : BoundedVariationOn (toNonemptyCompactsOn G hG_ne hG_comp x₀) (Icc a b) :=
      (isHausdorffBoundedVariationOn_iff_boundedVariationOn hG_ne hG_comp x₀).mp hG_bv
    rw [toNonemptyCompactsOn_def] at hcont_nc hbv_nc
    obtain ⟨g, hg_sel, -, hg_cont, hg_bv, hg_var⟩ :=
      SetValuedMap.exists_continuousOn_boundedVariationOn_selection
        hab hG_ne hG_comp ha hx₀ hcont_nc hbv_nc
    refine ⟨g, isSelectionOn_iff.mpr hg_sel, hg_cont, hg_bv, ?_⟩
    rw [setValuedEVariationOn_eq_eVariationOn hG_ne hG_comp x₀, toNonemptyCompactsOn_def]
    exact hg_var
  · refine ⟨fun _ ↦ 0, isSelectionOn_iff.mpr fun _ hu ↦ (hab (hu.1.trans hu.2)).elim, ?_, ?_, ?_⟩
    · rw [Icc_eq_empty hab]
      exact continuousOn_empty _
    · rw [BoundedVariationOn, eVariationOn_Icc_eq_zero_of_not_le hab]
      exact ENNReal.zero_ne_top
    · rw [eVariationOn_Icc_eq_zero_of_not_le hab]
      exact zero_le

/-- Theorem 3.7(a) (`\label{Maintheorem}`, `New_Arxiv_Version.tex:818-819`, `832-836`): if
$F : [a, b] \rightrightarrows \mathbb{R}$ has nonempty compact convex values, is Borel measurable,
integrably bounded, and of bounded variation on $[a, b]$ with respect to $H_d$, and $\rho > 1$,
then $u \mapsto {}_a\mathfrak{J}^\rho F(u)$ admits a continuous selection $g$ of bounded variation
on $[a, b]$ satisfying $V(g, [a, b]) \le V({}_a\mathfrak{J}^\rho F, [a, b])$. -/
theorem theorem_maintheorem_bv {ρ a b : ℝ} {F : ℝ → Set ℝ}
    (hρ : 1 < ρ)
    (hne : ∀ t ∈ Icc a b, (F t).Nonempty)
    (hcomp : ∀ t ∈ Icc a b, IsCompact (F t))
    (hconv : ∀ t ∈ Icc a b, Convex ℝ (F t))
    (hB : IsBorelSetValuedOn F a b)
    (hIB : IsIntegrablyBoundedOn F a b)
    (hBV : IsHausdorffBoundedVariationOn F a b) :
    ∃ g : ℝ → ℝ,
      IsSelectionOn (setValuedRLIntegral ρ a b F) g a b ∧
      ContinuousOn g (Icc a b) ∧
      BoundedVariationOn g (Icc a b) ∧
      eVariationOn g (Icc a b) ≤ setValuedEVariationOn (setValuedRLIntegral ρ a b F) (Icc a b) := by
  obtain ⟨_, _, hG_cont⟩ := theorem_conti_of_one_le hρ.le hne hcomp hB hIB
  obtain ⟨hG_ne, hG_comp, _, hG_bv⟩ := theorem_BV hρ hne hcomp hconv hB hIB hBV
  exact exists_continuousOn_bv_selection_of_hausdorff hG_ne hG_comp hG_cont hG_bv

/-- Remark 3.8 (`New_Arxiv_Version.tex:846-848`): convexity of $F(t)$ is not needed for Theorem
3.7(a); under nonempty compact values, Borel measurability, integrable boundedness, and bounded
variation on $[a, b]$, and $\rho > 1$, ${}_a\mathfrak{J}^\rho F$ still admits a continuous selection
$g$ of bounded variation with $V(g, [a, b]) \le V({}_a\mathfrak{J}^\rho F, [a, b])$. -/
theorem theorem_maintheorem_bv_without_convexity {ρ a b : ℝ} {F : ℝ → Set ℝ}
    (hρ : 1 < ρ)
    (hne : ∀ t ∈ Icc a b, (F t).Nonempty)
    (hcomp : ∀ t ∈ Icc a b, IsCompact (F t))
    (hB : IsBorelSetValuedOn F a b)
    (hIB : IsIntegrablyBoundedOn F a b)
    (hBV : IsHausdorffBoundedVariationOn F a b) :
    ∃ g : ℝ → ℝ,
      IsSelectionOn (setValuedRLIntegral ρ a b F) g a b ∧
      ContinuousOn g (Icc a b) ∧
      BoundedVariationOn g (Icc a b) ∧
      eVariationOn g (Icc a b) ≤ setValuedEVariationOn (setValuedRLIntegral ρ a b F) (Icc a b) := by
  obtain ⟨_, _, hG_cont⟩ := theorem_conti_of_one_le hρ.le hne hcomp hB hIB
  obtain ⟨hG_ne, hG_comp, _, hG_bv⟩ := theorem_BV_without_convexity hρ.le hne hcomp hB hIB hBV
  exact exists_continuousOn_bv_selection_of_hausdorff hG_ne hG_comp hG_cont hG_bv

/-- Lipschitz-constant-preserving Belov–Chistyakov selection (`New_Arxiv_Version.tex:838-842`):
if a nonempty compact-valued map $G : [a, b] \rightrightarrows \mathbb{R}$ is $L$-Lipschitz on
$[a, b]$ with respect to $H_d$, then $G$ admits a selection $g$ on $[a, b]$ with Lipschitz constant
at most $L$. -/
theorem exists_lipschitzWith_selection_of_isHausdorffLipschitzWithOn {a b L : ℝ} {G : ℝ → Set ℝ}
    (hne : ∀ u ∈ Icc a b, (G u).Nonempty)
    (hcomp : ∀ u ∈ Icc a b, IsCompact (G u))
    (hLip : IsHausdorffLipschitzWithOn L G a b) :
    ∃ g : ℝ → ℝ,
      IsSelectionOn G g a b ∧
      ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, |g u - g v| ≤ L * |u - v| := by
  by_cases hab : a ≤ b
  · have ha : a ∈ Icc a b := left_mem_Icc.mpr hab
    obtain ⟨x₀, hx₀⟩ := hne a ha
    have hL_nn : 0 ≤ L := (isHausdorffLipschitzWithOn_iff.mp hLip).1
    let K : ℝ≥0 := Real.toNNReal L
    have hK_coe : (K : ℝ) = L := Real.coe_toNNReal L hL_nn
    have hLip_K : IsHausdorffLipschitzWithOn (K : ℝ) G a b := hK_coe.symm ▸ hLip
    have hLip_nc : LipschitzOnWith K (toNonemptyCompactsOn G hne hcomp x₀) (Icc a b) :=
      (isHausdorffLipschitzWithOn_iff_lipschitzOnWith hne hcomp x₀ K).mp hLip_K
    rw [toNonemptyCompactsOn_def] at hLip_nc
    obtain ⟨g, hg_sel, -, hg_lip⟩ :=
      SetValuedMap.exists_lipschitzOnWith_selection hab hne hcomp ha hx₀ hLip_nc
    refine ⟨g, isSelectionOn_iff.mpr hg_sel, fun u hu v hv ↦ ?_⟩
    have hdist := (lipschitzOnWith_iff_dist_le_mul.mp hg_lip) u hu v hv
    simpa only [Real.dist_eq, hK_coe] using hdist
  · exact ⟨fun _ ↦ 0, isSelectionOn_iff.mpr fun _ hu ↦ (hab (hu.1.trans hu.2)).elim,
      fun _ hu ↦ (hab (hu.1.trans hu.2)).elim⟩

/-- Theorem 3.7(b) (`\label{Maintheorem}`, `New_Arxiv_Version.tex:820-821`, `838-842`): if
$F : [a, b] \rightrightarrows \mathbb{R}$ has nonempty compact values, is Borel measurable,
integrably bounded, and Lipschitz on $[a, b]$ with respect to $H_d$, and $\rho > 1$, then
${}_a\mathfrak{J}^\rho F$ admits a Lipschitz selection $g$ on $[a, b]$ with
$\mathrm{Lip}(g) \le \mathrm{Lip}({}_a\mathfrak{J}^\rho F)$, i.e., every Lipschitz constant $L$ of
${}_a\mathfrak{J}^\rho F$ is also a Lipschitz constant of $g$. -/
theorem theorem_maintheorem_lipschitz {ρ a b : ℝ} {F : ℝ → Set ℝ}
    (hρ : 1 < ρ)
    (hne : ∀ t ∈ Icc a b, (F t).Nonempty)
    (hcomp : ∀ t ∈ Icc a b, IsCompact (F t))
    (hB : IsBorelSetValuedOn F a b)
    (hIB : IsIntegrablyBoundedOn F a b)
    (hLip : IsHausdorffLipschitzOn F a b) :
    ∃ g : ℝ → ℝ,
      IsSelectionOn (setValuedRLIntegral ρ a b F) g a b ∧
      (∃ L : ℝ, 0 ≤ L ∧
        ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, |g u - g v| ≤ L * |u - v|) ∧
      ∀ L : ℝ, IsHausdorffLipschitzWithOn L (setValuedRLIntegral ρ a b F) a b →
        ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, |g u - g v| ≤ L * |u - v| := by
  obtain ⟨hG_ne, hG_comp, hG_lip⟩ := theorem_LP hρ hne hcomp hB hIB hLip
  let G : ℝ → Set ℝ := setValuedRLIntegral ρ a b F
  let S : Set ℝ := {L : ℝ | IsHausdorffLipschitzWithOn L G a b}
  have hS_ne : S.Nonempty := isHausdorffLipschitzOn_iff.mp hG_lip
  have hS_bdd : BddBelow S := ⟨0, fun _ hL ↦ (isHausdorffLipschitzWithOn_iff.mp hL).1⟩
  set L₀ : ℝ := sInf S
  have hL₀_nn : 0 ≤ L₀ := le_csInf hS_ne fun _ hL ↦ (isHausdorffLipschitzWithOn_iff.mp hL).1
  have hL₀_lip : IsHausdorffLipschitzWithOn L₀ G a b := by
    rw [isHausdorffLipschitzWithOn_iff]
    refine ⟨hL₀_nn, fun u hu v hv ↦ ?_⟩
    by_cases huv : u = v
    · subst huv
      simp [hausdorffDist_self_zero]
    · have hpos : 0 < |u - v| := abs_pos.mpr (sub_ne_zero.mpr huv)
      rw [← div_le_iff₀ hpos]
      refine le_csInf hS_ne fun L hL ↦ ?_
      exact (div_le_iff₀ hpos).mpr ((isHausdorffLipschitzWithOn_iff.mp hL).2 u hu v hv)
  obtain ⟨g, hg_sel, hg_lip⟩ :=
    exists_lipschitzWith_selection_of_isHausdorffLipschitzWithOn hG_ne hG_comp hL₀_lip
  refine ⟨g, hg_sel, ⟨L₀, hL₀_nn, hg_lip⟩, fun L hL u hu v hv ↦ ?_⟩
  exact (hg_lip u hu v hv).trans (mul_le_mul_of_nonneg_right (csInf_le hS_bdd hL) (abs_nonneg _))

/-! ### Theorem 3.9: Extremal Selections of ${}_a\mathfrak{J}^\rho F$ -/

/-- Lower extremal selection $g_-(u) := \min({}_a\mathfrak{J}^\rho F(u))$
(`New_Arxiv_Version.tex:860`). -/
def extremalLowerSelection (ρ a b : ℝ) (F : ℝ → Set ℝ) (u : ℝ) : ℝ :=
  lowerEnvelope (setValuedRLIntegral ρ a b F) u

lemma extremalLowerSelection_def (ρ a b : ℝ) (F : ℝ → Set ℝ) :
    extremalLowerSelection ρ a b F = lowerEnvelope (setValuedRLIntegral ρ a b F) := by rfl

@[simp]
theorem extremalLowerSelection_apply (ρ a b : ℝ) (F : ℝ → Set ℝ) (u : ℝ) :
    extremalLowerSelection ρ a b F u = lowerEnvelope (setValuedRLIntegral ρ a b F) u := by rfl

/-- Upper extremal selection $g_+(u) := \max({}_a\mathfrak{J}^\rho F(u))$
(`New_Arxiv_Version.tex:861`). -/
def extremalUpperSelection (ρ a b : ℝ) (F : ℝ → Set ℝ) (u : ℝ) : ℝ :=
  upperEnvelope (setValuedRLIntegral ρ a b F) u

lemma extremalUpperSelection_def (ρ a b : ℝ) (F : ℝ → Set ℝ) :
    extremalUpperSelection ρ a b F = upperEnvelope (setValuedRLIntegral ρ a b F) := by rfl

@[simp]
theorem extremalUpperSelection_apply (ρ a b : ℝ) (F : ℝ → Set ℝ) (u : ℝ) :
    extremalUpperSelection ρ a b F u = upperEnvelope (setValuedRLIntegral ρ a b F) u := by rfl

/-- Explicit formula for the lower extremal selection when $\rho \ge 1$:
$g_-(u) = ({}_a J^\rho \underline{f})(u)$. -/
theorem extremalLowerSelection_eq_riemannLiouvilleIntegral {ρ a b u : ℝ} {F : ℝ → Set ℝ}
    (hρ : 1 ≤ ρ) (hu : u ∈ Icc a b)
    (hne : ∀ t ∈ Icc a b, (F t).Nonempty)
    (hcomp : ∀ t ∈ Icc a b, IsCompact (F t))
    (hB : IsBorelSetValuedOn F a b)
    (hIB : IsIntegrablyBoundedOn F a b) :
    extremalLowerSelection ρ a b F u = riemannLiouvilleIntegral ρ a (lowerEnvelope F) u := by
  obtain ⟨h, hh_int, hh_bd⟩ := isIntegrablyBoundedOn_iff.mp hIB
  have hle : riemannLiouvilleIntegral ρ a (lowerEnvelope F) u ≤
      riemannLiouvilleIntegral ρ a (upperEnvelope F) u :=
    riemannLiouvilleIntegral_lowerEnvelope_le_upperEnvelope (zero_lt_one.trans_le hρ) hu
      hne hcomp hB (riemannLiouvilleIntegrable_of_integrableOn_of_one_le hρ hu hh_int) hh_bd
  rw [extremalLowerSelection_apply, lowerEnvelope_def,
    setValuedRLIntegral_eq_Icc_of_one_le hρ hu hne hcomp hB hIB, csInf_Icc hle]

/-- Explicit formula for the upper extremal selection when $\rho \ge 1$:
$g_+(u) = ({}_a J^\rho \overline{f})(u)$. -/
theorem extremalUpperSelection_eq_riemannLiouvilleIntegral {ρ a b u : ℝ} {F : ℝ → Set ℝ}
    (hρ : 1 ≤ ρ) (hu : u ∈ Icc a b)
    (hne : ∀ t ∈ Icc a b, (F t).Nonempty)
    (hcomp : ∀ t ∈ Icc a b, IsCompact (F t))
    (hB : IsBorelSetValuedOn F a b)
    (hIB : IsIntegrablyBoundedOn F a b) :
    extremalUpperSelection ρ a b F u = riemannLiouvilleIntegral ρ a (upperEnvelope F) u := by
  obtain ⟨h, hh_int, hh_bd⟩ := isIntegrablyBoundedOn_iff.mp hIB
  have hle : riemannLiouvilleIntegral ρ a (lowerEnvelope F) u ≤
      riemannLiouvilleIntegral ρ a (upperEnvelope F) u :=
    riemannLiouvilleIntegral_lowerEnvelope_le_upperEnvelope (zero_lt_one.trans_le hρ) hu
      hne hcomp hB (riemannLiouvilleIntegrable_of_integrableOn_of_one_le hρ hu hh_int) hh_bd
  rw [extremalUpperSelection_apply, upperEnvelope_def,
    setValuedRLIntegral_eq_Icc_of_one_le hρ hu hne hcomp hB hIB, csSup_Icc hle]

private lemma continuousOn_envelopes_of_isHausdorffContinuousOn {a b : ℝ} {G : ℝ → Set ℝ}
    (hG_ne : ∀ u ∈ Icc a b, (G u).Nonempty)
    (hG_comp : ∀ u ∈ Icc a b, IsCompact (G u))
    (hG_cont : IsHausdorffContinuousOn G a b) :
    ContinuousOn (lowerEnvelope G) (Icc a b) ∧ ContinuousOn (upperEnvelope G) (Icc a b) := by
  constructor
  · intro u₀ hu₀
    rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ dist_nonneg) ?_
      (isHausdorffContinuousAtOn_iff.mp (isHausdorffContinuousOn_iff.mp hG_cont u₀ hu₀))
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [Real.dist_eq]
    exact abs_lowerEnvelope_sub_le_hausdorffDist
      (hG_ne u hu) (hG_comp u hu) (hG_ne u₀ hu₀) (hG_comp u₀ hu₀)
  · intro u₀ hu₀
    rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ dist_nonneg) ?_
      (isHausdorffContinuousAtOn_iff.mp (isHausdorffContinuousOn_iff.mp hG_cont u₀ hu₀))
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [Real.dist_eq]
    exact abs_upperEnvelope_sub_le_hausdorffDist
      (hG_ne u hu) (hG_comp u hu) (hG_ne u₀ hu₀) (hG_comp u₀ hu₀)

/-- Theorem 3.9(a) (`New_Arxiv_Version.tex:865`), complementary $\rho \ge 1$ variant under
integrable boundedness: under Theorem 3.4 for $\rho \ge 1$, $G = {}_a\mathfrak{J}^\rho F$ is
Hausdorff-continuous on $[a, b]$, and both extremal selections $g_-$ and $g_+$ are continuous
selections of $G$ on $[a, b]$. -/
theorem extremal_selections_continuous_of_one_le {ρ a b : ℝ} {F : ℝ → Set ℝ}
    (hρ : 1 ≤ ρ)
    (hne : ∀ t ∈ Icc a b, (F t).Nonempty)
    (hcomp : ∀ t ∈ Icc a b, IsCompact (F t))
    (hB : IsBorelSetValuedOn F a b)
    (hIB : IsIntegrablyBoundedOn F a b) :
    IsHausdorffContinuousOn (setValuedRLIntegral ρ a b F) a b ∧
    IsSelectionOn (setValuedRLIntegral ρ a b F) (extremalLowerSelection ρ a b F) a b ∧
    IsSelectionOn (setValuedRLIntegral ρ a b F) (extremalUpperSelection ρ a b F) a b ∧
    ContinuousOn (extremalLowerSelection ρ a b F) (Icc a b) ∧
    ContinuousOn (extremalUpperSelection ρ a b F) (Icc a b) := by
  obtain ⟨hG_ne, hG_comp, hG_cont⟩ := theorem_conti_of_one_le hρ hne hcomp hB hIB
  obtain ⟨hlow_cont, hupp_cont⟩ :=
    continuousOn_envelopes_of_isHausdorffContinuousOn hG_ne hG_comp hG_cont
  refine ⟨hG_cont,
    isSelectionOn_iff.mpr fun u hu ↦ lowerEnvelope_mem (hG_ne u hu) (hG_comp u hu),
    isSelectionOn_iff.mpr fun u hu ↦ upperEnvelope_mem (hG_ne u hu) (hG_comp u hu), ?_, ?_⟩
  · rwa [extremalLowerSelection_def]
  · rwa [extremalUpperSelection_def]

/-- Theorem 3.9(a) (`New_Arxiv_Version.tex:850-866`, literal v2 statement): under the assumptions
of Theorem 3.4 (bounded $F$ and $\rho > 0$), $G = {}_a\mathfrak{J}^\rho F$ is Hausdorff-continuous
on $[a, b]$, and both extremal selections $g_-$ and $g_+$ are continuous selections of $G$ on
$[a, b]$. -/
theorem extremal_selections_continuous_of_isBoundedSetValuedOn {ρ a b : ℝ} {F : ℝ → Set ℝ}
    (hρ : 0 < ρ)
    (hne : ∀ t ∈ Icc a b, (F t).Nonempty)
    (hcomp : ∀ t ∈ Icc a b, IsCompact (F t))
    (hB : IsBorelSetValuedOn F a b)
    (hbdd : IsBoundedSetValuedOn F a b) :
    IsHausdorffContinuousOn (setValuedRLIntegral ρ a b F) a b ∧
    IsSelectionOn (setValuedRLIntegral ρ a b F) (extremalLowerSelection ρ a b F) a b ∧
    IsSelectionOn (setValuedRLIntegral ρ a b F) (extremalUpperSelection ρ a b F) a b ∧
    ContinuousOn (extremalLowerSelection ρ a b F) (Icc a b) ∧
    ContinuousOn (extremalUpperSelection ρ a b F) (Icc a b) := by
  obtain ⟨hG_ne, hG_comp, hG_cont⟩ := theorem_conti_of_isBoundedSetValuedOn hρ hne hcomp hB hbdd
  obtain ⟨hlow_cont, hupp_cont⟩ :=
    continuousOn_envelopes_of_isHausdorffContinuousOn hG_ne hG_comp hG_cont
  refine ⟨hG_cont,
    isSelectionOn_iff.mpr fun u hu ↦ lowerEnvelope_mem (hG_ne u hu) (hG_comp u hu),
    isSelectionOn_iff.mpr fun u hu ↦ upperEnvelope_mem (hG_ne u hu) (hG_comp u hu), ?_, ?_⟩
  · rwa [extremalLowerSelection_def]
  · rwa [extremalUpperSelection_def]

/-- Theorem 3.9(b) (`New_Arxiv_Version.tex:867-870`): under the assumptions of Theorem 3.5
($\rho > 1$), $G = {}_a\mathfrak{J}^\rho F$ has bounded variation on $[a, b]$, and both extremal
selections $g_-$ and $g_+$ are bounded-variation selections of $G$ satisfying
$V(g_-, [a, b]) \le V(G, [a, b])$ and $V(g_+, [a, b]) \le V(G, [a, b])$. -/
theorem extremal_selections_bv {ρ a b : ℝ} {F : ℝ → Set ℝ}
    (hρ : 1 < ρ)
    (hne : ∀ t ∈ Icc a b, (F t).Nonempty)
    (hcomp : ∀ t ∈ Icc a b, IsCompact (F t))
    (hconv : ∀ t ∈ Icc a b, Convex ℝ (F t))
    (hB : IsBorelSetValuedOn F a b)
    (hIB : IsIntegrablyBoundedOn F a b)
    (hBV : IsHausdorffBoundedVariationOn F a b) :
    IsHausdorffBoundedVariationOn (setValuedRLIntegral ρ a b F) a b ∧
    IsSelectionOn (setValuedRLIntegral ρ a b F) (extremalLowerSelection ρ a b F) a b ∧
    IsSelectionOn (setValuedRLIntegral ρ a b F) (extremalUpperSelection ρ a b F) a b ∧
    BoundedVariationOn (extremalLowerSelection ρ a b F) (Icc a b) ∧
    BoundedVariationOn (extremalUpperSelection ρ a b F) (Icc a b) ∧
    eVariationOn (extremalLowerSelection ρ a b F) (Icc a b) ≤
      setValuedEVariationOn (setValuedRLIntegral ρ a b F) (Icc a b) ∧
    eVariationOn (extremalUpperSelection ρ a b F) (Icc a b) ≤
      setValuedEVariationOn (setValuedRLIntegral ρ a b F) (Icc a b) := by
  obtain ⟨hG_ne, hG_comp, _, hG_bv⟩ := theorem_BV hρ hne hcomp hconv hB hIB hBV
  have hlow_var : eVariationOn (extremalLowerSelection ρ a b F) (Icc a b) ≤
      setValuedEVariationOn (setValuedRLIntegral ρ a b F) (Icc a b) := by
    rw [extremalLowerSelection_def]
    exact eVariationOn_lowerEnvelope_le_setValuedEVariationOn hG_ne hG_comp
  have hupp_var : eVariationOn (extremalUpperSelection ρ a b F) (Icc a b) ≤
      setValuedEVariationOn (setValuedRLIntegral ρ a b F) (Icc a b) := by
    rw [extremalUpperSelection_def]
    exact eVariationOn_upperEnvelope_le_setValuedEVariationOn hG_ne hG_comp
  have hG_ne_top : setValuedEVariationOn (setValuedRLIntegral ρ a b F) (Icc a b) ≠ ⊤ :=
    isHausdorffBoundedVariationOn_iff.mp hG_bv
  exact ⟨hG_bv,
    isSelectionOn_iff.mpr fun u hu ↦ lowerEnvelope_mem (hG_ne u hu) (hG_comp u hu),
    isSelectionOn_iff.mpr fun u hu ↦ upperEnvelope_mem (hG_ne u hu) (hG_comp u hu),
    ne_top_of_le_ne_top hG_ne_top hlow_var,
    ne_top_of_le_ne_top hG_ne_top hupp_var,
    hlow_var, hupp_var⟩

/-- Theorem 3.9(c) (`New_Arxiv_Version.tex:871-875`): under the assumptions of Theorem 3.6
($\rho > 1$), $G = {}_a\mathfrak{J}^\rho F$ is Lipschitz on $[a, b]$, and both extremal selections
$g_-$ and $g_+$ are Lipschitz selections of $G$ whose Lipschitz constants do not exceed any
Lipschitz constant $L$ of $G$. -/
theorem extremal_selections_lipschitz {ρ a b : ℝ} {F : ℝ → Set ℝ}
    (hρ : 1 < ρ)
    (hne : ∀ t ∈ Icc a b, (F t).Nonempty)
    (hcomp : ∀ t ∈ Icc a b, IsCompact (F t))
    (hB : IsBorelSetValuedOn F a b)
    (hIB : IsIntegrablyBoundedOn F a b)
    (hLip : IsHausdorffLipschitzOn F a b) :
    IsHausdorffLipschitzOn (setValuedRLIntegral ρ a b F) a b ∧
    IsSelectionOn (setValuedRLIntegral ρ a b F) (extremalLowerSelection ρ a b F) a b ∧
    IsSelectionOn (setValuedRLIntegral ρ a b F) (extremalUpperSelection ρ a b F) a b ∧
    (∀ L : ℝ, IsHausdorffLipschitzWithOn L (setValuedRLIntegral ρ a b F) a b →
      (∀ u ∈ Icc a b, ∀ v ∈ Icc a b,
        |extremalLowerSelection ρ a b F u - extremalLowerSelection ρ a b F v| ≤ L * |u - v|) ∧
      (∀ u ∈ Icc a b, ∀ v ∈ Icc a b,
        |extremalUpperSelection ρ a b F u - extremalUpperSelection ρ a b F v| ≤ L * |u - v|)) := by
  obtain ⟨hG_ne, hG_comp, hG_lip⟩ := theorem_LP hρ hne hcomp hB hIB hLip
  refine ⟨hG_lip,
    isSelectionOn_iff.mpr fun u hu ↦ lowerEnvelope_mem (hG_ne u hu) (hG_comp u hu),
    isSelectionOn_iff.mpr fun u hu ↦ upperEnvelope_mem (hG_ne u hu) (hG_comp u hu),
    fun L hL ↦ ?_⟩
  obtain ⟨_, hL_le⟩ := isHausdorffLipschitzWithOn_iff.mp hL
  refine ⟨fun u hu v hv ↦ ?_, fun u hu v hv ↦ ?_⟩
  · rw [extremalLowerSelection_apply, extremalLowerSelection_apply]
    exact (abs_lowerEnvelope_sub_le_hausdorffDist
      (hG_ne u hu) (hG_comp u hu) (hG_ne v hv) (hG_comp v hv)).trans (hL_le u hu v hv)
  · rw [extremalUpperSelection_apply, extremalUpperSelection_apply]
    exact (abs_upperEnvelope_sub_le_hausdorffDist
      (hG_ne u hu) (hG_comp u hu) (hG_ne v hv) (hG_comp v hv)).trans (hL_le u hu v hv)

/-- Sharpness witness for Theorem 3.9(a) (`New_Arxiv_Version.tex:850-866`) at $\rho = 1/2$
showing boundedness cannot be relaxed to integrable boundedness: on `jumpSingletonMap`, every
fiber ${}_0\mathfrak{J}^{1/2} G(u)$ is nonempty and compact, yet neither extremal selection $g_-$
nor $g_+$ is continuous on $[0, 1]$ (jumping from $0$ on $[0, 1/2]$ to $\Gamma(1/2) = \sqrt{\pi}$
on $(1/2, 1]$). -/
theorem sharpness_extremal_selections_discontinuous_half :
    ¬ ContinuousOn (extremalLowerSelection (1 / 2) 0 1 jumpSingletonMap) (Icc 0 1) ∧
    ¬ ContinuousOn (extremalUpperSelection (1 / 2) 0 1 jumpSingletonMap) (Icc 0 1) := by
  have hle_nhds : 𝓝[>] (1 / 2 : ℝ) ≤ 𝓝[Icc (0 : ℝ) 1] (1 / 2 : ℝ) := by
    refine le_inf nhdsWithin_le_nhds (le_principal_iff.mpr ?_)
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 / 2 : ℝ) < 1)] with u hu
    exact ⟨by linarith [hu.1], hu.2.le⟩
  have hG : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  have hmem : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hlow0 : extremalLowerSelection (1 / 2) 0 1 jumpSingletonMap (1 / 2) = 0 := by
    rw [extremalLowerSelection_apply, lowerEnvelope_def,
      setValuedRLIntegral_jumpSingletonMap_of_le_half ⟨by norm_num, le_rfl⟩, csInf_singleton]
  have hup0 : extremalUpperSelection (1 / 2) 0 1 jumpSingletonMap (1 / 2) = 0 := by
    rw [extremalUpperSelection_apply, upperEnvelope_def,
      setValuedRLIntegral_jumpSingletonMap_of_le_half ⟨by norm_num, le_rfl⟩, csSup_singleton]
  refine ⟨fun hcont ↦ ?_, fun hcont ↦ ?_⟩
  · have hlt : ∀ᶠ u in 𝓝[>] (1 / 2 : ℝ),
        extremalLowerSelection (1 / 2) 0 1 jumpSingletonMap u < Real.Gamma (1 / 2) := by
      have htend := (hcont (1 / 2) hmem).tendsto.mono_left hle_nhds
      rw [hlow0] at htend
      exact htend.eventually (Iio_mem_nhds hG)
    have heq : ∀ᶠ u in 𝓝[>] (1 / 2 : ℝ),
        extremalLowerSelection (1 / 2) 0 1 jumpSingletonMap u = Real.Gamma (1 / 2) := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 / 2 : ℝ) < 1)] with u hu
      rw [extremalLowerSelection_apply, lowerEnvelope_def,
        setValuedRLIntegral_jumpSingletonMap_of_gt_half ⟨hu.1, hu.2.le⟩, csInf_singleton]
    obtain ⟨u, h1, h2⟩ := (hlt.and heq).exists
    exact lt_irrefl _ (h2 ▸ h1)
  · have hlt : ∀ᶠ u in 𝓝[>] (1 / 2 : ℝ),
        extremalUpperSelection (1 / 2) 0 1 jumpSingletonMap u < Real.Gamma (1 / 2) := by
      have htend := (hcont (1 / 2) hmem).tendsto.mono_left hle_nhds
      rw [hup0] at htend
      exact htend.eventually (Iio_mem_nhds hG)
    have heq : ∀ᶠ u in 𝓝[>] (1 / 2 : ℝ),
        extremalUpperSelection (1 / 2) 0 1 jumpSingletonMap u = Real.Gamma (1 / 2) := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 / 2 : ℝ) < 1)] with u hu
      rw [extremalUpperSelection_apply, upperEnvelope_def,
        setValuedRLIntegral_jumpSingletonMap_of_gt_half ⟨hu.1, hu.2.le⟩, csSup_singleton]
    obtain ⟨u, h1, h2⟩ := (hlt.and heq).exists
    exact lt_irrefl _ (h2 ▸ h1)

/-! ### Application: Caputo Fractional Differential and Integral Inclusions for $\alpha \in (1, 2)$
-/

private lemma derivWithin_eq_deriv_on_Ioo {t₀ T : ℝ} {f : ℝ → ℝ} :
    EqOn (derivWithin f (Icc t₀ T)) (deriv f) (Ioo t₀ T) := by
  intro s hs
  exact derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)

private lemma deriv_derivWithin_eq_deriv_deriv_on_Ioo {t₀ T : ℝ} {u : ℝ → ℝ} :
    EqOn (deriv (derivWithin u (Icc t₀ T))) (deriv (deriv u)) (Ioo t₀ T) := by
  intro s hs
  have hmem : Ioo t₀ T ∈ 𝓝 s := Ioo_mem_nhds hs.1 hs.2
  have hev : derivWithin u (Icc t₀ T) =ᶠ[𝓝 s] deriv u :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioo t₀ T, hmem, derivWithin_eq_deriv_on_Ioo⟩
  exact hev.deriv_eq

private lemma iteratedDeriv_two_eq_deriv_deriv (u : ℝ → ℝ) :
    iteratedDeriv 2 u = deriv (deriv u) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]

private lemma caputoDerivOrder_two_eq_caputoDeriv_derivWithin {α t₀ T t : ℝ} {u : ℝ → ℝ}
    (ht : t ∈ Icc t₀ T) :
    caputoDerivOrder 2 α t₀ u t =
      caputoDeriv (α - 1) t₀ (derivWithin u (Icc t₀ T)) t := by
  rw [caputoDerivOrder_def, iteratedDeriv_two_eq_deriv_deriv, caputoDeriv_def]
  have hord : ((2 : ℕ) : ℝ) - α = 1 - (α - 1) := by norm_num; ring
  rw [hord]
  refine riemannLiouvilleIntegral_congr fun s hs ↦ ?_
  have hs' : s ∈ Ioo t₀ T := ⟨hs.1, hs.2.trans_le ht.2⟩
  exact (deriv_derivWithin_eq_deriv_deriv_on_Ioo hs').symm

private lemma continuousOn_caputoDerivOrder_two {α t₀ T : ℝ} {u : ℝ → ℝ}
    (hα2 : α < 2) (ht₀T : t₀ < T) (hu : ContDiffOn ℝ 2 u (Icc t₀ T)) :
    ContinuousOn (caputoDerivOrder 2 α t₀ u) (Icc t₀ T) := by
  have hud : UniqueDiffOn ℝ (Icc t₀ T) := uniqueDiffOn_Icc ht₀T
  have hu' : ContDiffOn ℝ 1 (derivWithin u (Icc t₀ T)) (Icc t₀ T) :=
    hu.derivWithin hud (by norm_num)
  have hu''_cd : ContDiffOn ℝ 0 (derivWithin (derivWithin u (Icc t₀ T)) (Icc t₀ T)) (Icc t₀ T) :=
    hu'.derivWithin hud (by norm_num)
  have hu'' : ContinuousOn (derivWithin (derivWithin u (Icc t₀ T)) (Icc t₀ T)) (Icc t₀ T) :=
    hu''_cd.continuousOn
  have hcont_rl :
      ContinuousOn
        (riemannLiouvilleIntegral (2 - α) t₀ (derivWithin (derivWithin u (Icc t₀ T)) (Icc t₀ T)))
        (Icc t₀ T) :=
    continuousOn_riemannLiouvilleIntegral (by linarith) ht₀T.le hu''
  refine hcont_rl.congr fun t ht ↦ ?_
  rw [caputoDerivOrder_def, iteratedDeriv_two_eq_deriv_deriv]
  have hord : ((2 : ℕ) : ℝ) - α = 2 - α := by norm_num
  rw [hord]
  refine riemannLiouvilleIntegral_congr fun s hs ↦ ?_
  have hs' : s ∈ Ioo t₀ T := ⟨hs.1, hs.2.trans_le ht.2⟩
  rw [derivWithin_eq_deriv_on_Ioo hs', deriv_derivWithin_eq_deriv_deriv_on_Ioo hs']

private lemma riemannLiouvilleIntegral_sub_one_caputoDerivOrder_two {α t₀ T t : ℝ} {u : ℝ → ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (ht₀T : t₀ < T) (hu : ContDiffOn ℝ 2 u (Icc t₀ T))
    (ht : t ∈ Icc t₀ T) :
    riemannLiouvilleIntegral (α - 1) t₀ (caputoDerivOrder 2 α t₀ u) t =
      derivWithin u (Icc t₀ T) t - derivWithin u (Icc t₀ T) t₀ := by
  have hud : UniqueDiffOn ℝ (Icc t₀ T) := uniqueDiffOn_Icc ht₀T
  have hu' : ContDiffOn ℝ 1 (derivWithin u (Icc t₀ T)) (Icc t₀ T) :=
    hu.derivWithin hud (by norm_num)
  have hcongr : riemannLiouvilleIntegral (α - 1) t₀ (caputoDerivOrder 2 α t₀ u) t =
      riemannLiouvilleIntegral (α - 1) t₀ (caputoDeriv (α - 1) t₀ (derivWithin u (Icc t₀ T))) t :=
    riemannLiouvilleIntegral_congr fun s hs ↦
      caputoDerivOrder_two_eq_caputoDeriv_derivWithin ⟨hs.1.le, hs.2.le.trans ht.2⟩
  rw [hcongr]
  exact riemannLiouvilleIntegral_caputoDeriv (by linarith) (by linarith) hu' ht

/-- Exact Volterra–Caputo inversion identity for $\alpha \in (1, 2)$
(`New_Arxiv_Version.tex:901-924`): for any $u \in C^2([t_0, T])$ and $t \in [t_0, T]$,
$$({}_{t_0} J^\alpha \, {}^C D^\alpha u)(t) = u(t) - u(t_0) - u'(t_0)(t - t_0).$$ -/
theorem riemannLiouvilleIntegral_caputoDerivOrder_two {α t₀ T t : ℝ} {u : ℝ → ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (ht₀T : t₀ < T) (hu : ContDiffOn ℝ 2 u (Icc t₀ T))
    (ht : t ∈ Icc t₀ T) :
    riemannLiouvilleIntegral α t₀ (caputoDerivOrder 2 α t₀ u) t =
      u t - u t₀ - derivWithin u (Icc t₀ T) t₀ * (t - t₀) := by
  have hud : UniqueDiffOn ℝ (Icc t₀ T) := uniqueDiffOn_Icc ht₀T
  have hu' : ContDiffOn ℝ 1 (derivWithin u (Icc t₀ T)) (Icc t₀ T) :=
    hu.derivWithin hud (by norm_num)
  have hcont_cap : ContinuousOn (caputoDerivOrder 2 α t₀ u) (Icc t₀ T) :=
    continuousOn_caputoDerivOrder_two hα2 ht₀T hu
  have hord : (1 : ℝ) + (α - 1) = α := by ring
  have hsemi : riemannLiouvilleIntegral 1 t₀
      (riemannLiouvilleIntegral (α - 1) t₀ (caputoDerivOrder 2 α t₀ u)) t =
      riemannLiouvilleIntegral α t₀ (caputoDerivOrder 2 α t₀ u) t := by
    simpa only [hord] using
      riemannLiouvilleIntegral_riemannLiouvilleIntegral
        (α := 1) (β := α - 1) zero_lt_one (by linarith) hcont_cap ht
  rw [← hsemi, riemannLiouvilleIntegral_one]
  have hcongr : ∫ s in Ioo t₀ t,
      riemannLiouvilleIntegral (α - 1) t₀ (caputoDerivOrder 2 α t₀ u) s =
      ∫ s in Ioo t₀ t, (derivWithin u (Icc t₀ T) s - derivWithin u (Icc t₀ T) t₀) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    exact riemannLiouvilleIntegral_sub_one_caputoDerivOrder_two hα1 hα2 ht₀T hu
      ⟨hs.1.le, hs.2.le.trans ht.2⟩
  rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.1]
  have hint1 : IntervalIntegrable (derivWithin u (Icc t₀ T)) volume t₀ t :=
    (hu'.continuousOn.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have hint2 : IntervalIntegrable (fun _ ↦ derivWithin u (Icc t₀ T) t₀) volume t₀ t :=
    intervalIntegrable_const
  rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const, smul_eq_mul,
    mul_comm (t - t₀)]
  have hftc : ∫ s in t₀..t, derivWithin u (Icc t₀ T) s = u t - u t₀ := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (hu.continuousOn.mono (Icc_subset_Icc_right ht.2)) (fun s hs ↦ ?_) hint1
    have hs' : s ∈ Ioo t₀ T := ⟨hs.1, hs.2.trans_le ht.2⟩
    have hdiff : DifferentiableAt ℝ u s :=
      (hu.differentiableOn (by norm_num) s (Ioo_subset_Icc_self hs')).differentiableAt
        (Icc_mem_nhds hs'.1 hs'.2)
    rw [derivWithin_eq_deriv_on_Ioo hs']
    exact hdiff.hasDerivAt
  rw [hftc]

/-- Exact equivalence between the Caputo initial-value problem and the Volterra integral equation
for $\alpha \in (1, 2)$ (`New_Arxiv_Version.tex:901-924`): for $u \in C^2([t_0, T])$ and
$v \in C([t_0, T])$, ${}^C D^\alpha u = v$ on $(t_0, T)$ with $u(t_0) = u_0$ and
$u'(t_0) = u_1$ if and only if
$u(t) = u_0 + u_1 (t - t_0) + ({}_{t_0} J^\alpha v)(t)$ for all $t \in [t_0, T]$. -/
theorem caputoDerivOrder_two_iff_riemannLiouvilleIntegral {α t₀ T u₀ u₁ : ℝ} {u v : ℝ → ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (ht₀T : t₀ < T)
    (hu : ContDiffOn ℝ 2 u (Icc t₀ T)) (hv : ContinuousOn v (Icc t₀ T)) :
    ((∀ t ∈ Ioo t₀ T, caputoDerivOrder 2 α t₀ u t = v t) ∧
      u t₀ = u₀ ∧ derivWithin u (Icc t₀ T) t₀ = u₁) ↔
    (∀ t ∈ Icc t₀ T, u t = u₀ + u₁ * (t - t₀) + riemannLiouvilleIntegral α t₀ v t) := by
  have hud : UniqueDiffOn ℝ (Icc t₀ T) := uniqueDiffOn_Icc ht₀T
  have hu' : ContDiffOn ℝ 1 (derivWithin u (Icc t₀ T)) (Icc t₀ T) :=
    hu.derivWithin hud (by norm_num)
  constructor
  · rintro ⟨hcap, hu0, hu1⟩ t ht
    have hcongr : riemannLiouvilleIntegral α t₀ v t =
        riemannLiouvilleIntegral α t₀ (caputoDerivOrder 2 α t₀ u) t :=
      riemannLiouvilleIntegral_congr fun s hs ↦ (hcap s ⟨hs.1, hs.2.trans_le ht.2⟩).symm
    have hinv := riemannLiouvilleIntegral_caputoDerivOrder_two hα1 hα2 ht₀T hu ht
    rw [hcongr, hinv, hu0, hu1]
    ring
  · intro heq
    have hu0 : u t₀ = u₀ := by
      have h0 := heq t₀ (left_mem_Icc.mpr ht₀T.le)
      simpa [riemannLiouvilleIntegral_same] using h0
    let w : ℝ → ℝ := riemannLiouvilleIntegral (α - 1) t₀ v
    have hw_cont : ContinuousOn w (Icc t₀ T) :=
      continuousOn_riemannLiouvilleIntegral (by linarith) ht₀T.le hv
    have hIα_eq : ∀ t ∈ Icc t₀ T, riemannLiouvilleIntegral α t₀ v t = ∫ s in t₀..t, w s := by
      intro t ht
      have hord : (1 : ℝ) + (α - 1) = α := by ring
      have hsemi : riemannLiouvilleIntegral 1 t₀ w t = riemannLiouvilleIntegral α t₀ v t := by
        simpa only [hord] using
          riemannLiouvilleIntegral_riemannLiouvilleIntegral
            (α := 1) (β := α - 1) zero_lt_one (by linarith) hv ht
      rw [← hsemi, riemannLiouvilleIntegral_one, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le ht.1]
    have hderiv_Ioo : ∀ t ∈ Ioo t₀ T, derivWithin u (Icc t₀ T) t = u₁ + w t := by
      intro t ht
      have hmem : Icc t₀ T ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
      have hw_int : IntervalIntegrable w volume t₀ t :=
        (hw_cont.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le
      have hw_meas : StronglyMeasurableAtFilter w (𝓝 t) volume :=
        (hw_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht
      have hhas_int : HasDerivAt (fun x ↦ ∫ s in t₀..x, w s) (w t) t :=
        intervalIntegral.integral_hasDerivAt_right hw_int hw_meas (hw_cont.continuousAt hmem)
      have hhas_aff : HasDerivAt (fun x ↦ u₀ + u₁ * (x - t₀)) u₁ t := by
        simpa using ((hasDerivAt_id t).sub_const t₀).const_mul u₁ |>.const_add u₀
      have hhas_sum : HasDerivAt (fun x ↦ u₀ + u₁ * (x - t₀) + ∫ s in t₀..x, w s) (u₁ + w t) t :=
        hhas_aff.add hhas_int
      have hev : u =ᶠ[𝓝 t] fun x ↦ u₀ + u₁ * (x - t₀) + ∫ s in t₀..x, w s := by
        filter_upwards [hmem] with x hx
        rw [heq x hx, hIα_eq x hx]
      rw [derivWithin_eq_deriv_on_Ioo ht]
      exact (hhas_sum.congr_of_eventuallyEq hev).deriv
    have hderiv_Icc : ∀ t ∈ Icc t₀ T, derivWithin u (Icc t₀ T) t = u₁ + w t := by
      have hclosure : Icc t₀ T ⊆ closure (Ioo t₀ T) := by
        rw [closure_Ioo ht₀T.ne]
      exact EqOn.of_subset_closure hderiv_Ioo hu'.continuousOn (continuousOn_const.add hw_cont)
        Ioo_subset_Icc_self hclosure
    have hu1 : derivWithin u (Icc t₀ T) t₀ = u₁ := by
      have h0 := hderiv_Icc t₀ (left_mem_Icc.mpr ht₀T.le)
      simpa [w, riemannLiouvilleIntegral_same] using h0
    refine ⟨fun t ht ↦ ?_, hu0, hu1⟩
    have hrl_eq : ∀ s ∈ Icc t₀ T,
        riemannLiouvilleIntegral (α - 1) t₀ (caputoDerivOrder 2 α t₀ u) s =
          riemannLiouvilleIntegral (α - 1) t₀ v s := by
      intro s hs
      rw [riemannLiouvilleIntegral_sub_one_caputoDerivOrder_two hα1 hα2 ht₀T hu hs,
        hderiv_Icc s hs, hu1, add_sub_cancel_left]
    have hcont_cap : ContinuousOn (caputoDerivOrder 2 α t₀ u) (Icc t₀ T) :=
      continuousOn_caputoDerivOrder_two hα2 ht₀T hu
    have hderiv_eq :
        riemannLiouvilleDeriv (α - 1) t₀
          (riemannLiouvilleIntegral (α - 1) t₀ (caputoDerivOrder 2 α t₀ u)) t =
        riemannLiouvilleDeriv (α - 1) t₀
          (riemannLiouvilleIntegral (α - 1) t₀ v) t := by
      rw [riemannLiouvilleDeriv_def, riemannLiouvilleDeriv_def]
      refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
      exact riemannLiouvilleIntegral_congr fun r hr ↦ hrl_eq r ⟨hr.1.le, hr.2.le.trans hs.2⟩
    rw [riemannLiouvilleDeriv_riemannLiouvilleIntegral (by linarith) (by linarith) hcont_cap ht,
      riemannLiouvilleDeriv_riemannLiouvilleIntegral (by linarith) (by linarith) hv ht] at hderiv_eq
    exact hderiv_eq

/-- Equivalence between the Caputo fractional differential inclusion `\eqref{CPEQN}` and the
Volterra integral inclusion `\eqref{INGEQN}` (`New_Arxiv_Version.tex:901-924`) for
$u \in C^2([t_0, T])$ and continuous selections $v \in C([t_0, T])$. -/
theorem caputo_diff_inclusion_iff_integral_inclusion {α t₀ T u₀ u₁ : ℝ} {u : ℝ → ℝ}
    {F : ℝ → ℝ → Set ℝ} (hα1 : 1 < α) (hα2 : α < 2) (ht₀T : t₀ < T)
    (hu : ContDiffOn ℝ 2 u (Icc t₀ T)) :
    ((∀ t ∈ Ioo t₀ T, caputoDerivOrder 2 α t₀ u t ∈ F t (u t)) ∧
      u t₀ = u₀ ∧ derivWithin u (Icc t₀ T) t₀ = u₁) ↔
    (∃ v : ℝ → ℝ, ContinuousOn v (Icc t₀ T) ∧
      (∀ s ∈ Ioo t₀ T, v s ∈ F s (u s)) ∧
      ∀ t ∈ Icc t₀ T, u t = u₀ + u₁ * (t - t₀) + riemannLiouvilleIntegral α t₀ v t) := by
  constructor
  · rintro ⟨hmem, hu0, hu1⟩
    have hcont : ContinuousOn (caputoDerivOrder 2 α t₀ u) (Icc t₀ T) :=
      continuousOn_caputoDerivOrder_two hα2 ht₀T hu
    refine ⟨caputoDerivOrder 2 α t₀ u, hcont, hmem, ?_⟩
    exact (caputoDerivOrder_two_iff_riemannLiouvilleIntegral hα1 hα2 ht₀T hu hcont).mp
      ⟨fun _ _ ↦ rfl, hu0, hu1⟩
  · rintro ⟨v, hv_cont, hv_mem, heq⟩
    obtain ⟨hcap, hu0, hu1⟩ :=
      (caputoDerivOrder_two_iff_riemannLiouvilleIntegral hα1 hα2 ht₀T hu hv_cont).mpr heq
    exact ⟨fun t ht ↦ hcap t ht ▸ hv_mem t ht, hu0, hu1⟩

private lemma boundedVariationOn_affine_add {a b u₀ u₁ : ℝ} {g : ℝ → ℝ}
    (hg : BoundedVariationOn g (Icc a b)) :
    BoundedVariationOn (fun t ↦ u₀ + u₁ * (t - a) + g t) (Icc a b) := by
  by_cases hab : a ≤ b
  · rw [BoundedVariationOn] at hg ⊢
    refine ne_top_of_le_ne_top
      (b := ENNReal.ofReal (|u₁| * (b - a)) + eVariationOn g (Icc a b))
      (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hg⟩) ?_
    rw [eVariationOn]
    refine iSup_le fun ⟨n, s, hs_mono, hs_mem⟩ ↦ ?_
    have hterm : ∀ i ∈ Finset.range n,
        edist (u₀ + u₁ * (s (i + 1) - a) + g (s (i + 1))) (u₀ + u₁ * (s i - a) + g (s i)) ≤
          ENNReal.ofReal (|u₁| * s (i + 1) - |u₁| * s i) + edist (g (s (i + 1))) (g (s i)) := by
      intro i _
      have hle : s i ≤ s (i + 1) := hs_mono (Nat.le_succ i)
      rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq,
        ← ENNReal.ofReal_add (by nlinarith [abs_nonneg u₁]) (abs_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hrew : (u₀ + u₁ * (s (i + 1) - a) + g (s (i + 1))) -
          (u₀ + u₁ * (s i - a) + g (s i)) =
          u₁ * (s (i + 1) - s i) + (g (s (i + 1)) - g (s i)) := by ring
      rw [hrew]
      calc |u₁ * (s (i + 1) - s i) + (g (s (i + 1)) - g (s i))|
          ≤ |u₁ * (s (i + 1) - s i)| + |g (s (i + 1)) - g (s i)| := abs_add_le _ _
        _ = |u₁| * (s (i + 1) - s i) + |g (s (i + 1)) - g (s i)| := by
            rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hle)]
        _ = |u₁| * s (i + 1) - |u₁| * s i + |g (s (i + 1)) - g (s i)| := by ring
    calc ∑ i ∈ Finset.range n,
          edist (u₀ + u₁ * (s (i + 1) - a) + g (s (i + 1))) (u₀ + u₁ * (s i - a) + g (s i))
        ≤ ∑ i ∈ Finset.range n,
            (ENNReal.ofReal (|u₁| * s (i + 1) - |u₁| * s i) + edist (g (s (i + 1))) (g (s i))) :=
          Finset.sum_le_sum hterm
      _ = (∑ i ∈ Finset.range n, ENNReal.ofReal (|u₁| * s (i + 1) - |u₁| * s i)) +
            ∑ i ∈ Finset.range n, edist (g (s (i + 1))) (g (s i)) := Finset.sum_add_distrib
      _ ≤ ENNReal.ofReal (|u₁| * (b - a)) + eVariationOn g (Icc a b) := by
          refine add_le_add ?_ (eVariationOn.sum_le hs_mono hs_mem)
          rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by
            have hle := hs_mono (Nat.le_succ i); nlinarith [abs_nonneg u₁],
            Finset.sum_range_sub (fun i ↦ |u₁| * s i) n]
          refine ENNReal.ofReal_le_ofReal ?_
          have h0 : a ≤ s 0 := (hs_mem 0).1
          have hn : s n ≤ b := (hs_mem n).2
          nlinarith [abs_nonneg u₁]
  · rw [BoundedVariationOn, eVariationOn_Icc_eq_zero_of_not_le hab]
    exact ENNReal.zero_ne_top

/-- Application (`New_Arxiv_Version.tex:926-929`), continuous bounded-variation selection: for
$\alpha > 1$, when $s \mapsto F(s, u(s))$ satisfies the hypotheses of Theorem 3.7(a) on
$[t_0, T]$, the integral inclusion operator
$t \mapsto u_0 + u_1 (t - t_0) + {}_{t_0}\mathfrak{J}^\alpha F(\cdot, u(\cdot))(t)$
admits a continuous selection of bounded variation on $[t_0, T]$. -/
theorem application_integral_operator_regular_selection {α t₀ T u₀ u₁ : ℝ} {u : ℝ → ℝ}
    {F : ℝ → ℝ → Set ℝ}
    (hα1 : 1 < α)
    (hne : ∀ s ∈ Icc t₀ T, (F s (u s)).Nonempty)
    (hcomp : ∀ s ∈ Icc t₀ T, IsCompact (F s (u s)))
    (hconv : ∀ s ∈ Icc t₀ T, Convex ℝ (F s (u s)))
    (hB : IsBorelSetValuedOn (fun s ↦ F s (u s)) t₀ T)
    (hIB : IsIntegrablyBoundedOn (fun s ↦ F s (u s)) t₀ T)
    (hBV : IsHausdorffBoundedVariationOn (fun s ↦ F s (u s)) t₀ T) :
    ∃ w : ℝ → ℝ,
      IsSelectionOn
        (fun t ↦ (fun y ↦ u₀ + u₁ * (t - t₀) + y) ''
          setValuedRLIntegral α t₀ T (fun s ↦ F s (u s)) t)
        w t₀ T ∧
      ContinuousOn w (Icc t₀ T) ∧
      BoundedVariationOn w (Icc t₀ T) := by
  obtain ⟨g, hg_sel, hg_cont, hg_bv, -⟩ :=
    theorem_maintheorem_bv hα1 hne hcomp hconv hB hIB hBV
  refine ⟨fun t ↦ u₀ + u₁ * (t - t₀) + g t, ?_, ?_, boundedVariationOn_affine_add hg_bv⟩
  · exact isSelectionOn_iff.mpr fun t ht ↦ ⟨g t, isSelectionOn_iff.mp hg_sel t ht, rfl⟩
  · exact ((continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))
      ).continuousOn).add hg_cont

/-- Application (`New_Arxiv_Version.tex:926-929`), Lipschitz selection: for $\alpha > 1$, when
$s \mapsto F(s, u(s))$ satisfies the hypotheses of Theorem 3.7(b) on $[t_0, T]$, the integral
inclusion operator
$t \mapsto u_0 + u_1 (t - t_0) + {}_{t_0}\mathfrak{J}^\alpha F(\cdot, u(\cdot))(t)$
admits a Lipschitz selection on $[t_0, T]$. -/
theorem application_integral_operator_lipschitz_selection {α t₀ T u₀ u₁ : ℝ} {u : ℝ → ℝ}
    {F : ℝ → ℝ → Set ℝ}
    (hα1 : 1 < α)
    (hne : ∀ s ∈ Icc t₀ T, (F s (u s)).Nonempty)
    (hcomp : ∀ s ∈ Icc t₀ T, IsCompact (F s (u s)))
    (hB : IsBorelSetValuedOn (fun s ↦ F s (u s)) t₀ T)
    (hIB : IsIntegrablyBoundedOn (fun s ↦ F s (u s)) t₀ T)
    (hLip : IsHausdorffLipschitzOn (fun s ↦ F s (u s)) t₀ T) :
    ∃ L : ℝ, 0 ≤ L ∧
      ∃ w : ℝ → ℝ,
        IsSelectionOn
          (fun t ↦ (fun y ↦ u₀ + u₁ * (t - t₀) + y) ''
            setValuedRLIntegral α t₀ T (fun s ↦ F s (u s)) t)
          w t₀ T ∧
        ∀ s ∈ Icc t₀ T, ∀ t ∈ Icc t₀ T, |w s - w t| ≤ L * |s - t| := by
  obtain ⟨g, hg_sel, ⟨L, hL_nn, hg_lip⟩, -⟩ :=
    theorem_maintheorem_lipschitz hα1 hne hcomp hB hIB hLip
  refine ⟨|u₁| + L, add_nonneg (abs_nonneg _) hL_nn,
    fun t ↦ u₀ + u₁ * (t - t₀) + g t, ?_, fun s hs t ht ↦ ?_⟩
  · exact isSelectionOn_iff.mpr fun t ht ↦ ⟨g t, isSelectionOn_iff.mp hg_sel t ht, rfl⟩
  · have hrew : (u₀ + u₁ * (s - t₀) + g s) - (u₀ + u₁ * (t - t₀) + g t) =
        u₁ * (s - t) + (g s - g t) := by ring
    rw [hrew]
    calc |u₁ * (s - t) + (g s - g t)|
        ≤ |u₁ * (s - t)| + |g s - g t| := abs_add_le _ _
      _ = |u₁| * |s - t| + |g s - g t| := by rw [abs_mul]
      _ ≤ |u₁| * |s - t| + L * |s - t| := add_le_add le_rfl (hg_lip s hs t ht)
      _ = (|u₁| + L) * |s - t| := by ring

/-! ### Joint Non-Vacuity Witness -/

/-- Joint non-vacuity witness for Theorems 3.1–3.7 and 3.9: the non-degenerate interval-valued map
$F(t) = [t, t + 1]$ on $[0, 1]$ with $\rho = 3/2 > 1$ simultaneously satisfies all standing
hypotheses (nonempty compact convex values, Borel graph, boundedness, integrable boundedness,
Hausdorff bounded variation, and Hausdorff Lipschitz continuity) and yields concrete continuous
bounded-variation and Lipschitz selections of ${}_0\mathfrak{J}^{3/2} F$ on $[0, 1]$. -/
theorem nonvacuity_main_theorems :
    let F : ℝ → Set ℝ := fun t ↦ Icc t (t + 1)
    let ρ : ℝ := 3 / 2
    1 < ρ ∧
    (∀ t ∈ Icc (0 : ℝ) 1, (F t).Nonempty) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, IsCompact (F t)) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, Convex ℝ (F t)) ∧
    IsBorelSetValuedOn F 0 1 ∧
    IsBoundedSetValuedOn F 0 1 ∧
    IsIntegrablyBoundedOn F 0 1 ∧
    IsHausdorffBoundedVariationOn F 0 1 ∧
    IsHausdorffLipschitzOn F 0 1 ∧
    (∃ g : ℝ → ℝ,
      IsSelectionOn (setValuedRLIntegral ρ 0 1 F) g 0 1 ∧
      ContinuousOn g (Icc 0 1) ∧
      BoundedVariationOn g (Icc 0 1) ∧
      eVariationOn g (Icc 0 1) ≤ setValuedEVariationOn (setValuedRLIntegral ρ 0 1 F) (Icc 0 1)) ∧
    (∃ g : ℝ → ℝ,
      IsSelectionOn (setValuedRLIntegral ρ 0 1 F) g 0 1 ∧
      (∃ L : ℝ, 0 ≤ L ∧
        ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, |g u - g v| ≤ L * |u - v|) ∧
      ∀ L : ℝ, IsHausdorffLipschitzWithOn L (setValuedRLIntegral ρ 0 1 F) 0 1 →
        ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, |g u - g v| ≤ L * |u - v|) ∧
    (ContinuousOn (extremalLowerSelection ρ 0 1 F) (Icc 0 1) ∧
      ContinuousOn (extremalUpperSelection ρ 0 1 F) (Icc 0 1) ∧
      BoundedVariationOn (extremalLowerSelection ρ 0 1 F) (Icc 0 1) ∧
      BoundedVariationOn (extremalUpperSelection ρ 0 1 F) (Icc 0 1)) := by
  intro F ρ
  have hρ : 1 < ρ := by norm_num [ρ]
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, (F t).Nonempty := fun t _ ↦ nonempty_Icc.mpr (by linarith)
  have hcomp : ∀ t ∈ Icc (0 : ℝ) 1, IsCompact (F t) := fun _ _ ↦ isCompact_Icc
  have hconv : ∀ t ∈ Icc (0 : ℝ) 1, Convex ℝ (F t) := fun _ _ ↦ convex_Icc _ _
  have hB : IsBorelSetValuedOn F 0 1 := by
    rw [isBorelSetValuedOn_iff, setValuedGraphOn_def]
    have hclosed : IsClosed {p : ℝ × ℝ | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ Icc p.1 (p.1 + 1)} := by
      have heq : {p : ℝ × ℝ | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ Icc p.1 (p.1 + 1)} =
          {p : ℝ × ℝ | (0 : ℝ) ≤ p.1} ∩ {p : ℝ × ℝ | p.1 ≤ 1} ∩
            {p : ℝ × ℝ | p.1 ≤ p.2} ∩ {p : ℝ × ℝ | p.2 ≤ p.1 + 1} := by
        ext ⟨x, y⟩
        simp [and_assoc]
      rw [heq]
      exact (((isClosed_le continuous_const continuous_fst).inter
        (isClosed_le continuous_fst continuous_const)).inter
        (isClosed_le continuous_fst continuous_snd)).inter
        (isClosed_le continuous_snd (continuous_fst.add continuous_const))
    exact hclosed.measurableSet
  have hbdd : IsBoundedSetValuedOn F 0 1 := by
    rw [isBoundedSetValuedOn_iff_exists_abs_le hne]
    refine ⟨2, by norm_num, fun t ht x hx ↦ ?_⟩
    rw [abs_of_nonneg (ht.1.trans hx.1)]
    linarith [ht.2, hx.2]
  have hIB : IsIntegrablyBoundedOn F 0 1 := hbdd.isIntegrablyBoundedOn hne
  have hLip1 : IsHausdorffLipschitzWithOn 1 F 0 1 := by
    rw [isHausdorffLipschitzWithOn_iff]
    refine ⟨zero_le_one, fun u _ v _ ↦ ?_⟩
    dsimp only [F]
    rw [PaperLib.Metric.hausdorffDist_Icc_Icc (by linarith) (by linarith)]
    have hsub : (u + 1) - (v + 1) = u - v := by ring
    rw [hsub, max_self, one_mul]
  have hLip : IsHausdorffLipschitzOn F 0 1 := isHausdorffLipschitzOn_iff.mpr ⟨1, hLip1⟩
  have hBV : IsHausdorffBoundedVariationOn F 0 1 := by
    rw [isHausdorffBoundedVariationOn_iff]
    refine ne_top_of_le_ne_top (b := 1) ENNReal.one_ne_top ?_
    rw [setValuedEVariationOn_def]
    refine iSup_le fun ⟨n, s, hs_mono, hs_mem⟩ ↦ ?_
    have hterm : ∀ i ∈ Finset.range n,
        hausdorffEDist (F (s (i + 1))) (F (s i)) ≤ ENNReal.ofReal (s (i + 1) - s i) := by
      intro i _
      have hfin : hausdorffEDist (F (s (i + 1))) (F (s i)) ≠ ⊤ :=
        hausdorffEDist_ne_top_of_nonempty_of_bounded
          (hne _ (hs_mem (i + 1))) (hne _ (hs_mem i))
          (hcomp _ (hs_mem (i + 1))).isBounded (hcomp _ (hs_mem i)).isBounded
      rw [← ENNReal.ofReal_toReal hfin, ← hausdorffDist]
      have hdist := (isHausdorffLipschitzWithOn_iff.mp hLip1).2 _ (hs_mem (i + 1)) _ (hs_mem i)
      rw [one_mul, abs_of_nonneg (sub_nonneg.mpr (hs_mono (Nat.le_succ i)))] at hdist
      exact ENNReal.ofReal_le_ofReal hdist
    calc ∑ i ∈ Finset.range n, hausdorffEDist (F (s (i + 1))) (F (s i))
        ≤ ∑ i ∈ Finset.range n, ENNReal.ofReal (s (i + 1) - s i) := Finset.sum_le_sum hterm
      _ = ENNReal.ofReal (∑ i ∈ Finset.range n, (s (i + 1) - s i)) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ sub_nonneg.mpr (hs_mono (Nat.le_succ i))]
      _ = ENNReal.ofReal (s n - s 0) := by rw [Finset.sum_range_sub s n]
      _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal (by linarith [(hs_mem 0).1, (hs_mem n).2])
      _ = 1 := ENNReal.ofReal_one
  have hExt_cont := extremal_selections_continuous_of_one_le hρ.le hne hcomp hB hIB
  have hExt_bv := extremal_selections_bv hρ hne hcomp hconv hB hIB hBV
  exact ⟨hρ, hne, hcomp, hconv, hB, hbdd, hIB, hBV, hLip,
    theorem_maintheorem_bv hρ hne hcomp hconv hB hIB hBV,
    theorem_maintheorem_lipschitz hρ hne hcomp hB hIB hLip,
    hExt_cont.2.2.2.1, hExt_cont.2.2.2.2, hExt_bv.2.2.2.1, hExt_bv.2.2.2.2.1⟩

end Papers.arxiv_2512_23584

end
