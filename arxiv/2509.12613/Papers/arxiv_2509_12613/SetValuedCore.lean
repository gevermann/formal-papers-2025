module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhishek Chakraborty, Angelia Nedić,
   "Randomized Feasibility-Update Algorithms for Stochastic Variational Inequality Problems",
   arXiv:2509.12613 (v3), https://arxiv.org/abs/2509.12613v3. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_12613.KorpelevichCore
public import Papers.arxiv_2509_12613.PopovCore

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Set-Valued Variational Inequality Definitions, Dual Gap, and One-Step Bounds

Core definitions, operator bounds, dual and modified dual gap functions, compact-graph attainment,
lower semicontinuity, measurability, Bochner integrability, gap-infeasibility decomposition, and
one-step pathwise descent inequalities for the set-valued extension of the Modified Stochastic
Korpelevich and Popov algorithms.

## Main definitions

- `IsSetValuedVISol`, `IsSetValuedMintySol`: Stampacchia and Minty solutions for set-valued
  variational inequalities (`\eqref{prob_multi_valued_VI}`).
- `IsSetValuedMonotoneOn`, `IsSetValuedGrowthOn`: set-valued monotonicity and controlled growth.
- `boundedSetValuedOpConst`: uniform norm bound `B_mv = L * √D + M + ‖fref‖`.
- `dualGapMV`, `modDualGapMV`: set-valued dual gap `G_mv` and modified dual gap `Ĝ_mv`.

## Main results

- `IsSetValuedVISol.isSetValuedMintySol`, `IsSetValuedMonotoneOn.selection_monotone`,
  `IsSetValuedGrowthOn.selection_growth`, `norm_le_boundedSetValuedOpConst`: basic structural and
  uniform norm bounds for set-valued operators and their selections.
- `dualGapMV_eq_zero_iff_minty`, `exists_eq_dualGapMV_of_isCompact_graph`: Minty characterization
  and supremum attainment under compact graph.
- `lowerSemicontinuous_dualGapMV`, `measurable_dualGapMV`, `measurable_modDualGapMV`,
  `abs_dualGapMV_le_mul_sqrt_diam`, `modDualGapMV_le_mul_sqrt_diam`, `integrable_dualGapMV`,
  `integrable_modDualGapMV`: regularity, boundedness, and integrability of `G_mv` and `Ĝ_mv`.
- `modDualGapMV_le_dualGapMV_add_mul_norm`, `integral_modDualGapMV_le_add_mul_norm`: pathwise and
  expected gap-infeasibility decompositions.
- `lem_Kor2_mv`, `lem_Popov2_diff_mv`: set-valued one-step pathwise inequalities for Algorithms 1
  and 3 relative to a selection `sel`.

## Source correspondence

Read against `main.tex` (`arXiv:2509.12613v3`), Section 7
(`\label{sec:multi_valued_F}`, lines 1405–1473).
-/

public section

open Set BigOperators Filter Topology MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

namespace Papers.arxiv_2509_12613

noncomputable section

section SetValuedDefinitions

variable {H : Type*} [NormedAddCommGroup H]

/-- Set-valued growth condition on `Y`: `‖fx - fy‖ ≤ L * ‖x - y‖ + M` for all `x, y ∈ Y`,
`fx ∈ F x`, and `fy ∈ F y`. -/
def IsSetValuedGrowthOn (Y : Set H) (L M : ℝ) (F : H → Set H) : Prop :=
  ∀ x ∈ Y, ∀ y ∈ Y, ∀ fx ∈ F x, ∀ fy ∈ F y, ‖fx - fy‖ ≤ L * ‖x - y‖ + M

/-- Characterization of `IsSetValuedGrowthOn`. -/
theorem isSetValuedGrowthOn_iff {Y : Set H} {L M : ℝ} {F : H → Set H} :
    IsSetValuedGrowthOn Y L M F ↔
      ∀ x ∈ Y, ∀ y ∈ Y, ∀ fx ∈ F x, ∀ fy ∈ F y, ‖fx - fy‖ ≤ L * ‖x - y‖ + M :=
  Iff.rfl

/-- Any selection `sel` of `F` on `Y` inherits the controlled-growth bound from
`IsSetValuedGrowthOn`. -/
theorem IsSetValuedGrowthOn.selection_growth {Y : Set H} {L M : ℝ} {F : H → Set H} {sel : H → H}
    (hgrowth : IsSetValuedGrowthOn Y L M F) (hsel : ∀ x ∈ Y, sel x ∈ F x) :
    ∀ u ∈ Y, ∀ v ∈ Y, ‖sel u - sel v‖ ≤ L * ‖u - v‖ + M :=
  fun u hu v hv ↦ hgrowth u hu v hv (sel u) (hsel u hu) (sel v) (hsel v hv)

/-- Uniform norm bound constant `B_mv = L * √D + M + ‖fref‖` for a set-valued operator on `Y`. -/
def boundedSetValuedOpConst (L M D : ℝ) (fref : H) : ℝ :=
  L * Real.sqrt D + M + ‖fref‖

/-- `boundedSetValuedOpConst` is nonnegative whenever `0 ≤ L` and `0 ≤ M`. -/
theorem boundedSetValuedOpConst_nonneg {L M : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M) (D : ℝ) (fref : H) :
    0 ≤ boundedSetValuedOpConst L M D fref := by
  unfold boundedSetValuedOpConst
  have h1 : 0 ≤ L * Real.sqrt D := mul_nonneg hL (Real.sqrt_nonneg D)
  have h2 : 0 ≤ ‖fref‖ := norm_nonneg _
  linarith

/-- Compatibility of `boundedSetValuedOpConst` with `boundedOpConst` along a selection. -/
theorem boundedSetValuedOpConst_eq_boundedOpConst (sel : H → H) (L M D : ℝ) (xref : H) :
    boundedSetValuedOpConst L M D (sel xref) = boundedOpConst sel L M D xref := by
  rw [boundedOpConst_def]; rfl

/-- Under diameter bound `‖x - y‖ ^ 2 ≤ D` on `Y` and `IsSetValuedGrowthOn Y L M F`, every
`x ∈ Y` and `fx ∈ F x` satisfy `‖fx‖ ≤ boundedSetValuedOpConst L M D fref`. -/
theorem norm_le_boundedSetValuedOpConst {Y : Set H} {F : H → Set H} {L M D : ℝ} {xref fref : H}
    (hL : 0 ≤ L) (hxref : xref ∈ Y) (hfref : fref ∈ F xref)
    (hdiam : ∀ x ∈ Y, ∀ y ∈ Y, ‖x - y‖ ^ 2 ≤ D)
    (hgrowth : IsSetValuedGrowthOn Y L M F) {x fx : H} (hx : x ∈ Y) (hfx : fx ∈ F x) :
    ‖fx‖ ≤ boundedSetValuedOpConst L M D fref := by
  have hnorm_le : ‖x - xref‖ ≤ Real.sqrt D := Real.le_sqrt_of_sq_le (hdiam x hx xref hxref)
  have htri : ‖fx‖ ≤ ‖fx - fref‖ + ‖fref‖ := by
    simpa [sub_add_cancel] using norm_add_le (fx - fref) fref
  have hgr := hgrowth x hx xref hxref fx hfx fref hfref
  have hmul : L * ‖x - xref‖ ≤ L * Real.sqrt D := mul_le_mul_of_nonneg_left hnorm_le hL
  unfold boundedSetValuedOpConst
  linarith

/-- Under diameter bound `‖x - y‖ ^ 2 ≤ D` on `Y` and `IsSetValuedGrowthOn Y L M F`, every
difference `fx - fy` for `x, y ∈ Y`, `fx ∈ F x`, `fy ∈ F y` satisfies
`‖fx - fy‖ ≤ boundedSetValuedOpConst L M D fref`. -/
theorem norm_sub_le_boundedSetValuedOpConst {Y : Set H} {F : H → Set H} {L M D : ℝ} (fref : H)
    (hL : 0 ≤ L) (hdiam : ∀ x ∈ Y, ∀ y ∈ Y, ‖x - y‖ ^ 2 ≤ D)
    (hgrowth : IsSetValuedGrowthOn Y L M F) {x y fx fy : H}
    (hx : x ∈ Y) (hy : y ∈ Y) (hfx : fx ∈ F x) (hfy : fy ∈ F y) :
    ‖fx - fy‖ ≤ boundedSetValuedOpConst L M D fref := by
  have hgr := hgrowth x hx y hy fx hfx fy hfy
  have hdm := norm_sub_le_sqrt_diam hdiam hx hy
  have hmul := mul_le_mul_of_nonneg_left hdm hL
  have hfn := norm_nonneg fref
  unfold boundedSetValuedOpConst
  linarith

variable [InnerProductSpace ℝ H]

/-- Stampacchia solution of the set-valued variational inequality `\eqref{prob_multi_valued_VI}`:
`x ∈ S` and there exists `f ∈ F x` such that `0 ≤ ⟪f, y - x⟫_ℝ` for all `y ∈ S`. -/
def IsSetValuedVISol (S : Set H) (F : H → Set H) (x : H) : Prop :=
  x ∈ S ∧ ∃ f ∈ F x, ∀ y ∈ S, 0 ≤ ⟪f, y - x⟫_ℝ

/-- Characterization of `IsSetValuedVISol`. -/
theorem isSetValuedVISol_iff {S : Set H} {F : H → Set H} {x : H} :
    IsSetValuedVISol S F x ↔ x ∈ S ∧ ∃ f ∈ F x, ∀ y ∈ S, 0 ≤ ⟪f, y - x⟫_ℝ :=
  Iff.rfl

/-- Minty solution of the set-valued variational inequality: `x ∈ S` and `0 ≤ ⟪fy, y - x⟫_ℝ` for
all `y ∈ S` and `fy ∈ F y`. -/
def IsSetValuedMintySol (S : Set H) (F : H → Set H) (x : H) : Prop :=
  x ∈ S ∧ ∀ y ∈ S, ∀ fy ∈ F y, 0 ≤ ⟪fy, y - x⟫_ℝ

/-- Characterization of `IsSetValuedMintySol`. -/
theorem isSetValuedMintySol_iff {S : Set H} {F : H → Set H} {x : H} :
    IsSetValuedMintySol S F x ↔ x ∈ S ∧ ∀ y ∈ S, ∀ fy ∈ F y, 0 ≤ ⟪fy, y - x⟫_ℝ :=
  Iff.rfl

/-- Set-valued monotonicity on `Y`: `0 ≤ ⟪fx - fy, x - y⟫_ℝ` for all `x, y ∈ Y`, `fx ∈ F x`, and
`fy ∈ F y`. -/
def IsSetValuedMonotoneOn (Y : Set H) (F : H → Set H) : Prop :=
  ∀ x ∈ Y, ∀ y ∈ Y, ∀ fx ∈ F x, ∀ fy ∈ F y, 0 ≤ ⟪fx - fy, x - y⟫_ℝ

/-- Characterization of `IsSetValuedMonotoneOn`. -/
theorem isSetValuedMonotoneOn_iff {Y : Set H} {F : H → Set H} :
    IsSetValuedMonotoneOn Y F ↔
      ∀ x ∈ Y, ∀ y ∈ Y, ∀ fx ∈ F x, ∀ fy ∈ F y, 0 ≤ ⟪fx - fy, x - y⟫_ℝ :=
  Iff.rfl

/-- Every Stampacchia solution of a monotone set-valued VI is a Minty solution. -/
theorem IsSetValuedVISol.isSetValuedMintySol {S : Set H} {F : H → Set H} {x : H}
    (hsol : IsSetValuedVISol S F x) (hmono : IsSetValuedMonotoneOn S F) :
    IsSetValuedMintySol S F x := by
  rcases hsol with ⟨hx, fx, hfx, hvi⟩
  refine ⟨hx, fun y hy fy hfy ↦ ?_⟩
  have hmon := hmono y hy x hx fy hfy fx hfx
  rw [inner_sub_left] at hmon
  linarith [hvi y hy]

/-- Any selection `sel` of a monotone set-valued mapping `F` on `Y` is a monotone operator on
`Y`. -/
theorem IsSetValuedMonotoneOn.selection_monotone {Y : Set H} {F : H → Set H} {sel : H → H}
    (hmono : IsSetValuedMonotoneOn Y F) (hsel : ∀ x ∈ Y, sel x ∈ F x) :
    GameTheory.IsMonotoneOperatorOn Y sel :=
  GameTheory.isMonotoneOperatorOn_iff.mpr fun x hx y hy ↦
    hmono x hx y hy (sel x) (hsel x hx) (sel y) (hsel y hy)

end SetValuedDefinitions

section SetValuedDualGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Set-valued dual gap function `G_mv(y) = sup_{x ∈ S} sup_{fx ∈ F(x)} ⟨fx, y - x⟩`. -/
def dualGapMV (S : Set H) (F : H → Set H) (y : H) : ℝ :=
  sSup {r : ℝ | ∃ x ∈ S, ∃ fx ∈ F x, r = ⟪fx, y - x⟫_ℝ}

/-- Modified set-valued dual gap function `Ĝ_mv(y) = |G_mv(y)|`. -/
def modDualGapMV (S : Set H) (F : H → Set H) (y : H) : ℝ :=
  |dualGapMV S F y|

/-- Nonnegativity of `modDualGapMV`. -/
theorem modDualGapMV_nonneg (S : Set H) (F : H → Set H) (y : H) :
    0 ≤ modDualGapMV S F y :=
  abs_nonneg _

/-- Uniform norm bounds on `F` over `S` and on `S` ensure `BddAbove` for `dualGapMV S F y`. -/
theorem dualGapMV_bddAbove_of_bounded {S : Set H} {F : H → Set H} {B R : ℝ}
    (hF : ∀ x ∈ S, ∀ fx ∈ F x, ‖fx‖ ≤ B) (hS : ∀ x ∈ S, ‖x‖ ≤ R) (y : H) :
    BddAbove {r : ℝ | ∃ x ∈ S, ∃ fx ∈ F x, r = ⟪fx, y - x⟫_ℝ} := by
  refine ⟨max B 0 * (‖y‖ + max R 0), ?_⟩
  rintro r ⟨x, hx, fx, hfx, rfl⟩
  calc ⟪fx, y - x⟫_ℝ
      ≤ ‖fx‖ * ‖y - x‖ := real_inner_le_norm _ _
    _ ≤ max B 0 * (‖y‖ + max R 0) := by
        refine mul_le_mul ((hF x hx fx hfx).trans (le_max_left _ _)) ?_ (norm_nonneg _)
          (le_max_right _ _)
        calc ‖y - x‖ ≤ ‖y‖ + ‖x‖ := norm_sub_le _ _
          _ ≤ ‖y‖ + max R 0 := add_le_add le_rfl ((hS x hx).trans (le_max_left _ _))

/-- Pointwise lower bound `⟪fx, y - x⟫_ℝ ≤ dualGapMV S F y` for `x ∈ S` and `fx ∈ F x`. -/
theorem le_dualGapMV_of_mem {S : Set H} {F : H → Set H} {y : H}
    (hbdd : BddAbove {r : ℝ | ∃ x ∈ S, ∃ fx ∈ F x, r = ⟪fx, y - x⟫_ℝ})
    {x fx : H} (hx : x ∈ S) (hfx : fx ∈ F x) :
    ⟪fx, y - x⟫_ℝ ≤ dualGapMV S F y :=
  le_csSup hbdd ⟨x, hx, fx, hfx, rfl⟩

/-- Upper bound `dualGapMV S F y ≤ c` from a uniform bound over `x ∈ S` and `fx ∈ F x`. -/
theorem dualGapMV_le_of_forall {S : Set H} {F : H → Set H}
    (hGne : ∃ x ∈ S, (F x).Nonempty) {y : H} {c : ℝ}
    (hle : ∀ x ∈ S, ∀ fx ∈ F x, ⟪fx, y - x⟫_ℝ ≤ c) :
    dualGapMV S F y ≤ c := by
  obtain ⟨x₀, hx₀, fx₀, hfx₀⟩ := hGne
  exact csSup_le ⟨⟪fx₀, y - x₀⟫_ℝ, x₀, hx₀, fx₀, hfx₀, rfl⟩
    fun _ ⟨x, hx, fx, hfx, hr⟩ ↦ hr ▸ hle x hx fx hfx

/-- For `y ∈ S` with nonempty `F y` and bounded gap set, `0 ≤ dualGapMV S F y`. -/
theorem dualGapMV_nonneg_of_mem {S : Set H} {F : H → Set H} {y : H}
    (hy : y ∈ S) (hFy : (F y).Nonempty)
    (hbdd : BddAbove {r : ℝ | ∃ x ∈ S, ∃ fx ∈ F x, r = ⟪fx, y - x⟫_ℝ}) :
    0 ≤ dualGapMV S F y := by
  obtain ⟨fy, hfy⟩ := hFy
  simpa using le_dualGapMV_of_mem hbdd hy hfy

/-- For `y ∈ S` with nonempty `F y` and bounded gap set, `modDualGapMV S F y = dualGapMV S F y`. -/
theorem modDualGapMV_eq_dualGapMV_of_mem {S : Set H} {F : H → Set H} {y : H}
    (hy : y ∈ S) (hFy : (F y).Nonempty)
    (hbdd : BddAbove {r : ℝ | ∃ x ∈ S, ∃ fx ∈ F x, r = ⟪fx, y - x⟫_ℝ}) :
    modDualGapMV S F y = dualGapMV S F y :=
  abs_of_nonneg (dualGapMV_nonneg_of_mem hy hFy hbdd)

/-- For `y ∈ S` with nonempty `F y` and bounded gap set, `dualGapMV S F y = 0` iff `y` is a
set-valued Minty solution. -/
theorem dualGapMV_eq_zero_iff_minty {S : Set H} {F : H → Set H} {y : H}
    (hy : y ∈ S) (hFy : (F y).Nonempty)
    (hbdd : BddAbove {r : ℝ | ∃ x ∈ S, ∃ fx ∈ F x, r = ⟪fx, y - x⟫_ℝ}) :
    dualGapMV S F y = 0 ↔ IsSetValuedMintySol S F y := by
  constructor
  · intro h0
    refine ⟨hy, fun x hx fx hfx ↦ ?_⟩
    have hle := le_dualGapMV_of_mem hbdd hx hfx
    rw [h0] at hle
    have hneg : x - y = -(y - x) := by abel
    rw [hneg, inner_neg_right]
    linarith
  · intro hminty
    apply le_antisymm
    · refine dualGapMV_le_of_forall ⟨y, hy, hFy⟩ fun x hx fx hfx ↦ ?_
      have hmx := hminty.2 x hx fx hfx
      have hneg : y - x = -(x - y) := by abel
      rw [hneg, inner_neg_right]
      linarith
    · exact dualGapMV_nonneg_of_mem hy hFy hbdd

/-- Attainment of `dualGapMV` when the restricted graph `{(x, f) ∈ S × H | f ∈ F x}` is compact
and nonempty (Section 7, line 1447). -/
theorem exists_eq_dualGapMV_of_isCompact_graph {S : Set H} {F : H → Set H}
    (hcomp : IsCompact {p : H × H | p.1 ∈ S ∧ p.2 ∈ F p.1})
    (hne : {p : H × H | p.1 ∈ S ∧ p.2 ∈ F p.1}.Nonempty) (y : H) :
    ∃ x ∈ S, ∃ fx ∈ F x, ⟪fx, y - x⟫_ℝ = dualGapMV S F y := by
  let gph : Set (H × H) := {p : H × H | p.1 ∈ S ∧ p.2 ∈ F p.1}
  have hcont : Continuous (fun p : H × H ↦ ⟪p.2, y - p.1⟫_ℝ) :=
    continuous_snd.inner (continuous_const.sub continuous_fst)
  obtain ⟨⟨x₀, fx₀⟩, ⟨hx₀, hfx₀⟩, hmax⟩ := hcomp.exists_isMaxOn hne hcont.continuousOn
  have hle_all : ∀ x ∈ S, ∀ fx ∈ F x, ⟪fx, y - x⟫_ℝ ≤ ⟪fx₀, y - x₀⟫_ℝ :=
    fun x hx fx hfx ↦ hmax (show (x, fx) ∈ gph from ⟨hx, hfx⟩)
  have hbdd : BddAbove {r : ℝ | ∃ x ∈ S, ∃ fx ∈ F x, r = ⟪fx, y - x⟫_ℝ} :=
    ⟨⟪fx₀, y - x₀⟫_ℝ, fun _ ⟨x, hx, fx, hfx, hr⟩ ↦ hr ▸ hle_all x hx fx hfx⟩
  refine ⟨x₀, hx₀, fx₀, hfx₀, le_antisymm (le_dualGapMV_of_mem hbdd hx₀ hfx₀)
    (dualGapMV_le_of_forall ⟨x₀, hx₀, fx₀, hfx₀⟩ hle_all)⟩

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] in
private lemma range_graph_eq_set {S : Set H} {F : H → Set H} (f : H × H → ℝ) :
    Set.range (fun p : ↥{p : H × H | p.1 ∈ S ∧ p.2 ∈ F p.1} ↦ f p.1) =
      {r : ℝ | ∃ x ∈ S, ∃ fx ∈ F x, r = f (x, fx)} := by
  ext r
  constructor
  · rintro ⟨⟨⟨x, fx⟩, hx, hfx⟩, rfl⟩
    exact ⟨x, hx, fx, hfx, rfl⟩
  · rintro ⟨x, hx, fx, hfx, rfl⟩
    exact ⟨⟨(x, fx), hx, hfx⟩, rfl⟩

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] in
private lemma sSup_graph_eq_iSup {S : Set H} {F : H → Set H} (f : H × H → ℝ) :
    sSup {r : ℝ | ∃ x ∈ S, ∃ fx ∈ F x, r = f (x, fx)} =
      ⨆ p : ↥{p : H × H | p.1 ∈ S ∧ p.2 ∈ F p.1}, f p.1 := by
  rw [iSup, range_graph_eq_set]

/-- Lower semicontinuity of `dualGapMV S F` when `F` and `S` are norm-bounded. -/
theorem lowerSemicontinuous_dualGapMV {S : Set H} {F : H → Set H} {B R : ℝ}
    (hF : ∀ x ∈ S, ∀ fx ∈ F x, ‖fx‖ ≤ B) (hS : ∀ x ∈ S, ‖x‖ ≤ R) :
    LowerSemicontinuous (dualGapMV S F) := by
  have heq : dualGapMV S F =
      fun y ↦ ⨆ p : ↥{p : H × H | p.1 ∈ S ∧ p.2 ∈ F p.1}, ⟪p.1.2, y - p.1.1⟫_ℝ := by
    ext y
    exact sSup_graph_eq_iSup (fun p : H × H ↦ ⟪p.2, y - p.1⟫_ℝ)
  rw [heq]
  refine lowerSemicontinuous_ciSup (fun y ↦ ?_) (fun p ↦ ?_)
  · rw [range_graph_eq_set (fun p : H × H ↦ ⟪p.2, y - p.1⟫_ℝ)]
    exact dualGapMV_bddAbove_of_bounded hF hS y
  · exact (continuous_const.inner (continuous_id.sub continuous_const)).lowerSemicontinuous

/-- Borel measurability of `dualGapMV S F` when `F` and `S` are bounded. -/
theorem measurable_dualGapMV [MeasurableSpace H] [OpensMeasurableSpace H]
    {S : Set H} {F : H → Set H} {B R : ℝ}
    (hF : ∀ x ∈ S, ∀ fx ∈ F x, ‖fx‖ ≤ B) (hS : ∀ x ∈ S, ‖x‖ ≤ R) :
    Measurable (dualGapMV S F) :=
  (lowerSemicontinuous_dualGapMV hF hS).measurable

/-- Borel measurability of `modDualGapMV S F` when `F` and `S` are bounded. -/
theorem measurable_modDualGapMV [MeasurableSpace H] [OpensMeasurableSpace H]
    {S : Set H} {F : H → Set H} {B R : ℝ}
    (hF : ∀ x ∈ S, ∀ fx ∈ F x, ‖fx‖ ≤ B) (hS : ∀ x ∈ S, ‖x‖ ≤ R) :
    Measurable (modDualGapMV S F) :=
  continuous_abs.measurable.comp (measurable_dualGapMV hF hS)

/-- Uniform bound `|dualGapMV S F y| ≤ B * √D` for `y ∈ Y`. -/
theorem abs_dualGapMV_le_mul_sqrt_diam {S Y : Set H} {F : H → Set H} {B D : ℝ}
    (hGne : ∃ x ∈ S, (F x).Nonempty) (hSY : S ⊆ Y)
    (hdiam : ∀ u ∈ Y, ∀ v ∈ Y, ‖u - v‖ ^ 2 ≤ D)
    (hF : ∀ x ∈ S, ∀ fx ∈ F x, ‖fx‖ ≤ B) {y : H} (hy : y ∈ Y) :
    |dualGapMV S F y| ≤ B * Real.sqrt D := by
  obtain ⟨x₀, hx₀, fx₀, hfx₀⟩ := hGne
  obtain ⟨R, hR⟩ := exists_norm_le_of_diam hdiam
  have hB : 0 ≤ B := (norm_nonneg fx₀).trans (hF x₀ hx₀ fx₀ hfx₀)
  have hbdd := dualGapMV_bddAbove_of_bounded hF (fun x hx ↦ hR x (hSY hx)) y
  rw [abs_le]
  constructor
  · have habs : |⟪fx₀, y - x₀⟫_ℝ| ≤ B * Real.sqrt D :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul (hF x₀ hx₀ fx₀ hfx₀)
        (norm_sub_le_sqrt_diam hdiam hy (hSY hx₀)) (norm_nonneg _) hB)
    exact (by linarith [(abs_le.mp habs).1] : -(B * Real.sqrt D) ≤ ⟪fx₀, y - x₀⟫_ℝ).trans
      (le_dualGapMV_of_mem hbdd hx₀ hfx₀)
  · refine dualGapMV_le_of_forall ⟨x₀, hx₀, fx₀, hfx₀⟩ fun x hx fx hfx ↦ ?_
    exact (real_inner_le_norm _ _).trans
      (mul_le_mul (hF x hx fx hfx) (norm_sub_le_sqrt_diam hdiam hy (hSY hx)) (norm_nonneg _) hB)

/-- Uniform bound `modDualGapMV S F y ≤ B * √D` for `y ∈ Y`. -/
theorem modDualGapMV_le_mul_sqrt_diam {S Y : Set H} {F : H → Set H} {B D : ℝ}
    (hGne : ∃ x ∈ S, (F x).Nonempty) (hSY : S ⊆ Y)
    (hdiam : ∀ u ∈ Y, ∀ v ∈ Y, ‖u - v‖ ^ 2 ≤ D)
    (hF : ∀ x ∈ S, ∀ fx ∈ F x, ‖fx‖ ≤ B) {y : H} (hy : y ∈ Y) :
    modDualGapMV S F y ≤ B * Real.sqrt D :=
  abs_dualGapMV_le_mul_sqrt_diam hGne hSY hdiam hF hy

/-- Pathwise gap-infeasibility decomposition (Section 7, lines 1455–1460):
`Ĝ_mv(xHat) ≤ G_mv(xTil) + B * ‖xHat - xTil‖` for `xTil ∈ S` with nonempty `F xTil`. -/
theorem modDualGapMV_le_dualGapMV_add_mul_norm {S : Set H} {F : H → Set H} {B R : ℝ}
    {xHat xTil : H} (hxTil : xTil ∈ S) (hFxTil : (F xTil).Nonempty)
    (hF : ∀ x ∈ S, ∀ fx ∈ F x, ‖fx‖ ≤ B) (hS : ∀ x ∈ S, ‖x‖ ≤ R) :
    modDualGapMV S F xHat ≤ dualGapMV S F xTil + B * ‖xHat - xTil‖ := by
  have hbdd_til := dualGapMV_bddAbove_of_bounded hF hS xTil
  have hbdd_hat := dualGapMV_bddAbove_of_bounded hF hS xHat
  have htil_nn : 0 ≤ dualGapMV S F xTil := dualGapMV_nonneg_of_mem hxTil hFxTil hbdd_til
  unfold modDualGapMV
  rw [abs_le]
  constructor
  · obtain ⟨fTil, hfTil⟩ := hFxTil
    have hlow := le_dualGapMV_of_mem hbdd_hat hxTil hfTil
    have habs : |⟪fTil, xHat - xTil⟫_ℝ| ≤ B * ‖xHat - xTil‖ :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hF xTil hxTil fTil hfTil) (norm_nonneg _))
    linarith [(abs_le.mp habs).1]
  · refine dualGapMV_le_of_forall ⟨xTil, hxTil, hFxTil⟩ fun x hx fx hfx ↦ ?_
    have hsplit : ⟪fx, xHat - x⟫_ℝ = ⟪fx, xTil - x⟫_ℝ + ⟪fx, xHat - xTil⟫_ℝ := by
      rw [← inner_add_right, show (xTil - x) + (xHat - xTil) = xHat - x by abel]
    have h1 : ⟪fx, xTil - x⟫_ℝ ≤ dualGapMV S F xTil := le_dualGapMV_of_mem hbdd_til hx hfx
    have h2 : ⟪fx, xHat - xTil⟫_ℝ ≤ B * ‖xHat - xTil‖ :=
      (real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hF x hx fx hfx) (norm_nonneg _))
    linarith

section Integrability

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace H]

/-- Bochner integrability of `dualGapMV S F (y s)` for any measurable `Y`-valued random vector
`y`. -/
theorem integrable_dualGapMV [OpensMeasurableSpace H] {S Y : Set H} {F : H → Set H} {B D : ℝ}
    (hGne : ∃ x ∈ S, (F x).Nonempty) (hSY : S ⊆ Y)
    (hdiam : ∀ u ∈ Y, ∀ v ∈ Y, ‖u - v‖ ^ 2 ≤ D)
    (hF : ∀ x ∈ S, ∀ fx ∈ F x, ‖fx‖ ≤ B) {y : Ω → H} (hy_meas : Measurable y)
    (hy_mem : ∀ᵐ s ∂P, y s ∈ Y) :
    Integrable (fun s ↦ dualGapMV S F (y s)) P := by
  obtain ⟨R, hR⟩ := exists_norm_le_of_diam hdiam
  have hmeas : Measurable (fun s ↦ dualGapMV S F (y s)) :=
    (measurable_dualGapMV hF fun x hx ↦ hR x (hSY hx)).comp hy_meas
  refine Integrable.of_bound hmeas.aestronglyMeasurable (B * Real.sqrt D) ?_
  filter_upwards [hy_mem] with s hs
  simpa [Real.norm_eq_abs] using abs_dualGapMV_le_mul_sqrt_diam hGne hSY hdiam hF hs

/-- Bochner integrability of `modDualGapMV S F (y s)` for any measurable `Y`-valued random vector
`y`. -/
theorem integrable_modDualGapMV [OpensMeasurableSpace H] {S Y : Set H} {F : H → Set H} {B D : ℝ}
    (hGne : ∃ x ∈ S, (F x).Nonempty) (hSY : S ⊆ Y)
    (hdiam : ∀ u ∈ Y, ∀ v ∈ Y, ‖u - v‖ ^ 2 ≤ D)
    (hF : ∀ x ∈ S, ∀ fx ∈ F x, ‖fx‖ ≤ B) {y : Ω → H} (hy_meas : Measurable y)
    (hy_mem : ∀ᵐ s ∂P, y s ∈ Y) :
    Integrable (fun s ↦ modDualGapMV S F (y s)) P :=
  (integrable_dualGapMV hGne hSY hdiam hF hy_meas hy_mem).abs

/-- Expected set-valued gap-infeasibility decomposition (Section 7, lines 1455–1460):
`𝔼[Ĝ_mv(xHat)] ≤ 𝔼[G_mv(xTil)] + B * 𝔼[‖xHat - xTil‖]`. -/
theorem integral_modDualGapMV_le_add_mul_norm [BorelSpace H] [SecondCountableTopology H]
    {S Y : Set H} {F : H → Set H} {B D : ℝ} (hSY : S ⊆ Y)
    (hdiam : ∀ u ∈ Y, ∀ v ∈ Y, ‖u - v‖ ^ 2 ≤ D)
    (hF : ∀ x ∈ S, ∀ fx ∈ F x, ‖fx‖ ≤ B) {xHat xTil : Ω → H}
    (hxHat_meas : Measurable xHat) (hxTil_meas : Measurable xTil)
    (hxHat_mem : ∀ᵐ s ∂P, xHat s ∈ Y) (hxTil_mem : ∀ᵐ s ∂P, xTil s ∈ S)
    (hFxTil : ∀ᵐ s ∂P, (F (xTil s)).Nonempty) :
    ∫ s, modDualGapMV S F (xHat s) ∂P ≤
      ∫ s, dualGapMV S F (xTil s) ∂P + B * ∫ s, ‖xHat s - xTil s‖ ∂P := by
  have hGne : ∃ x ∈ S, (F x).Nonempty := by
    have : (ae P).NeBot := ae_neBot.mpr (IsProbabilityMeasure.ne_zero P)
    obtain ⟨s₀, hs₀, hf₀⟩ := (hxTil_mem.and hFxTil).exists
    exact ⟨xTil s₀, hs₀, hf₀⟩
  obtain ⟨R, hR⟩ := exists_norm_le_of_diam hdiam
  have hS_bd : ∀ x ∈ S, ‖x‖ ≤ R := fun x hx ↦ hR x (hSY hx)
  have hxTil_Y : ∀ᵐ s ∂P, xTil s ∈ Y := hxTil_mem.mono fun s hs ↦ hSY hs
  have hint_mod := integrable_modDualGapMV hGne hSY hdiam hF hxHat_meas hxHat_mem
  have hint_dg := integrable_dualGapMV hGne hSY hdiam hF hxTil_meas hxTil_Y
  have hint_norm : Integrable (fun s ↦ ‖xHat s - xTil s‖) P := by
    have hmeas : Measurable (fun s ↦ ‖xHat s - xTil s‖) :=
      continuous_norm.measurable.comp (hxHat_meas.sub hxTil_meas)
    refine Integrable.of_bound hmeas.aestronglyMeasurable (Real.sqrt D) ?_
    filter_upwards [hxHat_mem, hxTil_Y] with s hs1 hs2
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using
      norm_sub_le_sqrt_diam hdiam hs1 hs2
  have hae : (fun s ↦ modDualGapMV S F (xHat s)) ≤ᵐ[P]
      fun s ↦ dualGapMV S F (xTil s) + B * ‖xHat s - xTil s‖ := by
    filter_upwards [hxTil_mem, hFxTil] with s hs hfs
    exact modDualGapMV_le_dualGapMV_add_mul_norm hs hfs hF hS_bd
  calc ∫ s, modDualGapMV S F (xHat s) ∂P
      ≤ ∫ s, (dualGapMV S F (xTil s) + B * ‖xHat s - xTil s‖) ∂P :=
        integral_mono_ae hint_mod (hint_dg.add (hint_norm.const_mul B)) hae
    _ = ∫ s, dualGapMV S F (xTil s) ∂P + ∫ s, B * ‖xHat s - xTil s‖ ∂P :=
        integral_add hint_dg (hint_norm.const_mul B)
    _ = ∫ s, dualGapMV S F (xTil s) ∂P + B * ∫ s, ‖xHat s - xTil s‖ ∂P := by
        rw [integral_const_mul]

end Integrability

end SetValuedDualGap

section SetValuedOneStepBounds

variable {H α Ξ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma two_mul_le_sq_div_add_mul_sq_mv {a b w : ℝ} (hw : 0 < w) :
    2 * a * b ≤ a ^ 2 / w + w * b ^ 2 := by
  have hsq : 0 ≤ (a - w * b) ^ 2 / w := div_nonneg (sq_nonneg _) hw.le
  have hid : a ^ 2 / w + w * b ^ 2 - 2 * a * b = (a - w * b) ^ 2 / w := by
    field_simp [hw.ne']; ring
  linarith

private lemma mv_mono_split_bound {Y : Set H} (hYcl : IsClosed Y) (hYconv : Convex ℝ Y)
    {g : α → H → ℝ} (hgcont : ∀ a, Continuous (g a)) (hgconv : ∀ a, ConvexOn ℝ Set.univ (g a))
    (hSne : (feasibleSet Y g).Nonempty) {F : H → Set H} {sel : H → H}
    (hsel_mem : ∀ z ∈ Y, sel z ∈ F z) (hmono : IsSetValuedMonotoneOn Y F)
    {w₄ ζ αk : ℝ} (hw₄ : 0 < w₄) (hζ : 0 < ζ) (hα : 0 < αk)
    {xk uk1 x fx : H} (huk1 : uk1 ∈ Y) (hx : x ∈ Y) (hfx : fx ∈ F x) :
    2 * αk * ⟪sel uk1, x - uk1⟫_ℝ ≤
      2 * αk * ⟪fx, x - Optimization.metricProj (feasibleSet Y g) xk⟫_ℝ +
        (1 / ζ + 1 / w₄) * ‖fx‖ ^ 2 * αk ^ 2 +
        ζ * Metric.infDist xk (feasibleSet Y g) ^ 2 +
        w₄ * ‖xk - uk1‖ ^ 2 := by
  have hScl := isClosed_feasibleSet_of_continuous hYcl hgcont
  have hSconv := convex_feasibleSet hYconv hgconv
  have hmon := hmono uk1 huk1 x hx (sel uk1) (hsel_mem uk1 huk1) fx hfx
  have hF_mon : ⟪sel uk1, x - uk1⟫_ℝ ≤ ⟪fx, x - uk1⟫_ℝ := by
    rw [inner_sub_left] at hmon
    have hneg : x - uk1 = -(uk1 - x) := (neg_sub _ _).symm
    rw [hneg, inner_neg_right, inner_neg_right]; linarith
  let px := Optimization.metricProj (feasibleSet Y g) xk
  have hsplit : 2 * αk * ⟪fx, x - uk1⟫_ℝ =
      2 * αk * ⟪fx, x - px⟫_ℝ + 2 * αk * ⟪fx, px - xk⟫_ℝ + 2 * αk * ⟪fx, xk - uk1⟫_ℝ := by
    have hadd : ⟪fx, x - uk1⟫_ℝ =
        ⟪fx, x - px⟫_ℝ + ⟪fx, px - xk⟫_ℝ + ⟪fx, xk - uk1⟫_ℝ := by
      rw [← inner_add_right, ← inner_add_right, sub_add_sub_cancel, sub_add_sub_cancel]
    rw [hadd]; ring
  have hy_ζ : 2 * αk * ⟪fx, px - xk⟫_ℝ ≤
      (1 / ζ) * ‖fx‖ ^ 2 * αk ^ 2 + ζ * Metric.infDist xk (feasibleSet Y g) ^ 2 := by
    have hcs := mul_le_mul_of_nonneg_left (real_inner_le_norm fx (px - xk))
      (by positivity : 0 ≤ 2 * αk)
    have hy := two_mul_le_sq_div_add_mul_sq_mv (a := αk * ‖fx‖) (b := ‖px - xk‖) hζ
    have hdist : ‖px - xk‖ ^ 2 = Metric.infDist xk (feasibleSet Y g) ^ 2 := by
      rw [norm_sub_rev, infDist_sq_eq_norm_sub_metricProj_sq hSne hScl hSconv xk]
    have halg : (αk * ‖fx‖) ^ 2 / ζ = (1 / ζ) * ‖fx‖ ^ 2 * αk ^ 2 := by ring
    rw [hdist] at hy
    linarith
  have hy_w4 : 2 * αk * ⟪fx, xk - uk1⟫_ℝ ≤
      (1 / w₄) * ‖fx‖ ^ 2 * αk ^ 2 + w₄ * ‖xk - uk1‖ ^ 2 := by
    have hcs := mul_le_mul_of_nonneg_left (real_inner_le_norm fx (xk - uk1))
      (by positivity : 0 ≤ 2 * αk)
    have hy := two_mul_le_sq_div_add_mul_sq_mv (a := αk * ‖fx‖) (b := ‖xk - uk1‖) hw₄
    have halg : (αk * ‖fx‖) ^ 2 / w₄ = (1 / w₄) * ‖fx‖ ^ 2 * αk ^ 2 := by ring
    linarith
  have hmul_mon := mul_le_mul_of_nonneg_left hF_mon (by positivity : 0 ≤ 2 * αk)
  linarith

/-- Set-valued one-step Korpelevich and feasibility inequality (`\label{lem_Kor2}` for set-valued
`F`, Section 7, lines 1462–1472) for any `x ∈ feasibleSet Y g` and `fx ∈ F x`, with errors
defined relative to a selection `sel` of `F` on `Y`. -/
theorem lem_Kor2_mv {Y : Set H} (hYcl : IsClosed Y) (hYconv : Convex ℝ Y)
    {g : α → H → ℝ} {subgradSel : α → H → H} (d₀ : H) {β M_g : ℝ}
    (hβ₀ : 0 < β) (hβ₂ : β < 2) (hgcont : ∀ a, Continuous (g a))
    (hgconv : ∀ a, ConvexOn ℝ Set.univ (g a))
    (hsel : ∀ a, ∀ z ∈ Y, 0 < max (g a z) 0 →
      subgradSel a z ∈ Optimization.hilbertSubdiff (fun y ↦ max (g a y) 0) z)
    (hbd : ∀ a, ∀ z ∈ Y, ∀ d ∈ Optimization.hilbertSubdiff (g a) z, ‖d‖ ≤ M_g)
    (hSne : (feasibleSet Y g).Nonempty) {F : H → Set H} {sel : H → H} (Fhat : H → Ξ → H)
    {L M w₄ ζ : ℝ} (hL : 0 < L) (hw₄₀ : 0 < w₄) (hw₄₁ : w₄ < 1) (hζ : 0 < ζ)
    (hsel_mem : ∀ z ∈ Y, sel z ∈ F z) (hmono : IsSetValuedMonotoneOn Y F)
    (hgrowth : IsSetValuedGrowthOn Y L M F)
    (αseq : ℕ → ℝ) (Nseq : ℕ → ℕ) (ξ₁ ξ₂ : ℕ → Ξ) (ω : ℕ → ℕ → α)
    {x₀ h₀ x fx : H} (hx₀ : x₀ ∈ Y) (hx : x ∈ feasibleSet Y g) (hfx : fx ∈ F x)
    {k : ℕ} (hk : 1 ≤ k) (hα₀ : 0 < αseq k)
    (hα_ub : αseq k ≤ Real.sqrt (1 - w₄) / (Real.sqrt 2 * L)) :
    let xIt := korpelevichX Y g subgradSel d₀ β Fhat αseq Nseq ξ₁ ξ₂ ω x₀
    let v := korpelevichV Y g subgradSel d₀ β Fhat αseq Nseq ξ₁ ξ₂ ω x₀
    let u := korpelevichU Y g subgradSel d₀ β Fhat αseq Nseq ξ₁ ξ₂ ω x₀
    let b₂ := korErr₂ Y g subgradSel d₀ β sel Fhat αseq Nseq ξ₁ ξ₂ ω x₀
    let b₁ := korErr₁ Y g subgradSel d₀ β sel Fhat αseq Nseq ξ₁ ξ₂ ω x₀
    let h := projErrSeq (feasibleSet Y g) b₂ αseq h₀
    2 * αseq k * ⟪fx, Optimization.metricProj (feasibleSet Y g) (xIt k) - x⟫_ℝ ≤
      ‖v k - x‖ ^ 2 - ‖v (k + 1) - x‖ ^ 2 + ‖h k - x‖ ^ 2 - ‖h (k + 1) - x‖ ^ 2 -
        (β * (2 - β) / M_g ^ 2) * ∑ i ∈ Finset.Icc 1 (Nseq k),
          (max (g (ω k i)
            (feasIter Y g subgradSel d₀ β (v k) (fun i ↦ ω k i) (i - 1))) 0) ^ 2 +
        ζ * Metric.infDist (xIt k) (feasibleSet Y g) ^ 2 +
        2 * αseq k * ⟪b₂ (k + 1), u (k + 1) - h k⟫_ℝ +
        ((1 / ζ + 1 / w₄) * ‖fx‖ ^ 2 + 6 * M ^ 2 +
          7 * ‖b₂ (k + 1)‖ ^ 2 + 6 * ‖b₁ (k + 1)‖ ^ 2) * (αseq k) ^ 2 := by
  intro xIt v u b₂ b₁ h
  have hYne : Y.Nonempty := hSne.mono (feasibleSet_subset_base Y g)
  have hxY : x ∈ Y := feasibleSet_subset_base Y g hx
  have hScl := isClosed_feasibleSet_of_continuous hYcl hgcont
  have hSconv := convex_feasibleSet hYconv hgconv
  have hu_mem : u (k + 1) ∈ Y :=
    korpelevichU_mem hYne hYcl hYconv g subgradSel d₀ β Fhat αseq Nseq ξ₁ ξ₂ ω hx₀ (k + 1)
  have hvk_mem : v k ∈ Y :=
    korpelevichV_mem hYne hYcl hYconv g subgradSel d₀ β Fhat αseq Nseq ξ₁ ξ₂ ω hx₀ k
  have hkor1 := lem_Kor1 hYcl hYconv g subgradSel d₀ β Fhat
    (w₁ := 1 / 3) (w₂ := 1) (w₃ := 1 / 3) (by norm_num) (by norm_num) (by norm_num)
    (hgrowth.selection_growth hsel_mem) αseq Nseq ξ₁ ξ₂ ω hx₀ hxY k hα₀
  dsimp only at hkor1
  have hnew := lem_new_seq hScl hSconv b₂ αseq (h₀ := h₀) hx k
  have h_b2_split : 2 * αseq k * ⟪b₂ (k + 1), u (k + 1) - x⟫_ℝ =
      2 * αseq k * ⟪b₂ (k + 1), h k - x⟫_ℝ + 2 * αseq k * ⟪b₂ (k + 1), u (k + 1) - h k⟫_ℝ := by
    have hid : ⟪b₂ (k + 1), u (k + 1) - x⟫_ℝ =
        ⟪b₂ (k + 1), h k - x⟫_ℝ + ⟪b₂ (k + 1), u (k + 1) - h k⟫_ℝ := by
      rw [← inner_add_right, add_comm (h k - x), sub_add_sub_cancel]
    rw [hid]; ring
  have h_mono_bound := mv_mono_split_bound hYcl hYconv hgcont hgconv hSne hsel_mem hmono
    hw₄₀ hζ hα₀ (xk := xIt k) hu_mem hxY hfx
  have hfeas : ‖xIt k - x‖ ^ 2 ≤ ‖v k - x‖ ^ 2 - (β * (2 - β) / M_g ^ 2) *
      ∑ i ∈ Finset.Icc 1 (Nseq k),
        (max (g (ω k i)
          (feasIter Y g subgradSel d₀ β (v k) (fun i ↦ ω k i) (i - 1))) 0) ^ 2 := by
    have hk_eq : k = (k - 1) + 1 := by omega
    have hxk_eq : xIt k =
        feasIter Y g subgradSel d₀ β (v k) (fun i ↦ ω k i) (Nseq k) := by
      dsimp [xIt, v]; conv_lhs => rw [hk_eq, korpelevichX_succ, ← hk_eq]
    rw [hxk_eq]
    exact feasIter_norm_sq_le hYcl hYconv d₀ hβ₀ hβ₂ hgcont hgconv hsel hbd hvk_mem hx
      (fun i ↦ ω k i) (Nseq k)
  have hdrop : 0 ≤ (1 - w₄ - 2 * L ^ 2 * (αseq k) ^ 2 / 1) * ‖xIt k - u (k + 1)‖ ^ 2 := by
    refine mul_nonneg ?_ (sq_nonneg _)
    have hsq_le : (αseq k) ^ 2 ≤ (Real.sqrt (1 - w₄) / (Real.sqrt 2 * L)) ^ 2 :=
      pow_le_pow_left₀ hα₀.le hα_ub 2
    have hsq_eq : (Real.sqrt (1 - w₄) / (Real.sqrt 2 * L)) ^ 2 = (1 - w₄) / (2 * L ^ 2) := by
      rw [div_pow, Real.sq_sqrt (sub_pos.mpr hw₄₁).le, mul_pow, Real.sq_sqrt (by norm_num)]
    have hmul := mul_le_mul_of_nonneg_left (hsq_le.trans_eq hsq_eq) (by positivity : 0 ≤ 2 * L ^ 2)
    have hcancel : 2 * L ^ 2 * ((1 - w₄) / (2 * L ^ 2)) = 1 - w₄ := by field_simp [hL.ne']
    linarith
  have h_inner_flip : 2 * αseq k * ⟪fx, Optimization.metricProj (feasibleSet Y g) (xIt k) - x⟫_ℝ =
      -(2 * αseq k * ⟪fx, x - Optimization.metricProj (feasibleSet Y g) (xIt k)⟫_ℝ) := by
    rw [← neg_sub x (Optimization.metricProj (feasibleSet Y g) (xIt k)), inner_neg_right]; ring
  have halg : (2 * (αseq k) ^ 2 / (1 / 3 : ℝ)) * (‖b₂ (k + 1)‖ ^ 2 + ‖b₁ (k + 1)‖ ^ 2) +
      2 * M ^ 2 * (αseq k) ^ 2 / (1 / 3 : ℝ) + (αseq k) ^ 2 * ‖b₂ (k + 1)‖ ^ 2 +
      (1 / ζ + 1 / w₄) * ‖fx‖ ^ 2 * (αseq k) ^ 2 =
      ((1 / ζ + 1 / w₄) * ‖fx‖ ^ 2 + 6 * M ^ 2 +
        7 * ‖b₂ (k + 1)‖ ^ 2 + 6 * ‖b₁ (k + 1)‖ ^ 2) * (αseq k) ^ 2 := by
    ring
  have hdist_u : (1 - w₄ - 2 * L ^ 2 * (αseq k) ^ 2 / 1) * ‖xIt k - u (k + 1)‖ ^ 2 =
      (1 - 2 * L ^ 2 * (αseq k) ^ 2 / 1) * ‖xIt k - u (k + 1)‖ ^ 2 -
        w₄ * ‖xIt k - u (k + 1)‖ ^ 2 := by
    ring
  have hvu_zero : (1 - (2 * (1 / 3 : ℝ) + 1 + 1 / 3) / 2) * ‖v (k + 1) - u (k + 1)‖ ^ 2 = 0 := by
    ring
  linarith [hkor1, hnew, h_b2_split, h_mono_bound, hfeas, hdrop, h_inner_flip, halg, hdist_u,
    hvu_zero]

omit [CompleteSpace H] in
private lemma two_mul_inner_le_two_sq_add_half_sq {αk B : ℝ} (hα : 0 ≤ αk) {z d : H}
    (hz : ‖z‖ ≤ B) :
    2 * αk * ⟪z, d⟫_ℝ ≤ 2 * B ^ 2 * αk ^ 2 + (1 / 2 : ℝ) * ‖d‖ ^ 2 := by
  have hcs := real_inner_le_norm z d
  have hmul : 2 * αk * ⟪z, d⟫_ℝ ≤ 2 * (αk * B) * ‖d‖ := by
    have h1 := mul_le_mul_of_nonneg_left
      (hcs.trans (mul_le_mul_of_nonneg_right hz (norm_nonneg d))) (by positivity : 0 ≤ 2 * αk)
    linarith
  have hy := two_mul_le_sq_div_add_mul_sq_mv (a := αk * B) (b := ‖d‖) (w := 1 / 2) (by norm_num)
  have halg : (αk * B) ^ 2 / (1 / 2 : ℝ) = 2 * B ^ 2 * αk ^ 2 := by ring
  linarith

omit [CompleteSpace H] in
private lemma norm_sub_smul_sub_sq (a b f : H) (t : ℝ) :
    ‖(a - t • f) - b‖ ^ 2 = ‖a - b‖ ^ 2 - 2 * t * ⟪f, a - b⟫_ℝ + t ^ 2 * ‖f‖ ^ 2 := by
  rw [show (a - t • f) - b = (a - b) - t • f by abel, norm_sub_sq_real,
    real_inner_smul_right, real_inner_comm (a - b) f, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

private lemma popov_step_core_mv {Y : Set H} (hYcl : IsClosed Y) (hYconv : Convex ℝ Y)
    {g : α → H → ℝ} (subgradSel : α → H → H) (d₀ : H) (β : ℝ)
    (hgcont : ∀ a, Continuous (g a)) (hgconv : ∀ a, ConvexOn ℝ Set.univ (g a))
    (hSne : (feasibleSet Y g).Nonempty) {F : H → Set H} {sel : H → H} (Fhat : H → Ξ → H)
    {ζ : ℝ} (hζ : 0 < ζ)
    (hsel_mem : ∀ z ∈ Y, sel z ∈ F z) (hmono : IsSetValuedMonotoneOn Y F)
    (αseq : ℕ → ℝ) (Nseq : ℕ → ℕ) (ξ : ℕ → Ξ) (ω : ℕ → ℕ → α)
    {x₀ x fx : H} (hx₀ : x₀ ∈ Y) (hx : x ∈ Y) (hfx : fx ∈ F x) (k : ℕ) (hα : 0 < αseq k) :
    let u := popovU Y g subgradSel d₀ β Fhat αseq Nseq ξ ω x₀
    let v := popovV Y g subgradSel d₀ β Fhat αseq Nseq ξ ω x₀
    let xIt := popovX Y g subgradSel d₀ β Fhat αseq Nseq ξ ω x₀
    let b := popovErr Y g subgradSel d₀ β sel Fhat αseq Nseq ξ ω x₀
    2 * αseq k * ⟪fx, Optimization.metricProj (feasibleSet Y g) (xIt k) - x⟫_ℝ ≤
      ‖xIt k - x‖ ^ 2 - ‖v (k + 1) - x‖ ^ 2 - ‖v (k + 1) - u (k + 1)‖ ^ 2 +
        2 * αseq k * ⟪b (k + 1), u (k + 1) - x⟫_ℝ +
        (1 / ζ + 1) * ‖fx‖ ^ 2 * (αseq k) ^ 2 +
        ζ * Metric.infDist (xIt k) (feasibleSet Y g) ^ 2 +
        2 * αseq k * ⟪Fhat (u k) (ξ k) - Fhat (u (k + 1)) (ξ (k + 1)),
          v (k + 1) - u (k + 1)⟫_ℝ := by
  intro u v xIt b
  have hYne : Y.Nonempty := ⟨x, hx⟩
  have hu_mem : u (k + 1) ∈ Y :=
    popovU_mem hYne hYcl hYconv g subgradSel d₀ β Fhat αseq Nseq ξ ω hx₀ (k + 1)
  have hv_mem : v (k + 1) ∈ Y :=
    popovV_mem hYne hYcl hYconv g subgradSel d₀ β Fhat αseq Nseq ξ ω hx₀ (k + 1)
  let f₁ : H := Fhat (u k) (ξ k)
  let f₂ : H := Fhat (u (k + 1)) (ξ (k + 1))
  have hv_eq : v (k + 1) = Optimization.metricProj Y (xIt k - αseq k • f₂) := by
    dsimp [v, f₂, xIt, u]; rw [popovV_succ]
  have hu_eq : u (k + 1) = Optimization.metricProj Y (xIt k - αseq k • f₁) := by
    dsimp [u, f₁, xIt]; rw [popovU_succ]
  have hproj_v := norm_metricProj_sub_sq_add_norm_sq_le hYne hYcl hYconv (xIt k - αseq k • f₂) hx
  rw [← hv_eq, norm_sub_smul_sub_sq, norm_sub_smul_sub_sq] at hproj_v
  have h_main1 : ‖v (k + 1) - x‖ ^ 2 ≤
      ‖xIt k - x‖ ^ 2 - ‖v (k + 1) - xIt k‖ ^ 2 + 2 * αseq k * ⟪f₂, x - v (k + 1)⟫_ℝ := by
    have hid : ⟪f₂, x - v (k + 1)⟫_ℝ = ⟪f₂, xIt k - v (k + 1)⟫_ℝ - ⟪f₂, xIt k - x⟫_ℝ := by
      rw [← inner_sub_right, sub_sub_sub_cancel_left]
    rw [norm_sub_rev (v (k + 1)) (xIt k), hid]; linarith
  have h_vx_split : ‖v (k + 1) - xIt k‖ ^ 2 =
      ‖v (k + 1) - u (k + 1)‖ ^ 2 + ‖xIt k - u (k + 1)‖ ^ 2 -
        2 * ⟪xIt k - u (k + 1), v (k + 1) - u (k + 1)⟫_ℝ := by
    rw [← sub_sub_sub_cancel_right (v (k + 1)) (xIt k) (u (k + 1)),
      norm_sub_sq_real, real_inner_comm (v (k + 1) - u (k + 1)) (xIt k - u (k + 1))]; ring
  have h_f2_split : 2 * αseq k * ⟪f₂, x - v (k + 1)⟫_ℝ =
      2 * αseq k * ⟪sel (u (k + 1)), x - u (k + 1)⟫_ℝ +
        2 * αseq k * ⟪b (k + 1), u (k + 1) - x⟫_ℝ +
        2 * αseq k * ⟪f₁, u (k + 1) - v (k + 1)⟫_ℝ +
        2 * αseq k * ⟪f₁ - f₂, v (k + 1) - u (k + 1)⟫_ℝ := by
    have hb_def : b (k + 1) = sel (u (k + 1)) - f₂ := by simp [b, f₂, u]
    have h1 : ⟪f₂, x - u (k + 1)⟫_ℝ =
        ⟪sel (u (k + 1)), x - u (k + 1)⟫_ℝ + ⟪b (k + 1), u (k + 1) - x⟫_ℝ := by
      rw [hb_def, inner_sub_left, ← neg_sub x (u (k + 1))]
      simp only [inner_neg_right]; ring
    have h2 : ⟪f₂, u (k + 1) - v (k + 1)⟫_ℝ =
        ⟪f₁, u (k + 1) - v (k + 1)⟫_ℝ + ⟪f₁ - f₂, v (k + 1) - u (k + 1)⟫_ℝ := by
      rw [inner_sub_left, ← neg_sub (u (k + 1)) (v (k + 1))]
      simp only [inner_neg_right]; ring
    have h3 : ⟪f₂, x - v (k + 1)⟫_ℝ =
        ⟪f₂, x - u (k + 1)⟫_ℝ + ⟪f₂, u (k + 1) - v (k + 1)⟫_ℝ := by
      rw [← inner_add_right, sub_add_sub_cancel]
    rw [h3, h1, h2]; ring
  have h_not_pos : 2 * ⟪xIt k - αseq k • f₁ - u (k + 1), v (k + 1) - u (k + 1)⟫_ℝ ≤ 0 := by
    have hin := Optimization.inner_sub_metricProj_le_zero hYne hYcl hYconv
      (xIt k - αseq k • f₁) hv_mem
    rw [← hu_eq] at hin; linarith
  have h_u_proj_id : 2 * ⟪xIt k - u (k + 1), v (k + 1) - u (k + 1)⟫_ℝ +
      2 * αseq k * ⟪f₁, u (k + 1) - v (k + 1)⟫_ℝ =
      2 * ⟪xIt k - αseq k • f₁ - u (k + 1), v (k + 1) - u (k + 1)⟫_ℝ := by
    rw [← neg_sub (v (k + 1)) (u (k + 1)), inner_neg_right,
      sub_right_comm (xIt k) (αseq k • f₁) (u (k + 1)),
      inner_sub_left (xIt k - u (k + 1)), real_inner_smul_left]; ring
  have h_mono_bound := mv_mono_split_bound hYcl hYconv hgcont hgconv hSne hsel_mem hmono
    one_pos hζ hα (xk := xIt k) hu_mem hx hfx
  have h_inner_flip : 2 * αseq k * ⟪fx, Optimization.metricProj (feasibleSet Y g) (xIt k) - x⟫_ℝ =
      -(2 * αseq k * ⟪fx, x - Optimization.metricProj (feasibleSet Y g) (xIt k)⟫_ℝ) := by
    rw [← neg_sub x (Optimization.metricProj (feasibleSet Y g) (xIt k)), inner_neg_right]; ring
  have hone : (1 / ζ + 1 / (1 : ℝ)) * ‖fx‖ ^ 2 * (αseq k) ^ 2 =
      (1 / ζ + 1) * ‖fx‖ ^ 2 * (αseq k) ^ 2 := by ring
  linarith

/-- Set-valued one-step Popov and feasibility inequality keeping `b̄_{k+1} - b̄_k` intact
(`\label{lem_Popov2}` for set-valued `F`, Section 7, lines 1462–1472) for any
`x ∈ feasibleSet Y g` and `fx ∈ F x`, with errors defined relative to a selection `sel` of `F`
on `Y`. -/
theorem lem_Popov2_diff_mv {Y : Set H} (hYcl : IsClosed Y) (hYconv : Convex ℝ Y)
    {g : α → H → ℝ} {subgradSel : α → H → H} (d₀ : H) {β M_g D : ℝ}
    (hβ₀ : 0 < β) (hβ₂ : β < 2) (hgcont : ∀ a, Continuous (g a))
    (hgconv : ∀ a, ConvexOn ℝ Set.univ (g a))
    (hsel : ∀ a, ∀ z ∈ Y, 0 < max (g a z) 0 →
      subgradSel a z ∈ Optimization.hilbertSubdiff (fun y ↦ max (g a y) 0) z)
    (hbd : ∀ a, ∀ z ∈ Y, ∀ d ∈ Optimization.hilbertSubdiff (g a) z, ‖d‖ ≤ M_g)
    (hSne : (feasibleSet Y g).Nonempty) (hdiam : ∀ u ∈ Y, ∀ v ∈ Y, ‖u - v‖ ^ 2 ≤ D)
    {F : H → Set H} {sel : H → H} (Fhat : H → Ξ → H) {L M ζ : ℝ} (hL : 0 ≤ L) (hζ : 0 < ζ)
    (hsel_mem : ∀ z ∈ Y, sel z ∈ F z) (hmono : IsSetValuedMonotoneOn Y F)
    (hgrowth : IsSetValuedGrowthOn Y L M F) {xref fref : H} (hxRef : xref ∈ Y)
    (hfRef : fref ∈ F xref) (αseq : ℕ → ℝ) (Nseq : ℕ → ℕ) (ξ : ℕ → Ξ) (ω : ℕ → ℕ → α)
    {x₀ h₀ x fx : H} (hx₀ : x₀ ∈ Y) (hx : x ∈ feasibleSet Y g) (hfx : fx ∈ F x)
    {k : ℕ} (hk : 1 ≤ k) (hα : 0 < αseq k) :
    let B : ℝ := boundedSetValuedOpConst L M D fref
    let u := popovU Y g subgradSel d₀ β Fhat αseq Nseq ξ ω x₀
    let v := popovV Y g subgradSel d₀ β Fhat αseq Nseq ξ ω x₀
    let xIt := popovX Y g subgradSel d₀ β Fhat αseq Nseq ξ ω x₀
    let b := popovErr Y g subgradSel d₀ β sel Fhat αseq Nseq ξ ω x₀
    let h := projErrSeq (feasibleSet Y g) b αseq h₀
    2 * αseq k * ⟪fx, Optimization.metricProj (feasibleSet Y g) (xIt k) - x⟫_ℝ ≤
      ‖v k - x‖ ^ 2 - ‖v (k + 1) - x‖ ^ 2 + ‖h k - x‖ ^ 2 - ‖h (k + 1) - x‖ ^ 2 -
        (β * (2 - β) / M_g ^ 2) * ∑ i ∈ Finset.Icc 1 (Nseq k),
          (max (g (ω k i)
            (feasIter Y g subgradSel d₀ β (v k) (fun i ↦ ω k i) (i - 1))) 0) ^ 2 +
        ζ * Metric.infDist (xIt k) (feasibleSet Y g) ^ 2 +
        2 * αseq k * ⟪b (k + 1), u (k + 1) - h k⟫_ℝ +
        ((1 / ζ + 3) * B ^ 2 + 2 * ‖b (k + 1) - b k‖ ^ 2 + ‖b (k + 1)‖ ^ 2) * (αseq k) ^ 2 := by
  intro B u v xIt b h
  have hYne : Y.Nonempty := hSne.mono (feasibleSet_subset_base Y g)
  have hxY : x ∈ Y := feasibleSet_subset_base Y g hx
  have hScl := isClosed_feasibleSet_of_continuous hYcl hgcont
  have hSconv := convex_feasibleSet hYconv hgconv
  have hcore := popov_step_core_mv hYcl hYconv subgradSel d₀ β hgcont hgconv hSne Fhat
    hζ hsel_mem hmono αseq Nseq ξ ω hx₀ hxY hfx k hα
  dsimp only at hcore
  have hnew := lem_new_seq hScl hSconv b αseq (h₀ := h₀) hx k
  have h_b_split : 2 * αseq k * ⟪b (k + 1), u (k + 1) - x⟫_ℝ =
      2 * αseq k * ⟪b (k + 1), h k - x⟫_ℝ + 2 * αseq k * ⟪b (k + 1), u (k + 1) - h k⟫_ℝ := by
    have hid : ⟪b (k + 1), u (k + 1) - x⟫_ℝ =
        ⟪b (k + 1), h k - x⟫_ℝ + ⟪b (k + 1), u (k + 1) - h k⟫_ℝ := by
      rw [← inner_add_right, add_comm (h k - x), sub_add_sub_cancel]
    rw [hid]; ring
  have huk_mem : u k ∈ Y := popovU_mem hYne hYcl hYconv g subgradSel d₀ β Fhat αseq Nseq ξ ω hx₀ k
  have huk1_mem : u (k + 1) ∈ Y :=
    popovU_mem hYne hYcl hYconv g subgradSel d₀ β Fhat αseq Nseq ξ ω hx₀ (k + 1)
  have hvk_mem : v k ∈ Y := popovV_mem hYne hYcl hYconv g subgradSel d₀ β Fhat αseq Nseq ξ ω hx₀ k
  have hF_diff_le : ‖sel (u k) - sel (u (k + 1))‖ ≤ B :=
    norm_sub_le_boundedSetValuedOpConst fref hL hdiam hgrowth huk_mem huk1_mem
      (hsel_mem _ huk_mem) (hsel_mem _ huk1_mem)
  have hFx_le : ‖fx‖ ≤ B :=
    norm_le_boundedSetValuedOpConst hL hxRef hfRef hdiam hgrowth hxY hfx
  have hFx_sq : ‖fx‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hFx_le 2
  have hF_sq_mul : (1 / ζ + 1) * ‖fx‖ ^ 2 * (αseq k) ^ 2 ≤
      (1 / ζ + 1) * B ^ 2 * (αseq k) ^ 2 := by
    have hc : 0 ≤ (1 / ζ + 1) * (αseq k) ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
    nlinarith
  let d : H := v (k + 1) - u (k + 1)
  have h_err_split : 2 * αseq k * ⟪Fhat (u k) (ξ k) - Fhat (u (k + 1)) (ξ (k + 1)), d⟫_ℝ =
      2 * αseq k * ⟪sel (u k) - sel (u (k + 1)), d⟫_ℝ +
        2 * αseq k * ⟪b (k + 1) - b k, d⟫_ℝ := by
    have hbk : b k = sel (u k) - Fhat (u k) (ξ k) := by simp [b, u]
    have hbk1 : b (k + 1) = sel (u (k + 1)) - Fhat (u (k + 1)) (ξ (k + 1)) := by simp [b, u]
    have heq : Fhat (u k) (ξ k) - Fhat (u (k + 1)) (ξ (k + 1)) =
        (sel (u k) - sel (u (k + 1))) + (b (k + 1) - b k) := by
      rw [hbk, hbk1]; abel
    rw [heq, inner_add_left]; ring
  have h_bdiff := two_mul_inner_le_two_sq_add_half_sq hα.le (d := d) (le_refl ‖b (k + 1) - b k‖)
  have h_Fdiff := two_mul_inner_le_two_sq_add_half_sq hα.le (d := d) hF_diff_le
  have hfeas : ‖xIt k - x‖ ^ 2 ≤ ‖v k - x‖ ^ 2 - (β * (2 - β) / M_g ^ 2) *
      ∑ i ∈ Finset.Icc 1 (Nseq k),
        (max (g (ω k i)
          (feasIter Y g subgradSel d₀ β (v k) (fun i ↦ ω k i) (i - 1))) 0) ^ 2 := by
    have hk_eq : k = (k - 1) + 1 := by omega
    have hxk_eq : xIt k = feasIter Y g subgradSel d₀ β (v k) (fun i ↦ ω k i) (Nseq k) := by
      dsimp [xIt, v]; conv_lhs => rw [hk_eq, popovX_succ, ← hk_eq]
    rw [hxk_eq]
    exact feasIter_norm_sq_le hYcl hYconv d₀ hβ₀ hβ₂ hgcont hgconv hsel hbd hvk_mem hx
      (fun i ↦ ω k i) (Nseq k)
  linarith [hcore, hnew, h_b_split, hF_sq_mul, h_err_split, h_bdiff, h_Fdiff, hfeas]

end SetValuedOneStepBounds

end

end Papers.arxiv_2509_12613
