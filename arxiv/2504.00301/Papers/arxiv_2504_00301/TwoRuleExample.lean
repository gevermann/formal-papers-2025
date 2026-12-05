module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanjay Ramassamy, Benjamin Terlat,
   "Wall-crossing phenomenon for the liquid bin model", arXiv:2504.00301,
   https://arxiv.org/abs/2504.00301, DOI: https://doi.org/10.4171/aihpd/237. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2504_00301.BoundaryCharac

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.LeftRightNhds

/-!
# Normalized Two-Rule Phase Transition ($N = 2$)

This module formalizes Example 1.5 (`\label{ex:N=2}`, `main.tex` lines 260–263) of
`arXiv:2504.00301` under standard Lean axioms:

- `normTwoParam`: the normalized two-rule parameter family with $a_1 \in (0, 1)$, $a_2 = 1$,
  $p_1 \in (0, 1)$, $p_2 = 1 - p_1$.
- `normTwoParam_mem_empty_iff` and `normTwoParam_mem_complete_iff`: exact region membership
  thresholds $p_1 \ge a_1 / (1 - a_1)$ for $P_\perp$ and $p_1 < a_1 / (1 - a_1)$ for $P_{K_2}$.
- `inv_zParam_normTwoParam` and `inv_zParam_normTwoParam_of_half_le`: closed piecewise rational
  front-speed formula $1 / z_1(w)$ and its collapse to a single smooth branch for $a_1 \ge 1 / 2$.
- `normTwoSpeed`, `continuousOn_normTwoSpeed`, and `not_differentiableAt_normTwoSpeed_critical`:
  continuity on $(0, 1)$ and non-differentiability at $p_1^c = a_1 / (1 - a_1)$ when $a_1 < 1 / 2$.

## Main declarations

- `Papers.arxiv_2504_00301.normTwoParam`, `Papers.arxiv_2504_00301.normTwoParam_mem_empty_iff`,
  `Papers.arxiv_2504_00301.normTwoParam_mem_complete_iff`,
  `Papers.arxiv_2504_00301.inv_zParam_normTwoParam`,
  `Papers.arxiv_2504_00301.inv_zParam_normTwoParam_of_half_le`,
  `Papers.arxiv_2504_00301.normTwoSpeed`, `Papers.arxiv_2504_00301.continuousOn_normTwoSpeed`,
  `Papers.arxiv_2504_00301.not_differentiableAt_normTwoSpeed_critical`

## Source correspondence

- `main.tex`:
  - `\label{ex:N=2}` (lines 260–263): `normTwoParam`, `normTwoParam_mem_empty_iff`,
    `normTwoParam_mem_complete_iff`, `inv_zParam_normTwoParam`,
    `inv_zParam_normTwoParam_of_half_le`, `normTwoSpeed`, `continuousOn_normTwoSpeed`,
    `not_differentiableAt_normTwoSpeed_critical`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_00301

open Filter Function Set Topology

section TwoRuleExample

private lemma normTwoParam_mem {a₁ p₁ : ℝ} (ha₁ : a₁ ∈ Ioo (0 : ℝ) 1)
    (hp₁ : p₁ ∈ Ioo (0 : ℝ) 1) :
    (![a₁, 1], ![p₁, 1 - p₁]) ∈ paramSpace 2 := by
  refine mem_paramSpace_iff.mpr ⟨fun i ↦ ?_, fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i
    · exact ha₁.1
    · exact zero_lt_one
  · fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) | exact ha₁.2
  · fin_cases i
    · exact hp₁.1
    · exact sub_pos.mpr hp₁.2

/-- Normalized two-rule parameter point with $a_1 \in (0, 1)$, $a_2 = 1$, $p_1 \in (0, 1)$, and
$p_2 = 1 - p_1$. -/
def normTwoParam (a₁ p₁ : ℝ) (ha₁ : a₁ ∈ Ioo (0 : ℝ) 1) (hp₁ : p₁ ∈ Ioo (0 : ℝ) 1) :
    ParamSpace 2 :=
  ⟨(![a₁, 1], ![p₁, 1 - p₁]), normTwoParam_mem ha₁ hp₁⟩

/-- Definitional coordinate formula for `normTwoParam`. -/
theorem normTwoParam_val_def (a₁ p₁ : ℝ) (ha₁ : a₁ ∈ Ioo (0 : ℝ) 1) (hp₁ : p₁ ∈ Ioo (0 : ℝ) 1) :
    (normTwoParam a₁ p₁ ha₁ hp₁).val = (![a₁, 1], ![p₁, 1 - p₁]) := by rfl

@[simp, grind =]
theorem normTwoParam_loc (a₁ p₁ : ℝ) (ha₁ : a₁ ∈ Ioo (0 : ℝ) 1) (hp₁ : p₁ ∈ Ioo (0 : ℝ) 1) :
    (normTwoParam a₁ p₁ ha₁ hp₁).loc = ![a₁, 1] := by
  rw [ParamSpace.loc_def, normTwoParam_val_def]

@[simp, grind =]
theorem normTwoParam_rate (a₁ p₁ : ℝ) (ha₁ : a₁ ∈ Ioo (0 : ℝ) 1) (hp₁ : p₁ ∈ Ioo (0 : ℝ) 1) :
    (normTwoParam a₁ p₁ ha₁ hp₁).rate = ![p₁, 1 - p₁] := by
  rw [ParamSpace.rate_def, normTwoParam_val_def]

/-- Step-distance coordinates of `normTwoParam`. -/
theorem normTwoParam_step (a₁ p₁ : ℝ) (ha₁ : a₁ ∈ Ioo (0 : ℝ) 1) (hp₁ : p₁ ∈ Ioo (0 : ℝ) 1) :
    (normTwoParam a₁ p₁ ha₁ hp₁).step = ![a₁, 1 - a₁] := by
  ext i
  fin_cases i <;> dsimp only
  · rw [ParamSpace.step_mk_zero Nat.zero_lt_two, normTwoParam_loc]; rfl
  · rw [ParamSpace.step_mk_succ _ 0 Nat.one_lt_two, normTwoParam_loc]; rfl

/-- Cumulative-rate coordinates of `normTwoParam`. -/
theorem normTwoParam_cum (a₁ p₁ : ℝ) (ha₁ : a₁ ∈ Ioo (0 : ℝ) 1) (hp₁ : p₁ ∈ Ioo (0 : ℝ) 1) :
    (normTwoParam a₁ p₁ ha₁ hp₁).cum = ![p₁, 1] := by
  ext i
  fin_cases i <;> dsimp only
  · rw [ParamSpace.cum_mk_zero Nat.zero_lt_two, normTwoParam_rate]; rfl
  · rw [ParamSpace.cum_mk_succ _ 0 Nat.one_lt_two, ParamSpace.cum_mk_zero Nat.zero_lt_two,
      normTwoParam_rate]
    change p₁ + (1 - p₁) = 1
    ring

private lemma zFormula_empty_two_zero (w : ParamSpace 2) :
    zFormula (DCGraph.empty 2) w Nat.zero_lt_two 0 = w.loc 0 / w.rate 0 := by
  have hnot : (0 : Fin 2) ∉ reduxVertices (DCGraph.empty 2) := by
    rw [mem_reduxVertices_iff, DCGraph.prevRightEnd_zero, DCGraph.rightEnd_empty]
    exact not_not.mpr rfl
  rw [zFormula_of_notMem_reduxVertices w Nat.zero_lt_two hnot, DCGraph.prevRightEnd_zero,
    ParamSpace.step_zero, ParamSpace.cum_zero]

private lemma zFormula_empty_two_one (w : ParamSpace 2) :
    zFormula (DCGraph.empty 2) w Nat.zero_lt_two 1 =
      (w.step 1 - w.rate 1 * (w.loc 0 / w.rate 0)) / w.rate 0 := by
  have hsys := (isLinearSystemSol_iff_step (DCGraph.empty 2) w Nat.zero_lt_two _).mp
    (isLinearSystemSol_zFormula (DCGraph.empty 2) w Nat.zero_lt_two) 1
  have hre : (DCGraph.empty 2).rightEnd 1 = 1 := DCGraph.rightEnd_empty 1
  have hpre : (DCGraph.empty 2).prevRightEnd 1 = 0 := by
    rw [show (1 : Fin 2) = Fin.succ 0 from rfl, DCGraph.prevRightEnd_succ,
      DCGraph.rightEnd_empty]
    rfl
  have hempty : (Finset.univ.filter fun j : Fin 2 ↦ (1 : Fin 2) < j ∧ j ≤ 1) = ∅ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
      not_and]
    intro h1 h2
    exact (h1.trans_le h2).false
  rw [hre, hpre, hempty, Finset.sum_empty, sub_zero] at hsys
  change w.step 1 = (w.cum 1 - w.cum 0) * zFormula (DCGraph.empty 2) w Nat.zero_lt_two 0 +
    w.cum 0 * zFormula (DCGraph.empty 2) w Nat.zero_lt_two 1 at hsys
  rw [zFormula_empty_two_zero, ParamSpace.cum_zero, show (1 : Fin 2) = Fin.succ 0 from rfl,
    ParamSpace.cum_succ, Fin.castSucc_zero, ParamSpace.cum_zero,
    show (Fin.succ 0 : Fin 2) = 1 from rfl] at hsys
  have hp0 : w.rate 0 ≠ 0 := (w.rate_pos 0).ne'
  field_simp [hp0] at hsys ⊢
  linarith

private lemma zFormula_complete_two_zero (w : ParamSpace 2) :
    zFormula (DCGraph.complete 2) w Nat.zero_lt_two 0 =
      (w.cum 1 * w.step 0 + (w.cum 1 - w.cum 0) * w.step 1) / (w.cum 1) ^ 2 := by
  have h := zFormula_zero_complete w Nat.zero_lt_two
  rw [show (⟨0, Nat.zero_lt_two⟩ : Fin 2) = 0 from rfl,
    show (⟨2 - 1, Nat.sub_lt Nat.zero_lt_two Nat.one_pos⟩ : Fin 2) = 1 from rfl,
    Fin.sum_univ_two] at h
  simp only [Fin.val_zero, ParamSpace.pref_zero, sub_zero, Fin.val_one,
    show w.pref 1 = w.cum 0 from w.pref_succ_eq_cum 0] at h
  exact h

private lemma zFormula_complete_two_one (w : ParamSpace 2) :
    zFormula (DCGraph.complete 2) w Nat.zero_lt_two 1 = w.step 1 / w.cum 1 := by
  have hnot : (1 : Fin 2) ∉ reduxVertices (DCGraph.complete 2) := by
    rw [mem_reduxVertices_iff, show (1 : Fin 2) = Fin.succ 0 from rfl, DCGraph.prevRightEnd_succ,
      DCGraph.rightEnd_complete, DCGraph.rightEnd_complete]
    exact not_not.mpr rfl
  rw [zFormula_of_notMem_reduxVertices w Nat.zero_lt_two hnot,
    show (1 : Fin 2) = Fin.succ 0 from rfl, DCGraph.prevRightEnd_succ,
    DCGraph.rightEnd_complete]
  rfl

private lemma edgeZFormula_two_eq (G : DCGraph 2) (w : ParamSpace 2) :
    edgeZFormula G w Nat.zero_lt_two (DirectedEdge.mk' 0 1 (by decide)) =
      zFormula G w Nat.zero_lt_two 1 := by
  rw [edgeZFormula_eq_edgeZSum, edgeZSum_of_dst_eq_succ] <;> simp

/-- Region membership for `normTwoParam` in the empty two-vertex graph `DCGraph.empty 2`:
`normTwoParam a₁ p₁ ha₁ hp₁ ∈ P_⊥` if and only if $a_1 / (1 - a_1) \le p_1$. -/
theorem normTwoParam_mem_empty_iff {a₁ p₁ : ℝ} (ha₁ : a₁ ∈ Ioo (0 : ℝ) 1)
    (hp₁ : p₁ ∈ Ioo (0 : ℝ) 1) :
    normTwoParam a₁ p₁ ha₁ hp₁ ∈ paramRegion (DCGraph.empty 2) Nat.zero_lt_two ↔
      a₁ / (1 - a₁) ≤ p₁ := by
  let w := normTwoParam a₁ p₁ ha₁ hp₁
  rw [mem_paramRegion_iff_edgeRelCond]
  have hmax : EdgeRelCond (DCGraph.empty 2) w Nat.zero_lt_two
      (DCGraph.empty 2).maximalEdges (· > ·) := by
    rw [DCGraph.maximalEdges_empty]
    exact edgeRelCond_empty _ _ _ _
  rw [and_iff_right hmax, DCGraph.minimalMissingEdges_empty, edgeRelCond_le_iff]
  have he_iff : (∀ e ∈ (DCGraph.line 2).edges,
        zFormula (DCGraph.empty 2) w Nat.zero_lt_two ⟨0, Nat.zero_lt_two⟩ ≤
          edgeZFormula (DCGraph.empty 2) w Nat.zero_lt_two e) ↔
      zFormula (DCGraph.empty 2) w Nat.zero_lt_two 0 ≤
        edgeZFormula (DCGraph.empty 2) w Nat.zero_lt_two (DirectedEdge.mk' 0 1 (by decide)) := by
    refine ⟨fun h ↦ h _ (by simp), fun h e he ↦ ?_⟩
    have he_eq : e = DirectedEdge.mk' 0 1 (by decide) := by
      have hlt := Fin.lt_def.mp e.src_lt_dst
      have h0 : e.src.val < 2 := e.src.isLt
      have h1 : e.dst.val < 2 := e.dst.isLt
      apply DirectedEdge.ext
      · rw [DirectedEdge.src_mk']; exact Fin.ext (by omega)
      · rw [DirectedEdge.dst_mk']; exact Fin.ext (by omega)
    rwa [he_eq]
  rw [he_iff, edgeZFormula_two_eq, zFormula_empty_two_zero, zFormula_empty_two_one,
    normTwoParam_loc, normTwoParam_rate, normTwoParam_step]
  have h1a : 0 < 1 - a₁ := sub_pos.mpr ha₁.2
  have hp_ne : p₁ ≠ 0 := hp₁.1.ne'
  change a₁ / p₁ ≤ ((1 - a₁) - (1 - p₁) * (a₁ / p₁)) / p₁ ↔ a₁ / (1 - a₁) ≤ p₁
  rw [div_le_div_iff_of_pos_right hp₁.1, div_le_iff₀ h1a]
  have hdiff : (1 - a₁) - (1 - p₁) * (a₁ / p₁) - a₁ = (p₁ - a₁ * p₁ - a₁) / p₁ := by
    field_simp [hp_ne]; ring
  constructor <;> intro h
  · have hnn : 0 ≤ (p₁ - a₁ * p₁ - a₁) / p₁ := by rw [← hdiff]; linarith
    have hm := mul_nonneg hnn hp₁.1.le
    rw [div_mul_cancel₀ _ hp_ne] at hm
    linarith
  · rw [← sub_nonneg, hdiff]
    exact div_nonneg (by linarith) hp₁.1.le

/-- Region membership for `normTwoParam` in the complete two-vertex graph `DCGraph.complete 2`:
`normTwoParam a₁ p₁ ha₁ hp₁ ∈ P_{K_2}` if and only if $p_1 < a_1 / (1 - a_1)$. -/
theorem normTwoParam_mem_complete_iff {a₁ p₁ : ℝ} (ha₁ : a₁ ∈ Ioo (0 : ℝ) 1)
    (hp₁ : p₁ ∈ Ioo (0 : ℝ) 1) :
    normTwoParam a₁ p₁ ha₁ hp₁ ∈ paramRegion (DCGraph.complete 2) Nat.zero_lt_two ↔
      p₁ < a₁ / (1 - a₁) := by
  let w := normTwoParam a₁ p₁ ha₁ hp₁
  rw [mem_paramRegion_iff_edgeRelCond]
  have hmin : EdgeRelCond (DCGraph.complete 2) w Nat.zero_lt_two
      (DCGraph.complete 2).minimalMissingEdges (· ≤ ·) := by
    rw [DCGraph.minimalMissingEdges_complete]
    exact edgeRelCond_empty _ _ _ _
  rw [and_iff_left hmin, DCGraph.maximalEdges_complete, dite_eq_left (by decide),
    edgeRelCond_gt_iff]
  let e0 : DirectedEdge 2 :=
    DirectedEdge.mk' ⟨0, by decide⟩ ⟨2 - 1, by decide⟩ (Fin.lt_def.mpr (by decide))
  have he0_eq : e0 = DirectedEdge.mk' 0 1 (by decide) := rfl
  have hsingleton : (∀ e ∈ ({e0} : Finset (DirectedEdge 2)),
      edgeZFormula (DCGraph.complete 2) w Nat.zero_lt_two e <
        zFormula (DCGraph.complete 2) w Nat.zero_lt_two ⟨0, Nat.zero_lt_two⟩) ↔
      edgeZFormula (DCGraph.complete 2) w Nat.zero_lt_two (DirectedEdge.mk' 0 1 (by decide)) <
        zFormula (DCGraph.complete 2) w Nat.zero_lt_two 0 := by
    simp only [Finset.mem_singleton, forall_eq, he0_eq]; rfl
  rw [hsingleton, edgeZFormula_two_eq, zFormula_complete_two_zero, zFormula_complete_two_one,
    normTwoParam_step, normTwoParam_cum]
  have hlhs : (1 - a₁) / (1 : ℝ) = 1 - a₁ := div_one _
  have hrhs : ((1 : ℝ) * a₁ + (1 - p₁) * (1 - a₁)) / (1 : ℝ) ^ 2 = 1 - p₁ * (1 - a₁) := by ring
  change (1 - a₁) / (1 : ℝ) <
      ((1 : ℝ) * a₁ + (1 - p₁) * (1 - a₁)) / (1 : ℝ) ^ 2 ↔ p₁ < a₁ / (1 - a₁)
  rw [hlhs, hrhs, lt_div_iff₀ (sub_pos.mpr ha₁.2)]
  constructor <;> intro h <;> linarith

/-- Explicit piecewise rational front-speed formula for the normalized two-rule liquid bin model:
$1 / z_1(w) = (1 - p_1 (1 - a_1))^{-1}$ when $p_1 < a_1 / (1 - a_1)$, and $p_1 / a_1$ otherwise. -/
theorem inv_zParam_normTwoParam {a₁ p₁ : ℝ} (ha₁ : a₁ ∈ Ioo (0 : ℝ) 1)
    (hp₁ : p₁ ∈ Ioo (0 : ℝ) 1) :
    1 / zParam (normTwoParam a₁ p₁ ha₁ hp₁) Nat.zero_lt_two 0 =
      if p₁ < a₁ / (1 - a₁) then (1 - p₁ * (1 - a₁))⁻¹ else p₁ / a₁ := by
  let w := normTwoParam a₁ p₁ ha₁ hp₁
  change 1 / zParam w Nat.zero_lt_two 0 = _
  split_ifs with hlt
  · have hw : w ∈ paramRegion (DCGraph.complete 2) Nat.zero_lt_two :=
      (normTwoParam_mem_complete_iff ha₁ hp₁).mpr hlt
    rw [zParam_eq_zFormula_of_mem_paramRegion hw 0, zFormula_complete_two_zero, normTwoParam_step,
      normTwoParam_cum]
    have hval : ((1 : ℝ) * a₁ + (1 - p₁) * (1 - a₁)) / (1 : ℝ) ^ 2 = 1 - p₁ * (1 - a₁) := by ring
    change 1 / (((1 : ℝ) * a₁ + (1 - p₁) * (1 - a₁)) / (1 : ℝ) ^ 2) = _
    rw [hval, one_div]
  · have hw : w ∈ paramRegion (DCGraph.empty 2) Nat.zero_lt_two :=
      (normTwoParam_mem_empty_iff ha₁ hp₁).mpr (not_lt.mp hlt)
    rw [zParam_eq_zFormula_of_mem_paramRegion hw 0, zFormula_empty_two_zero, normTwoParam_loc,
      normTwoParam_rate]
    change 1 / (a₁ / p₁) = p₁ / a₁
    rw [one_div_div]

/-- When $1 / 2 \le a_1 < 1$, the front speed is given by $(1 - p_1 (1 - a_1))^{-1}$ on the entire
open interval $p_1 \in (0, 1)$. -/
theorem inv_zParam_normTwoParam_of_half_le {a₁ p₁ : ℝ} (ha₁ : a₁ ∈ Ioo (0 : ℝ) 1)
    (ha₁_ge : 1 / 2 ≤ a₁) (hp₁ : p₁ ∈ Ioo (0 : ℝ) 1) :
    1 / zParam (normTwoParam a₁ p₁ ha₁ hp₁) Nat.zero_lt_two 0 = (1 - p₁ * (1 - a₁))⁻¹ := by
  have hlt : p₁ < a₁ / (1 - a₁) :=
    hp₁.2.trans_le ((le_div_iff₀ (sub_pos.mpr ha₁.2)).mpr (by linarith))
  rw [inv_zParam_normTwoParam ha₁ hp₁, ite_eq_left hlt]

/-- Normalized two-rule front speed as a function of $p_1 \in \mathbb{R}$ (vanishing outside
$(0, 1)$). -/
noncomputable def normTwoSpeed (a₁ : ℝ) (ha₁ : a₁ ∈ Ioo (0 : ℝ) 1) (p₁ : ℝ) : ℝ :=
  if hp₁ : p₁ ∈ Ioo (0 : ℝ) 1 then
    (zParam (normTwoParam a₁ p₁ ha₁ hp₁) Nat.zero_lt_two 0)⁻¹
  else 0

/-- Definitional formula for `normTwoSpeed`. -/
theorem normTwoSpeed_def (a₁ : ℝ) (ha₁ : a₁ ∈ Ioo (0 : ℝ) 1) (p₁ : ℝ) :
    normTwoSpeed a₁ ha₁ p₁ =
      if hp₁ : p₁ ∈ Ioo (0 : ℝ) 1 then
        (zParam (normTwoParam a₁ p₁ ha₁ hp₁) Nat.zero_lt_two 0)⁻¹
      else 0 := by rfl

/-- Evaluation of `normTwoSpeed` inside $(0, 1)$. -/
theorem normTwoSpeed_of_mem {a₁ : ℝ} (ha₁ : a₁ ∈ Ioo (0 : ℝ) 1) {p₁ : ℝ}
    (hp₁ : p₁ ∈ Ioo (0 : ℝ) 1) :
    normTwoSpeed a₁ ha₁ p₁ = (zParam (normTwoParam a₁ p₁ ha₁ hp₁) Nat.zero_lt_two 0)⁻¹ := by
  rw [normTwoSpeed_def, dite_eq_left hp₁]

/-- Closed piecewise rational formula for `normTwoSpeed` on $(0, 1)$. -/
theorem normTwoSpeed_eq {a₁ : ℝ} (ha₁ : a₁ ∈ Ioo (0 : ℝ) 1) {p₁ : ℝ}
    (hp₁ : p₁ ∈ Ioo (0 : ℝ) 1) :
    normTwoSpeed a₁ ha₁ p₁ =
      if p₁ < a₁ / (1 - a₁) then (1 - p₁ * (1 - a₁))⁻¹ else p₁ / a₁ := by
  rw [normTwoSpeed_of_mem ha₁ hp₁, ← one_div, inv_zParam_normTwoParam ha₁ hp₁]

/-- Continuity of the normalized two-rule front speed `normTwoSpeed a₁ ha₁` on $(0, 1)$. -/
theorem continuousOn_normTwoSpeed {a₁ : ℝ} (ha₁ : a₁ ∈ Ioo (0 : ℝ) 1) :
    ContinuousOn (normTwoSpeed a₁ ha₁) (Ioo 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let φ : Ioo (0 : ℝ) 1 → ParamSpace 2 := fun p ↦ normTwoParam a₁ p.1 ha₁ p.2
  have hφ_cont : Continuous φ := by
    have hval : (fun p : Ioo (0 : ℝ) 1 ↦ (φ p).val) =
        fun p ↦ (![a₁, 1], ![p.1, 1 - p.1]) :=
      funext fun p ↦ normTwoParam_val_def a₁ p.1 ha₁ p.2
    have hφ_val : Continuous (fun p : Ioo (0 : ℝ) 1 ↦ (φ p).val) := by
      rw [hval]
      refine continuous_const.prodMk (continuous_pi fun i ↦ ?_)
      fin_cases i
      · exact continuous_subtype_val
      · exact continuous_const.sub continuous_subtype_val
    exact Continuous.subtype_mk hφ_val _
  have heq : (Ioo (0 : ℝ) 1).domRestrict (normTwoSpeed a₁ ha₁) =
      fun p : Ioo (0 : ℝ) 1 ↦ (zParam (φ p) Nat.zero_lt_two 0)⁻¹ := by
    ext p
    exact normTwoSpeed_of_mem ha₁ p.2
  rw [heq]
  exact ((continuous_zParam_apply Nat.zero_lt_two 0).comp hφ_cont).inv₀
    fun p ↦ (zParam_pos (φ p) Nat.zero_lt_two 0).ne'

/-- When $0 < a_1 < 1 / 2$, the critical point $p_1^c = a_1 / (1 - a_1)$ lies in $(0, 1)$ and the
normalized two-rule front speed `normTwoSpeed a₁ ha₁` is not differentiable at $p_1^c$. -/
theorem not_differentiableAt_normTwoSpeed_critical {a₁ : ℝ} (ha₁ : a₁ ∈ Ioo (0 : ℝ) 1)
    (ha₁_lt : a₁ < 1 / 2) :
    a₁ / (1 - a₁) ∈ Ioo (0 : ℝ) 1 ∧
      ¬ DifferentiableAt ℝ (normTwoSpeed a₁ ha₁) (a₁ / (1 - a₁)) := by
  let pc : ℝ := a₁ / (1 - a₁)
  have h1a : 0 < 1 - a₁ := sub_pos.mpr ha₁.2
  have hpc_mem : pc ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos ha₁.1 h1a, (div_lt_one h1a).mpr (by linarith)⟩
  refine ⟨hpc_mem, fun hdiff ↦ ?_⟩
  let L : ℝ := deriv (normTwoSpeed a₁ ha₁) pc
  have hL : HasDerivAt (normTwoSpeed a₁ ha₁) L pc := hdiff.hasDerivAt
  have hpc_val : normTwoSpeed a₁ ha₁ pc = (1 - a₁)⁻¹ := by
    rw [normTwoSpeed_eq ha₁ hpc_mem, ite_eq_right (lt_irrefl pc)]
    dsimp [pc]
    field_simp [ha₁.1.ne', h1a.ne']
  have hlin : HasDerivAt (fun x : ℝ ↦ 1 - x * (1 - a₁)) (-(1 - a₁)) pc := by
    simpa using ((hasDerivAt_id pc).mul_const (1 - a₁)).const_sub 1
  have hden_pc : 1 - pc * (1 - a₁) = 1 - a₁ := by
    dsimp [pc]; rw [div_mul_cancel₀ _ h1a.ne']
  have hg₁ : HasDerivAt (fun x : ℝ ↦ (1 - x * (1 - a₁))⁻¹) ((1 - a₁)⁻¹) pc := by
    have hinv := hlin.inv (by rw [hden_pc]; exact h1a.ne')
    convert hinv using 1
    rw [hden_pc]
    field_simp [h1a.ne']
  have hleft_eq : normTwoSpeed a₁ ha₁ =ᶠ[𝓝[<] pc] fun x : ℝ ↦ (1 - x * (1 - a₁))⁻¹ := by
    have hmem : Ioo 0 pc ∈ 𝓝[<] pc :=
      inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds hpc_mem.1)) self_mem_nhdsWithin
    filter_upwards [hmem] with x hx
    rw [normTwoSpeed_eq ha₁ ⟨hx.1, hx.2.trans hpc_mem.2⟩, ite_eq_left hx.2]
  have hL_left : L = (1 - a₁)⁻¹ := by
    have h1 := (hg₁.hasDerivWithinAt (s := Iio pc)).congr_of_eventuallyEq hleft_eq
      (by rw [hpc_val, hden_pc])
    exact (uniqueDiffWithinAt_Iio pc).eq_deriv (Iio pc) hL.hasDerivWithinAt h1
  have hg₂ : HasDerivAt (fun x : ℝ ↦ x / a₁) (a₁⁻¹) pc := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id pc).div_const a₁
  have hright_eq : normTwoSpeed a₁ ha₁ =ᶠ[𝓝[>] pc] fun x : ℝ ↦ x / a₁ := by
    have hmem : Ioo pc 1 ∈ 𝓝[>] pc :=
      inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hpc_mem.2))
    filter_upwards [hmem] with x hx
    rw [normTwoSpeed_eq ha₁ ⟨hpc_mem.1.trans hx.1, hx.2⟩, ite_eq_right (not_lt.mpr hx.1.le)]
  have hL_right : L = a₁⁻¹ := by
    have h2 := (hg₂.hasDerivWithinAt (s := Ioi pc)).congr_of_eventuallyEq hright_eq
      (by rw [hpc_val]; dsimp [pc]; field_simp [ha₁.1.ne', h1a.ne'])
    exact (uniqueDiffWithinAt_Ioi pc).eq_deriv (Ioi pc) hL.hasDerivWithinAt h2
  have heq_inv : (1 - a₁)⁻¹ = a₁⁻¹ := hL_left.symm.trans hL_right
  have heq_a : 1 - a₁ = a₁ := inv_inj.mp heq_inv
  linarith

end TwoRuleExample

end Papers.arxiv_2504_00301

end
