module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cameron Seth, "A Tolerant Independent Set
   Tester", arXiv:2503.21441, https://arxiv.org/abs/2503.21441. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2503_21441.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Degree Threshold and Initial Containment Lemmas

This module formalizes Section 4.3 (`sect:initialContainment`, `main.tex:549-653`) of Cameron Seth,
*A Tolerant Independent Set Tester* (`arXiv:2503.21441`):

* `Papers.arxiv_2503_21441.degree_threshold_existence`: Lemma `lem:degreeThresholdExistence`
  (`main.tex:559-563`), proved via exact step-function telescoping without dyadic rounding.
* `Papers.arxiv_2503_21441.mrr_lower_bound`: Equation `eqn:weakGCLProgress1` (`main.tex:584`),
  showing every step with `|E(C)| > ε n² / 4` achieves large maximum removal ratio.
* `Papers.arxiv_2503_21441.weak_containment`: Lemma `lem:weakContainment` (`main.tex:578-587`),
  establishing termination of Algorithm 1 together with the initial containment and fingerprint
  length bounds.
-/

public section

namespace Papers.arxiv_2503_21441

open SimpleGraph Finset

/-! ### Degree Threshold Existence (`lem:degreeThresholdExistence`) -/

section DegreeThreshold

variable {V : Type*}

/-- The set of vertices in `U` having strictly more than `d` neighbors in `W`. -/
noncomputable def highDegSet (G : SimpleGraph V) (U W : Finset V) (d : ℝ) : Finset V := by
  classical
  exact U.filter fun u ↦ d < (G.inducedDeg W u : ℝ)

/-- Membership characterization for `highDegSet`. -/
theorem mem_highDegSet_iff {G : SimpleGraph V} {U W : Finset V} {d : ℝ} {u : V} :
    u ∈ highDegSet G U W d ↔ u ∈ U ∧ d < (G.inducedDeg W u : ℝ) := by
  classical
  simp [highDegSet]

private theorem highDegSet_eq_of_Ico (G : SimpleGraph V) (U W : Finset V) {k : ℕ} {x : ℝ}
    (hkx : (k : ℝ) ≤ x) (hxk : x < (k : ℝ) + 1) :
    highDegSet G U W x = highDegSet G U W (k : ℝ) := by
  ext u
  rw [mem_highDegSet_iff, mem_highDegSet_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h; exact lt_of_le_of_lt hkx h
  · intro h
    have hnat : k < G.inducedDeg W u := by exact_mod_cast h
    have hge : (k : ℝ) + 1 ≤ (G.inducedDeg W u : ℝ) := by exact_mod_cast hnat
    linarith

private theorem sum_inducedDeg_eq_sum_highDegSet (G : SimpleGraph V) (U W : Finset V) :
    ∑ u ∈ U, G.inducedDeg W u = ∑ k ∈ Finset.range W.card, (highDegSet G U W (k : ℝ)).card := by
  classical
  have h1 : ∀ u ∈ U,
      G.inducedDeg W u = ∑ k ∈ Finset.range W.card, if k < G.inducedDeg W u then 1 else 0 := by
    intro u _
    have hle : G.inducedDeg W u ≤ W.card := G.inducedDeg_le_card W u
    rw [Finset.sum_boole, Nat.cast_id]
    have hfilt : (Finset.range W.card).filter (fun k ↦ k < G.inducedDeg W u) =
        Finset.range (G.inducedDeg W u) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hfilt, Finset.card_range]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_boole, Nat.cast_id]
  congr 1
  ext u
  rw [Finset.mem_filter, mem_highDegSet_iff]
  exact and_congr_right fun _ ↦ by norm_cast

private theorem one_sub_div_le_log_div {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (b - a) / b ≤ Real.log (b / a) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hlog := Real.log_le_sub_one_of_pos (div_pos ha hb)
  have hinv : Real.log (b / a) = -Real.log (a / b) := by
    rw [Real.log_div hb.ne' ha.ne', Real.log_div ha.ne' hb.ne']; ring
  have halg : 1 - a / b = (b - a) / b := by field_simp [hb.ne']
  rw [hinv, ← halg]
  linarith

private theorem one_sub_div_lt_log_div {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    (b - a) / b < Real.log (b / a) := by
  have hb : 0 < b := lt_trans ha hab
  have hne : a / b ≠ 1 := by
    intro h
    have : a = b := (div_eq_one_iff_eq hb.ne').mp h
    linarith
  have hlog := Real.log_lt_sub_one_of_pos (div_pos ha hb) hne
  have hinv : Real.log (b / a) = -Real.log (a / b) := by
    rw [Real.log_div hb.ne' ha.ne', Real.log_div ha.ne' hb.ne']; ring
  have halg : 1 - a / b = (b - a) / b := by field_simp [hb.ne']
  rw [hinv, ← halg]
  linarith

/-- Sharp natural-log version of `lem:degreeThresholdExistence`:
there exists `d ∈ [m_UW / (2 |U|), |W|]` such that at least
`m_UW / (2 d ln(2 |U| |W| / m_UW))` vertices in `U` have strictly more than `d` neighbors in `W`. -/
theorem degree_threshold_existence_ln (G : SimpleGraph V) (U W : Finset V)
    {mUW : ℝ} (hm : 0 < mUW)
    (hedges : mUW ≤ ∑ u ∈ U, (G.inducedDeg W u : ℝ)) :
    ∃ d : ℝ,
      mUW / (2 * (U.card : ℝ)) ≤ d ∧ d ≤ (W.card : ℝ) ∧
      mUW / (2 * d * Real.log (2 * (U.card : ℝ) * (W.card : ℝ) / mUW)) ≤
        ((highDegSet G U W d).card : ℝ) := by
  have hle_prod : ∑ u ∈ U, (G.inducedDeg W u : ℝ) ≤ (U.card : ℝ) * (W.card : ℝ) := by
    calc
      ∑ u ∈ U, (G.inducedDeg W u : ℝ)
          ≤ ∑ _u ∈ U, (W.card : ℝ) :=
            Finset.sum_le_sum fun u _ ↦ by exact_mod_cast G.inducedDeg_le_card W u
      _ = (U.card : ℝ) * (W.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hm_le : mUW ≤ (U.card : ℝ) * (W.card : ℝ) := hedges.trans hle_prod
  have hU_pos : (0 : ℝ) < (U.card : ℝ) := by
    by_contra h
    have hU0 : U.card = 0 := by
      have : (U.card : ℝ) ≤ 0 := le_of_not_gt h
      exact_mod_cast le_antisymm this (Nat.cast_nonneg _)
    rw [hU0, Nat.cast_zero, zero_mul] at hm_le
    linarith
  have hW_pos : (0 : ℝ) < (W.card : ℝ) := by
    by_contra h
    have hW0 : W.card = 0 := by
      have : (W.card : ℝ) ≤ 0 := le_of_not_gt h
      exact_mod_cast le_antisymm this (Nat.cast_nonneg _)
    rw [hW0, Nat.cast_zero, mul_zero] at hm_le
    linarith
  set d₀ : ℝ := mUW / (2 * (U.card : ℝ))
  have hd₀_pos : 0 < d₀ := div_pos hm (by positivity)
  have hd₀_lt_W : d₀ < (W.card : ℝ) := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  set L : ℝ := Real.log (2 * (U.card : ℝ) * (W.card : ℝ) / mUW)
  have harg_ge2 : (2 : ℝ) ≤ 2 * (U.card : ℝ) * (W.card : ℝ) / mUW := by
    rw [le_div_iff₀ hm]
    linarith
  have hL_pos : 0 < L := Real.log_pos (by linarith)
  set C : ℝ := mUW / (2 * L)
  have hC_pos : 0 < C := div_pos hm (by positivity)
  by_contra hno
  push Not at hno
  have hlt_all : ∀ d : ℝ, d₀ ≤ d → d ≤ (W.card : ℝ) → ((highDegSet G U W d).card : ℝ) < C / d := by
    intro d hd1 hd2
    have h := hno d hd1 hd2
    have heq : mUW / (2 * d * L) = C / d := by
      simp only [C]
      ring
    rwa [← heq]
  have hbound_interval : ∀ (k : ℕ) (a : ℝ), (k : ℝ) ≤ a → a < (k : ℝ) + 1 →
      d₀ ≤ a → (k : ℝ) + 1 ≤ (W.card : ℝ) →
      ((highDegSet G U W (k : ℝ)).card : ℝ) * ((k : ℝ) + 1) ≤ C := by
    intro k a hka hak ha_ge hkW
    by_contra hgt
    push Not at hgt
    have hf_pos : (0 : ℝ) < ((highDegSet G U W (k : ℝ)).card : ℝ) := by
      by_contra hf0
      have : ((highDegSet G U W (k : ℝ)).card : ℝ) ≤ 0 := le_of_not_gt hf0
      nlinarith [Nat.cast_nonneg (α := ℝ) (highDegSet G U W (k : ℝ)).card]
    let x : ℝ := max a (C / ((highDegSet G U W (k : ℝ)).card : ℝ))
    have hx_lt : x < (k : ℝ) + 1 := by
      apply max_lt hak
      rw [div_lt_iff₀ hf_pos]
      linarith
    have hx_ge_a : a ≤ x := le_max_left _ _
    have hx_ge_d0 : d₀ ≤ x := ha_ge.trans hx_ge_a
    have hx_le_W : x ≤ (W.card : ℝ) := hx_lt.le.trans hkW
    have hx_lt_C : ((highDegSet G U W x).card : ℝ) < C / x := hlt_all x hx_ge_d0 hx_le_W
    rw [highDegSet_eq_of_Ico G U W (hka.trans hx_ge_a) hx_lt] at hx_lt_C
    have hx_pos : 0 < x := lt_of_lt_of_le hd₀_pos hx_ge_d0
    rw [lt_div_iff₀ hx_pos] at hx_lt_C
    have hx_ge_C : C / ((highDegSet G U W (k : ℝ)).card : ℝ) ≤ x := le_max_right _ _
    have hmul : C ≤ ((highDegSet G U W (k : ℝ)).card : ℝ) * x := by
      have := mul_le_mul_of_nonneg_left hx_ge_C hf_pos.le
      rwa [mul_div_cancel₀ _ hf_pos.ne'] at this
    linarith
  set k₀ : ℕ := ⌊d₀⌋₊
  have hk₀_le : (k₀ : ℝ) ≤ d₀ := Nat.floor_le hd₀_pos.le
  have hd₀_lt_k₀1 : d₀ < (k₀ : ℝ) + 1 := Nat.lt_floor_add_one d₀
  have hk₀_lt_W : k₀ < W.card := by
    have : (k₀ : ℝ) < (W.card : ℝ) := lt_of_le_of_lt hk₀_le hd₀_lt_W
    exact_mod_cast this
  have hsum_cast :
      ∑ u ∈ U, (G.inducedDeg W u : ℝ) =
        ∑ k ∈ Finset.range W.card, ((highDegSet G U W (k : ℝ)).card : ℝ) := by
    exact_mod_cast sum_inducedDeg_eq_sum_highDegSet G U W
  have hsplit :
      ∑ k ∈ Finset.range W.card, ((highDegSet G U W (k : ℝ)).card : ℝ) =
        (∑ k ∈ Finset.range k₀, ((highDegSet G U W (k : ℝ)).card : ℝ)) +
          ((highDegSet G U W (k₀ : ℝ)).card : ℝ) +
          (∑ k ∈ Finset.Ico (k₀ + 1) W.card, ((highDegSet G U W (k : ℝ)).card : ℝ)) := by
    have h1 := (Finset.sum_range_add_sum_Ico
      (f := fun k ↦ ((highDegSet G U W (k : ℝ)).card : ℝ)) (Nat.succ_le_of_lt hk₀_lt_W)).symm
    rw [h1, Finset.sum_range_succ]
  have hpre :
      (∑ k ∈ Finset.range k₀, ((highDegSet G U W (k : ℝ)).card : ℝ)) +
          ((highDegSet G U W (k₀ : ℝ)).card : ℝ) * (d₀ - (k₀ : ℝ)) ≤
        (U.card : ℝ) * d₀ := by
    have hleU : ∀ k : ℕ, ((highDegSet G U W (k : ℝ)).card : ℝ) ≤ (U.card : ℝ) := by
      intro k
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ U)
    have h1 : ∑ k ∈ Finset.range k₀, ((highDegSet G U W (k : ℝ)).card : ℝ) ≤
        (k₀ : ℝ) * (U.card : ℝ) := by
      calc
        ∑ k ∈ Finset.range k₀, ((highDegSet G U W (k : ℝ)).card : ℝ)
            ≤ ∑ _k ∈ Finset.range k₀, (U.card : ℝ) := Finset.sum_le_sum fun k _ ↦ hleU k
        _ = (k₀ : ℝ) * (U.card : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h2 : ((highDegSet G U W (k₀ : ℝ)).card : ℝ) * (d₀ - (k₀ : ℝ)) ≤
        (U.card : ℝ) * (d₀ - (k₀ : ℝ)) :=
      mul_le_mul_of_nonneg_right (hleU k₀) (by linarith)
    linarith
  have hUd0 : (U.card : ℝ) * d₀ = mUW / 2 := by
    simp only [d₀]
    field_simp [hU_pos.ne']
  have htail_ge :
      mUW / 2 ≤
        ((highDegSet G U W (k₀ : ℝ)).card : ℝ) * ((k₀ : ℝ) + 1 - d₀) +
          ∑ k ∈ Finset.Ico (k₀ + 1) W.card, ((highDegSet G U W (k : ℝ)).card : ℝ) := by
    have hdecomp : ((highDegSet G U W (k₀ : ℝ)).card : ℝ) =
        ((highDegSet G U W (k₀ : ℝ)).card : ℝ) * (d₀ - (k₀ : ℝ)) +
          ((highDegSet G U W (k₀ : ℝ)).card : ℝ) * ((k₀ : ℝ) + 1 - d₀) := by ring
    linarith [hedges, hsum_cast, hsplit, hpre, hUd0, hdecomp]
  have hfirst_le :
      ((highDegSet G U W (k₀ : ℝ)).card : ℝ) * ((k₀ : ℝ) + 1 - d₀) <
        C * (Real.log ((k₀ : ℝ) + 1) - Real.log d₀) := by
    have hC1 : ((highDegSet G U W (k₀ : ℝ)).card : ℝ) * ((k₀ : ℝ) + 1) ≤ C :=
      hbound_interval k₀ d₀ hk₀_le hd₀_lt_k₀1 le_rfl (by exact_mod_cast Nat.succ_le_of_lt hk₀_lt_W)
    have hk1_pos : (0 : ℝ) < (k₀ : ℝ) + 1 := by positivity
    have hle1 : ((highDegSet G U W (k₀ : ℝ)).card : ℝ) * ((k₀ : ℝ) + 1 - d₀) ≤
        C * (((k₀ : ℝ) + 1 - d₀) / ((k₀ : ℝ) + 1)) := by
      have hsub_nn : 0 ≤ (k₀ : ℝ) + 1 - d₀ := by linarith
      have := mul_le_mul_of_nonneg_right ((le_div_iff₀ hk1_pos).mpr hC1) hsub_nn
      linarith [mul_div_assoc C ((k₀ : ℝ) + 1 - d₀) ((k₀ : ℝ) + 1),
        div_mul_eq_mul_div C ((k₀ : ℝ) + 1) ((k₀ : ℝ) + 1 - d₀)]
    have hlt2 : ((k₀ : ℝ) + 1 - d₀) / ((k₀ : ℝ) + 1) < Real.log (((k₀ : ℝ) + 1) / d₀) :=
      one_sub_div_lt_log_div hd₀_pos hd₀_lt_k₀1
    rw [Real.log_div hk1_pos.ne' hd₀_pos.ne'] at hlt2
    exact lt_of_le_of_lt hle1 (mul_lt_mul_of_pos_left hlt2 hC_pos)
  have hrest_le :
      ∑ k ∈ Finset.Ico (k₀ + 1) W.card, ((highDegSet G U W (k : ℝ)).card : ℝ) ≤
        C * (Real.log (W.card : ℝ) - Real.log ((k₀ : ℝ) + 1)) := by
    have hterm : ∀ k ∈ Finset.Ico (k₀ + 1) W.card,
        ((highDegSet G U W (k : ℝ)).card : ℝ) ≤
          C * (Real.log ((k : ℝ) + 1) - Real.log (k : ℝ)) := by
      intro k hk
      rcases Finset.mem_Ico.mp hk with ⟨hk1, hkW⟩
      have hk_ge_d0 : d₀ ≤ (k : ℝ) := by
        have : (k₀ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk1
        linarith
      have hCk : ((highDegSet G U W (k : ℝ)).card : ℝ) * ((k : ℝ) + 1) ≤ C :=
        hbound_interval k (k : ℝ) le_rfl (by linarith) hk_ge_d0
          (by exact_mod_cast Nat.succ_le_of_lt hkW)
      have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le hd₀_pos hk_ge_d0
      have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
      have hle1 : ((highDegSet G U W (k : ℝ)).card : ℝ) ≤ C * (1 / ((k : ℝ) + 1)) := by
        have := (le_div_iff₀ hk1_pos).mpr hCk
        linarith [mul_one_div C ((k : ℝ) + 1)]
      have hle2 : 1 / ((k : ℝ) + 1) ≤ Real.log (((k : ℝ) + 1) / (k : ℝ)) := by
        have h := one_sub_div_le_log_div hk_pos (by linarith : (k : ℝ) ≤ (k : ℝ) + 1)
        simpa using h
      rw [Real.log_div hk1_pos.ne' hk_pos.ne'] at hle2
      exact hle1.trans (mul_le_mul_of_nonneg_left hle2 hC_pos.le)
    have hteles :
        ∑ k ∈ Finset.Ico (k₀ + 1) W.card, (Real.log ((k : ℝ) + 1) - Real.log (k : ℝ)) =
          Real.log (W.card : ℝ) - Real.log ((k₀ : ℝ) + 1) := by
      have h := Finset.sum_Ico_sub (f := fun k : ℕ ↦ Real.log (k : ℝ)) (Nat.succ_le_of_lt hk₀_lt_W)
      simpa only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one] using h
    calc
      ∑ k ∈ Finset.Ico (k₀ + 1) W.card, ((highDegSet G U W (k : ℝ)).card : ℝ)
          ≤ ∑ k ∈ Finset.Ico (k₀ + 1) W.card,
              C * (Real.log ((k : ℝ) + 1) - Real.log (k : ℝ)) := Finset.sum_le_sum hterm
      _ = C * ∑ k ∈ Finset.Ico (k₀ + 1) W.card, (Real.log ((k : ℝ) + 1) - Real.log (k : ℝ)) := by
            rw [← Finset.mul_sum]
      _ = C * (Real.log (W.card : ℝ) - Real.log ((k₀ : ℝ) + 1)) := by rw [hteles]
  have hlog_eq : Real.log (W.card : ℝ) - Real.log d₀ = L := by
    rw [← Real.log_div hW_pos.ne' hd₀_pos.ne']
    simp only [L, d₀]
    congr 1
    field_simp [hU_pos.ne', hm.ne']
  have hCL : C * L = mUW / 2 := by
    simp only [C]
    field_simp [hL_pos.ne']
  have hadd : C * (Real.log ((k₀ : ℝ) + 1) - Real.log d₀) +
      C * (Real.log (W.card : ℝ) - Real.log ((k₀ : ℝ) + 1)) =
      C * (Real.log (W.card : ℝ) - Real.log d₀) := by ring
  rw [hlog_eq, hCL] at hadd
  linarith

/-- **Lemma `lem:degreeThresholdExistence` (`main.tex:559-563`)**:
If `∑ u ∈ U, |N(u) ∩ W| ≥ m_UW > 0`, then there exists `d ∈ [m_UW / (2 |U|), |W|]` such that
the number of vertices in `U` with strictly more than `d` neighbors in `W` is at least
`m_UW / (4 d log₂(2 |U| |W| / m_UW))`. -/
theorem degree_threshold_existence (G : SimpleGraph V) (U W : Finset V)
    {mUW : ℝ} (hm : 0 < mUW)
    (hedges : mUW ≤ ∑ u ∈ U, (G.inducedDeg W u : ℝ)) :
    ∃ d : ℝ,
      mUW / (2 * (U.card : ℝ)) ≤ d ∧ d ≤ (W.card : ℝ) ∧
      mUW / (4 * d * Real.logb 2 (2 * (U.card : ℝ) * (W.card : ℝ) / mUW)) ≤
        ((highDegSet G U W d).card : ℝ) := by
  obtain ⟨d, hd1, hd2, hcnt⟩ := degree_threshold_existence_ln G U W hm hedges
  refine ⟨d, hd1, hd2, le_trans ?_ hcnt⟩
  have hle_prod : ∑ u ∈ U, (G.inducedDeg W u : ℝ) ≤ (U.card : ℝ) * (W.card : ℝ) := by
    calc
      ∑ u ∈ U, (G.inducedDeg W u : ℝ)
          ≤ ∑ _u ∈ U, (W.card : ℝ) :=
            Finset.sum_le_sum fun u _ ↦ by exact_mod_cast G.inducedDeg_le_card W u
      _ = (U.card : ℝ) * (W.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hm_le : mUW ≤ (U.card : ℝ) * (W.card : ℝ) := hedges.trans hle_prod
  have hU_pos : (0 : ℝ) < (U.card : ℝ) := by
    by_contra h
    have hU0 : U.card = 0 := by
      exact_mod_cast le_antisymm (le_of_not_gt h) (Nat.cast_nonneg _)
    rw [hU0, Nat.cast_zero, zero_mul] at hm_le
    linarith
  have hd_pos : 0 < d := lt_of_lt_of_le (div_pos hm (by positivity)) hd1
  have harg : (2 : ℝ) ≤ 2 * (U.card : ℝ) * (W.card : ℝ) / mUW := by
    rw [le_div_iff₀ hm]; linarith
  have hln_pos : 0 < Real.log (2 * (U.card : ℝ) * (W.card : ℝ) / mUW) :=
    Real.log_pos (by linarith)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt2 : Real.log 2 < 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  rw [Real.logb]
  have hden : 2 * d * Real.log (2 * (U.card : ℝ) * (W.card : ℝ) / mUW) ≤
      4 * d * (Real.log (2 * (U.card : ℝ) * (W.card : ℝ) / mUW) / Real.log 2) := by
    have h1 : 2 ≤ 4 / Real.log 2 := by
      rw [le_div_iff₀ hlog2_pos]
      linarith
    have h2 : 4 * d * (Real.log (2 * (U.card : ℝ) * (W.card : ℝ) / mUW) / Real.log 2) =
        (4 / Real.log 2) * (d * Real.log (2 * (U.card : ℝ) * (W.card : ℝ) / mUW)) := by ring
    rw [h2]
    nlinarith [mul_pos hd_pos hln_pos]
  exact div_le_div_of_nonneg_left hm.le (by positivity) hden

end DegreeThreshold

/-! ### Initial Containment Lemma (`lem:weakContainment`) -/

section InitialContainment

variable {V : Type*} [Fintype V]

/-- Basic log inequality: for `0 < ε`, `0 < ρ ≤ 1`, `ε ≤ ρ² / 2`, we have `4 ≤ log₂(8 ρ / ε)`. -/
theorem four_le_logb_eight_rho_div_eps {ρ ε : ℝ}
    (hε : 0 < ε) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hερ : ε ≤ ρ ^ 2 / 2) :
    4 ≤ Real.logb 2 (8 * ρ / ε) := by
  have hge16 : (16 : ℝ) ≤ 8 * ρ / ε := by
    rw [le_div_iff₀ hε]
    nlinarith
  calc
    (4 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (4 : ℕ)) := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
    _ ≤ Real.logb 2 (8 * ρ / ε) :=
          Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num at hge16 ⊢; linarith)

/-- Natural-log vs base-2 log bound used in `lem:weakContainment`:
`Real.log (1 / ρ) + 2 ≤ Real.logb 2 (8 * ρ / ε)`. -/
theorem log_inv_rho_add_two_le_logb {ρ ε : ℝ}
    (hε : 0 < ε) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hερ : ε ≤ ρ ^ 2 / 2) :
    Real.log (1 / ρ) + 2 ≤ Real.logb 2 (8 * ρ / ε) := by
  have hge : 16 / ρ ≤ 8 * ρ / ε := by
    rw [div_le_div_iff₀ hρ0 hε]
    nlinarith
  have hlog_le : Real.logb 2 (16 / ρ) ≤ Real.logb 2 (8 * ρ / ε) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) hge
  have h16 : Real.logb 2 (16 / ρ) = 4 + Real.logb 2 (1 / ρ) := by
    have hmul : 16 / ρ = (2 : ℝ) ^ (4 : ℕ) * (1 / ρ) := by ring
    rw [hmul, Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]
    ring
  have hln_le_logb : Real.log (1 / ρ) ≤ Real.logb 2 (1 / ρ) := by
    rw [Real.logb]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog2_le1 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have hnn : 0 ≤ Real.log (1 / ρ) := Real.log_nonneg ((one_le_div hρ0).mpr hρ1)
    rw [le_div_iff₀ hlog2_pos]
    nlinarith
  linarith

/-- Equation `eqn:weakGCLProgress1` (`main.tex:584`): for any container `C` with
`|E(C)| > ε n² / 4`, the maximum removal ratio satisfies
`MRR_G(J, C) ≥ √ℓ * max(|C|, ρ n) / (16 log₂(8 ρ / ε) |J|)`. -/
theorem mrr_lower_bound {G : SimpleGraph V} {ρ ε ℓ : ℝ}
    (hε : 0 < ε) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hερ : ε ≤ ρ ^ 2 / 2) (hℓ : 256 ≤ ℓ)
    (hfar : IsEpsFar G (fun H ↦ HasRhoIndepSet H ρ) ε)
    {J C : Finset V} (hJ : J.Nonempty)
    (hJsparse : (inducedEdgeCount G J : ℝ) < (ε / (ℓ * ρ ^ 2)) * (J.card : ℝ) ^ 2)
    (hCedges : ε * (Fintype.card V : ℝ) ^ 2 / 4 < (inducedEdgeCount G C : ℝ)) :
    (Real.sqrt ℓ * max (C.card : ℝ) (ρ * (Fintype.card V : ℝ))) /
        (16 * Real.logb 2 (8 * ρ / ε) * (J.card : ℝ)) ≤
      mrr G ρ ε ℓ J C := by
  classical
  set n : ℝ := (Fintype.card V : ℝ)
  set M : ℝ := max (C.card : ℝ) (ρ * n)
  set L : ℝ := Real.logb 2 (8 * ρ / ε)
  have hL4 : 4 ≤ L := four_le_logb_eight_rho_div_eps hε hρ0 hρ1 hερ
  have hLpos : 0 < L := by linarith
  have hJpos : (0 : ℝ) < (J.card : ℝ) := by exact_mod_cast hJ.card_pos
  have hsqrtℓ : 16 ≤ Real.sqrt ℓ := by
    have h16 : (16 : ℝ) = Real.sqrt (16 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
    rw [h16]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsqrtℓ_pos : 0 < Real.sqrt ℓ := by linarith
  have hthresh_pos : 0 < stepThreshold ρ ε ℓ J := stepThreshold_pos hε hρ0 (by linarith) hJ
  have hCedge_ge : (ε / (4 * ρ ^ 2)) * M ^ 2 ≤ (inducedEdgeCount G C : ℝ) := by
    by_cases hCge : ρ * n ≤ (C.card : ℝ)
    · have hM : M = (C.card : ℝ) := max_eq_left hCge
      rw [hM]
      have hge := inducedEdgeCount_ge_of_isEpsFar hfar hε hρ0 hρ1 hCge
      have h4 : (ε / (4 * ρ ^ 2)) * (C.card : ℝ) ^ 2 ≤ (ε / ρ ^ 2) * (C.card : ℝ) ^ 2 := by
        have : 0 ≤ (ε / ρ ^ 2) * (C.card : ℝ) ^ 2 := by positivity
        have heq : (ε / (4 * ρ ^ 2)) * (C.card : ℝ) ^ 2 =
            ((ε / ρ ^ 2) * (C.card : ℝ) ^ 2) / 4 := by ring
        linarith
      exact h4.trans hge
    · have hM : M = ρ * n := max_eq_right (le_of_not_ge hCge)
      rw [hM]
      have heq : (ε / (4 * ρ ^ 2)) * (ρ * n) ^ 2 = ε * n ^ 2 / 4 := by
        field_simp [hρ0.ne']
      rw [heq]
      exact hCedges.le
  have hCcard_pos : (0 : ℝ) < (C.card : ℝ) := by
    by_contra h
    have hC0 : C = ∅ := Finset.card_eq_zero.mp (by
      exact_mod_cast le_antisymm (le_of_not_gt h) (Nat.cast_nonneg _))
    subst hC0
    simp only [inducedEdgeCount_empty, Nat.cast_zero] at hCedges
    have : 0 ≤ ε * n ^ 2 / 4 := by positivity
    linarith
  have hMpos : 0 < M := lt_of_lt_of_le hCcard_pos (le_max_left _ _)
  set mUW : ℝ := (ε / (4 * ρ ^ 2)) * M ^ 2
  have hmUW_pos : 0 < mUW := by positivity
  have hsum_deg : mUW ≤ ∑ u ∈ C, (G.inducedDeg C u : ℝ) := by
    have h2 : ∑ u ∈ C, (G.inducedDeg C u : ℝ) = 2 * (inducedEdgeCount G C : ℝ) := by
      exact_mod_cast (two_mul_inducedEdgeCount G C).symm
    linarith
  obtain ⟨d, hd1, hd2, hhigh⟩ := degree_threshold_existence G C C hmUW_pos hsum_deg
  have hd_pos : 0 < d := lt_of_lt_of_le (div_pos hmUW_pos (by positivity)) hd1
  have hlog_bound : Real.logb 2 (2 * (C.card : ℝ) * (C.card : ℝ) / mUW) ≤ L := by
    have hCM : (C.card : ℝ) ≤ M := le_max_left _ _
    have harg_le : 2 * (C.card : ℝ) * (C.card : ℝ) / mUW ≤ 8 * ρ / ε := by
      have hsq : (C.card : ℝ) * (C.card : ℝ) ≤ M ^ 2 := by nlinarith
      have h1 : 2 * (C.card : ℝ) * (C.card : ℝ) / mUW ≤ 2 * M ^ 2 / mUW :=
        div_le_div_of_nonneg_right (by linarith) hmUW_pos.le
      have h2 : 2 * M ^ 2 / mUW = 8 * ρ ^ 2 / ε := by
        simp only [mUW]
        field_simp [hρ0.ne', hε.ne', hMpos.ne']
        ring
      have h3 : 8 * ρ ^ 2 / ε ≤ 8 * ρ / ε := by
        apply div_le_div_of_nonneg_right _ hε.le
        nlinarith
      linarith
    exact Real.logb_le_logb_of_le (by norm_num) (by positivity) harg_le
  have hhigh_ge : (ε * M ^ 2) / (16 * ρ ^ 2 * d * L) ≤ ((highDegSet G C C d).card : ℝ) := by
    refine le_trans ?_ hhigh
    have hlog_pos : 0 < Real.logb 2 (2 * (C.card : ℝ) * (C.card : ℝ) / mUW) := by
      have hle2 : ∑ u ∈ C, (G.inducedDeg C u : ℝ) ≤ (C.card : ℝ) * (C.card : ℝ) := by
        calc
          ∑ u ∈ C, (G.inducedDeg C u : ℝ)
              ≤ ∑ _u ∈ C, (C.card : ℝ) :=
                Finset.sum_le_sum fun u _ ↦ by exact_mod_cast G.inducedDeg_le_card C u
          _ = (C.card : ℝ) * (C.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      have harg2 : (2 : ℝ) ≤ 2 * (C.card : ℝ) * (C.card : ℝ) / mUW := by
        rw [le_div_iff₀ hmUW_pos]; linarith
      exact Real.logb_pos (by norm_num) (by linarith)
    have hrew : (ε * M ^ 2) / (16 * ρ ^ 2 * d * L) = mUW / (4 * d * L) := by
      simp only [mUW]
      field_simp [hρ0.ne', hd_pos.ne', hLpos.ne']
      ring
    rw [hrew]
    exact div_le_div_of_nonneg_left hmUW_pos.le (by positivity) (by nlinarith)
  -- Case split on vertices in `J` with `> d` neighbors in `C`
  by_cases hcase1 : ∃ v ∈ J, d < (G.inducedDeg C v : ℝ) ∧
      (G.inducedDeg J v : ℝ) < stepThreshold ρ ε ℓ J
  · rcases hcase1 with ⟨v, hvJ, hdv, hdegJ⟩
    have hratio_le := stepRatio_down_le_mrr G ρ ε ℓ J C hvJ
    refine le_trans ?_ hratio_le
    rw [stepRatio_down, max_eq_right hdegJ.le]
    have hd_lb : (ε * M ^ 2) / (8 * ρ ^ 2 * (C.card : ℝ)) ≤ d := by
      have heq : mUW / (2 * (C.card : ℝ)) = (ε * M ^ 2) / (8 * ρ ^ 2 * (C.card : ℝ)) := by
        simp only [mUW]; ring
      rwa [← heq]
    have h1 : (Real.sqrt ℓ * M) / (8 * (J.card : ℝ)) ≤
        (G.inducedDeg C v : ℝ) / stepThreshold ρ ε ℓ J := by
      rw [div_le_div_iff₀ (by positivity) hthresh_pos]
      have hCM : (C.card : ℝ) ≤ M := le_max_left _ _
      have hstep : (Real.sqrt ℓ * M) * stepThreshold ρ ε ℓ J =
          (ε * M * (J.card : ℝ)) / ρ ^ 2 := by
        rw [stepThreshold_eq]
        field_simp [hsqrtℓ_pos.ne', hρ0.ne']
      rw [hstep]
      have hmul : (ε * M * (J.card : ℝ)) / ρ ^ 2 ≤ 8 * (J.card : ℝ) * d := by
        have h2 : (ε * M) / (8 * ρ ^ 2) ≤ d := by
          refine le_trans ?_ hd_lb
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hfac : 0 ≤ ε * M * (8 * ρ ^ 2) := by positivity
          calc
            ε * M * (8 * ρ ^ 2 * (C.card : ℝ)) = (ε * M * (8 * ρ ^ 2)) * (C.card : ℝ) := by ring
            _ ≤ (ε * M * (8 * ρ ^ 2)) * M := mul_le_mul_of_nonneg_left hCM hfac
            _ = ε * M ^ 2 * (8 * ρ ^ 2) := by ring
        have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 8 * (J.card : ℝ))
        have hlhs : 8 * (J.card : ℝ) * (ε * M / (8 * ρ ^ 2)) = (ε * M * (J.card : ℝ)) / ρ ^ 2 := by
          field_simp [hρ0.ne']
        linarith
      have hdv' : 8 * (J.card : ℝ) * d ≤ (G.inducedDeg C v : ℝ) * (8 * (J.card : ℝ)) := by
        have := mul_le_mul_of_nonneg_left hdv.le (by positivity : (0 : ℝ) ≤ 8 * (J.card : ℝ))
        linarith
      exact hmul.trans hdv'
    have h2 : (Real.sqrt ℓ * M) / (16 * L * (J.card : ℝ)) ≤
        (Real.sqrt ℓ * M) / (8 * (J.card : ℝ)) := by
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      have h8 : (8 : ℝ) ≤ 16 * L := by linarith
      have := mul_le_mul_of_nonneg_right h8 hJpos.le
      linarith
    exact h2.trans h1
  · by_cases hcase2 : ∃ v ∈ J, d < (G.inducedDeg C v : ℝ) ∧
        (G.inducedDeg J v : ℝ) ≤ (2 * d * (J.card : ℝ)) / (Real.sqrt ℓ * M)
    · rcases hcase2 with ⟨v, hvJ, hdv, hdegJ⟩
      have hdegJ_ge : stepThreshold ρ ε ℓ J ≤ (G.inducedDeg J v : ℝ) := by
        by_contra hlt
        exact hcase1 ⟨v, hvJ, hdv, lt_of_not_ge hlt⟩
      have hratio_le := stepRatio_down_le_mrr G ρ ε ℓ J C hvJ
      refine le_trans ?_ hratio_le
      rw [stepRatio_down, max_eq_left hdegJ_ge]
      have hdegJ_pos : 0 < (G.inducedDeg J v : ℝ) := lt_of_lt_of_le hthresh_pos hdegJ_ge
      have h1 : (Real.sqrt ℓ * M) / (2 * (J.card : ℝ)) ≤
          (G.inducedDeg C v : ℝ) / (G.inducedDeg J v : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hdegJ_pos]
        have hmul := mul_le_mul_of_nonneg_left hdegJ (by positivity : (0 : ℝ) ≤ Real.sqrt ℓ * M)
        rw [mul_div_cancel₀ _ (by positivity)] at hmul
        have hdv' : 2 * d * (J.card : ℝ) ≤ (G.inducedDeg C v : ℝ) * (2 * (J.card : ℝ)) := by
          have := mul_le_mul_of_nonneg_right hdv.le (by positivity : (0 : ℝ) ≤ 2 * (J.card : ℝ))
          linarith
        exact hmul.trans hdv'
      have h2 : (Real.sqrt ℓ * M) / (16 * L * (J.card : ℝ)) ≤
          (Real.sqrt ℓ * M) / (2 * (J.card : ℝ)) := by
        refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
        have h2L : (2 : ℝ) ≤ 16 * L := by linarith
        have := mul_le_mul_of_nonneg_right h2L hJpos.le
        linarith
      exact h2.trans h1
    · -- Case 3: every vertex in `J_gt := highDegSet G J C d` has high degree in `G[J]`
      set Jgt : Finset V := highDegSet G J C d
      have hJgt_deg : ∀ v ∈ Jgt, (2 * d * (J.card : ℝ)) / (Real.sqrt ℓ * M) <
          (G.inducedDeg J v : ℝ) := by
        intro v hv
        rcases mem_highDegSet_iff.mp hv with ⟨hvJ, hdv⟩
        by_contra hle
        exact hcase2 ⟨v, hvJ, hdv, le_of_not_gt hle⟩
      have hJgt_card : (Jgt.card : ℝ) ≤ (ε * M * (J.card : ℝ)) / (Real.sqrt ℓ * ρ ^ 2 * d) := by
        have hsum_le : ∑ v ∈ Jgt, (G.inducedDeg J v : ℝ) ≤ 2 * (inducedEdgeCount G J : ℝ) := by
          have h2 : ∑ v ∈ J, (G.inducedDeg J v : ℝ) = 2 * (inducedEdgeCount G J : ℝ) := by
            exact_mod_cast (two_mul_inducedEdgeCount G J).symm
          rw [← h2]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ J)
            (fun _ _ _ ↦ Nat.cast_nonneg _)
        have hsum_ge : (Jgt.card : ℝ) * ((2 * d * (J.card : ℝ)) / (Real.sqrt ℓ * M)) ≤
            ∑ v ∈ Jgt, (G.inducedDeg J v : ℝ) := by
          calc
            (Jgt.card : ℝ) * ((2 * d * (J.card : ℝ)) / (Real.sqrt ℓ * M))
                = ∑ _v ∈ Jgt, ((2 * d * (J.card : ℝ)) / (Real.sqrt ℓ * M)) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ v ∈ Jgt, (G.inducedDeg J v : ℝ) :=
                  Finset.sum_le_sum fun v hv ↦ (hJgt_deg v hv).le
        have hcomb : (Jgt.card : ℝ) * ((2 * d * (J.card : ℝ)) / (Real.sqrt ℓ * M)) ≤
            2 * ((ε / (ℓ * ρ ^ 2)) * (J.card : ℝ) ^ 2) := by
          linarith [hJsparse]
        rw [le_div_iff₀ (by positivity)]
        have hsq : Real.sqrt ℓ * Real.sqrt ℓ = ℓ := Real.mul_self_sqrt (by linarith)
        have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : (0 : ℝ) ≤ Real.sqrt ℓ * M)
        have hlhs_eq : Real.sqrt ℓ * M *
            ((Jgt.card : ℝ) * (2 * d * (J.card : ℝ) / (Real.sqrt ℓ * M))) =
            (2 * (J.card : ℝ)) * ((Jgt.card : ℝ) * d) := by
          field_simp [hsqrtℓ_pos.ne', hMpos.ne']
        have hrhs_eq : Real.sqrt ℓ * M * (2 * (ε / (ℓ * ρ ^ 2) * (J.card : ℝ) ^ 2)) =
            (2 * (J.card : ℝ)) * ((ε * M * (J.card : ℝ)) / (Real.sqrt ℓ * ρ ^ 2)) := by
          have hℓpos : (0 : ℝ) < ℓ := by linarith
          field_simp [hsqrtℓ_pos.ne', hℓpos.ne', hρ0.ne']
          ring_nf
          rw [Real.sq_sqrt (by linarith)]
        rw [hlhs_eq, hrhs_eq] at hmul
        have hcancel := le_of_mul_le_mul_left hmul (by positivity : (0 : ℝ) < 2 * (J.card : ℝ))
        have hfin : (Jgt.card : ℝ) * (Real.sqrt ℓ * ρ ^ 2 * d) =
            (Real.sqrt ℓ * ρ ^ 2) * ((Jgt.card : ℝ) * d) := by ring
        rw [hfin]
        have := mul_le_mul_of_nonneg_left hcancel (by positivity : (0 : ℝ) ≤ Real.sqrt ℓ * ρ ^ 2)
        rwa [mul_div_cancel₀ _ (by positivity)] at this
      have hJgt_lt_J : Jgt.card < J.card := by
        have hle_half : (Jgt.card : ℝ) ≤ (J.card : ℝ) / 2 := by
          refine hJgt_card.trans ?_
          have hd_lb : (ε * M ^ 2) / (8 * ρ ^ 2 * (C.card : ℝ)) ≤ d := by
            have heq : mUW / (2 * (C.card : ℝ)) = (ε * M ^ 2) / (8 * ρ ^ 2 * (C.card : ℝ)) := by
              simp only [mUW]; ring
            rwa [← heq]
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have h1 : (ε * M) / (8 * ρ ^ 2) ≤ d := by
            refine le_trans ?_ hd_lb
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have hCM : (C.card : ℝ) ≤ M := le_max_left _ _
            have hfac : 0 ≤ ε * M * (8 * ρ ^ 2) := by positivity
            calc
              ε * M * (8 * ρ ^ 2 * (C.card : ℝ)) = (ε * M * (8 * ρ ^ 2)) * (C.card : ℝ) := by ring
              _ ≤ (ε * M * (8 * ρ ^ 2)) * M := mul_le_mul_of_nonneg_left hCM hfac
              _ = ε * M ^ 2 * (8 * ρ ^ 2) := by ring
          have h2 : 2 * (ε * M) ≤ Real.sqrt ℓ * ρ ^ 2 * d := by
            have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 16 * ρ ^ 2)
            have hlhs : 16 * ρ ^ 2 * (ε * M / (8 * ρ ^ 2)) = 2 * (ε * M) := by
              field_simp [hρ0.ne']; ring
            have h4 : 16 * ρ ^ 2 * d ≤ Real.sqrt ℓ * ρ ^ 2 * d := by gcongr
            linarith
          have h5 : ε * M * (J.card : ℝ) * 2 = (2 * (ε * M)) * (J.card : ℝ) := by ring
          have h6 : (J.card : ℝ) * (Real.sqrt ℓ * ρ ^ 2 * d) =
              (Real.sqrt ℓ * ρ ^ 2 * d) * (J.card : ℝ) := by ring
          rw [h5, h6]
          exact mul_le_mul_of_nonneg_right h2 hJpos.le
        have : (Jgt.card : ℝ) < (J.card : ℝ) := by linarith
        exact_mod_cast this
      let Jle : Finset V := J \ Jgt
      have hJle_ne : Jle.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hsub : J ⊆ Jgt := Finset.sdiff_eq_empty_iff_subset.mp hemp
        have := Finset.card_le_card hsub
        omega
      obtain ⟨v, hv_mem, hv_max⟩ := Finset.exists_max_image Jle (fun u ↦ G.inducedDeg C u) hJle_ne
      have hvJ : v ∈ J := (Finset.mem_sdiff.mp hv_mem).1
      have hv_le_d : (G.inducedDeg C v : ℝ) ≤ d := by
        have hnot : v ∉ Jgt := (Finset.mem_sdiff.mp hv_mem).2
        rw [mem_highDegSet_iff] at hnot
        push Not at hnot
        exact hnot hvJ
      have hC_sub : highDegSet G C C d ⊆ higherDegSet G C v := by
        intro u hu
        rcases mem_highDegSet_iff.mp hu with ⟨huC, hdu⟩
        rw [mem_higherDegSet_iff]
        refine ⟨huC, ?_⟩
        exact_mod_cast lt_of_le_of_lt hv_le_d hdu
      have hJ_sub : higherDegSet G C v ∩ J ⊆ Jgt := by
        intro u hu
        rcases Finset.mem_inter.mp hu with ⟨huH, huJ⟩
        have hgt_v : G.inducedDeg C v < G.inducedDeg C u := (mem_higherDegSet_iff.mp huH).2
        by_contra hnot
        have hu_le : u ∈ Jle := Finset.mem_sdiff.mpr ⟨huJ, hnot⟩
        have := hv_max u hu_le
        omega
      have hnum_ge : (ε * M ^ 2) / (16 * ρ ^ 2 * d * L) ≤ ((higherDegSet G C v).card : ℝ) :=
        hhigh_ge.trans (by exact_mod_cast Finset.card_le_card hC_sub)
      have hden_le : ((higherDegSet G C v ∩ J).card : ℝ) ≤
          (ε * M * (J.card : ℝ)) / (Real.sqrt ℓ * ρ ^ 2 * d) :=
        (by exact_mod_cast Finset.card_le_card hJ_sub : ((higherDegSet G C v ∩ J).card : ℝ) ≤
          (Jgt.card : ℝ)).trans hJgt_card
      have hratio_le := stepRatio_up_le_mrr G ρ ε ℓ J C hvJ
      refine le_trans ?_ hratio_le
      rw [stepRatio_up]
      have hmax_pos : 0 < max ((higherDegSet G C v ∩ J).card : ℝ) (stepThreshold ρ ε ℓ J) :=
        lt_of_lt_of_le hthresh_pos (le_max_right _ _)
      rw [div_le_div_iff₀ (by positivity) hmax_pos]
      have hboth : max ((higherDegSet G C v ∩ J).card : ℝ) (stepThreshold ρ ε ℓ J) ≤
          max ((ε * M * (J.card : ℝ)) / (Real.sqrt ℓ * ρ ^ 2 * d)) (stepThreshold ρ ε ℓ J) :=
        max_le_max_right _ hden_le
      have hmax_bound :
          (Real.sqrt ℓ * M) *
              max ((ε * M * (J.card : ℝ)) / (Real.sqrt ℓ * ρ ^ 2 * d)) (stepThreshold ρ ε ℓ J) ≤
            (16 * L * (J.card : ℝ)) * ((ε * M ^ 2) / (16 * ρ ^ 2 * d * L)) := by
        rw [mul_max_of_nonneg _ _ (by positivity)]
        apply max_le
        · have heq : (Real.sqrt ℓ * M) * ((ε * M * (J.card : ℝ)) / (Real.sqrt ℓ * ρ ^ 2 * d)) =
              (16 * L * (J.card : ℝ)) * ((ε * M ^ 2) / (16 * ρ ^ 2 * d * L)) := by
            field_simp [hsqrtℓ_pos.ne', hρ0.ne', hd_pos.ne', hLpos.ne']
          exact heq.le
        · have hd_le_M : d ≤ M := hd2.trans (le_max_left _ _)
          have h1 : (Real.sqrt ℓ * M) * stepThreshold ρ ε ℓ J =
              (ε * M * (J.card : ℝ)) / ρ ^ 2 := by
            rw [stepThreshold_eq]
            field_simp [hsqrtℓ_pos.ne', hρ0.ne']
          have h2 : (16 * L * (J.card : ℝ)) * ((ε * M ^ 2) / (16 * ρ ^ 2 * d * L)) =
              (ε * M ^ 2 * (J.card : ℝ)) / (ρ ^ 2 * d) := by
            field_simp [hρ0.ne', hd_pos.ne', hLpos.ne']
          rw [h1, h2, div_le_div_iff₀ (by positivity) (by positivity)]
          have h3 : ε * M * (J.card : ℝ) * (ρ ^ 2 * d) =
              (ε * M * (J.card : ℝ) * ρ ^ 2) * d := by ring
          have h4 : ε * M ^ 2 * (J.card : ℝ) * ρ ^ 2 =
              (ε * M * (J.card : ℝ) * ρ ^ 2) * M := by ring
          rw [h3, h4]
          exact mul_le_mul_of_nonneg_left hd_le_M (by positivity)
      calc
        Real.sqrt ℓ * M * max ((higherDegSet G C v ∩ J).card : ℝ) (stepThreshold ρ ε ℓ J)
            ≤ Real.sqrt ℓ * M *
                max ((ε * M * (J.card : ℝ)) / (Real.sqrt ℓ * ρ ^ 2 * d))
                  (stepThreshold ρ ε ℓ J) := mul_le_mul_of_nonneg_left hboth (by positivity)
        _ ≤ 16 * L * (J.card : ℝ) * ((ε * M ^ 2) / (16 * ρ ^ 2 * d * L)) := hmax_bound
        _ ≤ 16 * L * (J.card : ℝ) * ((higherDegSet G C v).card : ℝ) :=
              mul_le_mul_of_nonneg_left hnum_ge (by positivity)
        _ = ((higherDegSet G C v).card : ℝ) * (16 * L * (J.card : ℝ)) := by ring

end InitialContainment

section StepProgress

variable {V : Type*}

/-- Single-step progress bound (`main.tex:621`): for `step := chooseBestStep G ρ ε ℓ J C hJ`,
the number of vertices removed from `C` is at least
`MRR_G(J, C) * max(|(C ∩ J) \ (C' ∩ J)|, stepThreshold ρ ε ℓ J)`. -/
theorem step_progress_of_chooseBestStep [DecidableEq V] (G : SimpleGraph V) (ρ ε ℓ : ℝ)
    {J : Finset V} (hJ : J.Nonempty) (C : Finset V)
    (hε : 0 < ε) (hρ0 : 0 < ρ) (hℓ : 0 < ℓ) :
    mrr G ρ ε ℓ J C *
        max (((C ∩ J).card - (applyOp G C (chooseBestStep G ρ ε ℓ J C hJ) ∩ J).card : ℕ) : ℝ)
          (stepThreshold ρ ε ℓ J) ≤
      ((C.card - (applyOp G C (chooseBestStep G ρ ε ℓ J C hJ)).card : ℕ) : ℝ) := by
  have hthresh_pos : 0 < stepThreshold ρ ε ℓ J := stepThreshold_pos hε hρ0 hℓ hJ
  set step := chooseBestStep G ρ ε ℓ J C hJ
  have hspec : stepRatio G ρ ε ℓ J C step = mrr G ρ ε ℓ J C :=
    stepRatio_chooseBestStep G ρ ε ℓ hJ C
  have hJrem := card_inter_sub_applyOp_le G J C step
  rcases hstep : step with ⟨v, op⟩
  rw [hstep] at hspec hJrem
  cases op with
  | down =>
    rw [stepRatio_down] at hspec
    have hden_pos : 0 < max (G.inducedDeg J v : ℝ) (stepThreshold ρ ε ℓ J) :=
      lt_of_lt_of_le hthresh_pos (le_max_right _ _)
    have hnum_eq : ((C.card - (applyOp G C (v, StepOp.down)).card : ℕ) : ℝ) =
        (G.inducedDeg C v : ℝ) := by
      rw [card_applyOp_down]
      have hle : G.inducedDeg C v ≤ C.card := G.inducedDeg_le_card C v
      have : C.card - (C.card - G.inducedDeg C v) = G.inducedDeg C v := by omega
      rw [this]
    have hmrr_nn : 0 ≤ mrr G ρ ε ℓ J C := by
      rw [← hspec]; positivity
    have hmax_le :
        max (((C ∩ J).card - (applyOp G C (v, StepOp.down) ∩ J).card : ℕ) : ℝ)
            (stepThreshold ρ ε ℓ J) ≤
          max (G.inducedDeg J v : ℝ) (stepThreshold ρ ε ℓ J) :=
      max_le_max_right _ (by exact_mod_cast hJrem)
    calc
      mrr G ρ ε ℓ J C *
          max (((C ∩ J).card - (applyOp G C (v, StepOp.down) ∩ J).card : ℕ) : ℝ)
            (stepThreshold ρ ε ℓ J)
          ≤ mrr G ρ ε ℓ J C * max (G.inducedDeg J v : ℝ) (stepThreshold ρ ε ℓ J) :=
            mul_le_mul_of_nonneg_left hmax_le hmrr_nn
      _ = (G.inducedDeg C v : ℝ) := by
            rw [← hspec, div_mul_cancel₀ _ hden_pos.ne']
      _ = ((C.card - (applyOp G C (v, StepOp.down)).card : ℕ) : ℝ) := hnum_eq.symm
  | up =>
    rw [stepRatio_up] at hspec
    have hden_pos :
        0 < max (((higherDegSet G C v ∩ J).card : ℕ) : ℝ) (stepThreshold ρ ε ℓ J) :=
      lt_of_lt_of_le hthresh_pos (le_max_right _ _)
    have hnum_eq : ((C.card - (applyOp G C (v, StepOp.up)).card : ℕ) : ℝ) =
        ((higherDegSet G C v).card : ℝ) := by
      rw [card_applyOp_up]
      have hle : (higherDegSet G C v).card ≤ C.card :=
        Finset.card_le_card (higherDegSet_subset G C v)
      have : C.card - (C.card - (higherDegSet G C v).card) = (higherDegSet G C v).card := by omega
      rw [this]
    have hJrem_cast :
        (((C ∩ J).card - (applyOp G C (v, StepOp.up) ∩ J).card : ℕ) : ℝ) =
          ((higherDegSet G C v ∩ J).card : ℝ) := by
      exact_mod_cast hJrem
    rw [hJrem_cast, ← hspec, div_mul_cancel₀ _ hden_pos.ne', hnum_eq]

end StepProgress

section InitialContainmentPost

variable {V : Type*} [Fintype V]

/-- Termination of Algorithm 1 (`alg:Fingerprint`): the final container has at most `ε n² / 4`
edges. -/
theorem fingerprintGen_final_edgeCount_le {G : SimpleGraph V} {ρ ε ℓ : ℝ}
    (hε : 0 < ε) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hερ : ε ≤ ρ ^ 2 / 2) (hℓ : 256 ≤ ℓ)
    (hfar : IsEpsFar G (fun H ↦ HasRhoIndepSet H ρ) ε)
    {J : Finset V} (hJ : J.Nonempty)
    (hJsparse : (inducedEdgeCount G J : ℝ) < (ε / (ℓ * ρ ^ 2)) * (J.card : ℝ) ^ 2) :
    (inducedEdgeCount G
      (containerAt G Finset.univ (fingerprintGen G ρ ε ℓ J hJ)
        (fingerprintGen G ρ ε ℓ J hJ).length) : ℝ) ≤
      ε * (Fintype.card V : ℝ) ^ 2 / 4 := by
  classical
  refine fingerprintGen_final_edgeCount_le_of_shrink G ρ ε ℓ hJ ?_
  intro C hCedges
  have hmrr := mrr_lower_bound hε hρ0 hρ1 hερ hℓ hfar hJ hJsparse hCedges
  have hprog := step_progress_of_chooseBestStep G ρ ε ℓ hJ C hε hρ0 (by linarith)
  have hCpos : 0 < C.card := by
    by_contra h0
    have hCe : C = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hCe
    simp only [inducedEdgeCount_empty, Nat.cast_zero] at hCedges
    have : 0 ≤ ε * (Fintype.card V : ℝ) ^ 2 / 4 := by positivity
    linarith
  have hLpos : 0 < Real.logb 2 (8 * ρ / ε) :=
    lt_of_lt_of_le (by norm_num) (four_le_logb_eight_rho_div_eps hε hρ0 hρ1 hερ)
  have hJpos : (0 : ℝ) < (J.card : ℝ) := by exact_mod_cast hJ.card_pos
  have hMpos : 0 < max (C.card : ℝ) (ρ * (Fintype.card V : ℝ)) :=
    lt_of_lt_of_le (by exact_mod_cast hCpos) (le_max_left _ _)
  have hsqrt_pos : 0 < Real.sqrt ℓ := Real.sqrt_pos.mpr (by linarith)
  have hmrr_pos : 0 < mrr G ρ ε ℓ J C := lt_of_lt_of_le (by positivity) hmrr
  have hthresh_pos : 0 < stepThreshold ρ ε ℓ J := stepThreshold_pos hε hρ0 (by linarith) hJ
  have hrem_pos : (0 : ℝ) <
      ((C.card - (applyOp G C (chooseBestStep G ρ ε ℓ J C hJ)).card : ℕ) : ℝ) :=
    lt_of_lt_of_le (mul_pos hmrr_pos (lt_of_lt_of_le hthresh_pos (le_max_right _ _))) hprog
  have hrem_nat : 0 < C.card - (applyOp G C (chooseBestStep G ρ ε ℓ J C hJ)).card := by
    exact_mod_cast hrem_pos
  omega

/-- Post-threshold telescoping bound (used in both `lem:weakContainment` and `lem:GCL`):
summing over steps `k` with `t₀ ≤ k < F.length` yields upper bounds on both the fraction of `J`
removed and the number of steps `F.length - t₀` in terms of `(|C_{t₀}| - |C_{|F|}|) / (ρ n)`. -/
theorem post_threshold_bounds [DecidableEq V] {G : SimpleGraph V} {ρ ε ℓ : ℝ}
    (hε : 0 < ε) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hερ : ε ≤ ρ ^ 2 / 2) (hℓ : 256 ≤ ℓ)
    (hfar : IsEpsFar G (fun H ↦ HasRhoIndepSet H ρ) ε)
    {J : Finset V} (hJ : J.Nonempty)
    (hJsparse : (inducedEdgeCount G J : ℝ) < (ε / (ℓ * ρ ^ 2)) * (J.card : ℝ) ^ 2)
    (t₀ : ℕ) (ht₀ : t₀ ≤ (fingerprintGen G ρ ε ℓ J hJ).length) :
    let F := fingerprintGen G ρ ε ℓ J hJ
    let C := containerAt G Finset.univ F
    let L := Real.logb 2 (8 * ρ / ε)
    let gap := ((C t₀).card - (C F.length).card : ℝ)
    (Real.sqrt ℓ / (16 * L)) * (((C t₀ ∩ J).card - (C F.length ∩ J).card : ℕ) : ℝ) /
        (J.card : ℝ) * (ρ * (Fintype.card V : ℝ)) ≤ gap ∧
    ((F.length - t₀ : ℕ) : ℝ) * (ε / (16 * L * ρ ^ 2)) * (ρ * (Fintype.card V : ℝ)) ≤ gap := by
  intro F C L gap
  have hLpos : 0 < L :=
    lt_of_lt_of_le (by norm_num) (four_le_logb_eight_rho_div_eps hε hρ0 hρ1 hερ)
  have hJpos : (0 : ℝ) < (J.card : ℝ) := by exact_mod_cast hJ.card_pos
  have hsqrt_pos : 0 < Real.sqrt ℓ := Real.sqrt_pos.mpr (by linarith)
  have hstep : ∀ k ∈ Finset.Ico t₀ F.length,
      (Real.sqrt ℓ / (16 * L)) *
          (max ((((C k ∩ J).card - (C (k + 1) ∩ J).card : ℕ) : ℝ) / (J.card : ℝ))
            (ε / (Real.sqrt ℓ * ρ ^ 2))) * (ρ * (Fintype.card V : ℝ)) ≤
        ((C k).card : ℝ) - ((C (k + 1)).card : ℝ) := by
    intro k hk
    have hk_lt : k < F.length := (Finset.mem_Ico.mp hk).2
    have hspec := fingerprintGen_step_spec G ρ ε ℓ hJ k hk_lt
    have hmrr := mrr_lower_bound hε hρ0 hρ1 hερ hℓ hfar hJ hJsparse hspec.1
    have hprog := step_progress_of_chooseBestStep G ρ ε ℓ hJ (C k) hε hρ0 (by linarith)
    have hsucc : C (k + 1) = applyOp G (C k) (chooseBestStep G ρ ε ℓ J (C k) hJ) := by
      change containerAt G Finset.univ F (k + 1) = _
      rw [containerAt_succ G Finset.univ F hk_lt, hspec.2]
    rw [← hsucc] at hprog
    have hle_sub : (C (k + 1)).card ≤ (C k).card :=
      Finset.card_le_card (containerAt_antitone G Finset.univ F (Nat.le_succ k))
    have hsub_cast : (((C k).card - (C (k + 1)).card : ℕ) : ℝ) =
        ((C k).card : ℝ) - ((C (k + 1)).card : ℝ) := Nat.cast_sub hle_sub
    rw [hsub_cast] at hprog
    have hMge : ρ * (Fintype.card V : ℝ) ≤ max ((C k).card : ℝ) (ρ * (Fintype.card V : ℝ)) :=
      le_max_right _ _
    have hmrr' : (Real.sqrt ℓ * (ρ * (Fintype.card V : ℝ))) / (16 * L * (J.card : ℝ)) ≤
        mrr G ρ ε ℓ J (C k) :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hMge hsqrt_pos.le)
        (by positivity)).trans hmrr
    have hmax_eq :
        max ((((C k ∩ J).card - (C (k + 1) ∩ J).card : ℕ) : ℝ) / (J.card : ℝ))
            (ε / (Real.sqrt ℓ * ρ ^ 2)) * (J.card : ℝ) =
          max (((C k ∩ J).card - (C (k + 1) ∩ J).card : ℕ) : ℝ) (stepThreshold ρ ε ℓ J) := by
      rw [max_mul_of_nonneg _ _ hJpos.le, div_mul_cancel₀ _ hJpos.ne', stepThreshold_eq]
    have hnn_max : 0 ≤ max (((C k ∩ J).card - (C (k + 1) ∩ J).card : ℕ) : ℝ)
        (stepThreshold ρ ε ℓ J) :=
      le_trans (stepThreshold_nonneg hε.le J) (le_max_right _ _)
    calc
      (Real.sqrt ℓ / (16 * L)) *
          (max ((((C k ∩ J).card - (C (k + 1) ∩ J).card : ℕ) : ℝ) / (J.card : ℝ))
            (ε / (Real.sqrt ℓ * ρ ^ 2))) * (ρ * (Fintype.card V : ℝ))
          = ((Real.sqrt ℓ * (ρ * (Fintype.card V : ℝ))) / (16 * L * (J.card : ℝ))) *
              (max ((((C k ∩ J).card - (C (k + 1) ∩ J).card : ℕ) : ℝ) / (J.card : ℝ))
                (ε / (Real.sqrt ℓ * ρ ^ 2)) * (J.card : ℝ)) := by
            field_simp [hLpos.ne', hJpos.ne']
      _ = ((Real.sqrt ℓ * (ρ * (Fintype.card V : ℝ))) / (16 * L * (J.card : ℝ))) *
            max (((C k ∩ J).card - (C (k + 1) ∩ J).card : ℕ) : ℝ) (stepThreshold ρ ε ℓ J) := by
            rw [hmax_eq]
      _ ≤ mrr G ρ ε ℓ J (C k) *
            max (((C k ∩ J).card - (C (k + 1) ∩ J).card : ℕ) : ℝ) (stepThreshold ρ ε ℓ J) :=
            mul_le_mul_of_nonneg_right hmrr' hnn_max
      _ ≤ ((C k).card : ℝ) - ((C (k + 1)).card : ℝ) := hprog
  have hsum_all := Finset.sum_le_sum hstep
  have hteles_C :
      ∑ k ∈ Finset.Ico t₀ F.length, (((C k).card : ℝ) - ((C (k + 1)).card : ℝ)) = gap := by
    have h := Finset.sum_Ico_sub (f := fun k ↦ -((C k).card : ℝ)) ht₀
    simp only [sub_neg_eq_add, neg_add_eq_sub] at h
    exact h
  rw [hteles_C] at hsum_all
  constructor
  · have hsum_J :
        (Real.sqrt ℓ / (16 * L)) * (((C t₀ ∩ J).card - (C F.length ∩ J).card : ℕ) : ℝ) /
            (J.card : ℝ) * (ρ * (Fintype.card V : ℝ)) ≤
          ∑ k ∈ Finset.Ico t₀ F.length,
            (Real.sqrt ℓ / (16 * L)) *
              (max ((((C k ∩ J).card - (C (k + 1) ∩ J).card : ℕ) : ℝ) / (J.card : ℝ))
                (ε / (Real.sqrt ℓ * ρ ^ 2))) * (ρ * (Fintype.card V : ℝ)) := by
      have hsub_le : (C F.length ∩ J).card ≤ (C t₀ ∩ J).card :=
        Finset.card_le_card (Finset.inter_subset_inter_right
          (containerAt_antitone G Finset.univ F ht₀))
      have hteles_J :
          (((C t₀ ∩ J).card - (C F.length ∩ J).card : ℕ) : ℝ) =
            ∑ k ∈ Finset.Ico t₀ F.length, (((C k ∩ J).card - (C (k + 1) ∩ J).card : ℕ) : ℝ) := by
        rw [Nat.cast_sub hsub_le]
        have h := Finset.sum_Ico_sub (f := fun k ↦ -((C k ∩ J).card : ℝ)) ht₀
        simp only [sub_neg_eq_add, neg_add_eq_sub] at h
        rw [← h]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        exact (Nat.cast_sub (Finset.card_le_card (Finset.inter_subset_inter_right
          (containerAt_antitone G Finset.univ F (Nat.le_succ k))))).symm
      rw [hteles_J, Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hrew : (Real.sqrt ℓ / (16 * L)) * (((C k ∩ J).card - (C (k + 1) ∩ J).card : ℕ) : ℝ) /
          (J.card : ℝ) * (ρ * (Fintype.card V : ℝ)) =
          (Real.sqrt ℓ / (16 * L)) *
            ((((C k ∩ J).card - (C (k + 1) ∩ J).card : ℕ) : ℝ) / (J.card : ℝ)) *
            (ρ * (Fintype.card V : ℝ)) := by ring
      rw [hrew]
      refine mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)) (by positivity)
    exact hsum_J.trans hsum_all
  · have hsum_len :
        ((F.length - t₀ : ℕ) : ℝ) * (ε / (16 * L * ρ ^ 2)) * (ρ * (Fintype.card V : ℝ)) ≤
          ∑ k ∈ Finset.Ico t₀ F.length,
            (Real.sqrt ℓ / (16 * L)) *
              (max ((((C k ∩ J).card - (C (k + 1) ∩ J).card : ℕ) : ℝ) / (J.card : ℝ))
                (ε / (Real.sqrt ℓ * ρ ^ 2))) * (ρ * (Fintype.card V : ℝ)) := by
      have hconst :
          ((F.length - t₀ : ℕ) : ℝ) * (ε / (16 * L * ρ ^ 2)) * (ρ * (Fintype.card V : ℝ)) =
            ∑ _k ∈ Finset.Ico t₀ F.length,
              (Real.sqrt ℓ / (16 * L)) * (ε / (Real.sqrt ℓ * ρ ^ 2)) *
                (ρ * (Fintype.card V : ℝ)) := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        have heq : (Real.sqrt ℓ / (16 * L)) * (ε / (Real.sqrt ℓ * ρ ^ 2)) =
            ε / (16 * L * ρ ^ 2) := by
          field_simp [hsqrt_pos.ne', hLpos.ne', hρ0.ne']
        rw [heq]; ring
      rw [hconst]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)) (by positivity)
    exact hsum_len.trans hsum_all

/-- **Lemma `lem:weakContainment` (Initial Containment Lemma, `main.tex:578-587`)**:
Let `ε ≤ ρ² / 2` and `ℓ ≥ 256`. If `G` is `ε`-far from `ρ`-IndepSet and `J ⊆ V` is nonempty with
`|E(J)| < (ε / (ℓ ρ²)) |J|²`, let `F := fingerprintGen G ρ ε ℓ J hJ` and `C := C_{|F|}`. Then:
1. For every step `k < |F|`, `MRR_G(J, C_k) ≥ √ℓ max(|C_k|, ρ n) / (16 log₂(8 ρ / ε) |J|)`;
2. `|C ∩ J| ≥ (1 - 16 log₂²(8 ρ / ε) / √ℓ) |J|`;
3. `|F| ≤ 16 ρ² log₂²(8 ρ / ε) / ε`. -/
theorem weak_containment [DecidableEq V] {G : SimpleGraph V} {ρ ε ℓ : ℝ}
    (hε : 0 < ε) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hερ : ε ≤ ρ ^ 2 / 2) (hℓ : 256 ≤ ℓ)
    (hfar : IsEpsFar G (fun H ↦ HasRhoIndepSet H ρ) ε)
    {J : Finset V} (hJ : J.Nonempty)
    (hJsparse : (inducedEdgeCount G J : ℝ) < (ε / (ℓ * ρ ^ 2)) * (J.card : ℝ) ^ 2) :
    let F := fingerprintGen G ρ ε ℓ J hJ
    let C := containerAt G Finset.univ F
    (∀ k < F.length,
      (Real.sqrt ℓ * max ((C k).card : ℝ) (ρ * (Fintype.card V : ℝ))) /
          (16 * Real.logb 2 (8 * ρ / ε) * (J.card : ℝ)) ≤
        mrr G ρ ε ℓ J (C k)) ∧
    (1 - (16 * (Real.logb 2 (8 * ρ / ε)) ^ 2) / Real.sqrt ℓ) * (J.card : ℝ) ≤
      ((C F.length ∩ J).card : ℝ) ∧
    (F.length : ℝ) ≤ (16 * ρ ^ 2 * (Real.logb 2 (8 * ρ / ε)) ^ 2) / ε := by
  classical
  intro F C
  set n : ℝ := (Fintype.card V : ℝ)
  set L : ℝ := Real.logb 2 (8 * ρ / ε)
  have hL4 : 4 ≤ L := four_le_logb_eight_rho_div_eps hε hρ0 hρ1 hερ
  have hLpos : 0 < L := by linarith
  have hJpos : (0 : ℝ) < (J.card : ℝ) := by exact_mod_cast hJ.card_pos
  have hsqrt_pos : 0 < Real.sqrt ℓ := Real.sqrt_pos.mpr (by linarith)
  have hn_pos : 0 < n := by
    have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨hJ.choose⟩
    change (0 : ℝ) < (Fintype.card V : ℝ)
    exact_mod_cast this
  have hstep_mrr : ∀ k < F.length,
      (Real.sqrt ℓ * max ((C k).card : ℝ) (ρ * n)) / (16 * L * (J.card : ℝ)) ≤
        mrr G ρ ε ℓ J (C k) := by
    intro k hk
    have hspec := fingerprintGen_step_spec G ρ ε ℓ hJ k hk
    exact mrr_lower_bound hε hρ0 hρ1 hερ hℓ hfar hJ hJsparse hspec.1
  -- Final container has `< ρ n` vertices since `|E(C_{|F|})| ≤ ε n² / 4`
  have hfinal_edge := fingerprintGen_final_edgeCount_le hε hρ0 hρ1 hερ hℓ hfar hJ hJsparse
  have hfinal_lt : ((C F.length).card : ℝ) ≤ ρ * n := by
    by_contra hgt
    push Not at hgt
    have hge := inducedEdgeCount_ge_of_isEpsFar hfar hε hρ0 hρ1 hgt.le
    have h1 : (ε / ρ ^ 2) * (ρ * n) ^ 2 ≤ (ε / ρ ^ 2) * ((C F.length).card : ℝ) ^ 2 := by
      have : (ρ * n) ^ 2 ≤ ((C F.length).card : ℝ) ^ 2 := by nlinarith [mul_pos hρ0 hn_pos]
      exact mul_le_mul_of_nonneg_left this (by positivity)
    have h2 : (ε / ρ ^ 2) * (ρ * n) ^ 2 = ε * n ^ 2 := by field_simp [hρ0.ne']
    have h3 : 0 < ε * n ^ 2 := by positivity
    linarith
  -- Let `tStar` be the smallest index `≤ F.length` with `|C_{tStar}| ≤ ρ n`
  have hex : ∃ t : ℕ, t ≤ F.length ∧ ((C t).card : ℝ) ≤ ρ * n :=
    ⟨F.length, le_rfl, hfinal_lt⟩
  let tStar : ℕ := Nat.find hex
  have htStar_le : tStar ≤ F.length := (Nat.find_spec hex).1
  have htStar_card : ((C tStar).card : ℝ) ≤ ρ * n := (Nat.find_spec hex).2
  have htStar_min : ∀ k < tStar, ρ * n < ((C k).card : ℝ) := by
    intro k hk
    have hnot := Nat.find_min hex hk
    push Not at hnot
    exact hnot (lt_of_lt_of_le hk htStar_le).le
  -- Post-threshold bounds for steps `k ≥ tStar`
  have hpost := post_threshold_bounds hε hρ0 hρ1 hερ hℓ hfar hJ hJsparse tStar htStar_le
  have hgap_le : ((C tStar).card : ℝ) - ((C F.length).card : ℝ) ≤ ρ * n := by
    have : (0 : ℝ) ≤ ((C F.length).card : ℝ) := Nat.cast_nonneg _
    linarith
  have hpost_J :
      (((C tStar ∩ J).card - (C F.length ∩ J).card : ℕ) : ℝ) / (J.card : ℝ) ≤
        16 * L / Real.sqrt ℓ := by
    have h1 : (Real.sqrt ℓ / (16 * L)) *
        (((C tStar ∩ J).card - (C F.length ∩ J).card : ℕ) : ℝ) / (J.card : ℝ) * (ρ * n) ≤
        ρ * n := hpost.1.trans hgap_le
    have h2 : (Real.sqrt ℓ / (16 * L)) *
        (((C tStar ∩ J).card - (C F.length ∩ J).card : ℕ) : ℝ) / (J.card : ℝ) ≤ 1 :=
      le_of_mul_le_mul_right (by linarith : _ * (ρ * n) ≤ 1 * (ρ * n)) (by positivity)
    rw [le_div_iff₀ hsqrt_pos, div_mul_eq_mul_div, div_le_iff₀ hJpos]
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 16 * L * (J.card : ℝ))
    field_simp [hLpos.ne', hJpos.ne'] at h3
    linarith
  have hpost_len : ((F.length - tStar : ℕ) : ℝ) ≤ 16 * L * ρ ^ 2 / ε := by
    have h1 : ((F.length - tStar : ℕ) : ℝ) * (ε / (16 * L * ρ ^ 2)) * (ρ * n) ≤ ρ * n :=
      hpost.2.trans hgap_le
    have h2 : ((F.length - tStar : ℕ) : ℝ) * (ε / (16 * L * ρ ^ 2)) ≤ 1 :=
      le_of_mul_le_mul_right (by linarith : _ * (ρ * n) ≤ 1 * (ρ * n)) (by positivity)
    rw [le_div_iff₀ hε]
    have := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 16 * L * ρ ^ 2)
    field_simp [hLpos.ne', hρ0.ne'] at this
    linarith
  -- Pre-threshold bounds
  have hpre_J_and_len :
      (((J.card - (C tStar ∩ J).card : ℕ) : ℝ) / (J.card : ℝ)) ≤
          16 * L * (Real.log (1 / ρ) + 1) / Real.sqrt ℓ ∧
        (tStar : ℝ) ≤ 16 * ρ ^ 2 * L * (Real.log (1 / ρ) + 1) / ε := by
    by_cases ht0 : tStar = 0
    · rw [ht0]
      have hC0 : C 0 ∩ J = J := by
        simp only [C, containerAt_zero, Finset.univ_inter]
      rw [hC0, Nat.sub_self, Nat.cast_zero, zero_div]
      have hlog_nn : 0 ≤ Real.log (1 / ρ) := Real.log_nonneg ((one_le_div hρ0).mpr hρ1)
      exact ⟨by positivity, by positivity⟩
    · have ht1 : 1 ≤ tStar := Nat.pos_of_ne_zero ht0
      -- Multiplicative contraction for `0 ≤ k < tStar - 1`
      let β : ℕ → ℝ := fun k ↦
        (((C k ∩ J).card - (C (k + 1) ∩ J).card : ℕ) : ℝ) / (J.card : ℝ)
      let δ : ℕ → ℝ := fun k ↦
        (Real.sqrt ℓ / (16 * L)) * max (β k) (ε / (Real.sqrt ℓ * ρ ^ 2))
      have hstep_mult : ∀ k < tStar,
          ((C (k + 1)).card : ℝ) ≤ (1 - δ k) * ((C k).card : ℝ) := by
        intro k hk
        have hk_lt : k < F.length := lt_of_lt_of_le hk htStar_le
        have hspec := fingerprintGen_step_spec G ρ ε ℓ hJ k hk_lt
        have hmrr := hstep_mrr k hk_lt
        have hprog := step_progress_of_chooseBestStep G ρ ε ℓ hJ (C k) hε hρ0 (by linarith)
        have hsucc : C (k + 1) = applyOp G (C k) (chooseBestStep G ρ ε ℓ J (C k) hJ) := by
          change containerAt G Finset.univ F (k + 1) = _
          rw [containerAt_succ G Finset.univ F hk_lt, hspec.2]
        rw [← hsucc] at hprog
        have hle_sub : (C (k + 1)).card ≤ (C k).card :=
          Finset.card_le_card (containerAt_antitone G Finset.univ F (Nat.le_succ k))
        rw [Nat.cast_sub hle_sub] at hprog
        have hCge : ρ * n < ((C k).card : ℝ) := htStar_min k hk
        have hmaxC : max ((C k).card : ℝ) (ρ * n) = ((C k).card : ℝ) := max_eq_left hCge.le
        rw [hmaxC] at hmrr
        have hmax_eq :
            max (β k) (ε / (Real.sqrt ℓ * ρ ^ 2)) * (J.card : ℝ) =
              max (((C k ∩ J).card - (C (k + 1) ∩ J).card : ℕ) : ℝ) (stepThreshold ρ ε ℓ J) := by
          simp only [β]
          rw [max_mul_of_nonneg _ _ hJpos.le, div_mul_cancel₀ _ hJpos.ne', stepThreshold_eq]
        have hnn : 0 ≤ max (((C k ∩ J).card - (C (k + 1) ∩ J).card : ℕ) : ℝ)
            (stepThreshold ρ ε ℓ J) :=
          le_trans (stepThreshold_nonneg hε.le J) (le_max_right _ _)
        have hdiff_ge : δ k * ((C k).card : ℝ) ≤ ((C k).card : ℝ) - ((C (k + 1)).card : ℝ) := by
          calc
            δ k * ((C k).card : ℝ)
                = ((Real.sqrt ℓ * ((C k).card : ℝ)) / (16 * L * (J.card : ℝ))) *
                    (max (β k) (ε / (Real.sqrt ℓ * ρ ^ 2)) * (J.card : ℝ)) := by
                  simp only [δ]; field_simp [hLpos.ne', hJpos.ne']
            _ = ((Real.sqrt ℓ * ((C k).card : ℝ)) / (16 * L * (J.card : ℝ))) *
                  max (((C k ∩ J).card - (C (k + 1) ∩ J).card : ℕ) : ℝ)
                    (stepThreshold ρ ε ℓ J) := by rw [hmax_eq]
            _ ≤ mrr G ρ ε ℓ J (C k) *
                  max (((C k ∩ J).card - (C (k + 1) ∩ J).card : ℕ) : ℝ)
                    (stepThreshold ρ ε ℓ J) := mul_le_mul_of_nonneg_right hmrr hnn
            _ ≤ ((C k).card : ℝ) - ((C (k + 1)).card : ℝ) := hprog
        linarith
      -- Product bound up to `tStar - 1`
      have hprod_le : ∀ m ≤ tStar - 1,
          ((C m).card : ℝ) ≤ Real.exp (-(∑ k ∈ Finset.range m, δ k)) * n := by
        intro m hm
        induction m with
        | zero =>
          simp only [C, containerAt_zero, Finset.card_univ, Finset.range_zero, Finset.sum_empty,
            neg_zero, Real.exp_zero, one_mul, n]
          exact le_rfl
        | succ m ih =>
          have hm_lt : m < tStar := by omega
          have h1 := hstep_mult m hm_lt
          have hCm1_nn : (0 : ℝ) ≤ ((C (m + 1)).card : ℝ) := Nat.cast_nonneg _
          have hCm_pos : (0 : ℝ) < ((C m).card : ℝ) :=
            lt_trans (by positivity) (htStar_min m hm_lt)
          have h1sub_nn : 0 ≤ 1 - δ m := by nlinarith
          have hexp1 : 1 - δ m ≤ Real.exp (-(δ m)) := by
            linarith [Real.add_one_le_exp (-(δ m))]
          have hrec := ih (by omega)
          rw [Finset.sum_range_succ, neg_add, Real.exp_add]
          calc
            ((C (m + 1)).card : ℝ)
                ≤ (1 - δ m) * ((C m).card : ℝ) := h1
            _ ≤ Real.exp (-(δ m)) * ((C m).card : ℝ) :=
                  mul_le_mul_of_nonneg_right hexp1 hCm_pos.le
            _ ≤ Real.exp (-(δ m)) * (Real.exp (-(∑ k ∈ Finset.range m, δ k)) * n) :=
                  mul_le_mul_of_nonneg_left hrec (Real.exp_pos _).le
            _ = Real.exp (-(∑ k ∈ Finset.range m, δ k)) * Real.exp (-(δ m)) * n := by ring
      have hlast_gt : ρ * n < ((C (tStar - 1)).card : ℝ) := htStar_min (tStar - 1) (by omega)
      have hrho_exp : ρ ≤ Real.exp (-(∑ k ∈ Finset.range (tStar - 1), δ k)) := by
        have h := lt_of_lt_of_le hlast_gt (hprod_le (tStar - 1) le_rfl)
        exact (le_of_mul_le_mul_right h.le hn_pos)
      have hsum_δ : ∑ k ∈ Finset.range (tStar - 1), δ k ≤ Real.log (1 / ρ) := by
        have hlog := Real.log_le_log hρ0 hrho_exp
        rw [Real.log_exp] at hlog
        rw [Real.log_div one_ne_zero hρ0.ne', Real.log_one, zero_sub]
        linarith
      -- Bound at step `k = tStar - 1`
      have hlast_β : β (tStar - 1) ≤ 16 * L / Real.sqrt ℓ := by
        have h1 := hstep_mult (tStar - 1) (by omega)
        have hnn : (0 : ℝ) ≤ ((C tStar).card : ℝ) := by
          have : tStar - 1 + 1 = tStar := by omega
          rw [← this]; exact Nat.cast_nonneg _
        have hCpos : (0 : ℝ) < ((C (tStar - 1)).card : ℝ) :=
          lt_trans (by positivity) hlast_gt
        have hδ1 : δ (tStar - 1) ≤ 1 := by
          have heq : tStar - 1 + 1 = tStar := by omega
          rw [heq] at h1
          nlinarith
        have hle : (Real.sqrt ℓ / (16 * L)) * β (tStar - 1) ≤ 1 :=
          (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)).trans hδ1
        rw [le_div_iff₀ hsqrt_pos]
        have := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 16 * L)
        field_simp [hLpos.ne'] at this
        linarith
      -- Combine `k < tStar - 1` and `k = tStar - 1`
      have hsum_β_pre : ∑ k ∈ Finset.range (tStar - 1), β k ≤
          16 * L * Real.log (1 / ρ) / Real.sqrt ℓ := by
        have h1 : (Real.sqrt ℓ / (16 * L)) * ∑ k ∈ Finset.range (tStar - 1), β k ≤
            Real.log (1 / ρ) := by
          rw [Finset.mul_sum]
          refine (Finset.sum_le_sum fun k _ ↦ ?_).trans hsum_δ
          exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
        rw [le_div_iff₀ hsqrt_pos]
        have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 16 * L)
        field_simp [hLpos.ne'] at this
        linarith
      have hteles_pre :
          (((J.card - (C tStar ∩ J).card : ℕ) : ℝ) / (J.card : ℝ)) =
            (∑ k ∈ Finset.range (tStar - 1), β k) + β (tStar - 1) := by
        have hC0 : C 0 ∩ J = J := by simp only [C, containerAt_zero, Finset.univ_inter]
        have hsub : (C tStar ∩ J).card ≤ J.card :=
          Finset.card_le_card Finset.inter_subset_right
        have ht : ∑ k ∈ Finset.range tStar, (((C k ∩ J).card - (C (k + 1) ∩ J).card : ℕ) : ℝ) =
            (J.card : ℝ) - ((C tStar ∩ J).card : ℝ) := by
          have h := Finset.sum_range_sub (fun k ↦ -((C k ∩ J).card : ℝ)) tStar
          simp only [sub_neg_eq_add, neg_add_eq_sub, hC0] at h
          rw [← h]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          exact Nat.cast_sub (Finset.card_le_card (Finset.inter_subset_inter_right
            (containerAt_antitone G Finset.univ F (Nat.le_succ k))))
        have hsplit_r : ∑ k ∈ Finset.range tStar, β k =
            (∑ k ∈ Finset.range (tStar - 1), β k) + β (tStar - 1) := by
          have heq : tStar = (tStar - 1) + 1 := by omega
          conv_lhs => rw [heq, Finset.sum_range_succ]
        rw [← hsplit_r]
        simp only [β, ← Finset.sum_div, ht, Nat.cast_sub hsub]
      have hlen_pre : ((tStar - 1 : ℕ) : ℝ) ≤ 16 * ρ ^ 2 * L * Real.log (1 / ρ) / ε := by
        have h1 : ((tStar - 1 : ℕ) : ℝ) * (ε / (16 * L * ρ ^ 2)) ≤ Real.log (1 / ρ) := by
          have hconst : ((tStar - 1 : ℕ) : ℝ) * (ε / (16 * L * ρ ^ 2)) =
              ∑ _k ∈ Finset.range (tStar - 1),
                (Real.sqrt ℓ / (16 * L)) * (ε / (Real.sqrt ℓ * ρ ^ 2)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            have heq : (Real.sqrt ℓ / (16 * L)) * (ε / (Real.sqrt ℓ * ρ ^ 2)) =
                ε / (16 * L * ρ ^ 2) := by
              field_simp [hsqrt_pos.ne', hLpos.ne', hρ0.ne']
            rw [heq]
          rw [hconst]
          refine (Finset.sum_le_sum fun k _ ↦ ?_).trans hsum_δ
          exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
        rw [le_div_iff₀ hε]
        have := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 16 * L * ρ ^ 2)
        field_simp [hLpos.ne', hρ0.ne'] at this
        linarith
      have hone_le : (1 : ℝ) ≤ 16 * ρ ^ 2 * L / ε := by
        rw [le_div_iff₀ hε]
        nlinarith
      constructor
      · rw [hteles_pre]
        have hsum : 16 * L * Real.log (1 / ρ) / Real.sqrt ℓ + 16 * L / Real.sqrt ℓ =
            16 * L * (Real.log (1 / ρ) + 1) / Real.sqrt ℓ := by ring
        linarith
      · have htcast : (tStar : ℝ) = ((tStar - 1 : ℕ) : ℝ) + 1 := by
          have : tStar = (tStar - 1) + 1 := by omega
          exact_mod_cast this
        have hsum : 16 * ρ ^ 2 * L * Real.log (1 / ρ) / ε + 16 * ρ ^ 2 * L / ε =
            16 * ρ ^ 2 * L * (Real.log (1 / ρ) + 1) / ε := by ring
        linarith
  -- Combine pre-threshold and post-threshold bounds using `log(1/ρ) + 2 ≤ L`
  have hlog2 : Real.log (1 / ρ) + 2 ≤ L := log_inv_rho_add_two_le_logb hε hρ0 hρ1 hερ
  refine ⟨hstep_mrr, ?_, ?_⟩
  · have hJsub1 : (C tStar ∩ J).card ≤ J.card := Finset.card_le_card Finset.inter_subset_right
    have hJsub2 : (C F.length ∩ J).card ≤ (C tStar ∩ J).card :=
      Finset.card_le_card (Finset.inter_subset_inter_right
        (containerAt_antitone G Finset.univ F htStar_le))
    have htot_removed :
        ((J.card : ℝ) - ((C F.length ∩ J).card : ℝ)) / (J.card : ℝ) ≤
          16 * L ^ 2 / Real.sqrt ℓ := by
      have hsplitJ :
          ((J.card : ℝ) - ((C F.length ∩ J).card : ℝ)) / (J.card : ℝ) =
            (((J.card - (C tStar ∩ J).card : ℕ) : ℝ) / (J.card : ℝ)) +
              (((C tStar ∩ J).card - (C F.length ∩ J).card : ℕ) : ℝ) / (J.card : ℝ) := by
        rw [Nat.cast_sub hJsub1, Nat.cast_sub hJsub2]
        ring
      rw [hsplitJ]
      have h1 : 16 * L * (Real.log (1 / ρ) + 1) / Real.sqrt ℓ + 16 * L / Real.sqrt ℓ =
          16 * L * (Real.log (1 / ρ) + 2) / Real.sqrt ℓ := by ring
      have h2 : 16 * L * (Real.log (1 / ρ) + 2) / Real.sqrt ℓ ≤ 16 * L ^ 2 / Real.sqrt ℓ := by
        apply div_le_div_of_nonneg_right _ hsqrt_pos.le
        nlinarith
      linarith [hpre_J_and_len.1, hpost_J]
    have := mul_le_mul_of_nonneg_right htot_removed hJpos.le
    rw [div_mul_cancel₀ _ hJpos.ne'] at this
    linarith
  · have hFsplit : (F.length : ℝ) = (tStar : ℝ) + ((F.length - tStar : ℕ) : ℝ) := by
      exact_mod_cast (Nat.add_sub_of_le htStar_le).symm
    rw [hFsplit]
    have h1 : 16 * ρ ^ 2 * L * (Real.log (1 / ρ) + 1) / ε + 16 * L * ρ ^ 2 / ε =
        16 * ρ ^ 2 * L * (Real.log (1 / ρ) + 2) / ε := by ring
    have h2 : 16 * ρ ^ 2 * L * (Real.log (1 / ρ) + 2) / ε ≤ 16 * ρ ^ 2 * L ^ 2 / ε := by
      apply div_le_div_of_nonneg_right _ hε.le
      have hfac : 0 ≤ 16 * ρ ^ 2 * L := by positivity
      calc
        16 * ρ ^ 2 * L * (Real.log (1 / ρ) + 2)
            ≤ 16 * ρ ^ 2 * L * L := mul_le_mul_of_nonneg_left hlog2 hfac
        _ = 16 * ρ ^ 2 * L ^ 2 := by ring
    linarith [hpre_J_and_len.2, hpost_len]

end InitialContainmentPost

end Papers.arxiv_2503_21441
