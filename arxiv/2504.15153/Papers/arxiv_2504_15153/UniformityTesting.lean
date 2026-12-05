module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pinki Pradhan, Sampriti Roy, "Distribution
   Testing Meets Sum Estimation", arXiv:2504.15153, https://arxiv.org/abs/2504.15153. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.IID
public import Papers.arxiv_2504_15153.Defs

import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algorithm 1 (Testing Uniformity) and Theorem 4

Formalization of Algorithm 1 (`alg:uniformity`, `main.tex:183-200`) and Theorem 4
(`main.tex:202-225`) of `arXiv:2504.15153`.

Given conditional weighted sample access to `D_S` and conditional uniform sample access to `S`,
the tester draws `m₁` weighted samples from `D_S` and `m₂` uniform samples from `S`, and rejects
(`false`) iff some weighted sample `i` and uniform sample `j` satisfy
`w(i) > (1 + ε / 2) * w(j)` (written without division so `w(j) = 0` is handled cleanly).

## Main definitions

- `Papers.arxiv_2504_15153.uniformitySampleCount`: explicit sample count
  `⌈(4 / ε) * log (6 / ε)⌉` (which is `O((1 / ε) * log (1 / ε))`).
- `Papers.arxiv_2504_15153.uniformityTestAccepts`: deterministic decision predicate of
  Algorithm 1 (`true` for Accept, `false` for Reject).
- `Papers.arxiv_2504_15153.uniformityTestPMF`: output distribution of Algorithm 1.

## Main results

- `Papers.arxiv_2504_15153.uniformityTest_accept_of_uniform`: completeness (accepts with
  probability `1 ≥ 2/3` when `D_S = 𝒰_S`).
- `Papers.arxiv_2504_15153.uniformityTest_reject_of_far`: soundness (rejects with probability
  `≥ 2/3` when `d_TV(D_S, 𝒰_S) > ε` and `m₁, m₂ ≥ (4 / ε) * log 6`).
- `Papers.arxiv_2504_15153.testing_uniformity_theorem`: combined statement of Theorem 4
  (`main.tex:202-208`).
-/

public section

namespace Papers.arxiv_2504_15153

open scoped BigOperators ENNReal
open Cslib.Probability.PMF

/-! ### Algorithm 1: Testing Uniformity (`alg:uniformity`, `main.tex:183-200`) -/

/-- Sample complexity parameter `⌈(4 / ε) * log (6 / ε)⌉` for Algorithm 1
(`O((1 / ε) * log (1 / ε))` for `0 < ε < 1`). -/
public noncomputable def uniformitySampleCount (ε : ℝ) : ℕ :=
  Nat.ceil ((4 / ε) * Real.log (6 / ε))

/-- `uniformitySampleCount ε` satisfies the threshold `(4 / ε) * log 6 ≤ m` for `0 < ε < 1`. -/
public theorem le_uniformitySampleCount {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (4 / ε) * Real.log 6 ≤ (uniformitySampleCount ε : ℝ) := by
  have h6 : (6 : ℝ) ≤ 6 / ε := by
    rw [le_div_iff₀ hε0]
    linarith
  have hlog : Real.log 6 ≤ Real.log (6 / ε) := Real.log_le_log (by norm_num) h6
  have hmul : (4 / ε) * Real.log 6 ≤ (4 / ε) * Real.log (6 / ε) :=
    mul_le_mul_of_nonneg_left hlog (by positivity)
  exact le_trans hmul (Nat.le_ceil _)

/-- `uniformitySampleCount ε` is bounded by `(4 / ε) * log (6 / ε) + 1` for `0 < ε < 1`. -/
public theorem uniformitySampleCount_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (uniformitySampleCount ε : ℝ) ≤ (4 / ε) * Real.log (6 / ε) + 1 := by
  have hpos : 0 ≤ (4 / ε) * Real.log (6 / ε) := by
    have h6 : (1 : ℝ) ≤ 6 / ε := by rw [le_div_iff₀ hε0]; linarith
    exact mul_nonneg (by positivity) (Real.log_nonneg h6)
  exact (Nat.ceil_lt_add_one hpos).le

/-- Decision predicate of Algorithm 1 (`alg:uniformity`, `main.tex:190-198`): returns `true`
(Accept) iff no pair `(i, j)` with `i ∈ T₁`, `j ∈ T₂` satisfies `w(i) > (1 + ε/2) * w(j)`. -/
public noncomputable def uniformityTestAccepts {n m₁ m₂ : ℕ} (w : Fin n → ℝ) (ε : ℝ)
    (t₁ : Fin m₁ → Fin n) (t₂ : Fin m₂ → Fin n) : Bool := by
  classical
  exact decide (∀ (a : Fin m₁) (b : Fin m₂), w (t₁ a) ≤ (1 + ε / 2) * w (t₂ b))

/-- Characterization of `uniformityTestAccepts = true`. -/
public theorem uniformityTestAccepts_eq_true_iff {n m₁ m₂ : ℕ} (w : Fin n → ℝ) (ε : ℝ)
    (t₁ : Fin m₁ → Fin n) (t₂ : Fin m₂ → Fin n) :
    uniformityTestAccepts w ε t₁ t₂ = true ↔
      ∀ (a : Fin m₁) (b : Fin m₂), w (t₁ a) ≤ (1 + ε / 2) * w (t₂ b) := by
  classical
  simp [uniformityTestAccepts]

/-- Characterization of `uniformityTestAccepts = false` (Reject). -/
public theorem uniformityTestAccepts_eq_false_iff {n m₁ m₂ : ℕ} (w : Fin n → ℝ) (ε : ℝ)
    (t₁ : Fin m₁ → Fin n) (t₂ : Fin m₂ → Fin n) :
    uniformityTestAccepts w ε t₁ t₂ = false ↔
      ∃ (a : Fin m₁) (b : Fin m₂), (1 + ε / 2) * w (t₂ b) < w (t₁ a) := by
  classical
  simp only [uniformityTestAccepts, decide_eq_false_iff_not, not_forall, not_le]

/-- Output distribution of Algorithm 1 (`Testing Uniformity`, `alg:uniformity`, `main.tex:183-200`):
draws `m₁` i.i.d. weighted samples from `D_S` and `m₂` i.i.d. uniform samples from `S`. -/
public noncomputable def uniformityTestPMF {n : ℕ} (w : Fin n → ℝ) (S : Finset (Fin n))
    (hw : ∀ i ∈ S, 0 ≤ w i) (hS : 0 < subsetWeight w S) (ε : ℝ) (m₁ m₂ : ℕ) : PMF Bool :=
  (iid (condWeightPMF w S hw hS) m₁).bind fun t₁ =>
    (iid (uniformSubsetPMF S (nonempty_of_subsetWeight_pos hS)) m₂).map fun t₂ =>
      uniformityTestAccepts w ε t₁ t₂

/-- If every pair of elements in `S` has weight ratio at most `1 + ε/2`, Algorithm 1 accepts
with probability `1`. -/
public theorem uniformityTestPMF_accept_eq_one_of_forall {n : ℕ} {w : Fin n → ℝ}
    {S : Finset (Fin n)} (hw : ∀ i ∈ S, 0 ≤ w i) (hS : 0 < subsetWeight w S) (ε : ℝ)
    (m₁ m₂ : ℕ) (hbound : ∀ i ∈ S, ∀ j ∈ S, w i ≤ (1 + ε / 2) * w j) :
    (uniformityTestPMF w S hw hS ε m₁ m₂ true).toReal = 1 := by
  have hsupp₁ :
      ∀ t₁ ∈ (iid (condWeightPMF w S hw hS) m₁).support, ∀ a, t₁ a ∈ S := by
    intro t₁ ht₁ a
    rw [← piFin_const, mem_support_piFin_iff] at ht₁
    exact ((mem_support_condWeightPMF_iff hw hS (t₁ a)).mp (ht₁ a)).1
  have hsupp₂ :
      ∀ t₂ ∈ (iid (uniformSubsetPMF S (nonempty_of_subsetWeight_pos hS)) m₂).support,
        ∀ b, t₂ b ∈ S := by
    intro t₂ ht₂ b
    rw [← piFin_const, mem_support_piFin_iff] at ht₂
    exact (mem_support_uniformOfFinset_iff (nonempty_of_subsetWeight_pos hS) (t₂ b)).mp (ht₂ b)
  have heq : uniformityTestPMF w S hw hS ε m₁ m₂ true = 1 := by
    unfold uniformityTestPMF
    have hinner :
        ∀ t₁ ∈ (iid (condWeightPMF w S hw hS) m₁).support,
          ((iid (uniformSubsetPMF S (nonempty_of_subsetWeight_pos hS)) m₂).map
            (fun t₂ => uniformityTestAccepts w ε t₁ t₂)) true = 1 := by
      intro t₁ ht₁
      have hmap :
          (iid (uniformSubsetPMF S (nonempty_of_subsetWeight_pos hS)) m₂).map
            (fun t₂ => uniformityTestAccepts w ε t₁ t₂) = PMF.pure true := by
        rw [← PMF.map_const (iid (uniformSubsetPMF S (nonempty_of_subsetWeight_pos hS)) m₂) true]
        refine map_congr_on_support _ _ _ fun t₂ ht₂ => ?_
        simp only [Function.const_apply]
        rw [uniformityTestAccepts_eq_true_iff]
        intro a b
        exact hbound _ (hsupp₁ t₁ ht₁ a) _ (hsupp₂ t₂ ht₂ b)
      rw [hmap]
      simp
    have hle : (1 : ℝ≥0∞) ≤
        ((iid (condWeightPMF w S hw hS) m₁).bind fun t₁ =>
          (iid (uniformSubsetPMF S (nonempty_of_subsetWeight_pos hS)) m₂).map fun t₂ =>
            uniformityTestAccepts w ε t₁ t₂) true :=
      le_bind_apply_on_support _ fun t₁ ht₁ => (hinner t₁ ht₁).ge
    exact le_antisymm (PMF.coe_le_one _ true) hle
  rw [heq, ENNReal.toReal_one]

/-- Rejection probability lower bound from two independent sample events `E₁, E₂` whose product
guarantees `uniformityTestAccepts w ε t₁ t₂ = false`. -/
public theorem uniformityTestPMF_reject_ge_mul {n : ℕ} {w : Fin n → ℝ} {S : Finset (Fin n)}
    (hw : ∀ i ∈ S, 0 ≤ w i) (hS : 0 < subsetWeight w S) (ε : ℝ) (m₁ m₂ : ℕ)
    (E₁ : Set (Fin m₁ → Fin n)) (E₂ : Set (Fin m₂ → Fin n))
    (hrej : ∀ t₁ ∈ E₁, ∀ t₂ ∈ E₂, uniformityTestAccepts w ε t₁ t₂ = false) :
    ((iid (condWeightPMF w S hw hS) m₁).toOuterMeasure E₁).toReal *
        ((iid (uniformSubsetPMF S (nonempty_of_subsetWeight_pos hS)) m₂).toOuterMeasure E₂).toReal ≤
      (uniformityTestPMF w S hw hS ε m₁ m₂ false).toReal := by
  classical
  set μ₁ := condWeightPMF w S hw hS
  set μ₂ := uniformSubsetPMF S (nonempty_of_subsetWeight_pos hS)
  unfold uniformityTestPMF
  rw [bind_apply_toReal, toOuterMeasure_apply_toReal, Finset.sum_mul]
  refine Finset.sum_le_sum fun t₁ _ => ?_
  by_cases ht₁ : t₁ ∈ E₁
  · simp only [ht₁, ↓reduceIte]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    have hsub : E₂ ⊆ {t₂ | uniformityTestAccepts w ε t₁ t₂ = false} :=
      fun t₂ ht₂ => hrej t₁ ht₁ t₂ ht₂
    have hmap_eq :
        (((iid μ₂ m₂).map (fun t₂ => uniformityTestAccepts w ε t₁ t₂)) false).toReal =
        ((iid μ₂ m₂).toOuterMeasure {t₂ | uniformityTestAccepts w ε t₁ t₂ = false}).toReal := by
      rw [PMF.map_apply, toOuterMeasure_eq_tsum_mul_indicator]
      congr 1
      refine tsum_congr fun t₂ => ?_
      by_cases h : uniformityTestAccepts w ε t₁ t₂ = false <;> simp [h]
    rw [hmap_eq]
    exact ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) ((iid μ₂ m₂).toOuterMeasure.mono hsub)
  · simp only [ht₁, ↓reduceIte, zero_mul]
    exact mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-! ### Completeness of Algorithm 1 -/

/-- Completeness of Algorithm 1 (`main.tex:205,210`): if `D_S` is uniform over `S`, then
Algorithm 1 returns `Accept` (`true`) with probability `1` (hence `≥ 2/3`). -/
public theorem uniformityTest_accept_of_uniform {n : ℕ} {w : Fin n → ℝ} {S : Finset (Fin n)}
    (hw : ∀ i ∈ S, 0 ≤ w i) (hS : 0 < subsetWeight w S) {ε : ℝ} (hε : 0 ≤ ε)
    (m₁ m₂ : ℕ)
    (hunif : condWeightPMF w S hw hS = uniformSubsetPMF S (nonempty_of_subsetWeight_pos hS)) :
    (uniformityTestPMF w S hw hS ε m₁ m₂ true).toReal = 1 := by
  have hconst : ∀ i ∈ S, w i = subsetWeight w S / S.card := by
    intro i hi
    have hpt := congrArg (fun μ => (μ i).toReal) hunif
    rw [condWeightPMF_apply_toReal hw hS i, uniformSubsetPMF_apply_toReal] at hpt
    simp only [hi, ↓reduceIte] at hpt
    have h1 : w i = (1 / (S.card : ℝ)) * subsetWeight w S := (div_eq_iff hS.ne').mp hpt
    linarith [show (1 / (S.card : ℝ)) * subsetWeight w S = subsetWeight w S / S.card by ring]
  have hsupp₁ :
      ∀ t₁ ∈ (iid (condWeightPMF w S hw hS) m₁).support, ∀ a, t₁ a ∈ S := by
    intro t₁ ht₁ a
    rw [← piFin_const, mem_support_piFin_iff] at ht₁
    exact ((mem_support_condWeightPMF_iff hw hS (t₁ a)).mp (ht₁ a)).1
  have hsupp₂ :
      ∀ t₂ ∈ (iid (uniformSubsetPMF S (nonempty_of_subsetWeight_pos hS)) m₂).support,
        ∀ b, t₂ b ∈ S := by
    intro t₂ ht₂ b
    rw [← piFin_const, mem_support_piFin_iff] at ht₂
    exact (mem_support_uniformOfFinset_iff (nonempty_of_subsetWeight_pos hS) (t₂ b)).mp (ht₂ b)
  have heq : uniformityTestPMF w S hw hS ε m₁ m₂ true = 1 := by
    unfold uniformityTestPMF
    have hinner :
        ∀ t₁ ∈ (iid (condWeightPMF w S hw hS) m₁).support,
          ((iid (uniformSubsetPMF S (nonempty_of_subsetWeight_pos hS)) m₂).map
            (fun t₂ => uniformityTestAccepts w ε t₁ t₂)) true = 1 := by
      intro t₁ ht₁
      have hmap :
          (iid (uniformSubsetPMF S (nonempty_of_subsetWeight_pos hS)) m₂).map
            (fun t₂ => uniformityTestAccepts w ε t₁ t₂) = PMF.pure true := by
        rw [← PMF.map_const (iid (uniformSubsetPMF S (nonempty_of_subsetWeight_pos hS)) m₂) true]
        refine map_congr_on_support _ _ _ fun t₂ ht₂ => ?_
        simp only [Function.const_apply]
        rw [uniformityTestAccepts_eq_true_iff]
        intro a b
        have ha : w (t₁ a) = subsetWeight w S / S.card := hconst _ (hsupp₁ t₁ ht₁ a)
        have hb : w (t₂ b) = subsetWeight w S / S.card := hconst _ (hsupp₂ t₂ ht₂ b)
        have hpos : 0 ≤ subsetWeight w S / S.card := div_nonneg hS.le (Nat.cast_nonneg _)
        rw [ha, hb]
        nlinarith
      rw [hmap]
      simp
    have hle : (1 : ℝ≥0∞) ≤
        ((iid (condWeightPMF w S hw hS) m₁).bind fun t₁ =>
          (iid (uniformSubsetPMF S (nonempty_of_subsetWeight_pos hS)) m₂).map fun t₂ =>
            uniformityTestAccepts w ε t₁ t₂) true :=
      le_bind_apply_on_support _ fun t₁ ht₁ => (hinner t₁ ht₁).ge
    exact le_antisymm (PMF.coe_le_one _ true) hle
  rw [heq, ENNReal.toReal_one]

/-! ### Soundness of Algorithm 1 -/

/-- Heavy/light partition bounds from the proof of Theorem 4 (`main.tex:216-224`):
when `d_TV(D_S, 𝒰_S) > ε`, the sets
`L' = {l ∈ S | D_S(l) < (1 - ε/4) / |S|}` and `H' = {h ∈ S | D_S(h) > (1 + ε/4) / |S|}`
satisfy `|L'| / |S| > ε / 4` and `D_S(H') > ε / 4`. -/
private lemma heavy_light_sets_bounds {n : ℕ} {w : Fin n → ℝ} {S : Finset (Fin n)}
    (hw : ∀ i ∈ S, 0 ≤ w i) (hS : 0 < subsetWeight w S) {ε : ℝ} (hε0 : 0 < ε)
    (hfar : ε < dist (condWeightPMF w S hw hS)
      (uniformSubsetPMF S (nonempty_of_subsetWeight_pos hS))) :
    let L' := S.filter fun l => w l / subsetWeight w S < (1 - ε / 4) / (S.card : ℝ)
    let H' := S.filter fun h => (1 + ε / 4) / (S.card : ℝ) < w h / subsetWeight w S
    ε / 4 < (L'.card : ℝ) / (S.card : ℝ) ∧
      ε / 4 < subsetWeight w H' / subsetWeight w S := by
  classical
  intro L' H'
  set hSne := nonempty_of_subsetWeight_pos hS
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hSne
  set H := S.filter fun h => (1 : ℝ) / S.card ≤ w h / subsetWeight w S
  set L := S.filter fun l => w l / subsetWeight w S < (1 : ℝ) / S.card
  -- Sum of signed differences over `S` is `0`.
  have hsum_zero : ∑ i ∈ S, (w i / subsetWeight w S - 1 / (S.card : ℝ)) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, nsmul_eq_mul,
      show ∑ i ∈ S, w i = subsetWeight w S from rfl, div_self hS.ne',
      mul_one_div_cancel hcard_pos.ne', sub_self]
  have hHL_eq :
      ∑ h ∈ H, (w h / subsetWeight w S - 1 / (S.card : ℝ)) =
      ∑ l ∈ L, (1 / (S.card : ℝ) - w l / subsetWeight w S) := by
    have hsplit :
        (∑ h ∈ H, (w h / subsetWeight w S - 1 / (S.card : ℝ))) +
          ∑ l ∈ L, (w l / subsetWeight w S - 1 / (S.card : ℝ)) = 0 := by
      have hL : L = S.filter fun l => ¬ ((1 : ℝ) / S.card ≤ w l / subsetWeight w S) := by
        ext l; simp [L, not_le]
      rw [hL, Finset.sum_filter_add_sum_filter_not]
      exact hsum_zero
    have hneg :
        ∑ l ∈ L, (1 / (S.card : ℝ) - w l / subsetWeight w S) =
        - ∑ l ∈ L, (w l / subsetWeight w S - 1 / (S.card : ℝ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l _ => by ring
    linarith
  have htv_eq_H :
      dist (condWeightPMF w S hw hS) (uniformSubsetPMF S hSne) =
      ∑ h ∈ H, (w h / subsetWeight w S - 1 / (S.card : ℝ)) := by
    rw [dist_condWeightPMF_uniformSubsetPMF hw hS]
    have hL : L = S.filter fun l => ¬ ((1 : ℝ) / S.card ≤ w l / subsetWeight w S) := by
      ext l; simp [L, not_le]
    have hsplit :
        ∑ i ∈ S, |w i / subsetWeight w S - 1 / (S.card : ℝ)| =
          (∑ h ∈ H, |w h / subsetWeight w S - 1 / (S.card : ℝ)|) +
          ∑ l ∈ L, |w l / subsetWeight w S - 1 / (S.card : ℝ)| := by
      rw [hL, Finset.sum_filter_add_sum_filter_not]
    have hH_abs :
        ∑ h ∈ H, |w h / subsetWeight w S - 1 / (S.card : ℝ)| =
        ∑ h ∈ H, (w h / subsetWeight w S - 1 / (S.card : ℝ)) := by
      refine Finset.sum_congr rfl fun h hh => ?_
      rw [Finset.mem_filter] at hh
      exact abs_of_nonneg (by linarith [hh.2])
    have hL_abs :
        ∑ l ∈ L, |w l / subsetWeight w S - 1 / (S.card : ℝ)| =
        ∑ l ∈ L, (1 / (S.card : ℝ) - w l / subsetWeight w S) := by
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [Finset.mem_filter] at hl
      rw [abs_of_neg (by linarith [hl.2])]
      ring
    rw [hsplit, hH_abs, hL_abs, ← hHL_eq]
    ring
  have hH_gt : ε < ∑ h ∈ H, (w h / subsetWeight w S - 1 / (S.card : ℝ)) := by
    rwa [← htv_eq_H]
  have hL_gt : ε < ∑ l ∈ L, (1 / (S.card : ℝ) - w l / subsetWeight w S) := by
    rwa [← hHL_eq]
  constructor
  · -- Bound `|L'| / |S| > ε / 4` (in fact `> 3ε / 4`).
    have hL'_sub : L' ⊆ L := by
      intro l hl
      rw [Finset.mem_filter] at hl ⊢
      refine ⟨hl.1, lt_trans hl.2 ?_⟩
      exact div_lt_div_of_pos_right (by linarith) hcard_pos
    have hL_split :
        ∑ l ∈ L, (1 / (S.card : ℝ) - w l / subsetWeight w S) =
          (∑ l ∈ L', (1 / (S.card : ℝ) - w l / subsetWeight w S)) +
          ∑ l ∈ L \ L', (1 / (S.card : ℝ) - w l / subsetWeight w S) :=
      (Finset.sum_sdiff hL'_sub).symm.trans (add_comm _ _)
    have hpart1 :
        ∑ l ∈ L', (1 / (S.card : ℝ) - w l / subsetWeight w S) ≤
        (L'.card : ℝ) / (S.card : ℝ) := by
      calc
        ∑ l ∈ L', (1 / (S.card : ℝ) - w l / subsetWeight w S)
          ≤ ∑ _l ∈ L', (1 / (S.card : ℝ)) := by
              refine Finset.sum_le_sum fun l hl => ?_
              have hnn : 0 ≤ w l / subsetWeight w S :=
                div_nonneg (hw l (Finset.mem_filter.mp hl).1) hS.le
              linarith
        _ = (L'.card : ℝ) / (S.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    have hpart2 :
        ∑ l ∈ L \ L', (1 / (S.card : ℝ) - w l / subsetWeight w S) ≤ ε / 4 := by
      have hcard_le : ((L \ L').card : ℝ) ≤ (S.card : ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.sdiff_subset.trans (Finset.filter_subset _ S))
      calc
        ∑ l ∈ L \ L', (1 / (S.card : ℝ) - w l / subsetWeight w S)
          ≤ ∑ _l ∈ L \ L', ((ε / 4) / (S.card : ℝ)) := by
              refine Finset.sum_le_sum fun l hl => ?_
              rw [Finset.mem_sdiff] at hl
              have hlS : l ∈ S := (Finset.mem_filter.mp hl.1).1
              have hnot : ¬ (w l / subsetWeight w S < (1 - ε / 4) / (S.card : ℝ)) := by
                intro hlt
                exact hl.2 (Finset.mem_filter.mpr ⟨hlS, hlt⟩)
              push Not at hnot
              have hsub : 1 / (S.card : ℝ) - (1 - ε / 4) / (S.card : ℝ) =
                  (ε / 4) / (S.card : ℝ) := by ring
              linarith
        _ = ((L \ L').card : ℝ) * ((ε / 4) / (S.card : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (S.card : ℝ) * ((ε / 4) / (S.card : ℝ)) :=
              mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = ε / 4 := mul_div_cancel₀ _ hcard_pos.ne'
    linarith
  · -- Bound `D_S(H') > ε / 4` (in fact `> 3ε / 4`).
    have hH'_sub : H' ⊆ H := by
      intro h hh
      rw [Finset.mem_filter] at hh ⊢
      refine ⟨hh.1, le_of_lt (lt_trans ?_ hh.2)⟩
      exact div_lt_div_of_pos_right (by linarith) hcard_pos
    have hH_split :
        ∑ h ∈ H, (w h / subsetWeight w S - 1 / (S.card : ℝ)) =
          (∑ h ∈ H', (w h / subsetWeight w S - 1 / (S.card : ℝ))) +
          ∑ h ∈ H \ H', (w h / subsetWeight w S - 1 / (S.card : ℝ)) :=
      (Finset.sum_sdiff hH'_sub).symm.trans (add_comm _ _)
    have hpart1 :
        ∑ h ∈ H', (w h / subsetWeight w S - 1 / (S.card : ℝ)) ≤
        subsetWeight w H' / subsetWeight w S := by
      calc
        ∑ h ∈ H', (w h / subsetWeight w S - 1 / (S.card : ℝ))
          ≤ ∑ h ∈ H', (w h / subsetWeight w S) := by
              refine Finset.sum_le_sum fun h _ => ?_
              have : (0 : ℝ) ≤ 1 / (S.card : ℝ) := by positivity
              linarith
        _ = subsetWeight w H' / subsetWeight w S := by rw [← Finset.sum_div]
    have hpart2 :
        ∑ h ∈ H \ H', (w h / subsetWeight w S - 1 / (S.card : ℝ)) ≤ ε / 4 := by
      have hcard_le : ((H \ H').card : ℝ) ≤ (S.card : ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.sdiff_subset.trans (Finset.filter_subset _ S))
      calc
        ∑ h ∈ H \ H', (w h / subsetWeight w S - 1 / (S.card : ℝ))
          ≤ ∑ _h ∈ H \ H', ((ε / 4) / (S.card : ℝ)) := by
              refine Finset.sum_le_sum fun h hh => ?_
              rw [Finset.mem_sdiff] at hh
              have hhS : h ∈ S := (Finset.mem_filter.mp hh.1).1
              have hnot : ¬ ((1 + ε / 4) / (S.card : ℝ) < w h / subsetWeight w S) := by
                intro hlt
                exact hh.2 (Finset.mem_filter.mpr ⟨hhS, hlt⟩)
              push Not at hnot
              have hsub : (1 + ε / 4) / (S.card : ℝ) - 1 / (S.card : ℝ) =
                  (ε / 4) / (S.card : ℝ) := by ring
              linarith
        _ = ((H \ H').card : ℝ) * ((ε / 4) / (S.card : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (S.card : ℝ) * ((ε / 4) / (S.card : ℝ)) :=
              mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = ε / 4 := mul_div_cancel₀ _ hcard_pos.ne'
    linarith

/-- Helper: `(1 - p)^m ≤ 1/6` whenever `ε / 4 < p ≤ 1` and `(4 / ε) * log 6 ≤ m`. -/
private lemma one_sub_pow_le_one_sixth {p ε : ℝ} {m : ℕ} (hε0 : 0 < ε) (hp : ε / 4 ≤ p)
    (hp1 : p ≤ 1) (hm : (4 / ε) * Real.log 6 ≤ (m : ℝ)) :
    (1 - p) ^ m ≤ 1 / 6 := by
  have h1 : 0 ≤ 1 - p := by linarith
  have h2 : 1 - p ≤ Real.exp (-p) := by
    have := Real.add_one_le_exp (-p)
    linarith
  have hpow : (1 - p) ^ m ≤ Real.exp (-(m : ℝ) * p) := by
    calc
      (1 - p) ^ m ≤ (Real.exp (-p)) ^ m := pow_le_pow_left₀ h1 h2 m
      _ = Real.exp ((m : ℝ) * (-p)) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (-(m : ℝ) * p) := by ring_nf
  have hexp_le : -(m : ℝ) * p ≤ -Real.log 6 := by
    have hlog6 : Real.log 6 ≤ (m : ℝ) * (ε / 4) := by
      have hmul := (div_le_iff₀ hε0).mp (show 4 * Real.log 6 / ε ≤ (m : ℝ) by
        rwa [← div_mul_eq_mul_div])
      linarith
    have hmp : (m : ℝ) * (ε / 4) ≤ (m : ℝ) * p :=
      mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg m)
    linarith
  calc
    (1 - p) ^ m ≤ Real.exp (-(m : ℝ) * p) := hpow
    _ ≤ Real.exp (-Real.log 6) := Real.exp_le_exp.mpr hexp_le
    _ = 1 / 6 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; ring

/-- Soundness of Algorithm 1 (`main.tex:206,213-225`): if `d_TV(D_S, 𝒰_S) > ε` (`0 < ε < 1`)
and `m₁, m₂ ≥ (4 / ε) * log 6`, then Algorithm 1 returns `Reject` (`false`) with probability at
least `2/3` (in fact at least `25/36`). -/
public theorem uniformityTest_reject_of_far {n : ℕ} {w : Fin n → ℝ} {S : Finset (Fin n)}
    (hw : ∀ i ∈ S, 0 ≤ w i) (hS : 0 < subsetWeight w S) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {m₁ m₂ : ℕ} (hm₁ : (4 / ε) * Real.log 6 ≤ (m₁ : ℝ))
    (hm₂ : (4 / ε) * Real.log 6 ≤ (m₂ : ℝ))
    (hfar : ε < dist (condWeightPMF w S hw hS)
      (uniformSubsetPMF S (nonempty_of_subsetWeight_pos hS))) :
    (2 : ℝ) / 3 ≤ (uniformityTestPMF w S hw hS ε m₁ m₂ false).toReal := by
  classical
  set hSne := nonempty_of_subsetWeight_pos hS
  set μ₁ := condWeightPMF w S hw hS
  set μ₂ := uniformSubsetPMF S hSne
  set L' := S.filter fun l => w l / subsetWeight w S < (1 - ε / 4) / (S.card : ℝ)
  set H' := S.filter fun h => (1 + ε / 4) / (S.card : ℝ) < w h / subsetWeight w S
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hSne
  have hbounds := heavy_light_sets_bounds hw hS hε0 hfar
  -- Any pair `(i, j) ∈ H' × L'` triggers rejection.
  have hratio : ∀ i ∈ H', ∀ j ∈ L', (1 + ε / 2) * w j < w i := by
    intro i hi j hj
    rw [Finset.mem_filter] at hi hj
    have hprod : (1 + ε / 2) * (1 - ε / 4) < 1 + ε / 4 := by nlinarith
    have h1 : (1 + ε / 2) * (w j / subsetWeight w S) < (1 + ε / 4) / (S.card : ℝ) := by
      calc
        (1 + ε / 2) * (w j / subsetWeight w S)
          < (1 + ε / 2) * ((1 - ε / 4) / (S.card : ℝ)) :=
              mul_lt_mul_of_pos_left hj.2 (by linarith)
        _ = ((1 + ε / 2) * (1 - ε / 4)) / (S.card : ℝ) := by ring
        _ < (1 + ε / 4) / (S.card : ℝ) := div_lt_div_of_pos_right hprod hcard_pos
    have h2 : (1 + ε / 2) * (w j / subsetWeight w S) < w i / subsetWeight w S :=
      lt_trans h1 hi.2
    rw [← mul_div_assoc] at h2
    exact (div_lt_div_iff_of_pos_right hS).mp h2
  -- Define the good events `E₁ = {t₁ | ∃ a, t₁ a ∈ H'}` and `E₂ = {t₂ | ∃ b, t₂ b ∈ L'}`.
  set E₁ : Set (Fin m₁ → Fin n) := {t₁ | ∃ a, t₁ a ∈ (H' : Set (Fin n))}
  set E₂ : Set (Fin m₂ → Fin n) := {t₂ | ∃ b, t₂ b ∈ (L' : Set (Fin n))}
  have hprob_ge :
      ((iid μ₁ m₁).toOuterMeasure E₁).toReal * ((iid μ₂ m₂).toOuterMeasure E₂).toReal ≤
        (uniformityTestPMF w S hw hS ε m₁ m₂ false).toReal := by
    unfold uniformityTestPMF
    rw [bind_apply_toReal]
    have hstep1 :
        ∀ t₁ ∈ E₁,
          ((iid μ₂ m₂).toOuterMeasure E₂).toReal ≤
            (((iid μ₂ m₂).map (fun t₂ => uniformityTestAccepts w ε t₁ t₂)) false).toReal := by
      intro t₁ ht₁
      rcases ht₁ with ⟨a, ha⟩
      have hsub : E₂ ⊆ {t₂ | uniformityTestAccepts w ε t₁ t₂ = false} := by
        intro t₂ ht₂
        rcases ht₂ with ⟨b, hb⟩
        rw [Set.mem_ofPred_eq, uniformityTestAccepts_eq_false_iff]
        exact ⟨a, b, hratio (t₁ a) ha (t₂ b) hb⟩
      have hmap_eq :
          (((iid μ₂ m₂).map (fun t₂ => uniformityTestAccepts w ε t₁ t₂)) false).toReal =
          ((iid μ₂ m₂).toOuterMeasure {t₂ | uniformityTestAccepts w ε t₁ t₂ = false}).toReal := by
        rw [PMF.map_apply, toOuterMeasure_eq_tsum_mul_indicator]
        congr 1
        refine tsum_congr fun t₂ => ?_
        by_cases h : uniformityTestAccepts w ε t₁ t₂ = false <;> simp [h]
      rw [hmap_eq]
      exact ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
        ((iid μ₂ m₂).toOuterMeasure.mono hsub)
    rw [toOuterMeasure_apply_toReal, Finset.sum_mul]
    refine Finset.sum_le_sum fun t₁ _ => ?_
    by_cases ht₁ : t₁ ∈ E₁
    · simp only [ht₁, ↓reduceIte]
      exact mul_le_mul_of_nonneg_left (hstep1 t₁ ht₁) ENNReal.toReal_nonneg
    · simp only [ht₁, ↓reduceIte, zero_mul]
      exact mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  -- Lower bound `Pr[E₁] ≥ 5/6` and `Pr[E₂] ≥ 5/6`.
  have hE₁ : (5 : ℝ) / 6 ≤ ((iid μ₁ m₁).toOuterMeasure E₁).toReal := by
    have hcomp : ((iid μ₁ m₁).toOuterMeasure E₁ᶜ).toReal ≤ 1 / 6 := by
      have hEq : E₁ᶜ = {t₁ | ∀ a, t₁ a ∈ ((H' : Set (Fin n)))ᶜ} := by
        ext t₁; simp [E₁]
      rw [hEq, toOuterMeasure_iid_forall, ENNReal.toReal_pow]
      have h1 : (μ₁.toOuterMeasure (H' : Set (Fin n))ᶜ).toReal =
          1 - (μ₁.toOuterMeasure (H' : Set (Fin n))).toReal := by
        linarith [toOuterMeasure_toReal_add_compl μ₁ (H' : Set (Fin n))]
      rw [h1]
      have hp_eq : (μ₁.toOuterMeasure (H' : Set (Fin n))).toReal =
          subsetWeight w H' / subsetWeight w S := by
        rw [condWeightPMF_toOuterMeasure_finset_toReal hw hS H',
          Finset.inter_eq_left.mpr (Finset.filter_subset _ S)]
      have hp_le1 : subsetWeight w H' / subsetWeight w S ≤ 1 := by
        rw [div_le_one hS]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S)
          fun i hi _ => hw i hi
      rw [hp_eq]
      exact one_sub_pow_le_one_sixth hε0 hbounds.2.le hp_le1 hm₁
    linarith [toOuterMeasure_toReal_add_compl (iid μ₁ m₁) E₁]
  have hE₂ : (5 : ℝ) / 6 ≤ ((iid μ₂ m₂).toOuterMeasure E₂).toReal := by
    have hcomp : ((iid μ₂ m₂).toOuterMeasure E₂ᶜ).toReal ≤ 1 / 6 := by
      have hEq : E₂ᶜ = {t₂ | ∀ b, t₂ b ∈ ((L' : Set (Fin n)))ᶜ} := by
        ext t₂; simp [E₂]
      rw [hEq, toOuterMeasure_iid_forall, ENNReal.toReal_pow]
      have h1 : (μ₂.toOuterMeasure (L' : Set (Fin n))ᶜ).toReal =
          1 - (μ₂.toOuterMeasure (L' : Set (Fin n))).toReal := by
        linarith [toOuterMeasure_toReal_add_compl μ₂ (L' : Set (Fin n))]
      rw [h1]
      have hp_eq : (μ₂.toOuterMeasure (L' : Set (Fin n))).toReal =
          (L'.card : ℝ) / (S.card : ℝ) := by
        rw [uniformSubsetPMF_toOuterMeasure_finset_toReal S hSne L',
          Finset.inter_eq_left.mpr (Finset.filter_subset _ S)]
      have hp_le1 : (L'.card : ℝ) / (S.card : ℝ) ≤ 1 := by
        rw [div_le_one hcard_pos]
        exact_mod_cast Finset.card_le_card (Finset.filter_subset _ S)
      rw [hp_eq]
      exact one_sub_pow_le_one_sixth hε0 hbounds.1.le hp_le1 hm₂
    linarith [toOuterMeasure_toReal_add_compl (iid μ₂ m₂) E₂]
  have hprod : (2 : ℝ) / 3 ≤
      ((iid μ₁ m₁).toOuterMeasure E₁).toReal * ((iid μ₂ m₂).toOuterMeasure E₂).toReal := by
    nlinarith
  exact le_trans hprod hprob_ge

/-- **Theorem 4** (`main.tex:202-208`, Testing Uniformity): using
`m = uniformitySampleCount ε = O((1 / ε) * log (1 / ε))` weighted conditional samples from `D_S`
and `m` uniform conditional samples from `S`, Algorithm 1 (`alg:uniformity`):
1. Returns `Accept` (`true`) with probability at least `2/3` (in fact `1`) if `D_S = 𝒰_S`;
2. Returns `Reject` (`false`) with probability at least `2/3` if `d_TV(D_S, 𝒰_S) > ε`. -/
public theorem testing_uniformity_theorem {n : ℕ} {w : Fin n → ℝ} {S : Finset (Fin n)}
    (hw : ∀ i ∈ S, 0 ≤ w i) (hS : 0 < subsetWeight w S) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let m := uniformitySampleCount ε
    ((m : ℝ) ≤ (4 / ε) * Real.log (6 / ε) + 1) ∧
    (condWeightPMF w S hw hS = uniformSubsetPMF S (nonempty_of_subsetWeight_pos hS) →
      (2 : ℝ) / 3 ≤ (uniformityTestPMF w S hw hS ε m m true).toReal) ∧
    (ε < dist (condWeightPMF w S hw hS) (uniformSubsetPMF S (nonempty_of_subsetWeight_pos hS)) →
      (2 : ℝ) / 3 ≤ (uniformityTestPMF w S hw hS ε m m false).toReal) := by
  intro m
  refine ⟨uniformitySampleCount_le hε0 hε1, ?_, ?_⟩
  · intro hunif
    rw [uniformityTest_accept_of_uniform hw hS hε0.le m m hunif]
    norm_num
  · intro hfar
    exact uniformityTest_reject_of_far hw hS hε0 hε1
      (le_uniformitySampleCount hε0 hε1) (le_uniformitySampleCount hε0 hε1) hfar

end Papers.arxiv_2504_15153
