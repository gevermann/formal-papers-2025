module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cameron Seth, "A Tolerant Independent Set
   Tester", arXiv:2503.21441, https://arxiv.org/abs/2503.21441. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_21441.TesterHelpers
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tolerant Independent Set Tester

This module formalizes Theorem `thm:tolerantTester` (`main.tex:162-165`, Section 3
`main.tex:311-395`, including Remark 1 `2/3` vs `1/3` error bounds) of Cameron Seth,
*A Tolerant Independent Set Tester* (`arXiv:2503.21441`):

* `Papers.arxiv_2503_21441.tolerant_independent_set_tester`: Theorem `thm:tolerantTester`,
  producing a `Cslib.DenseGraphTesting.canonicalTester` on `s ≤ C (ρ³ / ε²) log₂⁵(1 / ε)`
  sampled vertices (making at most `s.choose 2` queries) that accepts every graph
  `(ε / (c log₂⁴(1 / ε)))`-close to `HasRhoIndepSet · ρ` with probability at least `2 / 3` and
  accepts every graph `ε`-far from `HasRhoIndepSet · ρ` with probability at most `1 / 3`.
* `Papers.arxiv_2503_21441.tolerant_independent_set_tester_nonvacuous`: unconditional
  non-degenerate witness showing both the `IsClose` and `IsEpsFar` regimes are simultaneously
  inhabited on non-trivial graphs.
-/

public section

namespace Papers.arxiv_2503_21441

open SimpleGraph Finset

section MainTheorem

/-- Parameter scaling inequalities for the non-trivial regime (`0 < ε < ρ² / 2`) of
`thm:tolerantTester`. -/
private theorem tolerant_tester_params {ρ ε : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hε : 0 < ε) (hερ : ε < ρ ^ 2 / 2) :
    let L₁ : ℝ := Real.logb 2 (1 / ε)
    let s : ℕ := ⌈(2 : ℝ) ^ (35 : ℕ) * (ρ ^ 3 / ε ^ 2) * L₁ ^ 5⌉₊
    let m : ℕ := ⌊(1 - ε / (8 * ρ ^ 2)) * (ρ * (s : ℝ))⌋₊
    1 < L₁ ∧
      (2 : ℝ) ^ (35 : ℕ) * (ρ ^ 3 / ε ^ 2) * L₁ ^ 5 ≤ (s : ℝ) ∧
      (s : ℝ) ≤ (2 : ℝ) ^ (36 : ℕ) * (ρ ^ 3 / ε ^ 2) * L₁ ^ 5 ∧
      (2 : ℝ) ^ (37 : ℕ) ≤ (s : ℝ) ∧
      (2 : ℝ) ^ (36 : ℕ) * L₁ ^ 5 ≤ (ε / ρ) * (s : ℝ) ∧
      (2 : ℝ) ^ (37 : ℕ) * L₁ ^ 5 ≤ ρ * (s : ℝ) ∧
      (m : ℝ) ≤ (1 - ε / (8 * ρ ^ 2)) * (ρ * (s : ℝ)) ∧
      (1 - ε / (8 * ρ ^ 2)) * (ρ * (s : ℝ)) - 1 < (m : ℝ) ∧
      2 ≤ m ∧ m ≤ s := by
  intro L₁ s m
  have hL1_gt1 : 1 < L₁ := by
    have hlt : (2 : ℝ) < 1 / ε := by
      rw [lt_div_iff₀ hε]
      nlinarith only [hρ0, hρ1, hερ]
    calc
      (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ < Real.logb 2 (1 / ε) := Real.logb_lt_logb (by norm_num) (by norm_num) hlt
  have hL1_pos : 0 < L₁ := by linarith
  have hL1_pow5_ge1 : (1 : ℝ) ≤ L₁ ^ 5 := one_le_pow₀ hL1_gt1.le
  have hρ2_div_ε : 2 < ρ ^ 2 / ε := by rw [lt_div_iff₀ hε]; linarith
  have hρ3_div_ε2 : 4 < ρ ^ 3 / ε ^ 2 := by
    have h1 : 4 / ρ < ρ ^ 3 / ε ^ 2 := by
      rw [div_lt_div_iff₀ hρ0 (sq_pos_of_pos hε)]
      have hsq : (2 * ε) ^ 2 < (ρ ^ 2) ^ 2 :=
        pow_lt_pow_left₀ (by linarith) (by positivity) (by norm_num)
      nlinarith only [hsq, show (2 * ε) ^ 2 = 4 * ε ^ 2 by ring,
        show (ρ ^ 2) ^ 2 = ρ ^ 3 * ρ by ring]
    have h2 : (4 : ℝ) ≤ 4 / ρ := by rw [le_div_iff₀ hρ0]; linarith
    linarith
  have hs_lb : (2 : ℝ) ^ (35 : ℕ) * (ρ ^ 3 / ε ^ 2) * L₁ ^ 5 ≤ (s : ℝ) := Nat.le_ceil _
  have hs_ub : (s : ℝ) ≤ (2 : ℝ) ^ (36 : ℕ) * (ρ ^ 3 / ε ^ 2) * L₁ ^ 5 := by
    have hlt : (s : ℝ) < (2 : ℝ) ^ (35 : ℕ) * (ρ ^ 3 / ε ^ 2) * L₁ ^ 5 + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (35 : ℕ) * (ρ ^ 3 / ε ^ 2) * L₁ ^ 5 := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (35 : ℕ) * (ρ ^ 3 / ε ^ 2) := by
        nlinarith only [hρ3_div_ε2, show (1 : ℝ) ≤ (2 : ℝ) ^ (35 : ℕ) by norm_num]
      exact h1.trans (le_mul_of_one_le_right (by positivity) hL1_pow5_ge1)
    have h2 : (2 : ℝ) ^ (36 : ℕ) * (ρ ^ 3 / ε ^ 2) * L₁ ^ 5 =
        2 * ((2 : ℝ) ^ (35 : ℕ) * (ρ ^ 3 / ε ^ 2) * L₁ ^ 5) := by ring
    linarith
  have hs_ge_big : (2 : ℝ) ^ (37 : ℕ) ≤ (s : ℝ) := by
    have h1 : (2 : ℝ) ^ (37 : ℕ) ≤ (2 : ℝ) ^ (35 : ℕ) * (ρ ^ 3 / ε ^ 2) := by
      have h37 : (2 : ℝ) ^ (37 : ℕ) = (2 : ℝ) ^ (35 : ℕ) * 4 := by norm_num
      nlinarith only [h37, hρ3_div_ε2, show (0 : ℝ) < (2 : ℝ) ^ (35 : ℕ) by positivity]
    exact (h1.trans (le_mul_of_one_le_right (by positivity) hL1_pow5_ge1)).trans hs_lb
  have hs_pos_r : (0 : ℝ) < (s : ℝ) := lt_of_lt_of_le (by positivity) hs_ge_big
  have hεs_div_ρ : (2 : ℝ) ^ (36 : ℕ) * L₁ ^ 5 ≤ (ε / ρ) * (s : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hs_lb (show (0 : ℝ) ≤ ε / ρ by positivity)
    have hlhs : (ε / ρ) * ((2 : ℝ) ^ (35 : ℕ) * (ρ ^ 3 / ε ^ 2) * L₁ ^ 5) =
        (2 : ℝ) ^ (35 : ℕ) * (ρ ^ 2 / ε) * L₁ ^ 5 := by
      field_simp [hρ0.ne', hε.ne']
    rw [hlhs] at h1
    have h2 : (2 : ℝ) ^ (36 : ℕ) * L₁ ^ 5 ≤ (2 : ℝ) ^ (35 : ℕ) * (ρ ^ 2 / ε) * L₁ ^ 5 := by
      have h3 : (2 : ℝ) ^ (36 : ℕ) * L₁ ^ 5 = 2 * ((2 : ℝ) ^ (35 : ℕ) * L₁ ^ 5) := by ring
      have h4 : (2 : ℝ) ^ (35 : ℕ) * (ρ ^ 2 / ε) * L₁ ^ 5 =
          (ρ ^ 2 / ε) * ((2 : ℝ) ^ (35 : ℕ) * L₁ ^ 5) := by ring
      rw [h3, h4]
      exact mul_le_mul_of_nonneg_right hρ2_div_ε.le (by positivity)
    exact h2.trans h1
  have hρs_lb : (2 : ℝ) ^ (37 : ℕ) * L₁ ^ 5 ≤ ρ * (s : ℝ) := by
    have h2 : 2 * (ε / ρ) ≤ ρ := by rw [mul_div_assoc', div_le_iff₀ hρ0]; linarith
    have h1 : 2 * ((ε / ρ) * (s : ℝ)) ≤ ρ * (s : ℝ) := by
      linarith [mul_le_mul_of_nonneg_right h2 hs_pos_r.le]
    have h3 : (2 : ℝ) ^ (37 : ℕ) * L₁ ^ 5 = 2 * ((2 : ℝ) ^ (36 : ℕ) * L₁ ^ 5) := by ring
    linarith
  have hε_div_8ρ2 : ε / (8 * ρ ^ 2) < 1 / 16 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hm_le_real : (m : ℝ) ≤ (1 - ε / (8 * ρ ^ 2)) * (ρ * (s : ℝ)) :=
    Nat.floor_le (mul_nonneg (by linarith) (by positivity))
  have hm_gt_real : (1 - ε / (8 * ρ ^ 2)) * (ρ * (s : ℝ)) - 1 < (m : ℝ) := by
    have := Nat.lt_floor_add_one ((1 - ε / (8 * ρ ^ 2)) * (ρ * (s : ℝ)))
    linarith
  have hm_ge2 : 2 ≤ m := by
    have h1 : (2 : ℝ) < (m : ℝ) := by
      have h2 : (15 / 16 : ℝ) * (ρ * (s : ℝ)) ≤ (1 - ε / (8 * ρ ^ 2)) * (ρ * (s : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h3 : (2 : ℝ) ^ (37 : ℕ) ≤ ρ * (s : ℝ) :=
        (le_mul_of_one_le_right (by positivity) hL1_pow5_ge1).trans hρs_lb
      have h4 : (16 : ℝ) ≤ (2 : ℝ) ^ (37 : ℕ) := by norm_num
      linarith
    exact_mod_cast h1.le
  have hm_le_s : m ≤ s := by
    have h1 : (m : ℝ) ≤ (s : ℝ) := by
      have ha : 1 - ε / (8 * ρ ^ 2) ≤ 1 := by
        have : 0 < ε / (8 * ρ ^ 2) := by positivity
        linarith
      have hb : ρ * (s : ℝ) ≤ (s : ℝ) := by
        have := mul_le_mul_of_nonneg_right hρ1 hs_pos_r.le
        linarith
      have hc : (1 - ε / (8 * ρ ^ 2)) * (ρ * (s : ℝ)) ≤ 1 * (s : ℝ) :=
        mul_le_mul ha hb (by positivity) zero_le_one
      linarith
    exact_mod_cast h1
  exact ⟨hL1_gt1, hs_lb, hs_ub, hs_ge_big, hεs_div_ρ, hρs_lb, hm_le_real, hm_gt_real, hm_ge2,
    hm_le_s⟩

/-- Completeness of the canonical tester in the non-trivial regime (`main.tex:333-348`): every
graph `(ε / (c * log₂⁴(1 / ε)))`-close to `HasRhoIndepSet · ρ` is accepted with probability at
least `2 / 3`. -/
private theorem tolerant_tester_completeness {ρ ε : ℝ} {n : ℕ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hε : 0 < ε) (hερ : ε < ρ ^ 2 / 2)
    (hs_le_n : ⌈(2 : ℝ) ^ (35 : ℕ) * (ρ ^ 3 / ε ^ 2) * (Real.logb 2 (1 / ε)) ^ 5⌉₊ ≤ n)
    (G : SimpleGraph (Fin n))
    (hclose : IsClose G (fun H ↦ HasRhoIndepSet H ρ)
      (ε / (20 * (2048 : ℝ) ^ 2 * (Real.logb 2 (1 / ε)) ^ 4))) :
    let L₁ : ℝ := Real.logb 2 (1 / ε)
    let ℓ : ℝ := (2048 : ℝ) ^ 2 * L₁ ^ 4
    let s : ℕ := ⌈(2 : ℝ) ^ (35 : ℕ) * (ρ ^ 3 / ε ^ 2) * L₁ ^ 5⌉₊
    let m : ℕ := ⌊(1 - ε / (8 * ρ ^ 2)) * (ρ * (s : ℝ))⌋₊
    let thresh : ℝ := (ε / (ℓ * ρ ^ 2)) * (m : ℝ) ^ 2
    let D := tolerantIndepSetDecision s m thresh
    ∀ [DecidablePred D],
      (2 / 3 : ℝ) ≤
        Cslib.DenseGraphTesting.acceptProb
          (Cslib.DenseGraphTesting.canonicalTester n s hs_le_n D) G := by
  classical
  intro L₁ ℓ s m thresh D _
  set c : ℝ := 20 * (2048 : ℝ) ^ 2
  obtain ⟨hL1_gt1, hs_lb, _, hs_ge_big, hεs_div_ρ, hρs_lb, hm_le_real, _, hm_ge2, _⟩ :=
    tolerant_tester_params hρ0 hρ1 hε hερ
  change 1 < L₁ at hL1_gt1
  change (2 : ℝ) ^ (35 : ℕ) * (ρ ^ 3 / ε ^ 2) * L₁ ^ 5 ≤ (s : ℝ) at hs_lb
  change (2 : ℝ) ^ (37 : ℕ) ≤ (s : ℝ) at hs_ge_big
  change (2 : ℝ) ^ (36 : ℕ) * L₁ ^ 5 ≤ (ε / ρ) * (s : ℝ) at hεs_div_ρ
  change (2 : ℝ) ^ (37 : ℕ) * L₁ ^ 5 ≤ ρ * (s : ℝ) at hρs_lb
  change (m : ℝ) ≤ (1 - ε / (8 * ρ ^ 2)) * (ρ * (s : ℝ)) at hm_le_real
  change 2 ≤ m at hm_ge2
  have hs_le_n' : s ≤ n := hs_le_n
  have hL1_pos : 0 < L₁ := by linarith
  have hL1_pow5_ge1 : (1 : ℝ) ≤ L₁ ^ 5 := one_le_pow₀ hL1_gt1.le
  have hs_pos : 0 < s := by
    have : (0 : ℝ) < (s : ℝ) := lt_of_lt_of_le (by positivity) hs_ge_big
    exact_mod_cast this
  have hn_ge_s : (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast hs_le_n'
  have hn_pos : 0 < n := lt_of_lt_of_le hs_pos hs_le_n'
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hs_pos_r : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos
  have hℓ_pos : 0 < ℓ := by positivity
  have hthresh_pos : 0 < thresh := by
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    positivity
  rw [isClose_hasRhoIndepSet_iff] at hclose
  rcases hclose with ⟨U, hUcard, hUedge⟩
  rw [Fintype.card_fin] at hUcard hUedge
  let P : Finset (Fin n) → Prop := fun S ↦
    ∃ J : Finset (Fin n), J ⊆ S ∧ J.card = m ∧ (inducedEdgeCount G J : ℝ) < thresh
  rw [acceptProb_canonicalTester_eq_powersetCard hs_le_n D G P
    (fun e ↦ tolerantIndepSetDecision_comap_iff G m thresh e)]
  have hU_ge_ρn : ρ * (n : ℝ) - 1 < (U.card : ℝ) := by
    rw [hUcard]
    have := Nat.lt_floor_add_one (ρ * (n : ℝ))
    linarith
  have hU_le_ρn : (U.card : ℝ) ≤ ρ * (n : ℝ) := by
    rw [hUcard]
    exact Nat.floor_le (by positivity)
  have hρn_ge : (2 : ℝ) ^ (37 : ℕ) ≤ ρ * (n : ℝ) := by
    have h1 : ρ * (s : ℝ) ≤ ρ * (n : ℝ) := mul_le_mul_of_nonneg_left hn_ge_s hρ0.le
    have h2 : (2 : ℝ) ^ (37 : ℕ) ≤ ρ * (s : ℝ) :=
      (le_mul_of_one_le_right (by positivity) hL1_pow5_ge1).trans hρs_lb
    linarith
  have hεs_big : (2 : ℝ) ^ (36 : ℕ) ≤ (ε / ρ) * (s : ℝ) :=
    (le_mul_of_one_le_right (by positivity) hL1_pow5_ge1).trans hεs_div_ρ
  have hU_ge_m : m ≤ U.card := by
    have h1 : (m : ℝ) ≤ (U.card : ℝ) := by
      have h2 : (1 - ε / (8 * ρ ^ 2)) * (ρ * (s : ℝ)) ≤ ρ * (n : ℝ) - 1 := by
        have h3 : (ε / (8 * ρ ^ 2)) * (ρ * (s : ℝ)) = ((ε / ρ) * (s : ℝ)) / 8 := by
          field_simp [hρ0.ne']
        have h4 : (2 : ℝ) ≤ ((ε / ρ) * (s : ℝ)) / 8 := by
          linarith [show (16 : ℝ) ≤ (2 : ℝ) ^ (36 : ℕ) by norm_num]
        have h5 : ρ * (s : ℝ) ≤ ρ * (n : ℝ) := mul_le_mul_of_nonneg_left hn_ge_s hρ0.le
        have h6 : (1 - ε / (8 * ρ ^ 2)) * (ρ * (s : ℝ)) =
            ρ * (s : ℝ) - (ε / (8 * ρ ^ 2)) * (ρ * (s : ℝ)) := by ring
        linarith
      linarith
    exact_mod_cast h1
  -- Step 1: `Pr[|S ∩ U| < m] ≤ 1 / 100` by Chebyshev
  let A := ((Finset.univ : Finset (Fin n)).powersetCard s).filter fun S ↦ m ≤ (S ∩ U).card
  let Ac := ((Finset.univ : Finset (Fin n)).powersetCard s).filter fun S ↦ (S ∩ U).card < m
  let μ : ℝ := (s : ℝ) * ((Finset.univ ∩ U).card : ℝ) / ((Finset.univ : Finset (Fin n)).card : ℝ)
  let δ : ℝ := ((ε / ρ) * (s : ℝ)) / 16
  have hδ_pos : 0 < δ := by positivity
  have hμ_ge : ρ * (s : ℝ) - 1 ≤ μ := by
    have hcardV : ((Finset.univ : Finset (Fin n)).card : ℝ) = (n : ℝ) := by
      rw [Finset.card_univ, Fintype.card_fin]
    simp only [μ, Finset.univ_inter, hcardV]
    have h1 : (s : ℝ) * (ρ * (n : ℝ) - 1) / (n : ℝ) ≤ (s : ℝ) * (U.card : ℝ) / (n : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hU_ge_ρn.le hs_pos_r.le) hn_pos_r.le
    have h2 : (s : ℝ) * (ρ * (n : ℝ) - 1) / (n : ℝ) = ρ * (s : ℝ) - (s : ℝ) / (n : ℝ) := by
      field_simp [hn_pos_r.ne']
    have h3 : (s : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos_r).mpr hn_ge_s
    linarith
  have hm_le_μδ : (m : ℝ) ≤ μ - δ := by
    have hrew :
        (1 - ε / (8 * ρ ^ 2)) * (ρ * (s : ℝ)) = ρ * (s : ℝ) - ((ε / ρ) * (s : ℝ)) / 8 := by
      rw [sub_mul, one_mul]
      congr 1
      field_simp [hρ0.ne']
    have h1 : (1 : ℝ) ≤ δ := by
      simp only [δ]
      linarith [show (16 : ℝ) ≤ (2 : ℝ) ^ (36 : ℕ) by norm_num]
    have h2δ : ((ε / ρ) * (s : ℝ)) / 8 = 2 * δ := by simp only [δ]; ring
    linarith
  have hAc_le : (Ac.card : ℝ) / (n.choose s : ℝ) ≤ 1 / 100 := by
    have hsub : Ac ⊆ ((Finset.univ : Finset (Fin n)).powersetCard s).filter
        fun W ↦ ((W ∩ U).card : ℝ) < μ - δ := by
      intro S hS
      rcases Finset.mem_filter.mp hS with ⟨hSp, hlt⟩
      refine Finset.mem_filter.mpr ⟨hSp, ?_⟩
      have : ((S ∩ U).card : ℝ) < (m : ℝ) := by exact_mod_cast hlt
      linarith
    have hcheb := card_filter_powersetCard_lt_le_chebyshev (n := s) (Finset.univ : Finset (Fin n)) U
      (by rw [Finset.card_univ, Fintype.card_fin]; exact hs_le_n') hδ_pos
    have hcardV : (Finset.univ : Finset (Fin n)).card = n := by
      rw [Finset.card_univ, Fintype.card_fin]
    have hμ_eq : μ = (s : ℝ) * ((Finset.univ ∩ U).card : ℝ) / (n : ℝ) := by simp only [μ, hcardV]
    rw [hcardV, ← hμ_eq] at hcheb
    have h1 : (Ac.card : ℝ) / (n.choose s : ℝ) ≤ μ / δ ^ 2 := by
      refine (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)).trans hcheb
      exact_mod_cast Finset.card_le_card hsub
    refine h1.trans ?_
    have hμ_le : μ ≤ ρ * (s : ℝ) := by
      simp only [μ, Finset.univ_inter, hcardV]
      rw [div_le_iff₀ hn_pos_r]
      have := mul_le_mul_of_nonneg_left hU_le_ρn hs_pos_r.le
      linarith
    have hdiv_le : μ / δ ^ 2 ≤ (ρ * (s : ℝ)) / δ ^ 2 :=
      div_le_div_of_nonneg_right hμ_le (sq_nonneg δ)
    refine hdiv_le.trans ?_
    have heq : (ρ * (s : ℝ)) / δ ^ 2 = 256 * (ρ ^ 3 / ε ^ 2) / (s : ℝ) := by
      simp only [δ]
      field_simp [hρ0.ne', hε.ne', hs_pos_r.ne']
      ring
    rw [heq, div_le_div_iff₀ hs_pos_r (by norm_num)]
    have h256 : (25600 : ℝ) ≤ (2 : ℝ) ^ (35 : ℕ) * L₁ ^ 5 :=
      (by norm_num : (25600 : ℝ) ≤ (2 : ℝ) ^ (35 : ℕ)).trans
        (le_mul_of_one_le_right (by positivity) hL1_pow5_ge1)
    have hbig : 25600 * (ρ ^ 3 / ε ^ 2) ≤ (2 : ℝ) ^ (35 : ℕ) * (ρ ^ 3 / ε ^ 2) * L₁ ^ 5 := by
      have hmul := mul_le_mul_of_nonneg_right h256 (show 0 ≤ ρ ^ 3 / ε ^ 2 by positivity)
      linarith [show (2 : ℝ) ^ (35 : ℕ) * L₁ ^ 5 * (ρ ^ 3 / ε ^ 2) =
        (2 : ℝ) ^ (35 : ℕ) * (ρ ^ 3 / ε ^ 2) * L₁ ^ 5 by ring]
    linarith
  -- Step 2: Double-counting Markov bound on `bad ⊆ A`
  let bad := A.filter fun S ↦
    ∀ J ∈ (S ∩ U).powersetCard m, thresh ≤ (inducedEdgeCount G J : ℝ)
  have hbad_le : (bad.card : ℝ) / (n.choose s : ℝ) ≤ 1 / 10 := by
    have hmarkov := completeness_bad_count_le (s := s) (m := m) G U thresh
    have hsum_eq : ∑ J ∈ U.powersetCard m, (inducedEdgeCount G J : ℝ) =
        ((U.card - 2).choose (m - 2) : ℝ) * (inducedEdgeCount G U : ℝ) := by
      exact_mod_cast sum_inducedEdgeCount_powersetCard G U hm_ge2
    have hUm_pos : (0 : ℝ) < (U.card.choose m : ℝ) := by exact_mod_cast Nat.choose_pos hU_ge_m
    have havg_le : (∑ J ∈ U.powersetCard m, (inducedEdgeCount G J : ℝ)) /
        (U.card.choose m : ℝ) ≤ thresh / 10 := by
      rw [hsum_eq, mul_div_right_comm]
      have hrat := choose_ratio_le_sq_div hU_ge_m hm_ge2
      have h1 : (((U.card - 2).choose (m - 2) : ℝ) / (U.card.choose m : ℝ)) *
          (inducedEdgeCount G U : ℝ) ≤
          ((m : ℝ) ^ 2 / (U.card : ℝ) ^ 2) * ((ε / (c * L₁ ^ 4)) * (n : ℝ) ^ 2) :=
        mul_le_mul hrat hUedge (Nat.cast_nonneg _) (by positivity)
      refine h1.trans ?_
      have hU_sq : (ρ * (n : ℝ)) ^ 2 / 2 ≤ (U.card : ℝ) ^ 2 := by
        have hU_ge : (3 / 4 : ℝ) * (ρ * (n : ℝ)) ≤ (U.card : ℝ) := by
          linarith [show (4 : ℝ) ≤ (2 : ℝ) ^ (37 : ℕ) by norm_num]
        have hsq := pow_le_pow_left₀ (by positivity) hU_ge 2
        have hnum : (ρ * (n : ℝ)) ^ 2 / 2 ≤ ((3 / 4 : ℝ) * (ρ * (n : ℝ))) ^ 2 := by
          have : ((3 / 4 : ℝ) * (ρ * (n : ℝ))) ^ 2 - (ρ * (n : ℝ)) ^ 2 / 2 =
              (1 / 16 : ℝ) * (ρ * (n : ℝ)) ^ 2 := by ring
          linarith [show 0 ≤ (1 / 16 : ℝ) * (ρ * (n : ℝ)) ^ 2 by positivity]
        exact hnum.trans hsq
      have hdiv : (m : ℝ) ^ 2 / (U.card : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 / ((ρ * (n : ℝ)) ^ 2 / 2) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hU_sq
      have h2 := mul_le_mul_of_nonneg_right hdiv
        (show 0 ≤ (ε / (c * L₁ ^ 4)) * (n : ℝ) ^ 2 by positivity)
      refine h2.trans ?_
      have heq : (m : ℝ) ^ 2 / ((ρ * (n : ℝ)) ^ 2 / 2) * ((ε / (c * L₁ ^ 4)) * (n : ℝ) ^ 2) =
          thresh / 10 := by
        simp only [thresh, ℓ, c]
        field_simp [hρ0.ne', hn_pos_r.ne', hL1_pos.ne']
        ring
      exact heq.le
    have hbad_A : (bad.card : ℝ) ≤ (A.card : ℝ) / 10 := by
      have h1 : (bad.card : ℝ) * thresh ≤
          (A.card : ℝ) * ((∑ J ∈ U.powersetCard m, (inducedEdgeCount G J : ℝ)) /
            (U.card.choose m : ℝ)) := by
        rw [mul_div_assoc', le_div_iff₀ hUm_pos]
        exact hmarkov
      have h2 : (A.card : ℝ) * ((∑ J ∈ U.powersetCard m, (inducedEdgeCount G J : ℝ)) /
          (U.card.choose m : ℝ)) ≤ (A.card : ℝ) * (thresh / 10) :=
        mul_le_mul_of_nonneg_left havg_le (Nat.cast_nonneg _)
      have h3 : (bad.card : ℝ) * thresh ≤ ((A.card : ℝ) / 10) * thresh := by linarith
      exact le_of_mul_le_mul_right h3 hthresh_pos
    have hA_le : (A.card : ℝ) ≤ (n.choose s : ℝ) := by
      have h := Finset.card_le_card (Finset.filter_subset _ _ :
        A ⊆ (Finset.univ : Finset (Fin n)).powersetCard s)
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at h
      exact_mod_cast h
    have hns_pos : (0 : ℝ) < (n.choose s : ℝ) := by exact_mod_cast Nat.choose_pos hs_le_n'
    rw [div_le_iff₀ hns_pos]
    linarith
  -- Step 3: Every `S ∈ A \ bad` satisfies `P S`
  have hsub_acc : A \ bad ⊆ ((Finset.univ : Finset (Fin n)).powersetCard s).filter P := by
    intro S hS
    rcases Finset.mem_sdiff.mp hS with ⟨hSA, hSnotbad⟩
    have hSpow : S ∈ (Finset.univ : Finset (Fin n)).powersetCard s :=
      (Finset.mem_filter.mp hSA).1
    rw [Finset.mem_filter] at hSnotbad
    push Not at hSnotbad
    obtain ⟨J, hJpow, hJedge⟩ := hSnotbad hSA
    rcases Finset.mem_powersetCard.mp hJpow with ⟨hJSU, hJcard⟩
    exact Finset.mem_filter.mpr ⟨hSpow, J, hJSU.trans Finset.inter_subset_left, hJcard, hJedge⟩
  have hns_pos : (0 : ℝ) < (n.choose s : ℝ) := by exact_mod_cast Nat.choose_pos hs_le_n'
  have hA_add_Ac : (A.card : ℝ) + (Ac.card : ℝ) = (n.choose s : ℝ) := by
    have hnat : A.card + Ac.card = ((Finset.univ : Finset (Fin n)).powersetCard s).card := by
      have h := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin n)).powersetCard s) (p := fun S ↦ m ≤ (S ∩ U).card)
      have heq : ((Finset.univ : Finset (Fin n)).powersetCard s).filter
          (fun S ↦ ¬ m ≤ (S ∩ U).card) = Ac := by
        ext S; simp only [Ac, Finset.mem_filter, not_le]
      rwa [heq] at h
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at hnat
    exact_mod_cast hnat
  have hbad_sub_A : bad ⊆ A := Finset.filter_subset _ _
  have hdiff_card : ((A \ bad).card : ℝ) = (A.card : ℝ) - (bad.card : ℝ) := by
    rw [Finset.card_sdiff_of_subset hbad_sub_A, Nat.cast_sub (Finset.card_le_card hbad_sub_A)]
  have hacc_ge : ((A \ bad).card : ℝ) / (n.choose s : ℝ) ≤
      (#(((Finset.univ : Finset (Fin n)).powersetCard s).filter P) : ℝ) / (n.choose s : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub_acc) hns_pos.le
  have hcalc : (2 / 3 : ℝ) ≤ ((A \ bad).card : ℝ) / (n.choose s : ℝ) := by
    rw [hdiff_card, sub_div]
    have hA_div : (A.card : ℝ) / (n.choose s : ℝ) = 1 - (Ac.card : ℝ) / (n.choose s : ℝ) := by
      rw [eq_sub_iff_add_eq, ← add_div, hA_add_Ac, div_self hns_pos.ne']
    linarith
  exact hcalc.trans hacc_ge

/-- Per-fingerprint conditioned Chernoff bound inside soundness of `thm:tolerantTester`
(`main.tex:355-378`). -/
private theorem tolerant_tester_soundness_per_fp {ρ ε : ℝ} {n : ℕ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hε : 0 < ε) (hερ : ε < ρ ^ 2 / 2)
    (hs_le_n : ⌈(2 : ℝ) ^ (35 : ℕ) * (ρ ^ 3 / ε ^ 2) * (Real.logb 2 (1 / ε)) ^ 5⌉₊ ≤ n)
    (G : SimpleGraph (Fin n)) (fp : Fingerprint (Fin n))
    (hk1 : 1 ≤ fp.seq.length)
    (hα_ge : ε / (2 * ρ ^ 2) ≤ 1 - ((containerGen G fp).card : ℝ) / (ρ * (n : ℝ)))
    (hα_le1 : 1 - ((containerGen G fp).card : ℝ) / (ρ * (n : ℝ)) ≤ 1)
    (hCeq : ((containerGen G fp).card : ℝ) =
      (1 - (1 - ((containerGen G fp).card : ℝ) / (ρ * (n : ℝ)))) * (ρ * (n : ℝ)))
    (hlen : (fp.seq.length : ℝ) ≤
      32 * (1 - ((containerGen G fp).card : ℝ) / (ρ * (n : ℝ))) * ρ ^ 2 *
        (Real.logb 2 (8 * ρ / ε)) ^ 2 / ε) :
    let L₁ : ℝ := Real.logb 2 (1 / ε)
    let s : ℕ := ⌈(2 : ℝ) ^ (35 : ℕ) * (ρ ^ 3 / ε ^ 2) * L₁ ^ 5⌉₊
    let α : ℝ := 1 - ((containerGen G fp).card : ℝ) / (ρ * (n : ℝ))
    let ev := ((Finset.univ : Finset (Fin n)).powersetCard s).filter fun S ↦
      fp.verts ⊆ S ∧ (1 - (5 / 8 : ℝ) * α) * (ρ * (s : ℝ)) ≤ ((S ∩ containerGen G fp).card : ℝ)
    (ev.card : ℝ) / (n.choose s : ℝ) ≤
      ((s.choose fp.verts.card : ℝ) / (n.choose fp.verts.card : ℝ)) *
        Real.exp (-(6 * (fp.seq.length : ℝ) * Real.log (s : ℝ))) := by
  classical
  intro L₁ s α ev
  obtain ⟨hL1_gt1, hs_lb, hs_ub, hs_ge_big, hεs_div_ρ, _, _, _, _, _⟩ :=
    tolerant_tester_params hρ0 hρ1 hε hερ
  change 1 < L₁ at hL1_gt1
  change (2 : ℝ) ^ (35 : ℕ) * (ρ ^ 3 / ε ^ 2) * L₁ ^ 5 ≤ (s : ℝ) at hs_lb
  change (s : ℝ) ≤ (2 : ℝ) ^ (36 : ℕ) * (ρ ^ 3 / ε ^ 2) * L₁ ^ 5 at hs_ub
  change (2 : ℝ) ^ (37 : ℕ) ≤ (s : ℝ) at hs_ge_big
  change (2 : ℝ) ^ (36 : ℕ) * L₁ ^ 5 ≤ (ε / ρ) * (s : ℝ) at hεs_div_ρ
  have hs_le_n' : s ≤ n := hs_le_n
  have hL1_pos : 0 < L₁ := by linarith
  have hL1_pow3_ge1 : (1 : ℝ) ≤ L₁ ^ 3 := one_le_pow₀ hL1_gt1.le
  have hs_pos : 0 < s := by
    have : (0 : ℝ) < (s : ℝ) := lt_of_lt_of_le (by positivity) hs_ge_big
    exact_mod_cast this
  have hn_ge_s : (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast hs_le_n'
  have hn_pos : 0 < n := lt_of_lt_of_le hs_pos hs_le_n'
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hs_pos_r : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos
  set L : ℝ := Real.logb 2 (8 * ρ / ε)
  have hL4 : 4 ≤ L := four_le_logb_eight_rho_div_eps hε hρ0 hρ1 hερ.le
  have hL_le : L ≤ 4 * L₁ := by
    have harg : 8 * ρ / ε ≤ (2 : ℝ) ^ (3 : ℕ) * (1 / ε) := by
      have : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
      rw [this, mul_one_div]
      exact div_le_div_of_nonneg_right (by linarith) hε.le
    have hle := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) harg
    rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)] at hle
    linarith
  have hL2 : L ^ 2 ≤ 16 * L₁ ^ 2 := by nlinarith only [hL4, hL_le, hL1_pos]
  have hlog_s : Real.log (s : ℝ) ≤ 34 * L₁ :=
    log_sample_bound hρ0 hρ1 hε hL1_gt1 hs_pos hs_ub
  set f : ℕ := fp.verts.card
  set k : ℕ := fp.seq.length
  have hf_le_k1 : f ≤ k + 1 := Fingerprint.card_verts_le fp
  have hf_le_2k : (f : ℝ) ≤ 2 * (k : ℝ) := by
    have : f ≤ 2 * k := by omega
    exact_mod_cast this
  have hα_pos : 0 < α := lt_of_lt_of_le (by positivity) hα_ge
  have hα_ge_k : ε * (k : ℝ) / (512 * ρ ^ 2 * L₁ ^ 2) ≤ α := by
    have h1 : (k : ℝ) ≤ 512 * α * ρ ^ 2 * L₁ ^ 2 / ε := by
      refine hlen.trans (div_le_div_of_nonneg_right ?_ hε.le)
      have hfac : 0 ≤ 32 * α * ρ ^ 2 := by positivity
      calc
        32 * α * ρ ^ 2 * L ^ 2 ≤ 32 * α * ρ ^ 2 * (16 * L₁ ^ 2) :=
          mul_le_mul_of_nonneg_left hL2 hfac
        _ = 512 * α * ρ ^ 2 * L₁ ^ 2 := by ring
    rw [div_le_iff₀ (by positivity)]
    have h2 := (le_div_iff₀ hε).mp h1
    linarith
  have hf_le_s : f ≤ s := by
    by_cases hemp : ev = ∅
    · have hk_le : (k : ℝ) ≤ 512 * ρ ^ 2 * L₁ ^ 2 / ε := by
        refine hlen.trans (div_le_div_of_nonneg_right ?_ hε.le)
        have h1 : 32 * α * L ^ 2 ≤ 512 * L₁ ^ 2 := by
          calc
            32 * α * L ^ 2 ≤ 32 * (16 * L₁ ^ 2) :=
              mul_le_mul (by linarith) hL2 (sq_nonneg L) (by norm_num)
            _ = 512 * L₁ ^ 2 := by ring
        calc
          32 * α * ρ ^ 2 * L ^ 2 = (32 * α * L ^ 2) * ρ ^ 2 := by ring
          _ ≤ (512 * L₁ ^ 2) * ρ ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ρ)
          _ = 512 * ρ ^ 2 * L₁ ^ 2 := by ring
      have h1 : 1024 * ρ ^ 2 * L₁ ^ 2 / ε ≤ (s : ℝ) := by
        have h2 : ρ ^ 2 / ε ≤ ρ ^ 3 / ε ^ 2 := by
          rw [div_le_div_iff₀ hε (sq_pos_of_pos hε)]
          have hερ' : ε ≤ ρ := by nlinarith only [hρ0, hρ1, hερ]
          have hmul := mul_le_mul_of_nonneg_left hερ' (by positivity : 0 ≤ ρ ^ 2 * ε)
          linarith [show ρ ^ 2 * ε * ε = ρ ^ 2 * ε ^ 2 by ring,
            show ρ ^ 2 * ε * ρ = ρ ^ 3 * ε by ring]
        have h3 : L₁ ^ 2 ≤ L₁ ^ 5 := by
          have := mul_le_mul_of_nonneg_left hL1_pow3_ge1 (sq_nonneg L₁)
          linarith [show L₁ ^ 2 * L₁ ^ 3 = L₁ ^ 5 by ring]
        have h4 : (ρ ^ 2 / ε) * L₁ ^ 2 ≤ (ρ ^ 3 / ε ^ 2) * L₁ ^ 5 :=
          mul_le_mul h2 h3 (sq_nonneg L₁) (by positivity)
        have h5 : 1024 * ρ ^ 2 * L₁ ^ 2 / ε = 1024 * ((ρ ^ 2 / ε) * L₁ ^ 2) := by ring
        have h6 : 1024 * ((ρ ^ 2 / ε) * L₁ ^ 2) ≤
            (2 : ℝ) ^ (35 : ℕ) * ((ρ ^ 3 / ε ^ 2) * L₁ ^ 5) :=
          mul_le_mul (by norm_num) h4 (by positivity) (by positivity)
        linarith [show (2 : ℝ) ^ (35 : ℕ) * ((ρ ^ 3 / ε ^ 2) * L₁ ^ 5) =
          (2 : ℝ) ^ (35 : ℕ) * (ρ ^ 3 / ε ^ 2) * L₁ ^ 5 by ring]
      have hle : (f : ℝ) ≤ (s : ℝ) := by
        have : 2 * (512 * ρ ^ 2 * L₁ ^ 2 / ε) = 1024 * ρ ^ 2 * L₁ ^ 2 / ε := by ring
        linarith
      exact_mod_cast hle
    · rcases Finset.nonempty_iff_ne_empty.mpr hemp with ⟨S, hS⟩
      rcases Finset.mem_filter.mp hS with ⟨hSpow, hFS, _⟩
      have := Finset.card_le_card hFS
      rwa [(Finset.mem_powersetCard.mp hSpow).2] at this
  let μ_fp : ℝ := ((s - f : ℕ) : ℝ) *
    (((Finset.univ \ fp.verts) ∩ (containerGen G fp \ fp.verts)).card : ℝ) /
    ((Finset.univ \ fp.verts).card : ℝ)
  have hμ_le : μ_fp ≤ (1 - α) * (ρ * (s : ℝ)) := by
    have hVcard : (Finset.univ \ fp.verts).card = n - f := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    have hCsub : ((Finset.univ \ fp.verts) ∩ (containerGen G fp \ fp.verts)).card ≤
        (containerGen G fp).card :=
      Finset.card_le_card (Finset.inter_subset_right.trans Finset.sdiff_subset)
    by_cases hnf0 : n - f = 0
    · have hsf0 : s - f = 0 := by omega
      simp only [μ_fp, hsf0, Nat.cast_zero, zero_mul, zero_div]
      exact mul_nonneg (by linarith) (by positivity)
    · have hnf_pos : (0 : ℝ) < ((n - f : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hnf0
      have hratio : ((s - f : ℕ) : ℝ) / ((n - f : ℕ) : ℝ) ≤ (s : ℝ) / (n : ℝ) := by
        rw [div_le_div_iff₀ hnf_pos hn_pos_r, Nat.cast_sub hf_le_s,
          Nat.cast_sub (hf_le_s.trans hs_le_n')]
        have hf_nn : (0 : ℝ) ≤ (f : ℝ) := Nat.cast_nonneg f
        nlinarith only [hn_ge_s, hf_nn]
      have h1 : μ_fp ≤ ((s - f : ℕ) : ℝ) / ((n - f : ℕ) : ℝ) * ((containerGen G fp).card : ℝ) := by
        simp only [μ_fp, hVcard, mul_div_right_comm]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hCsub) (by positivity)
      refine h1.trans ?_
      have h2 : ((s - f : ℕ) : ℝ) / ((n - f : ℕ) : ℝ) * ((containerGen G fp).card : ℝ) ≤
          (s : ℝ) / (n : ℝ) * ((containerGen G fp).card : ℝ) :=
        mul_le_mul_of_nonneg_right hratio (Nat.cast_nonneg _)
      refine h2.trans ?_
      rw [hCeq]
      have heq : (s : ℝ) / (n : ℝ) * ((1 - α) * (ρ * (n : ℝ))) = (1 - α) * (ρ * (s : ℝ)) := by
        field_simp [hn_pos_r.ne']
      exact heq.le
  let ϑ : ℝ := (1 - (5 / 8 : ℝ) * α) * (ρ * (s : ℝ)) - (f : ℝ)
  have hf_le_gap : (f : ℝ) ≤ (1 / 8 : ℝ) * α * (ρ * (s : ℝ)) := by
    have h1 : (1 / 8 : ℝ) * (ε * (k : ℝ) / (512 * ρ ^ 2 * L₁ ^ 2)) * (ρ * (s : ℝ)) ≤
        (1 / 8 : ℝ) * α * (ρ * (s : ℝ)) := by
      have ha : (1 / 8 : ℝ) * (ε * (k : ℝ) / (512 * ρ ^ 2 * L₁ ^ 2)) ≤ (1 / 8 : ℝ) * α :=
        mul_le_mul_of_nonneg_left hα_ge_k (by norm_num)
      exact mul_le_mul_of_nonneg_right ha (by positivity)
    refine le_trans ?_ h1
    have hrew : (1 / 8 : ℝ) * (ε * (k : ℝ) / (512 * ρ ^ 2 * L₁ ^ 2)) * (ρ * (s : ℝ)) =
        (((ε / ρ) * (s : ℝ)) / (4096 * L₁ ^ 2)) * (k : ℝ) := by
      field_simp [hρ0.ne', hL1_pos.ne']; ring
    rw [hrew]
    have hge2 : (2 : ℝ) ≤ ((ε / ρ) * (s : ℝ)) / (4096 * L₁ ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      have hL : L₁ ^ 2 ≤ L₁ ^ 5 := by
        have := mul_le_mul_of_nonneg_left hL1_pow3_ge1 (sq_nonneg L₁)
        linarith [show L₁ ^ 2 * L₁ ^ 3 = L₁ ^ 5 by ring]
      have h2 : 8192 * L₁ ^ 2 ≤ (2 : ℝ) ^ (36 : ℕ) * L₁ ^ 5 :=
        mul_le_mul (by norm_num) hL (sq_nonneg L₁) (by positivity)
      linarith
    have hmul := mul_le_mul_of_nonneg_right hge2 (Nat.cast_nonneg (α := ℝ) k)
    linarith
  have hgap : (1 / 4 : ℝ) * α * (ρ * (s : ℝ)) ≤ ϑ - μ_fp := by simp only [ϑ]; linarith
  have hϑ_ge_μ : μ_fp ≤ ϑ := by
    have : 0 < (1 / 4 : ℝ) * α * (ρ * (s : ℝ)) := by positivity
    linarith
  have hchern := card_powersetCard_superset_inter_ge_le hs_le_n' fp.verts (containerGen G fp)
    hf_le_s hϑ_ge_μ
  have hev_eq :
      ((Finset.univ : Finset (Fin n)).powersetCard s).filter
          (fun S ↦ fp.verts ⊆ S ∧ ϑ + (f : ℝ) ≤ ((S ∩ containerGen G fp).card : ℝ)) = ev := by
    ext S
    simp only [ev, ϑ, Finset.mem_filter, sub_add_cancel]
  rw [hev_eq] at hchern
  refine hchern.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
  have hsum_pos : 0 < ϑ + μ_fp := by
    have hμ_nn : 0 ≤ μ_fp :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    have : 0 < (1 / 4 : ℝ) * α * (ρ * (s : ℝ)) := by positivity
    linarith
  have hsum_le : ϑ + μ_fp ≤ 2 * (ρ * (s : ℝ)) := by
    have hf_nn : (0 : ℝ) ≤ (f : ℝ) := Nat.cast_nonneg f
    have hϑ_le : ϑ ≤ ρ * (s : ℝ) := by
      simp only [ϑ]
      have : 0 ≤ (5 / 8 : ℝ) * α * (ρ * (s : ℝ)) := by positivity
      linarith
    have hμ_le' : μ_fp ≤ ρ * (s : ℝ) := by
      have : 0 ≤ α * (ρ * (s : ℝ)) := by positivity
      linarith
    linarith
  have hrate1 : (α ^ 2 * (ρ * (s : ℝ))) / 32 ≤ (ϑ - μ_fp) ^ 2 / (ϑ + μ_fp) := by
    have hsq : ((1 / 4 : ℝ) * α * (ρ * (s : ℝ))) ^ 2 ≤ (ϑ - μ_fp) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hgap 2
    have h1 : ((1 / 4 : ℝ) * α * (ρ * (s : ℝ))) ^ 2 / (2 * (ρ * (s : ℝ))) ≤
        (ϑ - μ_fp) ^ 2 / (ϑ + μ_fp) :=
      (div_le_div_of_nonneg_left (sq_nonneg _) hsum_pos hsum_le).trans
        (div_le_div_of_nonneg_right hsq hsum_pos.le)
    have heq : ((1 / 4 : ℝ) * α * (ρ * (s : ℝ))) ^ 2 / (2 * (ρ * (s : ℝ))) =
        (α ^ 2 * (ρ * (s : ℝ))) / 32 := by
      field_simp [hρ0.ne', hs_pos_r.ne']; ring
    linarith
  have hrate2 : 6 * (k : ℝ) * Real.log (s : ℝ) ≤ (α ^ 2 * (ρ * (s : ℝ))) / 32 := by
    have hαsq : (ε * (k : ℝ) / (512 * ρ ^ 2 * L₁ ^ 2)) ^ 2 ≤ α ^ 2 :=
      pow_le_pow_left₀ (by positivity) hα_ge_k 2
    have h1 : (ε * (k : ℝ) / (512 * ρ ^ 2 * L₁ ^ 2)) ^ 2 * (ρ * (s : ℝ)) / 32 ≤
        (α ^ 2 * (ρ * (s : ℝ))) / 32 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hαsq (by positivity)) (by norm_num)
    refine le_trans ?_ h1
    have heq : (ε * (k : ℝ) / (512 * ρ ^ 2 * L₁ ^ 2)) ^ 2 * (ρ * (s : ℝ)) / 32 =
        ((ε ^ 2 * (s : ℝ)) / ((2 : ℝ) ^ (23 : ℕ) * ρ ^ 3 * L₁ ^ 4)) * (k : ℝ) ^ 2 := by
      field_simp [hρ0.ne', hL1_pos.ne']; ring
    rw [heq]
    have hk_sq : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
      have hk1_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      nlinarith only [hk1_r]
    have hcoeff : (2 : ℝ) ^ (12 : ℕ) * L₁ ≤
        (ε ^ 2 * (s : ℝ)) / ((2 : ℝ) ^ (23 : ℕ) * ρ ^ 3 * L₁ ^ 4) := by
      rw [le_div_iff₀ (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left hs_lb (sq_nonneg ε)
      have hrew : ε ^ 2 * ((2 : ℝ) ^ (35 : ℕ) * (ρ ^ 3 / ε ^ 2) * L₁ ^ 5) =
          (2 : ℝ) ^ (12 : ℕ) * L₁ * ((2 : ℝ) ^ (23 : ℕ) * ρ ^ 3 * L₁ ^ 4) := by
        field_simp [hε.ne']
      linarith
    have h6 : 6 * Real.log (s : ℝ) ≤ (2 : ℝ) ^ (12 : ℕ) * L₁ := by
      have h204 : (204 : ℝ) * L₁ ≤ (2 : ℝ) ^ (12 : ℕ) * L₁ :=
        mul_le_mul_of_nonneg_right (by norm_num) hL1_pos.le
      linarith
    have hstep1 : 6 * Real.log (s : ℝ) * (k : ℝ) ≤ ((2 : ℝ) ^ (12 : ℕ) * L₁) * (k : ℝ) :=
      mul_le_mul_of_nonneg_right h6 (Nat.cast_nonneg k)
    have hstep2 := mul_le_mul hcoeff hk_sq (Nat.cast_nonneg k) (by positivity)
    linarith
  linarith

/-- Soundness of the canonical tester in the non-trivial regime (`main.tex:349-390`): every graph
`ε`-far from `HasRhoIndepSet · ρ` is accepted with probability at most `1 / 3`. -/
private theorem tolerant_tester_soundness {ρ ε : ℝ} {n : ℕ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hε : 0 < ε) (hερ : ε < ρ ^ 2 / 2)
    (hs_le_n : ⌈(2 : ℝ) ^ (35 : ℕ) * (ρ ^ 3 / ε ^ 2) * (Real.logb 2 (1 / ε)) ^ 5⌉₊ ≤ n)
    (G : SimpleGraph (Fin n)) (hfar : IsEpsFar G (fun H ↦ HasRhoIndepSet H ρ) ε) :
    let L₁ : ℝ := Real.logb 2 (1 / ε)
    let ℓ : ℝ := (2048 : ℝ) ^ 2 * L₁ ^ 4
    let s : ℕ := ⌈(2 : ℝ) ^ (35 : ℕ) * (ρ ^ 3 / ε ^ 2) * L₁ ^ 5⌉₊
    let m : ℕ := ⌊(1 - ε / (8 * ρ ^ 2)) * (ρ * (s : ℝ))⌋₊
    let thresh : ℝ := (ε / (ℓ * ρ ^ 2)) * (m : ℝ) ^ 2
    let D := tolerantIndepSetDecision s m thresh
    ∀ [DecidablePred D],
      Cslib.DenseGraphTesting.acceptProb
        (Cslib.DenseGraphTesting.canonicalTester n s hs_le_n D) G ≤ (1 / 3 : ℝ) := by
  classical
  intro L₁ ℓ s m thresh D _
  obtain ⟨hL1_gt1, hs_lb, _, hs_ge_big, hεs_div_ρ, _, _, hm_gt_real, _, _⟩ :=
    tolerant_tester_params hρ0 hρ1 hε hερ
  change 1 < L₁ at hL1_gt1
  change (2 : ℝ) ^ (35 : ℕ) * (ρ ^ 3 / ε ^ 2) * L₁ ^ 5 ≤ (s : ℝ) at hs_lb
  change (2 : ℝ) ^ (37 : ℕ) ≤ (s : ℝ) at hs_ge_big
  change (2 : ℝ) ^ (36 : ℕ) * L₁ ^ 5 ≤ (ε / ρ) * (s : ℝ) at hεs_div_ρ
  change (1 - ε / (8 * ρ ^ 2)) * (ρ * (s : ℝ)) - 1 < (m : ℝ) at hm_gt_real
  have hs_le_n' : s ≤ n := hs_le_n
  have hL1_pos : 0 < L₁ := by linarith
  have hL1_pow5_ge1 : (1 : ℝ) ≤ L₁ ^ 5 := one_le_pow₀ hL1_gt1.le
  have hL1_pow4_ge1 : (1 : ℝ) ≤ L₁ ^ 4 := one_le_pow₀ hL1_gt1.le
  have hL1_pow2_ge1 : (1 : ℝ) ≤ L₁ ^ 2 := one_le_pow₀ hL1_gt1.le
  have hs_pos : 0 < s := by
    have : (0 : ℝ) < (s : ℝ) := lt_of_lt_of_le (by positivity) hs_ge_big
    exact_mod_cast this
  have hs_pos_r : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos
  let P : Finset (Fin n) → Prop := fun S ↦
    ∃ J : Finset (Fin n), J ⊆ S ∧ J.card = m ∧ (inducedEdgeCount G J : ℝ) < thresh
  rw [acceptProb_canonicalTester_eq_powersetCard hs_le_n D G P
    (fun e ↦ tolerantIndepSetDecision_comap_iff G m thresh e)]
  have hℓ_ge : 1024 * L₁ ^ 4 ≤ ℓ := by
    simp only [ℓ]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  obtain ⟨ℱ, hℱ_on, hℱ_props, hℱ_cover⟩ := graph_container_lemma hε hρ0 hρ1 hερ hℓ_ge hfar
  simp only [Fintype.card_fin] at hℱ_props hℱ_cover
  set L : ℝ := Real.logb 2 (8 * ρ / ε)
  have hL4 : 4 ≤ L := four_le_logb_eight_rho_div_eps hε hρ0 hρ1 hερ.le
  have hL_le : L ≤ 4 * L₁ := by
    have harg : 8 * ρ / ε ≤ (2 : ℝ) ^ (3 : ℕ) * (1 / ε) := by
      have : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
      rw [this, mul_one_div]
      exact div_le_div_of_nonneg_right (by linarith) hε.le
    have hle := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) harg
    rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)] at hle
    linarith
  have hL2 : L ^ 2 ≤ 16 * L₁ ^ 2 := by nlinarith only [hL4, hL_le, hL1_pos]
  have hsqrtℓ : Real.sqrt ℓ = 2048 * L₁ ^ 2 := by
    have heq : ℓ = (2048 * L₁ ^ 2) ^ 2 := by simp only [ℓ]; ring
    rw [heq, Real.sqrt_sq (by positivity)]
  have h32L2 : 32 * L ^ 2 / Real.sqrt ℓ ≤ 1 / 4 := by
    rw [hsqrtℓ, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  let αOf : Fingerprint (Fin n) → ℝ :=
    fun fp ↦ 1 - ((containerGen G fp).card : ℝ) / (ρ * (n : ℝ))
  let evOf : Fingerprint (Fin n) → Finset (Finset (Fin n)) := fun fp ↦
    ((Finset.univ : Finset (Fin n)).powersetCard s).filter
      fun S ↦ fp.verts ⊆ S ∧
        (1 - (5 / 8 : ℝ) * αOf fp) * (ρ * (s : ℝ)) ≤ ((S ∩ containerGen G fp).card : ℝ)
  have hcover :
      ((Finset.univ : Finset (Fin n)).powersetCard s).filter P ⊆ ℱ.biUnion evOf := by
    intro S hS
    rcases Finset.mem_filter.mp hS with ⟨hSpow, J, hJS, hJcard, hJedge⟩
    have hJsparse : (inducedEdgeCount G J : ℝ) < (ε / (ℓ * ρ ^ 2)) * (J.card : ℝ) ^ 2 := by
      rwa [hJcard]
    obtain ⟨fp, hfpℱ, hfpJ, hJinter⟩ := hℱ_cover J hJsparse
    refine Finset.mem_biUnion.mpr ⟨fp, hfpℱ, Finset.mem_filter.mpr ⟨hSpow, ?_, ?_⟩⟩
    · exact (Fingerprint.verts_subset_of_isOn hfpJ).trans hJS
    · have hα_ge : ε / (2 * ρ ^ 2) ≤ αOf fp := (hℱ_props fp hfpℱ).1
      have hα_pos : 0 < αOf fp := lt_of_lt_of_le (by positivity) hα_ge
      have hα_le1 : αOf fp ≤ 1 := (hℱ_props fp hfpℱ).2.1
      have h1 : (1 - αOf fp / 4) * (m : ℝ) ≤ ((J ∩ containerGen G fp).card : ℝ) := by
        rw [← hJcard]
        refine le_trans ?_ hJinter
        apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
        have : 32 * αOf fp * L ^ 2 / Real.sqrt ℓ ≤ αOf fp / 4 := by
          have hrew :
              32 * αOf fp * L ^ 2 / Real.sqrt ℓ = αOf fp * (32 * L ^ 2 / Real.sqrt ℓ) := by ring
          rw [hrew]
          linarith [mul_le_mul_of_nonneg_left h32L2 hα_pos.le]
        linarith
      have h2 : (1 - (3 / 8 : ℝ) * αOf fp) * (ρ * (s : ℝ)) ≤ (m : ℝ) := by
        have hsub1 : (ε / (8 * ρ ^ 2)) * (ρ * (s : ℝ)) ≤ (αOf fp / 4) * (ρ * (s : ℝ)) := by
          have : ε / (8 * ρ ^ 2) = (ε / (2 * ρ ^ 2)) / 4 := by ring
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        have hsub2 : (1 : ℝ) ≤ (αOf fp / 8) * (ρ * (s : ℝ)) := by
          have h3 : (ε / (16 * ρ ^ 2)) * (ρ * (s : ℝ)) ≤ (αOf fp / 8) * (ρ * (s : ℝ)) := by
            have : ε / (16 * ρ ^ 2) = (ε / (2 * ρ ^ 2)) / 8 := by ring
            exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          have h4 : (ε / (16 * ρ ^ 2)) * (ρ * (s : ℝ)) = ((ε / ρ) * (s : ℝ)) / 16 := by
            field_simp [hρ0.ne']
          have h16 : (16 : ℝ) ≤ (2 : ℝ) ^ (36 : ℕ) * L₁ ^ 5 :=
            (by norm_num : (16 : ℝ) ≤ (2 : ℝ) ^ (36 : ℕ)).trans
              (le_mul_of_one_le_right (by positivity) hL1_pow5_ge1)
          linarith
        have hrew : (1 - ε / (8 * ρ ^ 2)) * (ρ * (s : ℝ)) =
            ρ * (s : ℝ) - (ε / (8 * ρ ^ 2)) * (ρ * (s : ℝ)) := by ring
        have hrew2 : (1 - (3 / 8 : ℝ) * αOf fp) * (ρ * (s : ℝ)) =
            ρ * (s : ℝ) - (αOf fp / 4) * (ρ * (s : ℝ)) - (αOf fp / 8) * (ρ * (s : ℝ)) := by ring
        linarith
      have h3 : (1 - (5 / 8 : ℝ) * αOf fp) * (ρ * (s : ℝ)) ≤ (1 - αOf fp / 4) * (m : ℝ) := by
        have h4 : (1 - αOf fp / 4) * ((1 - (3 / 8 : ℝ) * αOf fp) * (ρ * (s : ℝ))) ≤
            (1 - αOf fp / 4) * (m : ℝ) := mul_le_mul_of_nonneg_left h2 (by linarith)
        have h5 : (1 - (5 / 8 : ℝ) * αOf fp) * (ρ * (s : ℝ)) ≤
            (1 - αOf fp / 4) * ((1 - (3 / 8 : ℝ) * αOf fp) * (ρ * (s : ℝ))) := by
          have hnn : 0 ≤ (3 / 32 : ℝ) * (αOf fp) ^ 2 * (ρ * (s : ℝ)) := by positivity
          linarith [show (1 - αOf fp / 4) * ((1 - (3 / 8 : ℝ) * αOf fp) * (ρ * (s : ℝ))) -
              (1 - (5 / 8 : ℝ) * αOf fp) * (ρ * (s : ℝ)) =
              (3 / 32 : ℝ) * (αOf fp) ^ 2 * (ρ * (s : ℝ)) by ring]
        exact h5.trans h4
      have h4 : ((J ∩ containerGen G fp).card : ℝ) ≤ ((S ∩ containerGen G fp).card : ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.inter_subset_inter_right hJS)
      exact h3.trans (h1.trans h4)
  have hunion :
      (#(((Finset.univ : Finset (Fin n)).powersetCard s).filter P) : ℝ) / (n.choose s : ℝ) ≤
        ∑ fp ∈ ℱ, ((evOf fp).card : ℝ) / (n.choose s : ℝ) := by
    have hcard : #(((Finset.univ : Finset (Fin n)).powersetCard s).filter P) ≤
        ∑ fp ∈ ℱ, (evOf fp).card :=
      (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (Nat.cast_nonneg _)
  set kMax : ℕ := ⌊512 * ρ ^ 2 * L₁ ^ 2 / ε⌋₊
  have hk_le_kMax : ∀ fp ∈ ℱ, fp.seq.length ≤ kMax := by
    intro fp hfp
    have hprops := hℱ_props fp hfp
    have hα1 : αOf fp ≤ 1 := hprops.2.1
    have hle : (fp.seq.length : ℝ) ≤ 512 * ρ ^ 2 * L₁ ^ 2 / ε := by
      refine hprops.2.2.2.trans (div_le_div_of_nonneg_right ?_ hε.le)
      have h1 : 32 * αOf fp * L ^ 2 ≤ 512 * L₁ ^ 2 := by
        calc
          32 * αOf fp * L ^ 2 ≤ 32 * (16 * L₁ ^ 2) :=
            mul_le_mul (by linarith) hL2 (sq_nonneg L) (by norm_num)
          _ = 512 * L₁ ^ 2 := by ring
      calc
        32 * αOf fp * ρ ^ 2 * L ^ 2 = (32 * αOf fp * L ^ 2) * ρ ^ 2 := by ring
        _ ≤ (512 * L₁ ^ 2) * ρ ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ρ)
        _ = 512 * ρ ^ 2 * L₁ ^ 2 := by ring
    exact Nat.le_floor hle
  have hkMax_real : (kMax : ℝ) ≤ 512 * ρ ^ 2 * L₁ ^ 2 / ε := Nat.floor_le (by positivity)
  have hlog_s_pos : 0 < Real.log (s : ℝ) :=
    Real.log_pos (by linarith [show (2 : ℝ) ≤ (2 : ℝ) ^ (37 : ℕ) by norm_num])
  let fMax : ℕ := kMax + 1
  have hsum_le :
      ∑ fp ∈ ℱ, ((evOf fp).card : ℝ) / (n.choose s : ℝ) ≤
        ∑ f ∈ Finset.Icc 1 fMax, ∑ k ∈ Finset.Icc 1 kMax,
          ∑ _fp ∈ ℱ.filter (fun fp ↦ fp.verts.card = f ∧ fp.seq.length = k),
            ((s.choose f : ℝ) / (n.choose f : ℝ)) *
              Real.exp (-(6 * (k : ℝ) * Real.log (s : ℝ))) := by
    have h1 :
        ∑ fp ∈ ℱ, ((evOf fp).card : ℝ) / (n.choose s : ℝ) ≤
          ∑ fp ∈ ℱ, ((s.choose fp.verts.card : ℝ) / (n.choose fp.verts.card : ℝ)) *
            Real.exp (-(6 * (fp.seq.length : ℝ) * Real.log (s : ℝ))) := by
      refine Finset.sum_le_sum fun fp hfp ↦ ?_
      have hp := hℱ_props fp hfp
      exact tolerant_tester_soundness_per_fp hρ0 hρ1 hε hερ hs_le_n G fp
        (hℱ_on fp hfp).2 hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
    refine h1.trans ?_
    have hfib :
        ∑ p ∈ Finset.Icc 1 fMax ×ˢ Finset.Icc 1 kMax,
            ∑ fp ∈ ℱ.filter (fun fp ↦ (fp.verts.card, fp.seq.length) = p),
              ((s.choose fp.verts.card : ℝ) / (n.choose fp.verts.card : ℝ)) *
                Real.exp (-(6 * (fp.seq.length : ℝ) * Real.log (s : ℝ))) =
          ∑ fp ∈ ℱ, ((s.choose fp.verts.card : ℝ) / (n.choose fp.verts.card : ℝ)) *
            Real.exp (-(6 * (fp.seq.length : ℝ) * Real.log (s : ℝ))) := by
      refine Finset.sum_fiberwise_of_maps_to
        (s := ℱ) (t := Finset.Icc 1 fMax ×ˢ Finset.Icc 1 kMax)
        (g := fun fp ↦ (fp.verts.card, fp.seq.length))
        (f := fun fp ↦ ((s.choose fp.verts.card : ℝ) / (n.choose fp.verts.card : ℝ)) *
          Real.exp (-(6 * (fp.seq.length : ℝ) * Real.log (s : ℝ)))) ?_
      intro fp hfp
      have hk1 : 1 ≤ fp.seq.length := (hℱ_on fp hfp).2
      have hkne : fp.seq ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hf1 : 1 ≤ fp.verts.card := (Fingerprint.verts_nonempty_of_seq_ne_nil hkne).card_pos
      have hf_le : fp.verts.card ≤ fMax :=
        (Fingerprint.card_verts_le fp).trans (Nat.succ_le_succ (hk_le_kMax fp hfp))
      exact Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨hf1, hf_le⟩, Finset.mem_Icc.mpr ⟨hk1, hk_le_kMax fp hfp⟩⟩
    rw [← hfib, Finset.sum_product]
    refine le_of_eq (Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_)
    have hfeq : ℱ.filter (fun fp ↦ (fp.verts.card, fp.seq.length) = (f, k)) =
        ℱ.filter (fun fp ↦ fp.verts.card = f ∧ fp.seq.length = k) := by
      ext fp; simp only [Finset.mem_filter, Prod.mk.injEq]
    rw [hfeq]
    refine Finset.sum_congr rfl fun fp hfp ↦ ?_
    rcases (Finset.mem_filter.mp hfp).2 with ⟨hf_eq, hk_eq⟩
    rw [hf_eq, hk_eq]
  have hfMax_sq : (fMax : ℝ) ^ 2 ≤ (s : ℝ) / 8 := by
    have hfMax_le : (fMax : ℝ) ≤ 1024 * ρ ^ 2 * L₁ ^ 2 / ε := by
      have h1 : (1 : ℝ) ≤ 512 * ρ ^ 2 * L₁ ^ 2 / ε := by
        rw [one_le_div hε]
        have h2 : ε ≤ 512 * ρ ^ 2 := by linarith
        exact h2.trans (le_mul_of_one_le_right (by positivity) hL1_pow2_ge1)
      have hfcast : (fMax : ℝ) = (kMax : ℝ) + 1 := by simp [fMax]
      have h2 : 512 * ρ ^ 2 * L₁ ^ 2 / ε + 512 * ρ ^ 2 * L₁ ^ 2 / ε =
          1024 * ρ ^ 2 * L₁ ^ 2 / ε := by ring
      linarith
    have hsq : (fMax : ℝ) ^ 2 ≤ (1024 * ρ ^ 2 * L₁ ^ 2 / ε) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hfMax_le 2
    refine hsq.trans ?_
    have hrew : (1024 * ρ ^ 2 * L₁ ^ 2 / ε) ^ 2 =
        (2 : ℝ) ^ (20 : ℕ) * ρ * (ρ ^ 3 / ε ^ 2) * L₁ ^ 4 := by ring
    rw [hrew]
    have h1 : ρ * ((ρ ^ 3 / ε ^ 2) * L₁ ^ 4) ≤ (ρ ^ 3 / ε ^ 2) * L₁ ^ 5 := by
      have hL : L₁ ^ 4 ≤ L₁ ^ 5 := by
        have := mul_le_mul_of_nonneg_left hL1_gt1.le (by positivity : 0 ≤ L₁ ^ 4)
        linarith [show L₁ ^ 4 * L₁ = L₁ ^ 5 by ring]
      have h2 := mul_le_mul hρ1 hL (by positivity) zero_le_one
      have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ ρ ^ 3 / ε ^ 2)
      linarith [show (ρ ^ 3 / ε ^ 2) * (ρ * L₁ ^ 4) = ρ * ((ρ ^ 3 / ε ^ 2) * L₁ ^ 4) by ring,
        show (ρ ^ 3 / ε ^ 2) * (1 * L₁ ^ 5) = (ρ ^ 3 / ε ^ 2) * L₁ ^ 5 by ring]
    have h2 : (2 : ℝ) ^ (20 : ℕ) * ((ρ ^ 3 / ε ^ 2) * L₁ ^ 5) ≤ (s : ℝ) / 8 := by
      have h3 : 8 * (2 : ℝ) ^ (20 : ℕ) ≤ (2 : ℝ) ^ (35 : ℕ) := by norm_num
      have h4 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ (ρ ^ 3 / ε ^ 2) * L₁ ^ 5 by positivity)
      linarith [show (2 : ℝ) ^ (35 : ℕ) * ((ρ ^ 3 / ε ^ 2) * L₁ ^ 5) =
        (2 : ℝ) ^ (35 : ℕ) * (ρ ^ 3 / ε ^ 2) * L₁ ^ 5 by ring]
    have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (20 : ℕ))
    linarith [show (2 : ℝ) ^ (20 : ℕ) * (ρ * ((ρ ^ 3 / ε ^ 2) * L₁ ^ 4)) =
      (2 : ℝ) ^ (20 : ℕ) * ρ * (ρ ^ 3 / ε ^ 2) * L₁ ^ 4 by ring]
  have hterm_le : ∀ f ∈ Finset.Icc 1 fMax, ∀ k ∈ Finset.Icc 1 kMax,
      ∑ _fp ∈ ℱ.filter (fun fp ↦ fp.verts.card = f ∧ fp.seq.length = k),
          ((s.choose f : ℝ) / (n.choose f : ℝ)) *
            Real.exp (-(6 * (k : ℝ) * Real.log (s : ℝ))) ≤
        1 / (s : ℝ) ^ 2 := by
    intro f hf k hk
    rcases Finset.mem_Icc.mp hf with ⟨hf1, hf_le⟩
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hk_le⟩
    rw [Finset.sum_const, nsmul_eq_mul]
    by_cases hfk : f ≤ k + 1
    · have hcnt := card_filter_fingerprints_le (f := f) (k := k) ℱ
        (fun fp hfp ↦ (hℱ_on fp hfp).1)
      have hfMax_le_sq : (fMax : ℝ) ≤ (fMax : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ (fMax : ℝ) := by exact_mod_cast (by omega : 1 ≤ fMax)
        nlinarith only [this]
      have hnf_pos : (0 : ℝ) < (n.choose f : ℝ) := by
        have hf_le_s : f ≤ s := by
          have h1 : (f : ℝ) ≤ (fMax : ℝ) := by exact_mod_cast hf_le
          have : (f : ℝ) ≤ (s : ℝ) := by linarith
          exact_mod_cast this
        exact_mod_cast Nat.choose_pos (hf_le_s.trans hs_le_n')
      have h1 : (#(ℱ.filter fun fp ↦ fp.verts.card = f ∧ fp.seq.length = k) : ℝ) *
          (((s.choose f : ℝ) / (n.choose f : ℝ)) *
            Real.exp (-(6 * (k : ℝ) * Real.log (s : ℝ)))) ≤
          ((2 * f) ^ k * (k * f + 1) : ℝ) * (s.choose f : ℝ) *
            Real.exp (-(6 * (k : ℝ) * Real.log (s : ℝ))) := by
        have hcnt_r : (#(ℱ.filter fun fp ↦ fp.verts.card = f ∧ fp.seq.length = k) : ℝ) ≤
            (n.choose f : ℝ) * ((2 * f) ^ k * (k * f + 1) : ℝ) := by exact_mod_cast hcnt
        have hmul := mul_le_mul_of_nonneg_right hcnt_r (by positivity :
          0 ≤ ((s.choose f : ℝ) / (n.choose f : ℝ)) *
            Real.exp (-(6 * (k : ℝ) * Real.log (s : ℝ))))
        refine hmul.trans ?_
        have heq : (n.choose f : ℝ) * ((2 * f) ^ k * (k * f + 1) : ℝ) *
            (((s.choose f : ℝ) / (n.choose f : ℝ)) *
              Real.exp (-(6 * (k : ℝ) * Real.log (s : ℝ)))) =
            ((2 * f) ^ k * (k * f + 1) : ℝ) * (s.choose f : ℝ) *
              Real.exp (-(6 * (k : ℝ) * Real.log (s : ℝ))) := by
          field_simp [hnf_pos.ne']
        exact heq.le
      refine h1.trans ?_
      have h2f_le_s : (2 * (f : ℝ)) ≤ (s : ℝ) := by
        have h1 : (f : ℝ) ≤ (fMax : ℝ) := by exact_mod_cast hf_le
        linarith
      have hkf_le_s : ((k : ℝ) * (f : ℝ) + 1) ≤ (s : ℝ) := by
        have hk_le' : (k : ℝ) ≤ (fMax : ℝ) := by exact_mod_cast (by omega : k ≤ fMax)
        have hf_le' : (f : ℝ) ≤ (fMax : ℝ) := by exact_mod_cast hf_le
        have hprod : (k : ℝ) * (f : ℝ) ≤ (fMax : ℝ) ^ 2 := by
          have := mul_le_mul hk_le' hf_le' (Nat.cast_nonneg f) (Nat.cast_nonneg fMax)
          linarith [show (fMax : ℝ) * (fMax : ℝ) = (fMax : ℝ) ^ 2 by ring]
        linarith [show (8 : ℝ) ≤ (2 : ℝ) ^ (37 : ℕ) by norm_num]
      have hpow_le : ((2 * f) ^ k * (k * f + 1) : ℝ) * (s.choose f : ℝ) ≤ (s : ℝ) ^ (4 * k) := by
        have ha : (2 * (f : ℝ)) ^ k ≤ (s : ℝ) ^ k :=
          pow_le_pow_left₀ (by positivity) h2f_le_s k
        have hc : (s.choose f : ℝ) ≤ (s : ℝ) ^ f := by exact_mod_cast choose_le_pow s f
        have hd : (s : ℝ) ^ f ≤ (s : ℝ) ^ (2 * k) :=
          pow_le_pow_right₀ (by linarith [show (1 : ℝ) ≤ (2 : ℝ) ^ (37 : ℕ) by norm_num])
            (by omega : f ≤ 2 * k)
        have he : (s : ℝ) ^ k * (s : ℝ) * (s : ℝ) ^ (2 * k) ≤ (s : ℝ) ^ (4 * k) := by
          have hrew : (s : ℝ) ^ k * (s : ℝ) * (s : ℝ) ^ (2 * k) = (s : ℝ) ^ (3 * k + 1) := by
            rw [← pow_succ, ← pow_add]; congr 1; omega
          rw [hrew]
          exact pow_le_pow_right₀ (by linarith [show (1 : ℝ) ≤ (2 : ℝ) ^ (37 : ℕ) by norm_num])
            (by omega : 3 * k + 1 ≤ 4 * k)
        have hmul1 : (2 * (f : ℝ)) ^ k * ((k : ℝ) * (f : ℝ) + 1) ≤ (s : ℝ) ^ k * (s : ℝ) :=
          mul_le_mul ha hkf_le_s (by positivity) (by positivity)
        have hmul2 := mul_le_mul hmul1 (hc.trans hd) (Nat.cast_nonneg _) (by positivity)
        exact hmul2.trans he
      have hexp_s : (s : ℝ) ^ (4 * k) = Real.exp (4 * (k : ℝ) * Real.log (s : ℝ)) := by
        rw [show (4 * (k : ℝ)) = ((4 * k : ℕ) : ℝ) by push_cast; ring,
          ← Real.log_pow, Real.exp_log (pow_pos hs_pos_r _)]
      have hprod_exp :
          (s : ℝ) ^ (4 * k) * Real.exp (-(6 * (k : ℝ) * Real.log (s : ℝ))) ≤
            1 / (s : ℝ) ^ 2 := by
        rw [hexp_s, ← Real.exp_add]
        have harg : 4 * (k : ℝ) * Real.log (s : ℝ) + -(6 * (k : ℝ) * Real.log (s : ℝ)) ≤
            -(2 * Real.log (s : ℝ)) := by
          have hk1_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
          nlinarith only [hk1_r, hlog_s_pos]
        refine (Real.exp_le_exp.mpr harg).trans ?_
        have hrhs : Real.exp (-(2 * Real.log (s : ℝ))) = 1 / (s : ℝ) ^ 2 := by
          have h2log : 2 * Real.log (s : ℝ) = ((2 : ℕ) : ℝ) * Real.log (s : ℝ) := by norm_num
          rw [Real.exp_neg, h2log, ← Real.log_pow, Real.exp_log (sq_pos_of_pos hs_pos_r), one_div]
        exact hrhs.le
      exact (mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le).trans hprod_exp
    · have hemp : ℱ.filter (fun fp ↦ fp.verts.card = f ∧ fp.seq.length = k) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro fp hfp
        rcases (Finset.mem_filter.mp hfp).2 with ⟨hf_eq, hk_eq⟩
        have := Fingerprint.card_verts_le fp
        omega
      rw [hemp, Finset.card_empty, Nat.cast_zero, zero_mul]
      positivity
  refine hunion.trans (hsum_le.trans ?_)
  have hsum_bound :
      ∑ f ∈ Finset.Icc 1 fMax, ∑ k ∈ Finset.Icc 1 kMax,
          ∑ _fp ∈ ℱ.filter (fun fp ↦ fp.verts.card = f ∧ fp.seq.length = k),
            ((s.choose f : ℝ) / (n.choose f : ℝ)) *
              Real.exp (-(6 * (k : ℝ) * Real.log (s : ℝ))) ≤
        ((fMax : ℝ) * (kMax : ℝ)) / (s : ℝ) ^ 2 := by
    calc
      ∑ f ∈ Finset.Icc 1 fMax, ∑ k ∈ Finset.Icc 1 kMax,
          ∑ _fp ∈ ℱ.filter (fun fp ↦ fp.verts.card = f ∧ fp.seq.length = k),
            ((s.choose f : ℝ) / (n.choose f : ℝ)) *
              Real.exp (-(6 * (k : ℝ) * Real.log (s : ℝ)))
          ≤ ∑ _f ∈ Finset.Icc 1 fMax, ∑ _k ∈ Finset.Icc 1 kMax, (1 / (s : ℝ) ^ 2) :=
            Finset.sum_le_sum fun f hf ↦ Finset.sum_le_sum fun k hk ↦ hterm_le f hf k hk
      _ = ((fMax : ℝ) * (kMax : ℝ)) / (s : ℝ) ^ 2 := by
            simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
            have h1 : fMax + 1 - 1 = fMax := by omega
            have h2 : kMax + 1 - 1 = kMax := by omega
            rw [h1, h2]
            ring
  refine hsum_bound.trans ?_
  have hprod : (fMax : ℝ) * (kMax : ℝ) ≤ (fMax : ℝ) ^ 2 := by
    have : (kMax : ℝ) ≤ (fMax : ℝ) := by exact_mod_cast (by omega : kMax ≤ fMax)
    nlinarith only [this, Nat.cast_nonneg (α := ℝ) fMax]
  have h1 : ((fMax : ℝ) * (kMax : ℝ)) / (s : ℝ) ^ 2 ≤ ((s : ℝ) / 8) / (s : ℝ) ^ 2 :=
    div_le_div_of_nonneg_right (hprod.trans hfMax_sq) (sq_nonneg _)
  refine h1.trans ?_
  have h2 : ((s : ℝ) / 8) / (s : ℝ) ^ 2 = 1 / (8 * (s : ℝ)) := by field_simp [hs_pos_r.ne']
  rw [h2, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith [show (1 : ℝ) ≤ (2 : ℝ) ^ (37 : ℕ) by norm_num]

/-- **Theorem `thm:tolerantTester` (A Tolerant Independent Set Tester, `main.tex:162-165`,
`324-390`, with Remark 1 `2/3` vs `1/3` error bounds, `main.tex:392-395`)**:
There exist absolute constants `c > 0` and `C > 0` such that for all `0 < ρ ≤ 1`, `0 < ε < 1`,
and `n > 0`, there is a canonical sample-based tester (`Cslib.DenseGraphTesting.canonicalTester`,
making at most `s.choose 2` edge queries) with sample complexity
`s ≤ C * (ρ³ / ε²) * log₂⁵(1 / ε)` that accepts every graph `(ε / (c log₂⁴(1 / ε)))`-close to
`HasRhoIndepSet · ρ` with probability at least `2 / 3` and accepts every graph `ε`-far from
`HasRhoIndepSet · ρ` with probability at most `1 / 3`. -/
theorem tolerant_independent_set_tester :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
      ∀ {ρ ε : ℝ}, 0 < ρ → ρ ≤ 1 → 0 < ε → ε < 1 →
        ∀ (n : ℕ), 0 < n →
          ∃ (s : ℕ) (hs : s ≤ n) (D : SimpleGraph (Fin s) → Prop) (_ : DecidablePred D),
            (s : ℝ) ≤ C * (ρ ^ 3 / ε ^ 2) * (Real.logb 2 (1 / ε)) ^ 5 ∧
            Cslib.ProbOracleComp.IsQueryBounded
              (Cslib.DenseGraphTesting.canonicalTester n s hs D) (s.choose 2) ∧
            (∀ G : SimpleGraph (Fin n),
              IsClose G (fun H ↦ HasRhoIndepSet H ρ) (ε / (c * (Real.logb 2 (1 / ε)) ^ 4)) →
              (2 / 3 : ℝ) ≤
                Cslib.DenseGraphTesting.acceptProb
                  (Cslib.DenseGraphTesting.canonicalTester n s hs D) G) ∧
            (∀ G : SimpleGraph (Fin n),
              IsEpsFar G (fun H ↦ HasRhoIndepSet H ρ) ε →
              Cslib.DenseGraphTesting.acceptProb
                (Cslib.DenseGraphTesting.canonicalTester n s hs D) G ≤ (1 / 3 : ℝ)) := by
  classical
  refine ⟨20 * (2048 : ℝ) ^ 2, by norm_num, (2 : ℝ) ^ (36 : ℕ), by positivity, ?_⟩
  intro ρ ε hρ0 hρ1 hε hε1 n hn
  have hL1_pos : 0 < Real.logb 2 (1 / ε) :=
    Real.logb_pos (by norm_num) ((one_lt_div hε).mpr hε1)
  by_cases hερ : ε < ρ ^ 2 / 2
  · let s₀ : ℕ := ⌈(2 : ℝ) ^ (35 : ℕ) * (ρ ^ 3 / ε ^ 2) * (Real.logb 2 (1 / ε)) ^ 5⌉₊
    obtain ⟨hL1_gt1, _, hs₀_ub, _, _, _, _, _, _, _⟩ := tolerant_tester_params hρ0 hρ1 hε hερ
    change (s₀ : ℝ) ≤ (2 : ℝ) ^ (36 : ℕ) * (ρ ^ 3 / ε ^ 2) * (Real.logb 2 (1 / ε)) ^ 5 at hs₀_ub
    by_cases hs_le : s₀ ≤ n
    · let ℓ : ℝ := (2048 : ℝ) ^ 2 * (Real.logb 2 (1 / ε)) ^ 4
      let m : ℕ := ⌊(1 - ε / (8 * ρ ^ 2)) * (ρ * (s₀ : ℝ))⌋₊
      let thresh : ℝ := (ε / (ℓ * ρ ^ 2)) * (m : ℝ) ^ 2
      let D := tolerantIndepSetDecision s₀ m thresh
      exact ⟨s₀, hs_le, D, inferInstance, hs₀_ub,
        Cslib.DenseGraphTesting.isQueryBounded_canonicalTester n s₀ hs_le D,
        fun G hclose ↦ tolerant_tester_completeness hρ0 hρ1 hε hερ hs_le G hclose,
        fun G hfar ↦ tolerant_tester_soundness hρ0 hρ1 hε hερ hs_le G hfar⟩
    · -- Small-`n` regime (`n < s₀`): inspect the entire graph deterministically
      push Not at hs_le
      let ε₁ : ℝ := ε / (20 * (2048 : ℝ) ^ 2 * (Real.logb 2 (1 / ε)) ^ 4)
      let D : SimpleGraph (Fin n) → Prop := fun H ↦ IsClose H (fun H' ↦ HasRhoIndepSet H' ρ) ε₁
      refine ⟨n, le_rfl, D, inferInstance, ?_,
        Cslib.DenseGraphTesting.isQueryBounded_canonicalTester n n le_rfl D, ?_, ?_⟩
      · have hn_lt : (n : ℝ) < (s₀ : ℝ) := by exact_mod_cast hs_le
        linarith
      · intro G hclose
        change IsClose G (fun H' ↦ HasRhoIndepSet H' ρ) ε₁ at hclose
        rw [acceptProb_canonicalTester_eq_powersetCard le_rfl D G
          (fun _ ↦ IsClose G (fun H' ↦ HasRhoIndepSet H' ρ) ε₁)
          (fun e ↦ isClose_comap_iff_self G ρ ε₁ e)]
        simp only [hclose, Finset.filter_true, Finset.card_powersetCard, Finset.card_univ,
          Fintype.card_fin, Nat.choose_self, Nat.cast_one, div_one]
        norm_num
      · intro G hfar
        have hnotclose : ¬ IsClose G (fun H' ↦ HasRhoIndepSet H' ρ) ε₁ := by
          intro hclose
          rw [isClose_hasRhoIndepSet_iff] at hclose
          rw [isEpsFar_hasRhoIndepSet_iff] at hfar
          rcases hclose with ⟨U, hUcard, hUedge⟩
          have hge := hfar U hUcard
          have hε1_lt : ε₁ < ε := by
            simp only [ε₁]
            rw [div_lt_iff₀ (by positivity)]
            have h1 : (1 : ℝ) ≤ (Real.logb 2 (1 / ε)) ^ 4 := one_le_pow₀ hL1_gt1.le
            have h2 : ε < ε * (20 * (2048 : ℝ) ^ 2) := by linarith
            rw [← mul_assoc]
            exact h2.trans_le (le_mul_of_one_le_right (by positivity) h1)
          have hn_pos_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
          rw [Fintype.card_fin] at hge hUedge
          nlinarith only [hge, hUedge, hε1_lt, sq_pos_of_pos hn_pos_r]
        rw [acceptProb_canonicalTester_eq_powersetCard le_rfl D G
          (fun _ ↦ IsClose G (fun H' ↦ HasRhoIndepSet H' ρ) ε₁)
          (fun e ↦ isClose_comap_iff_self G ρ ε₁ e)]
        simp only [hnotclose, Finset.filter_false, Finset.card_empty, Nat.cast_zero, zero_div]
        norm_num
  · -- Trivial regime (`ρ² / 2 ≤ ε < 1`): no graph is `ε`-far, so a 0-sample tester suffices
    push Not at hερ
    let D : SimpleGraph (Fin 0) → Prop := fun _ ↦ True
    refine ⟨0, Nat.zero_le n, D, inferInstance, ?_,
      Cslib.DenseGraphTesting.isQueryBounded_canonicalTester n 0 (Nat.zero_le n) D, ?_, ?_⟩
    · simp only [Nat.cast_zero]
      positivity
    · intro G _
      rw [acceptProb_canonicalTester_eq_powersetCard (Nat.zero_le n) D G (fun _ ↦ True)
        (fun _ ↦ Iff.rfl)]
      simp only [Finset.filter_true, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
        Nat.choose_zero_right, Nat.cast_one, div_one]
      norm_num
    · intro G hfar
      exfalso
      exact not_isEpsFar_hasRhoIndepSet_of_ge G hρ0 hρ1 hερ (by simpa using hn) hfar

/-- Unconditional non-degenerate witness that both the `IsClose` and `IsEpsFar` regimes of
`tolerant_independent_set_tester` are simultaneously inhabited on non-trivial graphs on `Fin 20`
(`⊥` is `ε₁`-close and `⊤` is `ε`-far for `ρ = 1 / 2`, `ε = 1 / 16`). -/
theorem tolerant_independent_set_tester_nonvacuous :
    ∀ c : ℝ, 0 < c →
      ∃ (ρ ε : ℝ) (Gclose Gfar : SimpleGraph (Fin 20)),
        0 < ρ ∧ ρ ≤ 1 ∧ 0 < ε ∧ ε < 1 ∧
        IsClose Gclose (fun H ↦ HasRhoIndepSet H ρ) (ε / (c * (Real.logb 2 (1 / ε)) ^ 4)) ∧
        IsEpsFar Gfar (fun H ↦ HasRhoIndepSet H ρ) ε := by
  intro c hc
  refine ⟨1 / 2, 1 / 16, ⊥, ⊤, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · rw [isClose_hasRhoIndepSet_iff]
    have hfloor : ⌊(1 / 2 : ℝ) * (Fintype.card (Fin 20) : ℝ)⌋₊ = 10 := by
      simp only [Fintype.card_fin]; norm_num
    obtain ⟨U, _, hUcard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin 20)))
      (by simp : 10 ≤ (Finset.univ : Finset (Fin 20)).card)
    refine ⟨U, by rw [hfloor, hUcard], ?_⟩
    have hE0 : inducedEdgeCount (⊥ : SimpleGraph (Fin 20)) U = 0 := by
      have h2 := two_mul_inducedEdgeCount (⊥ : SimpleGraph (Fin 20)) U
      have h0 : ∑ v ∈ U, (⊥ : SimpleGraph (Fin 20)).inducedDeg U v = 0 := by
        refine Finset.sum_eq_zero fun v _ ↦ ?_
        rw [inducedDeg_eq_card_filter]
        simp
      omega
    rw [hE0, Nat.cast_zero]
    have hlog : 0 < Real.logb 2 (1 / (1 / 16 : ℝ)) := by
      apply Real.logb_pos (by norm_num); norm_num
    positivity
  · rw [isEpsFar_hasRhoIndepSet_iff]
    intro U hUcard
    have hfloor : ⌊(1 / 2 : ℝ) * (Fintype.card (Fin 20) : ℝ)⌋₊ = 10 := by
      simp only [Fintype.card_fin]; norm_num
    rw [hfloor] at hUcard
    have hE : inducedEdgeCount (⊤ : SimpleGraph (Fin 20)) U = U.card.choose 2 := by
      have h2 := two_mul_inducedEdgeCount (⊤ : SimpleGraph (Fin 20)) U
      have hdeg : ∀ v ∈ U, (⊤ : SimpleGraph (Fin 20)).inducedDeg U v = U.card - 1 := by
        intro v hv
        rw [inducedDeg_eq_card_filter]
        have heq : U.filter (fun u ↦ (⊤ : SimpleGraph (Fin 20)).Adj v u) = U.erase v := by
          ext u
          simp only [Finset.mem_filter, SimpleGraph.top_adj, Finset.mem_erase]
          exact ⟨fun ⟨hu, hne⟩ ↦ ⟨hne.symm, hu⟩, fun ⟨hne, hu⟩ ↦ ⟨hu, hne.symm⟩⟩
        rw [heq, Finset.card_erase_of_mem hv]
      rw [Finset.sum_congr rfl hdeg, Finset.sum_const, smul_eq_mul] at h2
      rw [Nat.choose_two_right]
      have heven : 2 ∣ U.card * (U.card - 1) := by
        rcases Nat.even_or_odd U.card with ⟨t, ht⟩ | ⟨t, ht⟩
        · exact ⟨t * (U.card - 1), by rw [ht]; ring⟩
        · have hsub : U.card - 1 = 2 * t := by omega
          exact ⟨U.card * t, by rw [hsub]; ring⟩
      omega
    rw [hE, hUcard, Fintype.card_fin, Nat.choose_two_right]
    norm_num

end MainTheorem

end Papers.arxiv_2503_21441
