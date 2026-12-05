module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vijay V. Vazirani, "Arctic Auctions, Linear
   Fisher Markets, and Rational Convex Programs", arXiv:2511.21637,
   https://arxiv.org/abs/2511.21637. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_21637.Defs
public import Mathlib.Order.Bounds.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Constructions
import Mathlib.Topology.Order.Compact

/-!
# Convex Program Characterization for the Arctic Auction

Formalizes the convex-program characterization in Section 3 (`sec.RCP`) of Vazirani
(arXiv:2511.21637); see `Papers.«arxiv-2511.21637».RCP` for Theorem 2 (`thm.RCP`):

* **Lemma 1** (`lem.facts`, `ArcticAuction.IsEquilibrium.facts`): equilibrium allocations and
  prices satisfy the three maximum-bang-per-buck and price-upper-bound conditions.
* **Lemma 2** (`lem.arctic`, `ArcticAuction.IsArcticKKT.facts`): KKT primal-dual solutions to
  convex program `(1)` (`eq.arctic`) satisfy the three conditions of Lemma 1.
* **Theorem 1** (`thm.arctic`, `ArcticAuction.IsArcticKKT.isEquilibrium` and
  `ArcticAuction.isEquilibrium_iff_isMaxOn_convexObjective`): optimal primal and dual solutions
  to convex program `(1)` give equilibrium allocations and prices for the Arctic Auction,
  together with full primal-dual equivalence, existence (`IsNonDegenerate.exists_isEquilibrium`),
  and uniqueness of equilibrium utilities and prices.

## Main results

* `Papers.«arxiv-2511.21637».ArcticAuction.IsEquilibrium.facts` (Lemma 1)
* `Papers.«arxiv-2511.21637».ArcticAuction.IsArcticKKT.facts` (Lemma 2)
* `Papers.«arxiv-2511.21637».ArcticAuction.IsArcticKKT.isEquilibrium` (Theorem 1)
* `Papers.«arxiv-2511.21637».ArcticAuction.isEquilibrium_iff_isMaxOn_convexObjective`
* `Papers.«arxiv-2511.21637».ArcticAuction.IsNonDegenerate.exists_isEquilibrium`
* `Papers.«arxiv-2511.21637».ArcticAuction.price_eq_of_isEquilibrium`
-/

public section

namespace Papers.arxiv_2511_21637

open Cslib.GameTheory.Market Finset

namespace ArcticAuction

section Section3

variable {B G : Type*} [Fintype B] [Fintype G]

/-! ### Lemma 1 (`lem.facts`): equilibrium properties -/

/-- **Lemma 1** (`lem.facts`): in any equilibrium `(x, s, p)` of an Arctic Auction with positive
buyer budgets, for every buyer `i`:
1. If `x_{ij} > 0` then `j` is an mbpb good for `i`, `p_j ≤ u_{ij}`, and `α_i ≥ 1`.
2. If `s_i > 0` and `∃ j, x_{ij} > 0`, then `α_i = 1` and every good bought by `i` satisfies
   `p_j = u_{ij}`.
3. If `∀ j, x_{ij} = 0`, then `∀ j, u_{ij} ≤ p_j` and `α_i ≤ 1`. -/
theorem IsEquilibrium.facts {M : ArcticAuction B G} {x : B → G → ℝ} {s : B → ℝ} {p : G → ℝ}
    (heq : M.IsEquilibrium x s p) (hbudget : ∀ i : B, 0 < M.budget i) :
    M.SatisfiesEquilibriumFacts x s p := by
  classical
  have hpart1 : ∀ i j, 0 < x i j →
      M.IsMbpbGood p i j ∧ p j ≤ M.utility i j ∧ 1 ≤ M.mbpb p i := by
    intro i j hxij
    have hopt := heq.buyer_opt i
    have hfeas := hopt.1
    have hpj : 0 < p j := heq.price_pos j
    have hmbpb : M.IsMbpbGood p i j := by
      rw [M.isMbpbGood_iff_forall_le]
      intro k
      rw [M.bangPerBuck_eq, M.bangPerBuck_eq]
      by_cases hjk : k = j
      · subst hjk; exact le_rfl
      · have hpk : 0 < p k := heq.price_pos k
        let b' : G → ℝ := fun g =>
          if g = j then 0 else if g = k then x i k + (p j * x i j) / p k else x i g
        have hb'_nn : ∀ g, 0 ≤ b' g := fun g => by
          simp only [b']
          split_ifs
          · exact le_rfl
          · exact add_nonneg (hfeas.1 k) (div_nonneg (mul_nonneg hpj.le hxij.le) hpk.le)
          · exact hfeas.1 g
        have hworth : bundleWorth p b' (s i) = bundleWorth p (x i) (s i) := by
          simp only [bundleWorth_eq_sum]
          congr 1
          have hsum_diff : ∑ g : G, p g * b' g - ∑ g : G, p g * x i g = 0 := by
            rw [← Finset.sum_sub_distrib,
              Finset.sum_eq_add j k (Ne.symm hjk)
                (fun g _ hg => by simp [b', hg.1, hg.2]) (by simp) (by simp)]
            simp only [b', ↓reduceIte, hjk, mul_zero, zero_sub, mul_add]
            have : p k * (p j * x i j / p k) = p j * x i j := by field_simp [hpk.ne']
            linarith
          linarith
        have hle := hopt.2 b' (s i) ⟨hb'_nn, hfeas.2.1, hworth.le.trans hfeas.2.2⟩
        have hudiff : linearUtility (M.utility i) b' - linearUtility (M.utility i) (x i) =
            (M.utility i k / p k - M.utility i j / p j) * (p j * x i j) := by
          simp only [linearUtility_eq_sum, ← Finset.sum_sub_distrib]
          rw [Finset.sum_eq_add j k (Ne.symm hjk)
            (fun g _ hg => by simp [b', hg.1, hg.2]) (by simp) (by simp)]
          simp only [b', ↓reduceIte, hjk, mul_zero, zero_sub, mul_add]
          field_simp [hpj.ne', hpk.ne']
          ring
        have hnonpos : (M.utility i k / p k - M.utility i j / p j) * (p j * x i j) ≤ 0 := by
          linarith
        have hpx : 0 < p j * x i j := mul_pos hpj hxij
        nlinarith
    have hpu : p j ≤ M.utility i j := by
      let b' : G → ℝ := fun g => if g = j then 0 else x i g
      let r' : ℝ := s i + p j * x i j
      have hb'_nn : ∀ g, 0 ≤ b' g := fun g => by
        simp only [b']; split_ifs; exacts [le_rfl, hfeas.1 g]
      have hr'_nn : 0 ≤ r' := add_nonneg hfeas.2.1 (mul_nonneg hpj.le hxij.le)
      have hworth : bundleWorth p b' r' = bundleWorth p (x i) (s i) := by
        simp only [bundleWorth_eq_sum, r']
        have hdiff : ∑ g : G, p g * b' g - ∑ g : G, p g * x i g = -(p j * x i j) := by
          rw [← Finset.sum_sub_distrib,
            Finset.sum_eq_single j (fun g _ hg => by simp [b', hg]) (by simp)]
          simp [b']
        linarith
      have hle := hopt.2 b' r' ⟨hb'_nn, hr'_nn, hworth.le.trans hfeas.2.2⟩
      have hudiff : linearUtility (M.utility i) b' - linearUtility (M.utility i) (x i) =
          -(M.utility i j * x i j) := by
        simp only [linearUtility_eq_sum, ← Finset.sum_sub_distrib]
        rw [Finset.sum_eq_single j (fun g _ hg => by simp [b', hg]) (by simp)]
        simp [b']
      nlinarith
    have hge1 : 1 ≤ M.mbpb p i := by
      rw [← hmbpb, M.bangPerBuck_eq, one_le_div hpj]
      exact hpu
    exact ⟨hmbpb, hpu, hge1⟩
  refine ⟨hpart1, ?_, ?_⟩
  · intro i hsi ⟨j₀, hj₀⟩
    obtain ⟨hmbpb₀, _, hge1⟩ := hpart1 i j₀ hj₀
    have hopt := heq.buyer_opt i
    have hfeas := hopt.1
    have hp₀ : 0 < p j₀ := heq.price_pos j₀
    have hle1 : M.mbpb p i ≤ 1 := by
      let b' : G → ℝ := fun g => if g = j₀ then x i j₀ + s i / p j₀ else x i g
      have hb'_nn : ∀ g, 0 ≤ b' g := fun g => by
        simp only [b']; split_ifs
        · exact add_nonneg (hfeas.1 j₀) (div_nonneg hsi.le hp₀.le)
        · exact hfeas.1 g
      have hworth : bundleWorth p b' 0 = bundleWorth p (x i) (s i) := by
        simp only [bundleWorth_eq_sum, add_zero]
        have hdiff : ∑ g : G, p g * b' g - ∑ g : G, p g * x i g = s i := by
          rw [← Finset.sum_sub_distrib,
            Finset.sum_eq_single j₀ (fun g _ hg => by simp [b', hg]) (by simp)]
          simp only [b', ↓reduceIte, mul_add]
          have : p j₀ * (s i / p j₀) = s i := mul_div_cancel₀ _ hp₀.ne'
          linarith
        linarith
      have hle := hopt.2 b' 0 ⟨hb'_nn, le_rfl, hworth.le.trans hfeas.2.2⟩
      have hudiff : linearUtility (M.utility i) b' - linearUtility (M.utility i) (x i) =
          (M.utility i j₀ / p j₀) * s i := by
        simp only [linearUtility_eq_sum, ← Finset.sum_sub_distrib]
        rw [Finset.sum_eq_single j₀ (fun g _ hg => by simp [b', hg]) (by simp)]
        simp only [b', ↓reduceIte, mul_add]
        field_simp [hp₀.ne']
        ring
      have hrat : M.utility i j₀ / p j₀ ≤ 1 := by nlinarith
      rwa [← hmbpb₀, M.bangPerBuck_eq]
    have hα : M.mbpb p i = 1 := le_antisymm hle1 hge1
    refine ⟨hα, fun j hxij => ?_⟩
    obtain ⟨hj_mbpb, _, _⟩ := hpart1 i j hxij
    have h1 : M.utility i j / p j = 1 := by
      rw [← M.bangPerBuck_eq, hj_mbpb, hα]
    exact ((div_eq_one_iff_eq (heq.price_pos j).ne').mp h1).symm
  · intro i hx0
    have hopt := heq.buyer_opt i
    have hsi_eq : s i = M.budget i := by
      have hm := heq.money_clear i
      rw [bundleWorth_eq_sum] at hm
      have hsum0 : ∑ j : G, p j * x i j = 0 :=
        Finset.sum_eq_zero fun j _ => by simp [hx0 j]
      linarith
    have hsi_pos : 0 < s i := hsi_eq ▸ hbudget i
    have hup : ∀ j : G, M.utility i j ≤ p j := by
      intro j
      have hpj : 0 < p j := heq.price_pos j
      let b' : G → ℝ := fun g => if g = j then s i / p j else 0
      have hb'_nn : ∀ g, 0 ≤ b' g := fun g => by
        simp only [b']; split_ifs; exacts [div_nonneg hsi_pos.le hpj.le, le_rfl]
      have hworth : bundleWorth p b' 0 = M.budget i := by
        rw [bundleWorth_eq_sum, add_zero,
          Finset.sum_eq_single j (fun g _ hg => by simp [b', hg]) (by simp)]
        simp only [b', ↓reduceIte]
        rw [mul_div_cancel₀ _ hpj.ne', hsi_eq]
      have hle := hopt.2 b' 0 ⟨hb'_nn, le_rfl, hworth.le⟩
      have hu0 : linearUtility (M.utility i) (x i) = 0 := by
        rw [linearUtility_eq_sum]
        exact Finset.sum_eq_zero fun g _ => by simp [hx0 g]
      have hub' : linearUtility (M.utility i) b' = M.utility i j * (s i / p j) := by
        rw [linearUtility_eq_sum,
          Finset.sum_eq_single j (fun g _ hg => by simp [b', hg]) (by simp)]
        simp [b']
      rw [hu0, hub', zero_add, add_zero] at hle
      have hmul : M.utility i j * s i ≤ p j * s i := by
        have := mul_le_mul_of_nonneg_right hle hpj.le
        have hcancel : M.utility i j * (s i / p j) * p j = M.utility i j * s i := by
          field_simp [hpj.ne']
        linarith
      exact le_of_mul_le_mul_right hmul hsi_pos
    refine ⟨hup, M.mbpb_le_of_forall p i zero_le_one fun j => ?_⟩
    rw [M.bangPerBuck_eq, div_le_one (heq.price_pos j)]
    exact hup j

/-! ### KKT properties, Lemma 2 (`lem.arctic`), and Theorem 1 (`thm.arctic`) -/

theorem IsArcticKKT.price_pos {M : ArcticAuction B G} {x : B → G → ℝ} {s : B → ℝ}
    {p : G → ℝ} {lam : ℝ} (hkkt : M.IsArcticKKT x s p lam)
    (hbudget : ∀ i : B, 0 < M.budget i) (hgood : ∀ j : G, ∃ i : B, 0 < M.utility i j)
    (j : G) : 0 < p j := by
  obtain ⟨i, hi⟩ := hgood j
  have h1 : 0 < M.budget i * M.utility i j := mul_pos (hbudget i) hi
  have h2 : M.budget i * M.utility i j ≤ p j * M.totalUtility x s i := hkkt.stationarity_x i j
  exact pos_of_mul_pos_left (h1.trans_le h2) (hkkt.primal.2 i).le

theorem IsArcticKKT.lam_pos {M : ArcticAuction B G} {x : B → G → ℝ} {s : B → ℝ}
    {p : G → ℝ} {lam : ℝ} (hkkt : M.IsArcticKKT x s p lam)
    (hbudget : ∀ i : B, 0 < M.budget i) (i : B) : 0 < lam :=
  (div_pos (hbudget i) (hkkt.primal.2 i)).trans_le (hkkt.stationarity_s i)

theorem IsArcticKKT.budget_le_totalUtility {M : ArcticAuction B G} {x : B → G → ℝ} {s : B → ℝ}
    {p : G → ℝ} {lam : ℝ} (hkkt : M.IsArcticKKT x s p lam) (i : B) :
    M.budget i ≤ M.totalUtility x s i := by
  have h1 : M.budget i / M.totalUtility x s i ≤ 1 :=
    (hkkt.stationarity_s i).trans hkkt.lam_le_one
  exact (div_le_one (hkkt.primal.2 i)).mp h1

/-- **Lemma 2** (`lem.arctic`): optimal primal and dual (KKT) solutions to convex program `(1)`
(`eq.arctic`) satisfy the three equilibrium conditions of Lemma 1 (`lem.facts`). -/
theorem IsArcticKKT.facts {M : ArcticAuction B G} {x : B → G → ℝ} {s : B → ℝ}
    {p : G → ℝ} {lam : ℝ} (hkkt : M.IsArcticKKT x s p lam)
    (hbudget : ∀ i : B, 0 < M.budget i) (hgood : ∀ j : G, ∃ i : B, 0 < M.utility i j) :
    M.SatisfiesEquilibriumFacts x s p := by
  have hp_pos : ∀ j : G, 0 < p j := hkkt.price_pos hbudget hgood
  have hratio_le : ∀ i j, M.bangPerBuck p i j ≤ M.totalUtility x s i / M.budget i := by
    intro i j
    rw [M.bangPerBuck_eq, div_le_div_iff₀ (hp_pos j) (hbudget i)]
    linarith [hkkt.stationarity_x i j]
  have hratio_eq : ∀ i j, 0 < x i j →
      M.bangPerBuck p i j = M.totalUtility x s i / M.budget i := by
    intro i j hxij
    rw [M.bangPerBuck_eq, div_eq_div_iff (hp_pos j).ne' (hbudget i).ne']
    linarith [hkkt.slackness_x i j hxij]
  have hpart1 : ∀ i j, 0 < x i j →
      M.IsMbpbGood p i j ∧ p j ≤ M.utility i j ∧ 1 ≤ M.mbpb p i := by
    intro i j hxij
    have hmbpb : M.IsMbpbGood p i j := by
      rw [M.isMbpbGood_iff_forall_le]
      intro k
      rw [hratio_eq i j hxij]
      exact hratio_le i k
    have hα_eq : M.mbpb p i = M.totalUtility x s i / M.budget i := by
      rw [← hmbpb, hratio_eq i j hxij]
    have hge1 : 1 ≤ M.mbpb p i := by
      rw [hα_eq, one_le_div (hbudget i)]
      exact hkkt.budget_le_totalUtility i
    have hpu : p j ≤ M.utility i j := by
      have h1 : 1 ≤ M.utility i j / p j := by
        rw [← M.bangPerBuck_eq, hmbpb]; exact hge1
      exact (one_le_div (hp_pos j)).mp h1
    exact ⟨hmbpb, hpu, hge1⟩
  refine ⟨hpart1, ?_, ?_⟩
  · intro i hsi ⟨j₀, hj₀⟩
    have hsum_pos : 0 < ∑ k : B, s k :=
      hsi.trans_le (Finset.single_le_sum (fun k _ => hkkt.primal.1.2.1 k) (Finset.mem_univ i))
    have hlam1 : lam = 1 := hkkt.sum_s_slackness hsum_pos
    have hUeq : M.totalUtility x s i = M.budget i := by
      have h8 := hkkt.slackness_s i hsi
      rw [hlam1] at h8
      exact ((div_eq_one_iff_eq (hkkt.primal.2 i).ne').mp h8.symm).symm
    obtain ⟨hj₀_mbpb, _, _⟩ := hpart1 i j₀ hj₀
    have hα1 : M.mbpb p i = 1 := by
      rw [← hj₀_mbpb, hratio_eq i j₀ hj₀, hUeq, div_self (hbudget i).ne']
    refine ⟨hα1, fun j hxij => ?_⟩
    obtain ⟨hj_mbpb, _, _⟩ := hpart1 i j hxij
    have h1 : M.utility i j / p j = 1 := by rw [← M.bangPerBuck_eq, hj_mbpb, hα1]
    exact ((div_eq_one_iff_eq (hp_pos j).ne').mp h1).symm
  · intro i hx0
    have hw0 : M.goodsUtility x i = 0 := by
      rw [goodsUtility_eq_sum]
      exact Finset.sum_eq_zero fun j _ => by simp [hx0 j]
    have hU_eq_s : M.totalUtility x s i = s i := by simp [totalUtility_eq_add, hw0]
    have hsi_ge : M.budget i ≤ s i := hU_eq_s ▸ hkkt.budget_le_totalUtility i
    have hsi_pos : 0 < s i := (hbudget i).trans_le hsi_ge
    have hsum_pos : 0 < ∑ k : B, s k :=
      hsi_pos.trans_le (Finset.single_le_sum (fun k _ => hkkt.primal.1.2.1 k) (Finset.mem_univ i))
    have hlam1 : lam = 1 := hkkt.sum_s_slackness hsum_pos
    have hsi_eq : s i = M.budget i := by
      have h8 := hkkt.slackness_s i hsi_pos
      rw [hlam1, hU_eq_s] at h8
      exact ((div_eq_one_iff_eq hsi_pos.ne').mp h8.symm).symm
    have hup : ∀ j : G, M.utility i j ≤ p j := fun j => by
      have h5 := hkkt.stationarity_x i j
      rw [hU_eq_s, hsi_eq] at h5
      exact le_of_mul_le_mul_left (by linarith) (hbudget i)
    refine ⟨hup, M.mbpb_le_of_forall p i zero_le_one fun j => ?_⟩
    rw [M.bangPerBuck_eq, div_le_one (hp_pos j)]
    exact hup j

/-- In any KKT solution to convex program `(1)`, each buyer's bundle worth equals `M.budget i`. -/
theorem IsArcticKKT.bundleWorth_eq_budget {M : ArcticAuction B G} {x : B → G → ℝ} {s : B → ℝ}
    {p : G → ℝ} {lam : ℝ} (hkkt : M.IsArcticKKT x s p lam) (i : B) :
    bundleWorth p (x i) (s i) = M.budget i := by
  have hUi : 0 < M.totalUtility x s i := hkkt.primal.2 i
  have hterm : ∀ j : G, (p j * x i j) * M.totalUtility x s i =
      M.budget i * (M.utility i j * x i j) := by
    intro j
    rcases (hkkt.primal.1.1 i j).eq_or_lt with h0 | hpos
    · simp [← h0]
    · have h6 := hkkt.slackness_x i j hpos
      linear_combination -x i j * h6
  have hs_term : s i * M.totalUtility x s i = M.budget i * s i := by
    rcases (hkkt.primal.1.2.1 i).eq_or_lt with h0 | hpos
    · simp [← h0]
    · have hsum_pos : 0 < ∑ k : B, s k :=
        hpos.trans_le (Finset.single_le_sum (fun k _ => hkkt.primal.1.2.1 k) (Finset.mem_univ i))
      have hlam1 : lam = 1 := hkkt.sum_s_slackness hsum_pos
      have h8 := hkkt.slackness_s i hpos
      rw [hlam1] at h8
      have hUeq : M.totalUtility x s i = M.budget i :=
        ((div_eq_one_iff_eq hUi.ne').mp h8.symm).symm
      rw [hUeq, mul_comm]
  have hmul : bundleWorth p (x i) (s i) * M.totalUtility x s i =
      M.budget i * M.totalUtility x s i := by
    calc bundleWorth p (x i) (s i) * M.totalUtility x s i
        = (∑ j : G, (p j * x i j) * M.totalUtility x s i) +
            s i * M.totalUtility x s i := by
          rw [bundleWorth_eq_sum, add_mul, Finset.sum_mul]
      _ = (∑ j : G, M.budget i * (M.utility i j * x i j)) + M.budget i * s i := by
          rw [Finset.sum_congr rfl fun j _ => hterm j, hs_term]
      _ = M.budget i * M.totalUtility x s i := by
          rw [← Finset.mul_sum, totalUtility_eq_sum, mul_add]
  exact mul_right_cancel₀ hUi.ne' hmul

/-- **Theorem 1** (`thm.arctic`): optimal primal and dual (KKT) solutions to convex program `(1)`
(`eq.arctic`) give equilibrium allocations and prices for the Arctic Auction. -/
theorem IsArcticKKT.isEquilibrium {M : ArcticAuction B G} {x : B → G → ℝ} {s : B → ℝ}
    {p : G → ℝ} {lam : ℝ} (hkkt : M.IsArcticKKT x s p lam)
    (hbudget : ∀ i : B, 0 < M.budget i) (hgood : ∀ j : G, ∃ i : B, 0 < M.utility i j) :
    M.IsEquilibrium x s p := by
  have hp_pos : ∀ j : G, 0 < p j := hkkt.price_pos hbudget hgood
  have hworth : ∀ i : B, bundleWorth p (x i) (s i) = M.budget i := hkkt.bundleWorth_eq_budget
  refine ⟨hp_pos, fun i => ?_, fun j => hkkt.price_slackness j (hp_pos j), hworth⟩
  refine ⟨⟨hkkt.primal.1.1 i, hkkt.primal.1.2.1 i, (hworth i).le⟩, fun b r hbr => ?_⟩
  have hUi : 0 < M.totalUtility x s i := hkkt.primal.2 i
  have hmi : 0 < M.budget i := hbudget i
  have hmul : M.budget i * (linearUtility (M.utility i) b + r) ≤
      M.budget i * (linearUtility (M.utility i) (x i) + s i) := by
    have h1 : M.budget i * linearUtility (M.utility i) b ≤
        expenditure p b * M.totalUtility x s i := by
      calc M.budget i * linearUtility (M.utility i) b
          = ∑ j : G, (M.budget i * M.utility i j) * b j := by
              simp only [linearUtility_eq_sum, Finset.mul_sum, mul_assoc]
        _ ≤ ∑ j : G, (p j * M.totalUtility x s i) * b j :=
              Finset.sum_le_sum fun j _ =>
                mul_le_mul_of_nonneg_right (hkkt.stationarity_x i j) (hbr.1 j)
        _ = expenditure p b * M.totalUtility x s i := by
              rw [expenditure_eq_sum, Finset.sum_mul]
              exact Finset.sum_congr rfl fun j _ => by ring
    have h2 : M.budget i * r ≤ r * M.totalUtility x s i := by
      have := mul_le_mul_of_nonneg_right (hkkt.budget_le_totalUtility i) hbr.2.1
      linarith
    have h3 : (expenditure p b + r) * M.totalUtility x s i ≤
        M.budget i * M.totalUtility x s i :=
      mul_le_mul_of_nonneg_right (by simpa only [bundleWorth_eq_add] using hbr.2.2) hUi.le
    have hU_eq : linearUtility (M.utility i) (x i) + s i = M.totalUtility x s i := by
      simp [totalUtility_eq_sum, linearUtility_eq_sum]
    rw [hU_eq]
    linarith
  exact le_of_mul_le_mul_left hmul hmi

/-- Converse of Theorem 1: every Arctic Auction equilibrium `(x, s, p)` (under positive budgets)
satisfies the KKT conditions `(1)`–`(8)` of convex program `(1)` with dual variable `λ = 1`. -/
theorem IsEquilibrium.isArcticKKT {M : ArcticAuction B G} {x : B → G → ℝ} {s : B → ℝ} {p : G → ℝ}
    (heq : M.IsEquilibrium x s p) (hbudget : ∀ i : B, 0 < M.budget i) :
    M.IsArcticKKT x s p 1 := by
  have hfacts := heq.facts hbudget
  have hx_nn : ∀ i j, 0 ≤ x i j := fun i => (heq.buyer_opt i).1.1
  have hs_nn : ∀ i, 0 ≤ s i := fun i => (heq.buyer_opt i).1.2.1
  have hU_ge_m : ∀ i : B, M.budget i ≤ M.totalUtility x s i := fun i => by
    have hopt := (heq.buyer_opt i).2 0 (M.budget i)
      ⟨fun _ => le_rfl, (hbudget i).le, by simp [bundleWorth_eq_add, expenditure_zero_right]⟩
    have h0 : linearUtility (M.utility i) 0 = 0 := by simp [linearUtility_eq_sum]
    have hU : M.totalUtility x s i = linearUtility (M.utility i) (x i) + s i := by
      simp [totalUtility_eq_sum, linearUtility_eq_sum]
    linarith
  have hU_pos : ∀ i : B, 0 < M.totalUtility x s i := fun i => (hbudget i).trans_le (hU_ge_m i)
  have hU_eq : ∀ i : B, M.totalUtility x s i = max (M.mbpb p i) 1 * M.budget i := by
    intro i
    by_cases hex : ∃ j : G, 0 < x i j
    · obtain ⟨j₀, hj₀⟩ := hex
      obtain ⟨hmbpb₀, _, hge1⟩ := hfacts.1 i j₀ hj₀
      rw [max_eq_left hge1]
      have hterm : ∀ j : G, M.utility i j * x i j = M.mbpb p i * (p j * x i j) := by
        intro j
        rcases (hx_nn i j).eq_or_lt with h0 | hpos
        · simp [← h0]
        · have hj := (hfacts.1 i j hpos).1
          rw [← hj, M.bangPerBuck_eq]
          field_simp [(heq.price_pos j).ne']
      have hs_eq : s i = M.mbpb p i * s i := by
        rcases (hs_nn i).eq_or_lt with h0 | hpos
        · simp [← h0]
        · rw [(hfacts.2.1 i hpos ⟨j₀, hj₀⟩).1, one_mul]
      calc M.totalUtility x s i
          = (∑ j : G, M.mbpb p i * (p j * x i j)) + M.mbpb p i * s i := by
              rw [totalUtility_eq_sum, Finset.sum_congr rfl fun j _ => hterm j, ← hs_eq]
        _ = M.mbpb p i * bundleWorth p (x i) (s i) := by
              rw [bundleWorth_eq_sum, ← Finset.mul_sum, mul_add]
        _ = M.mbpb p i * M.budget i := by rw [heq.money_clear i]
    · push Not at hex
      have hx0 : ∀ j : G, x i j = 0 := fun j => le_antisymm (hex j) (hx_nn i j)
      have hle1 : M.mbpb p i ≤ 1 := (hfacts.2.2 i hx0).2
      rw [max_eq_right hle1, one_mul]
      have hm := heq.money_clear i
      rw [bundleWorth_eq_sum] at hm
      have hsum0 : ∑ j : G, p j * x i j = 0 := Finset.sum_eq_zero fun j _ => by simp [hx0 j]
      have hsumU0 : ∑ j : G, M.utility i j * x i j = 0 :=
        Finset.sum_eq_zero fun j _ => by simp [hx0 j]
      rw [totalUtility_eq_sum, hsumU0, zero_add]
      linarith
  refine ⟨⟨⟨hx_nn, hs_nn, fun j => (heq.goods_clear j).le⟩, hU_pos⟩,
    fun j => (heq.price_pos j).le, fun j _ => heq.goods_clear j, le_rfl, fun _ => rfl, ?_, ?_, ?_,
    ?_⟩
  · intro i j
    rw [hU_eq i]
    have h1 : M.utility i j / p j ≤ max (M.mbpb p i) 1 := by
      rw [← M.bangPerBuck_eq]
      exact (M.bangPerBuck_le_mbpb p i j).trans (le_max_left _ _)
    have h2 : M.utility i j ≤ p j * max (M.mbpb p i) 1 := by
      have := (div_le_iff₀ (heq.price_pos j)).mp h1
      linarith
    have := mul_le_mul_of_nonneg_left h2 (hbudget i).le
    linarith
  · intro i j hxij
    obtain ⟨hj_mbpb, _, hge1⟩ := hfacts.1 i j hxij
    rw [hU_eq i, max_eq_left hge1, ← hj_mbpb, M.bangPerBuck_eq]
    field_simp [(heq.price_pos j).ne']
  · intro i
    exact (div_le_one (hU_pos i)).mpr (hU_ge_m i)
  · intro i hsi
    symm
    rw [div_eq_one_iff_eq (hU_pos i).ne', hU_eq i]
    by_cases hex : ∃ j : G, 0 < x i j
    · rw [(hfacts.2.1 i hsi hex).1, max_self, one_mul]
    · push Not at hex
      have hx0 : ∀ j : G, x i j = 0 := fun j => le_antisymm (hex j) (hx_nn i j)
      rw [max_eq_right (hfacts.2.2 i hx0).2, one_mul]

/-! ### Global optimality, existence, and uniqueness for convex program `(1)` -/

private theorem convexObjective_sub (M : ArcticAuction B G) (x y : B → G → ℝ) (s t : B → ℝ) :
    M.convexObjective y t - M.convexObjective x s =
      (∑ i : B, M.budget i * (Real.log (M.totalUtility y t i) - Real.log (M.totalUtility x s i))) -
        ∑ i : B, (t i - s i) := by
  simp only [convexObjective_eq, mul_sub, Finset.sum_sub_distrib]
  ring

private theorem IsArcticKKT.linearized_le_zero {M : ArcticAuction B G}
    {x y : B → G → ℝ} {s t : B → ℝ} {p : G → ℝ} {lam : ℝ}
    (hkkt : M.IsArcticKKT x s p lam) (hy : IsPrimalFeasible y t) :
    (∑ i : B, M.budget i * (M.totalUtility y t i / M.totalUtility x s i - 1)) -
      ∑ i : B, (t i - s i) ≤ 0 := by
  have hwalras : (∑ j : G, p j) + ∑ i : B, s i = ∑ i : B, M.budget i := by
    have h1 : ∑ j : G, p j = ∑ j : G, p j * ∑ i : B, x i j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rcases (hkkt.price_nonneg j).eq_or_lt with h0 | hpos
      · simp [← h0]
      · rw [hkkt.price_slackness j hpos, mul_one]
    calc (∑ j : G, p j) + ∑ i : B, s i
        = (∑ j : G, ∑ i : B, p j * x i j) + ∑ i : B, s i := by
            rw [h1]; simp only [Finset.mul_sum]
      _ = (∑ i : B, ∑ j : G, p j * x i j) + ∑ i : B, s i := by rw [Finset.sum_comm]
      _ = ∑ i : B, bundleWorth p (x i) (s i) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ => (bundleWorth_eq_sum p (x i) (s i)).symm
      _ = ∑ i : B, M.budget i :=
            Finset.sum_congr rfl fun i _ => hkkt.bundleWorth_eq_budget i
  have hterm : ∀ i : B,
      M.budget i * (M.totalUtility y t i / M.totalUtility x s i) ≤
        (∑ j : G, p j * y i j) + t i := by
    intro i
    have hUi : 0 < M.totalUtility x s i := hkkt.primal.2 i
    have hx_le : M.budget i * (M.goodsUtility y i / M.totalUtility x s i) ≤
        ∑ j : G, p j * y i j := by
      calc M.budget i * (M.goodsUtility y i / M.totalUtility x s i)
          = ∑ j : G, (M.budget i * M.utility i j / M.totalUtility x s i) * y i j := by
              rw [goodsUtility_eq_sum, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ => by ring
        _ ≤ ∑ j : G, p j * y i j :=
              Finset.sum_le_sum fun j _ =>
                mul_le_mul_of_nonneg_right ((div_le_iff₀ hUi).mpr (hkkt.stationarity_x i j))
                  (hy.1 i j)
    have hs_le : M.budget i * (t i / M.totalUtility x s i) ≤ t i := by
      have h1 : M.budget i / M.totalUtility x s i ≤ 1 :=
        (hkkt.stationarity_s i).trans hkkt.lam_le_one
      calc M.budget i * (t i / M.totalUtility x s i)
          = (M.budget i / M.totalUtility x s i) * t i := by ring
        _ ≤ 1 * t i := mul_le_mul_of_nonneg_right h1 (hy.2.1 i)
        _ = t i := one_mul _
    rw [totalUtility_eq_add, add_div, mul_add]
    exact add_le_add hx_le hs_le
  have hsum_le : ∑ i : B, M.budget i * (M.totalUtility y t i / M.totalUtility x s i) ≤
      (∑ j : G, p j) + ∑ i : B, t i := by
    calc ∑ i : B, M.budget i * (M.totalUtility y t i / M.totalUtility x s i)
        ≤ ∑ i : B, ((∑ j : G, p j * y i j) + t i) :=
            Finset.sum_le_sum fun i _ => hterm i
      _ = (∑ j : G, p j * ∑ i : B, y i j) + ∑ i : B, t i := by
            rw [Finset.sum_add_distrib, Finset.sum_comm]
            congr 1
            exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
      _ ≤ (∑ j : G, p j * 1) + ∑ i : B, t i := by
            gcongr with j _
            · exact hkkt.price_nonneg j
            · exact hy.2.2 j
      _ = (∑ j : G, p j) + ∑ i : B, t i := by simp
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
  linarith

/-- **KKT sufficiency for global optimality** of convex program `(1)` (`eq.arctic`). -/
theorem IsArcticKKT.convexObjective_le {M : ArcticAuction B G}
    {x y : B → G → ℝ} {s t : B → ℝ} {p : G → ℝ} {lam : ℝ}
    (hkkt : M.IsArcticKKT x s p lam) (hy : M.IsPositiveUtilityPrimal y t) :
    M.convexObjective y t ≤ M.convexObjective x s := by
  have hlog : ∀ i : B,
      M.budget i * (Real.log (M.totalUtility y t i) - Real.log (M.totalUtility x s i)) ≤
        M.budget i * (M.totalUtility y t i / M.totalUtility x s i - 1) := by
    intro i
    rw [← Real.log_div (hy.2 i).ne' (hkkt.primal.2 i).ne']
    exact mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos (hy.2 i) (hkkt.primal.2 i))) (M.budget_nonneg i)
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hlog i
  linarith [convexObjective_sub M x y s t, hkkt.linearized_le_zero hy.1]

/-- Any positive-utility primal achieving the optimum of `(1)` induces the exact same buyer
utilities `totalUtility y t = totalUtility x s`. -/
theorem IsArcticKKT.totalUtility_eq_of_convexObjective_eq {M : ArcticAuction B G}
    {x y : B → G → ℝ} {s t : B → ℝ} {p : G → ℝ} {lam : ℝ}
    (hkkt : M.IsArcticKKT x s p lam) (hbudget : ∀ i : B, 0 < M.budget i)
    (hy : M.IsPositiveUtilityPrimal y t)
    (hobj : M.convexObjective x s ≤ M.convexObjective y t) :
    M.totalUtility y t = M.totalUtility x s := by
  ext i₀
  by_contra hne
  have hlog : ∀ i : B,
      M.budget i * (Real.log (M.totalUtility y t i) - Real.log (M.totalUtility x s i)) ≤
        M.budget i * (M.totalUtility y t i / M.totalUtility x s i - 1) := by
    intro i
    rw [← Real.log_div (hy.2 i).ne' (hkkt.primal.2 i).ne']
    exact mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos (hy.2 i) (hkkt.primal.2 i))) (M.budget_nonneg i)
  have hlt := Finset.sum_lt_sum (s := Finset.univ) (fun i _ => hlog i) ⟨i₀, Finset.mem_univ _, by
    rw [← Real.log_div (hy.2 i₀).ne' (hkkt.primal.2 i₀).ne']
    exact mul_lt_mul_of_pos_left
      (Real.log_lt_sub_one_of_pos (div_pos (hy.2 i₀) (hkkt.primal.2 i₀))
        fun h => hne ((div_eq_one_iff_eq (hkkt.primal.2 i₀).ne').mp h)) (hbudget i₀)⟩
  linarith [convexObjective_sub M x y s t, hkkt.linearized_le_zero hy.1]

/-- **Uniqueness of Arctic Auction equilibrium buyer utilities**. -/
theorem totalUtility_eq_of_isEquilibrium {M : ArcticAuction B G}
    (hbudget : ∀ i : B, 0 < M.budget i) {x y : B → G → ℝ} {s t : B → ℝ} {p q : G → ℝ}
    (hx : M.IsEquilibrium x s p) (hy : M.IsEquilibrium y t q) :
    M.totalUtility x s = M.totalUtility y t := by
  have hkkt_x := hx.isArcticKKT hbudget
  have hkkt_y := hy.isArcticKKT hbudget
  exact (hkkt_x.totalUtility_eq_of_convexObjective_eq hbudget hkkt_y.primal
    (hkkt_y.convexObjective_le hkkt_x.primal)).symm

/-- **Uniqueness of Arctic Auction equilibrium prices**. -/
theorem price_eq_of_isEquilibrium {M : ArcticAuction B G}
    (hbudget : ∀ i : B, 0 < M.budget i) {x y : B → G → ℝ} {s t : B → ℝ} {p q : G → ℝ}
    (hx : M.IsEquilibrium x s p) (hy : M.IsEquilibrium y t q) :
    p = q := by
  have hle : ∀ {x₁ x₂ : B → G → ℝ} {s₁ s₂ : B → ℝ} {p₁ p₂ : G → ℝ},
      M.IsEquilibrium x₁ s₁ p₁ → M.IsEquilibrium x₂ s₂ p₂ → ∀ j : G, p₁ j ≤ p₂ j := by
    intro x₁ x₂ s₁ s₂ p₁ p₂ hx₁ hx₂ j
    have hkkt₁ := hx₁.isArcticKKT hbudget
    have hkkt₂ := hx₂.isArcticKKT hbudget
    have hUeq := totalUtility_eq_of_isEquilibrium hbudget hx₁ hx₂
    obtain ⟨i, -, hi⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ)
      (f := fun _ => (0 : ℝ)) (g := fun i => x₁ i j) (by simp [hx₁.goods_clear j])
    have h1 := hkkt₁.slackness_x i j hi
    have h2 := hkkt₂.stationarity_x i j
    rw [← congrFun hUeq i] at h2
    exact le_of_mul_le_mul_right (by linarith) (hkkt₁.primal.2 i)
  ext j
  exact le_antisymm (hle hx hy j) (hle hy hx j)

/-- Explicit dual price `max_i (m_i * u_{ij} / (w_i(x_i) + s_i))` induced by a positive-utility
primal solution `(x, s)` of convex program `(1)`. -/
noncomputable def arcticDualPrice (M : ArcticAuction B G) (x : B → G → ℝ) (s : B → ℝ)
    (j : G) : ℝ :=
  if hB : (Finset.univ : Finset B).Nonempty then
    Finset.univ.sup' hB fun i => M.budget i * M.utility i j / M.totalUtility x s i
  else 0

private theorem directional_log_increase {m₁ m₂ U₁ U₂ u₁ u₂ c : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hU₁ : 0 < U₁) (hU₂ : 0 < U₂)
    (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂) (hc : 0 < c)
    (hslope : m₁ * u₁ / U₁ < m₂ * u₂ / U₂) :
    ∃ ε : ℝ, 0 < ε ∧ ε < c ∧ 0 < U₁ - u₁ * ε ∧ 0 < U₂ + u₂ * ε ∧
      m₁ * Real.log U₁ + m₂ * Real.log U₂ <
        m₁ * Real.log (U₁ - u₁ * ε) + m₂ * Real.log (U₂ + u₂ * ε) := by
  set a : ℝ := u₁ / U₁
  set b : ℝ := u₂ / U₂
  have ha : 0 ≤ a := div_nonneg hu₁ hU₁.le
  have hb_nn : 0 ≤ b := div_nonneg hu₂ hU₂.le
  have hΔ : 0 < m₂ * b - m₁ * a :=
    sub_pos.mpr (by simpa only [a, b, mul_div_assoc] using hslope)
  set D₁ : ℝ := 2 * (a + 1)
  set D₂ : ℝ := 2 * ((m₁ + m₂) * a * b + 1)
  have hD₁ : 0 < D₁ := by positivity
  have hD₂ : 0 < D₂ := by positivity
  set ε : ℝ := min (c / 2) (min (1 / D₁) ((m₂ * b - m₁ * a) / D₂))
  have hε_pos : 0 < ε := lt_min (half_pos hc) (lt_min (div_pos one_pos hD₁) (div_pos hΔ hD₂))
  have hε_lt_c : ε < c := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hc)
  have hε_D₁ : ε ≤ 1 / D₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hε_D₂ : ε ≤ (m₂ * b - m₁ * a) / D₂ := (min_le_right _ _).trans (min_le_right _ _)
  have haε_lt : a * ε < 1 := by
    have hle : ε * D₁ ≤ 1 := (le_div_iff₀ hD₁).mp hε_D₁
    nlinarith
  have hx₁ : 0 < 1 - a * ε := sub_pos.mpr haε_lt
  have hx₂ : 0 < 1 + b * ε := by nlinarith
  have hU₁_sub : U₁ - u₁ * ε = U₁ * (1 - a * ε) := by
    rw [← div_mul_cancel₀ u₁ hU₁.ne']; ring
  have hU₂_add : U₂ + u₂ * ε = U₂ * (1 + b * ε) := by
    rw [← div_mul_cancel₀ u₂ hU₂.ne']; ring
  refine ⟨ε, hε_pos, hε_lt_c, hU₁_sub.symm ▸ mul_pos hU₁ hx₁, hU₂_add.symm ▸ mul_pos hU₂ hx₂, ?_⟩
  have hlog₁ : -(a * ε) / (1 - a * ε) ≤ Real.log (1 - a * ε) :=
    (show -(a * ε) / (1 - a * ε) = 1 - (1 - a * ε)⁻¹ by field_simp [hx₁.ne']; ring).trans_le
      (Real.one_sub_inv_le_log_of_pos hx₁)
  have hlog₂ : (b * ε) / (1 + b * ε) ≤ Real.log (1 + b * ε) :=
    (show (b * ε) / (1 + b * ε) = 1 - (1 + b * ε)⁻¹ by field_simp [hx₂.ne']; ring).trans_le
      (Real.one_sub_inv_le_log_of_pos hx₂)
  have hcross : m₁ * a * (1 + b * ε) < m₂ * b * (1 - a * ε) := by
    have hle : ε * D₂ ≤ m₂ * b - m₁ * a := (le_div_iff₀ hD₂).mp hε_D₂
    have hab_nn : 0 ≤ (m₁ + m₂) * a * b := by positivity
    nlinarith
  have hfrac : m₁ * ((a * ε) / (1 - a * ε)) < m₂ * ((b * ε) / (1 + b * ε)) := by
    rw [← mul_div_assoc, ← mul_div_assoc, div_lt_div_iff₀ hx₁ hx₂]
    linarith [mul_lt_mul_of_pos_right hcross hε_pos]
  have hm₁_le := mul_le_mul_of_nonneg_left hlog₁ hm₁.le
  rw [neg_div, mul_neg] at hm₁_le
  rw [hU₁_sub, hU₂_add, Real.log_mul hU₁.ne' hx₁.ne', Real.log_mul hU₂.ne' hx₂.ne']
  linarith [mul_le_mul_of_nonneg_left hlog₂ hm₂.le]

/-- **Primal global optimality implies KKT** for convex program `(1)` (`eq.arctic`), with explicit
dual prices `M.arcticDualPrice x s` and `λ = 1`. -/
theorem isArcticKKT_of_isMaxOn {M : ArcticAuction B G} (hnd : M.IsNonDegenerate)
    {x : B → G → ℝ} {s : B → ℝ} (hxs : M.IsPositiveUtilityPrimal x s)
    (hmax : IsMaxOn (fun v : (B → G → ℝ) × (B → ℝ) => M.convexObjective v.1 v.2)
      {v | M.IsPositiveUtilityPrimal v.1 v.2} (x, s)) :
    M.IsArcticKKT x s (M.arcticDualPrice x s) 1 := by
  classical
  set p : G → ℝ := M.arcticDualPrice x s
  have hstat_div : ∀ i j, M.budget i * M.utility i j / M.totalUtility x s i ≤ p j := by
    intro i j
    have hB : (Finset.univ : Finset B).Nonempty := ⟨i, Finset.mem_univ i⟩
    rw [show p j = Finset.univ.sup' hB
      (fun k => M.budget k * M.utility k j / M.totalUtility x s k) by
        simp [p, arcticDualPrice, hB]]
    exact Finset.le_sup' (f := fun k => M.budget k * M.utility k j / M.totalUtility x s k)
      (Finset.mem_univ i)
  have hstat : ∀ i j, M.budget i * M.utility i j ≤ p j * M.totalUtility x s i := fun i j =>
    (div_le_iff₀ (hxs.2 i)).mp (hstat_div i j)
  have hp_nn : ∀ j : G, 0 ≤ p j := fun j => by
    by_cases hB : (Finset.univ : Finset B).Nonempty
    · obtain ⟨i, -⟩ := hB
      exact (div_nonneg (mul_nonneg (M.budget_nonneg i) (M.utility_nonneg i j))
        (hxs.2 i).le).trans (hstat_div i j)
    · simp [p, arcticDualPrice, hB]
  have hperturb_x : ∀ (j : G) (d : B → ℝ), (∀ i, 0 ≤ x i j + d i) →
      ∑ i, x i j + ∑ i, d i ≤ 1 →
      (∀ i, 0 < M.totalUtility x s i + M.utility i j * d i) →
      ∑ i, M.budget i * (Real.log (M.totalUtility x s i + M.utility i j * d i) -
        Real.log (M.totalUtility x s i)) ≤ 0 := by
    intro j d hnn hsum hpos
    let y : B → G → ℝ := fun i g => x i g + if g = j then d i else 0
    have hU : ∀ i, M.totalUtility y s i = M.totalUtility x s i + M.utility i j * d i := by
      intro i
      simp only [totalUtility_eq_sum, y, mul_add, Finset.sum_add_distrib]
      have : ∑ g : G, M.utility i g * (if g = j then d i else 0) = M.utility i j * d i := by
        rw [Finset.sum_eq_single j (fun g _ hg => by simp [hg]) (by simp)]
        simp
      linarith
    have hy : M.IsPositiveUtilityPrimal y s := by
      refine ⟨⟨fun i g => ?_, hxs.1.2.1, fun g => ?_⟩, fun i => by rw [hU]; exact hpos i⟩
      · rcases eq_or_ne g j with rfl | hg
        exacts [by simpa [y] using hnn i, by simpa [y, hg] using hxs.1.1 i g]
      · rcases eq_or_ne g j with rfl | hg
        exacts [by simpa [y, Finset.sum_add_distrib] using hsum,
          by simpa [y, hg] using hxs.1.2.2 g]
    have hobj := isMaxOn_iff.mp hmax (y, s) hy
    have hsub := convexObjective_sub M x y s s
    simp only [sub_self, Finset.sum_const_zero, sub_zero] at hsub
    simp only [← hU]
    linarith
  have hperturb_s : ∀ (i₀ : B) (δ : ℝ), 0 ≤ s i₀ + δ → 0 < M.totalUtility x s i₀ + δ →
      M.budget i₀ * (Real.log (M.totalUtility x s i₀ + δ) - Real.log (M.totalUtility x s i₀)) -
        δ ≤ 0 := by
    intro i₀ δ hnn hpos
    let t : B → ℝ := fun i => s i + if i = i₀ then δ else 0
    have hU : ∀ i, M.totalUtility x t i = M.totalUtility x s i + if i = i₀ then δ else 0 := by
      intro i; simp [totalUtility_eq_add, t, add_assoc]
    have ht : M.IsPositiveUtilityPrimal x t := by
      refine ⟨⟨hxs.1.1, fun i => ?_, hxs.1.2.2⟩, fun i => ?_⟩
      · rcases eq_or_ne i i₀ with rfl | hi
        exacts [by simpa [t] using hnn, by simpa [t, hi] using hxs.1.2.1 i]
      · rcases eq_or_ne i i₀ with rfl | hi
        exacts [by simpa [hU] using hpos, by simpa [hU, hi] using hxs.2 i]
    have hobj := isMaxOn_iff.mp hmax (x, t) ht
    have hsub := convexObjective_sub M x x s t
    have hsum1 : ∑ i : B, M.budget i * (Real.log (M.totalUtility x t i) -
        Real.log (M.totalUtility x s i)) =
        M.budget i₀ * (Real.log (M.totalUtility x s i₀ + δ) -
          Real.log (M.totalUtility x s i₀)) := by
      rw [Finset.sum_eq_single i₀ (fun i _ hi => by simp [hU, hi]) (by simp)]
      simp [hU]
    have hsum2 : ∑ i : B, (t i - s i) = δ := by
      rw [Finset.sum_eq_single i₀ (fun i _ hi => by simp [t, hi]) (by simp)]
      simp [t]
    rw [hsum1, hsum2] at hsub
    linarith
  have hstat_s : ∀ i : B, M.budget i / M.totalUtility x s i ≤ 1 := by
    intro i
    by_contra hlt
    push Not at hlt
    set U := M.totalUtility x s i
    set m := M.budget i
    have hU : 0 < U := hxs.2 i
    have hΔ : 0 < m - U := by linarith [(one_lt_div hU).mp hlt]
    set δ : ℝ := (m - U) / 2
    have hδ : 0 < δ := half_pos hΔ
    have h1 := hperturb_s i δ (by linarith [hxs.1.2.1 i]) (by linarith)
    have hlog : δ / (U + δ) ≤ Real.log (U + δ) - Real.log U := by
      rw [← Real.log_div (by linarith : U + δ ≠ 0) hU.ne']
      have hpos_r : 0 < (U + δ) / U := div_pos (by linarith) hU
      have heq : δ / (U + δ) = 1 - ((U + δ) / U)⁻¹ := by
        field_simp [hU.ne', (show U + δ ≠ 0 by linarith)]; ring
      exact heq.trans_le (Real.one_sub_inv_le_log_of_pos hpos_r)
    have hmul : m * (δ / (U + δ)) > δ := by
      rw [gt_iff_lt, ← mul_div_assoc, lt_div_iff₀ (by linarith : 0 < U + δ)]
      have hδ_eq : δ = (m - U) / 2 := rfl
      nlinarith
    have h2 := mul_le_mul_of_nonneg_left hlog (hnd.budget_pos i).le
    linarith
  refine ⟨hxs, hp_nn, fun j _ => ?_, le_rfl, fun _ => rfl, hstat, fun i₁ j hxi₁ => ?_,
    hstat_s, fun i hsi => ?_⟩
  · rcases (hxs.1.2.2 j).eq_or_lt with hfull | hslack
    · exact hfull
    · exfalso
      obtain ⟨i₀, hi₀⟩ := hnd.good_desired j
      have hδ : 0 < 1 - ∑ i : B, x i j := sub_pos.mpr hslack
      let d : B → ℝ := Pi.single i₀ (1 - ∑ i : B, x i j)
      have hd_nn : ∀ i, 0 ≤ d i := fun i => by by_cases h : i = i₀ <;> simp [d, h, hδ.le]
      have h := hperturb_x j d (fun i => add_nonneg (hxs.1.1 i j) (hd_nn i))
        (by simp [d])
        (fun i => add_pos_of_pos_of_nonneg (hxs.2 i) (mul_nonneg (M.utility_nonneg i j) (hd_nn i)))
      rw [Finset.sum_eq_single i₀ (fun i _ hi => by simp [d, hi]) (by simp)] at h
      simp only [d, Pi.single_eq_same] at h
      exact h.not_gt (mul_pos (hnd.budget_pos i₀) (sub_pos.mpr
        (Real.log_lt_log (hxs.2 i₀) (lt_add_of_pos_right _ (mul_pos hi₀ hδ)))))
  · apply (hstat i₁ j).antisymm
    by_contra hlt
    push Not at hlt
    have hlt_div : M.budget i₁ * M.utility i₁ j / M.totalUtility x s i₁ < p j :=
      (div_lt_iff₀ (hxs.2 i₁)).mpr hlt
    have hB : (Finset.univ : Finset B).Nonempty := ⟨i₁, Finset.mem_univ i₁⟩
    obtain ⟨i₂, -, hi₂_eq⟩ := Finset.exists_mem_eq_sup' hB
      (fun k => M.budget k * M.utility k j / M.totalUtility x s k)
    have hpj : p j = M.budget i₂ * M.utility i₂ j / M.totalUtility x s i₂ := by
      simpa only [p, arcticDualPrice, hB, dite_eq_left] using hi₂_eq
    rw [hpj] at hlt_div
    have hne : i₁ ≠ i₂ := fun h => lt_irrefl _ (h ▸ hlt_div)
    obtain ⟨ε, hε_pos, hε_lt, hU₁', hU₂', hlog_inc⟩ :=
      directional_log_increase (hnd.budget_pos i₁) (hnd.budget_pos i₂) (hxs.2 i₁) (hxs.2 i₂)
        (M.utility_nonneg i₁ j) (M.utility_nonneg i₂ j) hxi₁ hlt_div
    let d : B → ℝ := fun i => if i = i₁ then -ε else if i = i₂ then ε else 0
    have hd0 : ∀ i, i ≠ i₁ ∧ i ≠ i₂ → d i = 0 := fun i hi => by simp [d, hi.1, hi.2]
    have h := hperturb_x j d
      (fun i => by
        simp only [d]; split_ifs with h1
        · subst h1; linarith
        all_goals linarith [hxs.1.1 i j])
      (by
        rw [Fintype.sum_eq_add (f := d) i₁ i₂ hne hd0]
        simpa [d, hne.symm] using hxs.1.2.2 j)
      (fun i => by
        simp only [d]; split_ifs with h1 h2
        · subst h1; linarith
        · subst h2; linarith
        · simpa using hxs.2 i)
    rw [Fintype.sum_eq_add i₁ i₂ hne fun i hi => by simp [hd0 i hi]] at h
    simp only [d, ↓reduceIte, hne.symm, mul_neg, ← sub_eq_add_neg] at h
    linarith
  · apply le_antisymm ?_ (hstat_s i)
    by_contra hlt
    push Not at hlt
    set U := M.totalUtility x s i
    set m := M.budget i
    have hU : 0 < U := hxs.2 i
    have hm_lt : m < U := (div_lt_one hU).mp hlt
    set ε : ℝ := min (s i / 2) ((U - m) / 2)
    have hε : 0 < ε := lt_min (half_pos hsi) (half_pos (sub_pos.mpr hm_lt))
    have hε_s : ε < s i := (min_le_left _ _).trans_lt (half_lt_self hsi)
    have hε_U : ε ≤ (U - m) / 2 := min_le_right _ _
    have hU_sub_pos : 0 < U - ε := by linarith [hnd.budget_pos i]
    have h1 := hperturb_s i (-ε) (by linarith) (by linarith)
    have hlog : -ε / (U - ε) ≤ Real.log (U - ε) - Real.log U := by
      rw [← Real.log_div hU_sub_pos.ne' hU.ne']
      have heq : -ε / (U - ε) = 1 - ((U - ε) / U)⁻¹ := by
        field_simp [hU.ne', hU_sub_pos.ne']; ring
      exact heq.trans_le (Real.one_sub_inv_le_log_of_pos (div_pos hU_sub_pos hU))
    have h2 : m * (-ε / (U - ε)) ≤ m * (Real.log (U - ε) - Real.log U) :=
      mul_le_mul_of_nonneg_left hlog (hnd.budget_pos i).le
    have h3 : m * (ε / (U - ε)) < ε := by
      rw [← mul_div_assoc, div_lt_iff₀ hU_sub_pos]
      nlinarith
    have h1' : m * (Real.log (U - ε) - Real.log U) + ε ≤ 0 := by
      simpa only [U, m, ← sub_eq_add_neg, sub_neg_eq_add] using h1
    have h4 : m * (-ε / (U - ε)) = -(m * (ε / (U - ε))) := by ring
    linarith

/-- **Three-way equivalence** between Arctic Auction equilibrium, KKT conditions `(1)`–`(8)`,
and global optimality of convex program `(1)` (`eq.arctic`). -/
theorem isEquilibrium_iff_isMaxOn_convexObjective {M : ArcticAuction B G}
    (hnd : M.IsNonDegenerate) (x : B → G → ℝ) (s : B → ℝ) :
    (∃ p : G → ℝ, M.IsEquilibrium x s p) ↔
      M.IsPositiveUtilityPrimal x s ∧
        IsMaxOn (fun v : (B → G → ℝ) × (B → ℝ) => M.convexObjective v.1 v.2)
          {v | M.IsPositiveUtilityPrimal v.1 v.2} (x, s) := by
  constructor
  · rintro ⟨p, heq⟩
    have hkkt := heq.isArcticKKT hnd.budget_pos
    exact ⟨hkkt.primal, fun v hv => hkkt.convexObjective_le hv⟩
  · rintro ⟨hxs, hmax⟩
    exact ⟨M.arcticDualPrice x s,
      (isArcticKKT_of_isMaxOn hnd hxs hmax).isEquilibrium hnd.budget_pos hnd.good_desired⟩

/-- **Existence of an Arctic Auction equilibrium** (and finite optimal solution to convex program
`(1)`) for every non-degenerate Arctic Auction. -/
theorem IsNonDegenerate.exists_isEquilibrium {M : ArcticAuction B G} (hnd : M.IsNonDegenerate) :
    ∃ (x : B → G → ℝ) (s : B → ℝ) (p : G → ℝ), M.IsEquilibrium x s p := by
  classical
  let x₀ : B → G → ℝ := fun _ _ => 0
  let s₀ : B → ℝ := M.budget
  have hxs₀ : M.IsPositiveUtilityPrimal x₀ s₀ := by
    refine ⟨⟨fun _ _ => le_rfl, M.budget_nonneg, fun _ => by simp [x₀]⟩, fun i => ?_⟩
    simpa [totalUtility_eq_sum, x₀, s₀] using hnd.budget_pos i
  let Umax : B → ℝ := fun i => (∑ j : G, M.utility i j) + M.budget i
  have hUmax_pos : ∀ i : B, 0 < Umax i := fun i =>
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun j _ => M.utility_nonneg i j) (hnd.budget_pos i)
  let δ : B → ℝ := fun i =>
    min (M.budget i)
      (Real.exp ((M.convexObjective x₀ s₀ -
        ∑ k ∈ Finset.univ.erase i, M.budget k * Real.log (Umax k)) / M.budget i))
  have hδ_pos : ∀ i : B, 0 < δ i := fun i => lt_min (hnd.budget_pos i) (Real.exp_pos _)
  let K : Set ((B → G → ℝ) × (B → ℝ)) :=
    {v | (∀ i j, 0 ≤ v.1 i j) ∧ (∀ i, 0 ≤ v.2 i ∧ v.2 i ≤ M.budget i) ∧
      (∀ j, ∑ i : B, v.1 i j ≤ 1) ∧ ∀ i, δ i ≤ M.totalUtility v.1 v.2 i}
  have hxs₀_K : (x₀, s₀) ∈ K := by
    refine ⟨fun _ _ => le_rfl, fun i => ⟨M.budget_nonneg i, le_rfl⟩,
      fun _ => by simp [x₀], fun i => ?_⟩
    rw [totalUtility_eq_sum]
    simp only [x₀, s₀, mul_zero, Finset.sum_const_zero, zero_add]
    exact min_le_left _ _
  have hK_closed : IsClosed K := by
    dsimp only [K]
    simp only [Set.ofPred_and, Set.ofPred_forall, totalUtility_eq_sum]
    refine (isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_le continuous_const (by fun_prop)).inter ?_
    refine ((isClosed_iInter fun i =>
      (isClosed_le continuous_const (by fun_prop)).inter
        (isClosed_le (by fun_prop) continuous_const))).inter ?_
    refine (isClosed_iInter fun j => isClosed_le (by fun_prop) continuous_const).inter ?_
    exact isClosed_iInter fun i => isClosed_le continuous_const (by fun_prop)
  have hK_compact : IsCompact K := by
    let Box : Set ((B → G → ℝ) × (B → ℝ)) :=
      (Set.univ.pi fun _ : B => Set.univ.pi fun _ : G => Set.Icc (0 : ℝ) 1) ×ˢ
        (Set.univ.pi fun i : B => Set.Icc (0 : ℝ) (M.budget i))
    have hBox : IsCompact Box :=
      (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc).prod
        (isCompact_univ_pi fun _ => isCompact_Icc)
    refine hBox.of_isClosed_subset hK_closed fun v hv => ?_
    refine ⟨fun i _ j _ => ⟨hv.1 i j,
        (Finset.single_le_sum (fun k _ => hv.1 k j) (Finset.mem_univ i)).trans (hv.2.2.1 j)⟩,
      fun i _ => hv.2.1 i⟩
  have hf_cont : ContinuousOn (fun v : (B → G → ℝ) × (B → ℝ) => M.convexObjective v.1 v.2) K := by
    have hfun : (fun v : (B → G → ℝ) × (B → ℝ) => M.convexObjective v.1 v.2) =
        fun v => (∑ i : B, M.budget i * Real.log (M.totalUtility v.1 v.2 i)) - ∑ i : B, v.2 i :=
      funext fun v => M.convexObjective_eq v.1 v.2
    rw [hfun]
    refine ContinuousOn.sub ?_ (continuousOn_finsetSum _ fun i _ => by fun_prop)
    refine continuousOn_finsetSum _ fun i _ => continuousOn_const.mul
      (ContinuousOn.log ?_ fun v hv => ((hδ_pos i).trans_le (hv.2.2.2 i)).ne')
    simp only [totalUtility_eq_sum]
    fun_prop
  obtain ⟨⟨xStar, sStar⟩, hStar_K, hStar_max⟩ :=
    hK_compact.exists_isMaxOn ⟨(x₀, s₀), hxs₀_K⟩ hf_cont
  have hStar_pos : M.IsPositiveUtilityPrimal xStar sStar :=
    ⟨⟨hStar_K.1, fun i => (hStar_K.2.1 i).1, hStar_K.2.2.1⟩,
      fun i => (hδ_pos i).trans_le (hStar_K.2.2.2 i)⟩
  -- Capping `s_i` at `m_i` strictly/weakly improves each buyer's term `m_i log(w_i + s_i) - s_i`.
  have hcap_s : ∀ (y : B → G → ℝ) (t : B → ℝ), M.IsPositiveUtilityPrimal y t →
      let t' : B → ℝ := fun i => min (t i) (M.budget i)
      M.IsPositiveUtilityPrimal y t' ∧ M.convexObjective y t ≤ M.convexObjective y t' := by
    intro y t hyt t'
    have ht'_nn : ∀ i, 0 ≤ t' i := fun i => le_min (hyt.1.2.1 i) (M.budget_nonneg i)
    have hU'_pos : ∀ i, 0 < M.totalUtility y t' i := fun i => by
      rw [totalUtility_eq_add]
      dsimp only [t']
      rcases le_total (t i) (M.budget i) with hle | hge
      · rw [min_eq_left hle, ← totalUtility_eq_add]; exact hyt.2 i
      · rw [min_eq_right hge]
        exact add_pos_of_nonneg_of_pos (M.goodsUtility_nonneg hyt.1.1 i) (hnd.budget_pos i)
    refine ⟨⟨⟨hyt.1.1, ht'_nn, hyt.1.2.2⟩, hU'_pos⟩, ?_⟩
    have hterm : ∀ i : B,
        M.budget i * Real.log (M.totalUtility y t i) - t i ≤
          M.budget i * Real.log (M.totalUtility y t' i) - t' i := by
      intro i
      rcases le_total (t i) (M.budget i) with hle | hge
      · have hti : t' i = t i := min_eq_left hle
        have hUi : M.totalUtility y t' i = M.totalUtility y t i := by
          simp only [totalUtility_eq_add, hti]
        rw [hti, hUi]
      · have hti : t' i = M.budget i := min_eq_right hge
        set U' := M.totalUtility y t' i
        have hU'_eq : M.goodsUtility y i + M.budget i = U' := by
          simp only [U', totalUtility_eq_add, hti]
        have hU'_ge : M.budget i ≤ U' := by
          rw [← hU'_eq]; linarith [M.goodsUtility_nonneg hyt.1.1 i]
        have hU'_p : 0 < U' := (hnd.budget_pos i).trans_le hU'_ge
        have hU_eq : M.totalUtility y t i = U' + (t i - M.budget i) := by
          rw [← hU'_eq, totalUtility_eq_add]; ring
        have hlog : Real.log (M.totalUtility y t i) - Real.log U' ≤
            (t i - M.budget i) / U' := by
          rw [← Real.log_div (hyt.2 i).ne' hU'_p.ne']
          have h1 := Real.log_le_sub_one_of_pos (div_pos (hyt.2 i) hU'_p)
          have h2 : M.totalUtility y t i / U' - 1 = (t i - M.budget i) / U' := by
            rw [hU_eq]; field_simp [hU'_p.ne']; ring
          linarith
        have hmul := mul_le_mul_of_nonneg_left hlog (M.budget_nonneg i)
        have hdiv : M.budget i * ((t i - M.budget i) / U') ≤ t i - M.budget i := by
          rw [← mul_div_assoc, div_le_iff₀ hU'_p]
          nlinarith
        rw [hti]
        linarith
    simp only [convexObjective_eq, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun i _ => hterm i
  have hStar_global : IsMaxOn (fun v : (B → G → ℝ) × (B → ℝ) => M.convexObjective v.1 v.2)
      {v | M.IsPositiveUtilityPrimal v.1 v.2} (xStar, sStar) := by
    rintro ⟨y, t⟩ hyt
    obtain ⟨hyt', hobj_le⟩ := hcap_s y t hyt
    set t' : B → ℝ := fun i => min (t i) (M.budget i)
    refine hobj_le.trans ?_
    by_cases hlow : M.convexObjective y t' < M.convexObjective x₀ s₀
    · exact hlow.le.trans (hStar_max hxs₀_K)
    · push Not at hlow
      have hU_le : ∀ k : B, M.totalUtility y t' k ≤ Umax k := by
        intro k
        rw [totalUtility_eq_sum]
        have h1 : ∑ j : G, M.utility k j * y k j ≤ ∑ j : G, M.utility k j := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hy_le : y k j ≤ 1 :=
            (Finset.single_le_sum (fun b _ => hyt'.1.1 b j) (Finset.mem_univ k)).trans
              (hyt'.1.2.2 j)
          calc M.utility k j * y k j ≤ M.utility k j * 1 :=
                mul_le_mul_of_nonneg_left hy_le (M.utility_nonneg k j)
            _ = M.utility k j := mul_one _
        exact add_le_add h1 (min_le_right _ _)
      have hyt'_K : (y, t') ∈ K := by
        refine ⟨hyt'.1.1, fun i => ⟨hyt'.1.2.1 i, min_le_right _ _⟩, hyt'.1.2.2, fun i => ?_⟩
        refine (min_le_right _ _).trans ?_
        have hrest : ∑ k ∈ Finset.univ.erase i, M.budget k * Real.log (M.totalUtility y t' k) ≤
            ∑ k ∈ Finset.univ.erase i, M.budget k * Real.log (Umax k) :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
            (Real.log_le_log (hyt'.2 k) (hU_le k)) (M.budget_nonneg k)
        have hsplit := Finset.add_sum_erase Finset.univ
          (fun k => M.budget k * Real.log (M.totalUtility y t' k)) (Finset.mem_univ i)
        have hsum_t'_nn : 0 ≤ ∑ k : B, t' k := Finset.sum_nonneg fun k _ => hyt'.1.2.1 k
        rw [← Real.exp_log (hyt'.2 i)]
        refine Real.exp_le_exp.mpr ((div_le_iff₀ (hnd.budget_pos i)).mpr ?_)
        rw [convexObjective_eq M y t'] at hlow
        linarith
      exact hStar_max hyt'_K
  obtain ⟨pStar, heq⟩ :=
    (isEquilibrium_iff_isMaxOn_convexObjective hnd xStar sStar).mpr ⟨hStar_pos, hStar_global⟩
  exact ⟨xStar, sStar, pStar, heq⟩

end Section3

end ArcticAuction

end Papers.arxiv_2511_21637
