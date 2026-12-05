module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fang Chen, Xianping Guo, Xin Guo, Junyu
   Zhang, "Algorithms for zero-sum stochastic games with the risk-sensitive average criterion",
   arXiv:2505.04546, https://arxiv.org/abs/2505.04546. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_04546.PinnedBellman

/-!
# Computation of $\varepsilon$-Saddle Points and Algorithm 2

This module formalizes the convergence analysis and main algorithms in Section 4 of the paper:
multiplicative Perron-Shapley eigenvector approximation
$U_{N_\varepsilon}^\varepsilon \le h^* \le e^{\theta \varepsilon} U_{N_\varepsilon}^\varepsilon$
via pinned Bellman iteration (Theorem 4.1), the sharpened risk-sensitivity threshold using the
optimal anchor state $i_*$ (Corollary 4.1), and Algorithm 2 for computing stationary
$\varepsilon$-saddle points.

## Main declarations

* `Papers.arxiv_2505_04546.pinnedIter_approx_and_saddle`,
  `Papers.arxiv_2505_04546.thm_sd`, `Papers.arxiv_2505_04546.sd_cor`: multiplicative
  approximation $U_{N_\varepsilon}^\varepsilon \le h^* \le e^{\theta \varepsilon}
  U_{N_\varepsilon}^\varepsilon$ and $\varepsilon$-saddle point guarantees (Theorem 4.1 and
  Corollary 4.1).
* `Papers.arxiv_2505_04546.algo2SaddlePair`, `Papers.arxiv_2505_04546.algo2SaddlePair_def`,
  `Papers.arxiv_2505_04546.algo2SaddlePair_isEpsSaddlePoint`,
  `Papers.arxiv_2505_04546.algo2SaddlePair_isEpsSaddlePoint_of_costSpan_eq_zero`: Algorithm 2
  construction and finite-time $\varepsilon$-saddle point guarantees.

## Source correspondence

* Theorem `\label{thm-sd}` and Corollary `\label{sd-cor}` (Section 4):
  `pinnedIter_approx_and_saddle`, `thm_sd`, `sd_cor`.
* Algorithm `\label{algo2}` (Section 4): `algo2SaddlePair`,
  `algo2SaddlePair_isEpsSaddlePoint`.

## Formalization Notes

None.
-/

public section

open Filter Finset Function MeasureTheory Preorder ProbabilityTheory
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2505_04546

/-! ### Pinned Bellman iteration bounds (Steps 1–4 of Theorem 4.1) -/

section PinnedIterAnalysis

variable {E A B : Type*} [Fintype E]

private noncomputable def pinnedStep [DecidableEq E] (G : RiskSensitiveGame E A B)
    (i_star : E) (rho : ℝ) (u : E → ℝ) (i : E) : ℝ :=
  (if i = i_star then 1 else 0) +
    Real.exp (-G.theta * rho) * (if i = i_star then 0 else 1) * shapleyOp G u i

private lemma pinnedStep_self [DecidableEq E] (G : RiskSensitiveGame E A B)
    (i_star : E) (rho : ℝ) (u : E → ℝ) :
    pinnedStep G i_star rho u i_star = 1 := by
  simp [pinnedStep]

private lemma pinnedStep_of_ne [DecidableEq E] (G : RiskSensitiveGame E A B)
    (i_star : E) (rho : ℝ) (u : E → ℝ) {i : E} (hi : i ≠ i_star) :
    pinnedStep G i_star rho u i = Real.exp (-G.theta * rho) * shapleyOp G u i := by
  simp [pinnedStep, hi]

private lemma pinnedStep_iterate_pinnedIter [DecidableEq E] (G : RiskSensitiveGame E A B)
    (i_star : E) (rho : ℝ) (m k : ℕ) :
    (pinnedStep G i_star rho)^[k] (pinnedIter G i_star rho m) =
      pinnedIter G i_star rho (m + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply', ih, ← Nat.add_assoc]
      funext i
      exact (pinnedIter_succ G i_star rho (m + k) i).symm

private lemma rho_star_bounds [Nonempty E] [Finite A] [Finite B]
    [MeasurableSpace E] [MeasurableSingletonClass E]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace B] [MeasurableSingletonClass B]
    {G : RiskSensitiveGame E A B} (hirr : IsIrreducibleGame G) (hc : IsNonnegCost G) :
    let rho_star := G.theta⁻¹ * Real.log (perronRoot G)
    minCost G ≤ rho_star ∧ rho_star ≤ maxCost G ∧
      maxCost G - rho_star ≤ costSpan G ∧ rho_star - minCost G ≤ costSpan G := by
  obtain ⟨hval, hgv, _⟩ := pro_value_gameValue_and_saddle hirr hc
  obtain ⟨i₀⟩ := ‹Nonempty E›
  have hmin : minCost G ≤ G.theta⁻¹ * Real.log (perronRoot G) := by
    rw [← hgv i₀, gameValue_eq_lowerValue_of_hasGameValue hval i₀]
    exact minCost_le_lowerValue G i₀
  have hmax : G.theta⁻¹ * Real.log (perronRoot G) ≤ maxCost G := by
    rw [← hgv i₀, gameValue_eq_upperValue]
    exact upperValue_le_maxCost G i₀
  refine ⟨hmin, hmax, ?_, ?_⟩
  · rw [costSpan_def]; linarith
  · rw [costSpan_def]; linarith

private lemma exists_normalized_shapley_eigenvec [Nonempty E] [DecidableEq E]
    {G : RiskSensitiveGame E A B} (hirr : IsIrreducibleGame G) (hc : IsNonnegCost G)
    (i_star : E) :
    ∃ h_norm ∈ posFuncs E,
      h_norm i_star = 1 ∧
      IsShapleySolution G (perronRoot G) h_norm ∧
      ∀ k : ℕ, (pinnedStep G i_star (G.theta⁻¹ * Real.log (perronRoot G)))^[k] h_norm = h_norm := by
  obtain ⟨h_star, hh_pos, heig⟩ := exists_shapley_eigenpair_of_isIrreducibleGame hirr hc
  have h_is_pos : 0 < h_star i_star := hh_pos i_star
  let h_norm : E → ℝ := (h_star i_star)⁻¹ • h_star
  have hnorm_pos : h_norm ∈ posFuncs E := fun i ↦ mul_pos (inv_pos.mpr h_is_pos) (hh_pos i)
  have hnorm_self : h_norm i_star = 1 := inv_mul_cancel₀ h_is_pos.ne'
  have hnorm_eig : IsShapleySolution G (perronRoot G) h_norm :=
    heig.smul (inv_nonneg.mpr h_is_pos.le)
  have hperron_pos : 0 < perronRoot G := zero_lt_one.trans_le (one_le_perronRoot hc)
  have hexp_rho :
      Real.exp (-G.theta * (G.theta⁻¹ * Real.log (perronRoot G))) = (perronRoot G)⁻¹ := by
    have hmul : -G.theta * (G.theta⁻¹ * Real.log (perronRoot G)) = -Real.log (perronRoot G) := by
      field_simp [G.theta_ne_zero]
    rw [hmul, Real.exp_neg, Real.exp_log hperron_pos]
  have hstep_fix : pinnedStep G i_star (G.theta⁻¹ * Real.log (perronRoot G)) h_norm = h_norm := by
    funext i
    by_cases hi : i = i_star
    · subst hi; rw [pinnedStep_self, hnorm_self]
    · rw [pinnedStep_of_ne G i_star _ h_norm hi, hexp_rho, ← hnorm_eig i,
        inv_mul_cancel_left₀ hperron_pos.ne']
  refine ⟨h_norm, hnorm_pos, hnorm_self, hnorm_eig, fun k ↦ ?_⟩
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, hstep_fix]

/-! #### Step 1: Upper bound $U_n^\varepsilon \le h^*$ -/

private lemma pinnedIter_le_normalized_eigenvec [Nonempty E] [DecidableEq E]
    {G : RiskSensitiveGame E A B} (hc : IsNonnegCost G) (i_star : E)
    {h_norm : E → ℝ} (hh_pos : h_norm ∈ posFuncs E)
    (heig : IsShapleySolution G (perronRoot G) h_norm) (hself : h_norm i_star = 1)
    {rho_eps : ℝ} (hrho : G.theta⁻¹ * Real.log (perronRoot G) ≤ rho_eps)
    (n : ℕ) (i : E) :
    pinnedIter G i_star rho_eps n i ≤ h_norm i := by
  have hperron_pos : 0 < perronRoot G := zero_lt_one.trans_le (one_le_perronRoot hc)
  have hexp_le : Real.exp (-G.theta * rho_eps) ≤ (perronRoot G)⁻¹ := by
    have h1 : -G.theta * rho_eps ≤ -Real.log (perronRoot G) := by
      have hmul := mul_le_mul_of_nonneg_left hrho G.theta_pos.le
      have hcancel : G.theta * (G.theta⁻¹ * Real.log (perronRoot G)) = Real.log (perronRoot G) :=
        mul_inv_cancel_left₀ G.theta_ne_zero _
      linarith
    calc Real.exp (-G.theta * rho_eps) ≤ Real.exp (-Real.log (perronRoot G)) :=
          Real.exp_le_exp.mpr h1
      _ = (perronRoot G)⁻¹ := by rw [Real.exp_neg, Real.exp_log hperron_pos]
  induction n generalizing i with
  | zero =>
      by_cases hi : i = i_star
      · subst hi; simp [hself]
      · rw [pinnedIter_zero_of_ne G i_star rho_eps hi]; exact (hh_pos i).le
  | succ n ih =>
      by_cases hi : i = i_star
      · subst hi; simp [hself]
      · rw [pinnedIter_succ_of_ne G i_star rho_eps n hi]
        have hop_nonneg : 0 ≤ shapleyOp G (pinnedIter G i_star rho_eps n) i :=
          shapleyOp_mem_nonnegFuncs G (pinnedIter_mem_nonnegFuncs G i_star rho_eps n) i
        calc Real.exp (-G.theta * rho_eps) * shapleyOp G (pinnedIter G i_star rho_eps n) i
            ≤ (perronRoot G)⁻¹ * shapleyOp G (pinnedIter G i_star rho_eps n) i :=
              mul_le_mul_of_nonneg_right hexp_le hop_nonneg
          _ ≤ (perronRoot G)⁻¹ * shapleyOp G h_norm i :=
              mul_le_mul_of_nonneg_left (shapleyOp_mono G ih i) (inv_nonneg.mpr hperron_pos.le)
          _ = (perronRoot G)⁻¹ * (perronRoot G * h_norm i) := by rw [← heig i]
          _ = h_norm i := inv_mul_cancel_left₀ hperron_pos.ne' _

/-! #### Step 2: Monotonicity and block contraction of $U_n^*$ -/

private lemma pinnedIter_mono_succ [DecidableEq E] (G : RiskSensitiveGame E A B)
    (i_star : E) (rho : ℝ) (n : ℕ) (i : E) :
    pinnedIter G i_star rho n i ≤ pinnedIter G i_star rho (n + 1) i := by
  induction n generalizing i with
  | zero =>
      by_cases hi : i = i_star
      · subst hi; simp
      · rw [pinnedIter_zero_of_ne G i_star rho hi, pinnedIter_succ_of_ne G i_star rho 0 hi]
        exact mul_nonneg (Real.exp_pos _).le
          (shapleyOp_mem_nonnegFuncs G (pinnedIter_mem_nonnegFuncs G i_star rho 0) i)
  | succ n ih =>
      by_cases hi : i = i_star
      · subst hi; simp
      · rw [pinnedIter_succ_of_ne G i_star rho n hi, pinnedIter_succ_of_ne G i_star rho (n + 1) hi]
        exact mul_le_mul_of_nonneg_left (shapleyOp_mono G ih i) (Real.exp_pos _).le

private lemma pinnedIter_mono [DecidableEq E] (G : RiskSensitiveGame E A B)
    (i_star : E) (rho : ℝ) {m n : ℕ} (hmn : m ≤ n) (i : E) :
    pinnedIter G i_star rho m i ≤ pinnedIter G i_star rho n i :=
  monotone_nat_of_le_succ (f := fun k ↦ pinnedIter G i_star rho k i)
    (fun k ↦ pinnedIter_mono_succ G i_star rho k i) hmn

private lemma pinnedStep_iterate_sub_le [Nonempty E] [DecidableEq E]
    (G : RiskSensitiveGame E A B) (i_star : E) {rho : ℝ} (hrho : maxCost G - rho ≤ costSpan G)
    {u v : E → ℝ} (hu : u i_star = 1) (hv : v i_star = 1) :
    ∀ (k : ℕ) {i : E}, i ≠ i_star →
      ((pinnedStep G i_star rho)^[k] u) i ≤
        ((pinnedStep G i_star rho)^[k] v) i +
          ‖u - v‖ * Real.exp (G.theta * (k : ℝ) * costSpan G) * avoidanceProb G i_star k i
  | 0, i, _ => by
      simp only [Function.iterate_zero, id_eq, Nat.cast_zero, mul_zero, zero_mul, Real.exp_zero,
        mul_one, avoidanceProb_zero]
      have hle : u i - v i ≤ ‖u - v‖ := by
        simpa [Pi.sub_apply] using apply_le_norm (u - v) i
      linarith
  | k + 1, i, hi => by
      let uk := (pinnedStep G i_star rho)^[k] u
      let vk := (pinnedStep G i_star rho)^[k] v
      have huk_self : uk i_star = 1 := by
        cases k with
        | zero => exact hu
        | succ m =>
            dsimp only [uk]
            rw [Function.iterate_succ_apply']
            exact pinnedStep_self G i_star rho _
      have hvk_self : vk i_star = 1 := by
        cases k with
        | zero => exact hv
        | succ m =>
            dsimp only [vk]
            rw [Function.iterate_succ_apply']
            exact pinnedStep_self G i_star rho _
      let C : ℝ := ‖u - v‖ * Real.exp (G.theta * (k : ℝ) * costSpan G)
      have hC_nonneg : 0 ≤ C := mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
      have hkern : ∀ a ∈ G.admA i, ∀ b ∈ G.admB i,
          shapleyStageKernel G uk i a b ≤
            shapleyStageKernel G vk i a b +
              Real.exp (G.theta * maxCost G) * C * avoidanceProb G i_star (k + 1) i := by
        intro a ha b hb
        have hsum_j :
            ∑ j : E, uk j * G.transProb i a b j ≤
              (∑ j : E, vk j * G.transProb i a b j) + C * avoidanceProb G i_star (k + 1) i := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i_star),
            ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i_star),
            huk_self, hvk_self]
          have herase_eq :
              Finset.univ.erase i_star = Finset.univ.filter (fun j : E ↦ j ≠ i_star) := by
            ext j; simp [ne_comm]
          have herase_le :
              ∑ j ∈ Finset.univ.erase i_star, uk j * G.transProb i a b j ≤
                (∑ j ∈ Finset.univ.erase i_star, vk j * G.transProb i a b j) +
                  C * avoidanceProb G i_star (k + 1) i := by
            calc ∑ j ∈ Finset.univ.erase i_star, uk j * G.transProb i a b j
                ≤ ∑ j ∈ Finset.univ.erase i_star,
                    (vk j + C * avoidanceProb G i_star k j) * G.transProb i a b j := by
                  refine Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right ?_
                    (G.transProb_nonneg i a ha b hb j)
                  exact pinnedStep_iterate_sub_le G i_star hrho hu hv k
                    (Finset.ne_of_mem_erase hj)
              _ = (∑ j ∈ Finset.univ.erase i_star, vk j * G.transProb i a b j) +
                    C * ∑ j ∈ Finset.univ.erase i_star,
                      G.transProb i a b j * avoidanceProb G i_star k j := by
                  simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
                  congr 1
                  exact Finset.sum_congr rfl fun j _ ↦ by ring
              _ ≤ (∑ j ∈ Finset.univ.erase i_star, vk j * G.transProb i a b j) +
                    C * avoidanceProb G i_star (k + 1) i := by
                  refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ hC_nonneg) _
                  rw [herase_eq, avoidanceProb_succ]
                  exact Finset.le_sup' (fun ab : A × B ↦
                    ∑ j ∈ Finset.univ.filter (· ≠ i_star),
                      G.transProb i ab.1 ab.2 j * avoidanceProb G i_star k j)
                    (Finset.mem_product.mpr (⟨ha, hb⟩ : (a, b).1 ∈ G.admA i ∧ (a, b).2 ∈ G.admB i))
          linarith
        rw [shapleyStageKernel_apply, shapleyStageKernel_apply]
        have hexp_cost : Real.exp (G.theta * G.cost i a b) ≤ Real.exp (G.theta * maxCost G) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (cost_le_maxCost G ha hb) G.theta_pos.le)
        calc Real.exp (G.theta * G.cost i a b) * ∑ j : E, uk j * G.transProb i a b j
            ≤ Real.exp (G.theta * G.cost i a b) *
                ((∑ j : E, vk j * G.transProb i a b j) + C * avoidanceProb G i_star (k + 1) i) :=
              mul_le_mul_of_nonneg_left hsum_j (Real.exp_pos _).le
          _ = Real.exp (G.theta * G.cost i a b) * (∑ j : E, vk j * G.transProb i a b j) +
                Real.exp (G.theta * G.cost i a b) * (C * avoidanceProb G i_star (k + 1) i) := by
              ring
          _ ≤ Real.exp (G.theta * G.cost i a b) * (∑ j : E, vk j * G.transProb i a b j) +
                Real.exp (G.theta * maxCost G) * C * avoidanceProb G i_star (k + 1) i := by
              refine add_le_add_right ?_ _
              rw [← mul_assoc]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hexp_cost hC_nonneg)
                (avoidanceProb_nonneg G i_star (k + 1) i)
      let D : ℝ := Real.exp (G.theta * maxCost G) * C * avoidanceProb G i_star (k + 1) i
      have hstage : ∀ {μ : A → ℝ} {ν : B → ℝ},
          μ ∈ probDistSet (G.admA i) → ν ∈ probDistSet (G.admB i) →
          shapleyStageOp G μ ν uk i ≤ shapleyStageOp G μ ν vk i + D := by
        intro μ ν hμ hν
        rw [shapleyStageOp_apply, shapleyStageOp_apply]
        calc ∑ a ∈ G.admA i, ∑ b ∈ G.admB i, shapleyStageKernel G uk i a b * μ a * ν b
            ≤ ∑ a ∈ G.admA i, ∑ b ∈ G.admB i,
                (shapleyStageKernel G vk i a b + D) * μ a * ν b :=
              Finset.sum_le_sum fun a ha ↦ Finset.sum_le_sum fun b hb ↦
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hkern a ha b hb)
                  (hμ.nonneg a)) (hν.nonneg b)
          _ = (∑ a ∈ G.admA i, ∑ b ∈ G.admB i, shapleyStageKernel G vk i a b * μ a * ν b) +
                D * (∑ a ∈ G.admA i, μ a) * (∑ b ∈ G.admB i, ν b) := by
              simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
              congr 1
              rw [Finset.sum_comm]
          _ = (∑ a ∈ G.admA i, ∑ b ∈ G.admB i, shapleyStageKernel G vk i a b * μ a * ν b) + D := by
              rw [hμ.sum_mem_eq_one, hν.sum_mem_eq_one, mul_one, mul_one]
      have hsup_stage : ∀ {μ : A → ℝ}, μ ∈ probDistSet (G.admA i) →
          sSup ((fun ν ↦ shapleyStageOp G μ ν uk i) '' probDistSet (G.admB i)) ≤
            sSup ((fun ν ↦ shapleyStageOp G μ ν vk i) '' probDistSet (G.admB i)) + D := by
        intro μ hμ
        refine csSup_le ((probDistSet_nonempty (G.admB_nonempty i)).image _) ?_
        rintro _ ⟨ν, hν, rfl⟩
        exact (hstage hμ hν).trans (add_le_add_left
          (le_csSup (bddAbove_shapleyStageOp_of_probDist G vk i hμ) ⟨ν, hν, rfl⟩) D)
      have hop_le : shapleyOp G uk i ≤ shapleyOp G vk i + D := by
        rw [shapleyOp_apply, shapleyOp_apply]
        have hneA := (probDistSet_nonempty (G.admA_nonempty i)).image
          (fun μ ↦ sSup ((fun ν ↦ shapleyStageOp G μ ν vk i) '' probDistSet (G.admB i)))
        refine sub_le_iff_le_add.mp (le_csInf hneA ?_)
        rintro _ ⟨μ, hμ, rfl⟩
        exact sub_le_iff_le_add.mpr
          ((csInf_le ⟨-(∑ a ∈ G.admA i, ∑ b ∈ G.admB i, |shapleyStageKernel G uk i a b|), by
            rintro _ ⟨μ', hμ', rfl⟩
            obtain ⟨ν₀, hν₀⟩ := probDistSet_nonempty (G.admB_nonempty i)
            refine le_trans ?_
              (le_csSup (bddAbove_shapleyStageOp_of_probDist G uk i hμ') ⟨ν₀, hν₀, rfl⟩)
            dsimp only
            rw [shapleyStageOp_apply]
            refine neg_le_of_abs_le ?_
            refine (Finset.abs_sum_le_sum_abs
                (fun a ↦ ∑ b ∈ G.admB i, shapleyStageKernel G uk i a b * μ' a * ν₀ b)
                (G.admA i)).trans (Finset.sum_le_sum fun a _ ↦ ?_)
            refine (Finset.abs_sum_le_sum_abs
                (fun b ↦ shapleyStageKernel G uk i a b * μ' a * ν₀ b) (G.admB i)).trans
              (Finset.sum_le_sum fun b _ ↦ ?_)
            rw [abs_mul, abs_mul, abs_of_nonneg (hμ'.nonneg a), abs_of_nonneg (hν₀.nonneg b)]
            exact (mul_le_of_le_one_right
                (mul_nonneg (abs_nonneg _) (hμ'.nonneg a)) (hν₀.le_one b)).trans
              (mul_le_of_le_one_right (abs_nonneg _) (hμ'.le_one a))⟩
            ((Set.mem_image _ _ _).mpr ⟨μ, hμ, rfl⟩)).trans (hsup_stage hμ))
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        pinnedStep_of_ne G i_star rho uk hi, pinnedStep_of_ne G i_star rho vk hi]
      have hexp_span :
          Real.exp (-G.theta * rho) * Real.exp (G.theta * maxCost G) ≤
            Real.exp (G.theta * costSpan G) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have h1 : -G.theta * rho + G.theta * maxCost G = G.theta * (maxCost G - rho) := by ring
        rw [h1]
        exact mul_le_mul_of_nonneg_left hrho G.theta_pos.le
      calc Real.exp (-G.theta * rho) * shapleyOp G uk i
          ≤ Real.exp (-G.theta * rho) * (shapleyOp G vk i + D) :=
            mul_le_mul_of_nonneg_left hop_le (Real.exp_pos _).le
        _ = Real.exp (-G.theta * rho) * shapleyOp G vk i +
              (Real.exp (-G.theta * rho) * Real.exp (G.theta * maxCost G)) * C *
                avoidanceProb G i_star (k + 1) i := by dsimp [D]; ring
        _ ≤ Real.exp (-G.theta * rho) * shapleyOp G vk i +
              Real.exp (G.theta * costSpan G) * C * avoidanceProb G i_star (k + 1) i := by
            refine add_le_add_right ?_ _
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hexp_span hC_nonneg)
              (avoidanceProb_nonneg G i_star (k + 1) i)
        _ = Real.exp (-G.theta * rho) * shapleyOp G vk i +
              ‖u - v‖ * Real.exp (G.theta * ((k + 1 : ℕ) : ℝ) * costSpan G) *
                avoidanceProb G i_star (k + 1) i := by
            congr 1
            dsimp [C]
            have hexp_k1 :
                Real.exp (G.theta * costSpan G) * Real.exp (G.theta * (k : ℝ) * costSpan G) =
                  Real.exp (G.theta * ((k + 1 : ℕ) : ℝ) * costSpan G) := by
              rw [← Real.exp_add]; push_cast; congr 1; ring
            calc Real.exp (G.theta * costSpan G) *
                  (‖u - v‖ * Real.exp (G.theta * (k : ℝ) * costSpan G)) *
                  avoidanceProb G i_star (k + 1) i
                = ‖u - v‖ *
                    (Real.exp (G.theta * costSpan G) * Real.exp (G.theta * (k : ℝ) * costSpan G)) *
                    avoidanceProb G i_star (k + 1) i := by ring
              _ = ‖u - v‖ * Real.exp (G.theta * ((k + 1 : ℕ) : ℝ) * costSpan G) *
                    avoidanceProb G i_star (k + 1) i := by rw [hexp_k1]

private lemma norm_pinnedIter_le_exp [Nonempty E] [DecidableEq E]
    (G : RiskSensitiveGame E A B) (i_star : E) {rho : ℝ} (hrho : maxCost G - rho ≤ costSpan G)
    (n : ℕ) :
    ‖pinnedIter G i_star rho n‖ ≤ Real.exp ((n : ℝ) * G.theta * costSpan G) := by
  have hspan_nonneg : 0 ≤ costSpan G := costSpan_nonneg G
  induction n with
  | zero =>
      rw [norm_eq_sup'_abs, Nat.cast_zero, zero_mul, zero_mul, Real.exp_zero]
      refine Finset.sup'_le _ _ fun i _ ↦ ?_
      rw [pinnedIter_zero]
      split_ifs <;> norm_num
  | succ n ih =>
      rw [norm_eq_sup'_abs]
      refine Finset.sup'_le _ _ fun i _ ↦ ?_
      by_cases hi : i = i_star
      · subst hi
        rw [pinnedIter_self, abs_one]
        exact Real.one_le_exp
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) G.theta_pos.le) hspan_nonneg)
      · have hnonneg := pinnedIter_mem_nonnegFuncs G i_star rho (n + 1) i
        rw [abs_of_nonneg hnonneg, pinnedIter_succ_of_ne G i_star rho n hi]
        have hu_le :
            ∀ j : E, pinnedIter G i_star rho n j ≤ (‖pinnedIter G i_star rho n‖ • oneVec E) j :=
          fun j ↦ le_norm_mul_oneVec (pinnedIter_mem_nonnegFuncs G i_star rho n) j
        have hop_le : shapleyOp G (pinnedIter G i_star rho n) i ≤
            ‖pinnedIter G i_star rho n‖ * Real.exp (G.theta * maxCost G) := by
          calc shapleyOp G (pinnedIter G i_star rho n) i
              ≤ shapleyOp G (‖pinnedIter G i_star rho n‖ • oneVec E) i :=
                shapleyOp_mono G hu_le i
            _ = ‖pinnedIter G i_star rho n‖ * shapleyOp G (oneVec E) i := by
                rw [shapleyOp_smul G (norm_nonneg _) (oneVec E), Pi.smul_apply, smul_eq_mul]
            _ ≤ ‖pinnedIter G i_star rho n‖ * Real.exp (G.theta * maxCost G) := by
                refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
                rw [shapleyOp_apply]
                classical
                obtain ⟨a₀, ha₀⟩ := G.admA_nonempty i
                obtain ⟨ν₀, hν₀⟩ := probDistSet_nonempty (G.admB_nonempty i)
                obtain ⟨lb, hlb⟩ := bddBelow_shapleyStageOp_of_probDist G (oneVec E) i hν₀
                have hsup_le :
                    sSup ((fun ν ↦ shapleyStageOp G (diracDist a₀) ν (oneVec E) i) ''
                      probDistSet (G.admB i)) ≤ Real.exp (G.theta * maxCost G) := by
                  refine csSup_le ((probDistSet_nonempty (G.admB_nonempty i)).image
                    (fun ν ↦ shapleyStageOp G (diracDist a₀) ν (oneVec E) i)) ?_
                  rintro _ ⟨ν, hν, rfl⟩
                  dsimp only
                  rw [shapleyStageOp_diracDist_left G ν (oneVec E) i ha₀]
                  calc ∑ b ∈ G.admB i, shapleyStageKernel G (oneVec E) i a₀ b * ν b
                      ≤ ∑ b ∈ G.admB i, Real.exp (G.theta * maxCost G) * ν b := by
                        refine Finset.sum_le_sum fun b hb ↦ mul_le_mul_of_nonneg_right ?_
                          (hν.nonneg b)
                        rw [shapleyStageKernel_apply]
                        simp only [oneVec_apply, one_mul, G.transProb_sum_eq_one i a₀ ha₀ b hb,
                          mul_one]
                        exact Real.exp_le_exp.mpr
                          (mul_le_mul_of_nonneg_left (cost_le_maxCost G ha₀ hb) G.theta_pos.le)
                    _ = Real.exp (G.theta * maxCost G) := by
                        rw [← Finset.mul_sum, hν.sum_mem_eq_one, mul_one]
                refine (csInf_le ⟨lb, ?_⟩
                  ((Set.mem_image _ _ _).mpr
                    ⟨diracDist a₀, isProbDistOn_diracDist ha₀, rfl⟩)).trans hsup_le
                rintro _ ⟨μ, hμ, rfl⟩
                exact le_trans (hlb ⟨μ, hμ, rfl⟩)
                  (le_csSup (bddAbove_shapleyStageOp_of_probDist G (oneVec E) i hμ)
                    ⟨ν₀, hν₀, rfl⟩)
        have hexp_span :
            Real.exp (-G.theta * rho) * Real.exp (G.theta * maxCost G) ≤
              Real.exp (G.theta * costSpan G) := by
          rw [← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have h1 : -G.theta * rho + G.theta * maxCost G = G.theta * (maxCost G - rho) := by ring
          rw [h1]
          exact mul_le_mul_of_nonneg_left hrho G.theta_pos.le
        calc Real.exp (-G.theta * rho) * shapleyOp G (pinnedIter G i_star rho n) i
            ≤ Real.exp (-G.theta * rho) *
                (‖pinnedIter G i_star rho n‖ * Real.exp (G.theta * maxCost G)) :=
              mul_le_mul_of_nonneg_left hop_le (Real.exp_pos _).le
          _ = (Real.exp (-G.theta * rho) * Real.exp (G.theta * maxCost G)) *
                ‖pinnedIter G i_star rho n‖ := by ring
          _ ≤ Real.exp (G.theta * costSpan G) * Real.exp ((n : ℝ) * G.theta * costSpan G) :=
              mul_le_mul hexp_span ih (norm_nonneg _) (Real.exp_pos _).le
          _ = Real.exp (((n + 1 : ℕ) : ℝ) * G.theta * costSpan G) := by
              rw [← Real.exp_add]; push_cast; congr 1; ring

private lemma norm_pinnedIter_block_sub_le [Nonempty E] [DecidableEq E]
    (G : RiskSensitiveGame E A B) (i_star : E) {rho : ℝ} (hrho : maxCost G - rho ≤ costSpan G)
    (m n : ℕ) :
    ‖pinnedIter G i_star rho (m + Fintype.card E) -
        pinnedIter G i_star rho (n + Fintype.card E)‖ ≤
      (Real.exp (G.theta * (Fintype.card E : ℝ) * costSpan G) *
          (1 - anchorReturnRate G i_star)) *
        ‖pinnedIter G i_star rho m - pinnedIter G i_star rho n‖ := by
  let β : ℝ :=
    Real.exp (G.theta * (Fintype.card E : ℝ) * costSpan G) * (1 - anchorReturnRate G i_star)
  have hβ_nonneg : 0 ≤ β :=
    mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (anchorReturnRate_le_one G i_star))
  rw [norm_eq_sup'_abs]
  refine Finset.sup'_le _ _ fun i _ ↦ ?_
  rw [Pi.sub_apply]
  by_cases hi : i = i_star
  · subst hi
    simp only [pinnedIter_self, sub_self, abs_zero]
    exact mul_nonneg hβ_nonneg (norm_nonneg _)
  · rw [abs_sub_le_iff]
    refine ⟨?_, ?_⟩
    · have h1 := pinnedStep_iterate_sub_le G i_star hrho (pinnedIter_self G i_star rho m)
        (pinnedIter_self G i_star rho n) (Fintype.card E) hi
      rw [pinnedStep_iterate_pinnedIter, pinnedStep_iterate_pinnedIter] at h1
      have h2 :
          ‖pinnedIter G i_star rho m - pinnedIter G i_star rho n‖ *
              Real.exp (G.theta * (Fintype.card E : ℝ) * costSpan G) *
              avoidanceProb G i_star (Fintype.card E) i ≤
            β * ‖pinnedIter G i_star rho m - pinnedIter G i_star rho n‖ := by
        calc ‖pinnedIter G i_star rho m - pinnedIter G i_star rho n‖ *
                Real.exp (G.theta * (Fintype.card E : ℝ) * costSpan G) *
                avoidanceProb G i_star (Fintype.card E) i
            ≤ ‖pinnedIter G i_star rho m - pinnedIter G i_star rho n‖ *
                Real.exp (G.theta * (Fintype.card E : ℝ) * costSpan G) *
                (1 - anchorReturnRate G i_star) :=
              mul_le_mul_of_nonneg_left
                (avoidanceProb_card_le_one_sub_anchorReturnRate G i_star i)
                (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
          _ = β * ‖pinnedIter G i_star rho m - pinnedIter G i_star rho n‖ := by dsimp [β]; ring
      linarith
    · have h1 := pinnedStep_iterate_sub_le G i_star hrho (pinnedIter_self G i_star rho n)
        (pinnedIter_self G i_star rho m) (Fintype.card E) hi
      rw [pinnedStep_iterate_pinnedIter, pinnedStep_iterate_pinnedIter, norm_sub_rev] at h1
      have h2 :
          ‖pinnedIter G i_star rho m - pinnedIter G i_star rho n‖ *
              Real.exp (G.theta * (Fintype.card E : ℝ) * costSpan G) *
              avoidanceProb G i_star (Fintype.card E) i ≤
            β * ‖pinnedIter G i_star rho m - pinnedIter G i_star rho n‖ := by
        calc ‖pinnedIter G i_star rho m - pinnedIter G i_star rho n‖ *
                Real.exp (G.theta * (Fintype.card E : ℝ) * costSpan G) *
                avoidanceProb G i_star (Fintype.card E) i
            ≤ ‖pinnedIter G i_star rho m - pinnedIter G i_star rho n‖ *
                Real.exp (G.theta * (Fintype.card E : ℝ) * costSpan G) *
                (1 - anchorReturnRate G i_star) :=
              mul_le_mul_of_nonneg_left
                (avoidanceProb_card_le_one_sub_anchorReturnRate G i_star i)
                (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
          _ = β * ‖pinnedIter G i_star rho m - pinnedIter G i_star rho n‖ := by dsimp [β]; ring
      linarith

private lemma normalized_eigenvec_le_pinnedIter_add [Nonempty E] [DecidableEq E]
    (G : RiskSensitiveGame E A B) (hspan : 0 < costSpan G) (i_star : E)
    {eta ε : ℝ} (heta_pos : 0 < eta) (heta_le : eta ≤ anchorReturnRate G i_star) (hε : 0 < ε)
    (htheta : eta < 1 → G.theta < saddleThreshold G eta)
    {h_norm : E → ℝ} (hself : h_norm i_star = 1)
    (hfix : ∀ k : ℕ,
      (pinnedStep G i_star (G.theta⁻¹ * Real.log (perronRoot G)))^[k] h_norm = h_norm)
    (hrho_span : maxCost G - (G.theta⁻¹ * Real.log (perronRoot G)) ≤ costSpan G)
    (i : E) :
    let rho_star := G.theta⁻¹ * Real.log (perronRoot G)
    let N_eps := saddleTotalSteps G eta ε
    h_norm i ≤
      pinnedIter G i_star rho_star N_eps i +
        eta * Real.exp (-G.theta * (Fintype.card E : ℝ) * costSpan G) *
          (Real.exp (G.theta * ε / 2) - 1) := by
  let rho_star := G.theta⁻¹ * Real.log (perronRoot G)
  let cardE := Fintype.card E
  let k_eps := saddleBlockSteps G eta ε
  let N_eps := saddleTotalSteps G eta ε
  let β_i : ℝ :=
    Real.exp (G.theta * (cardE : ℝ) * costSpan G) * (1 - anchorReturnRate G i_star)
  let β_η : ℝ := Real.exp (G.theta * (cardE : ℝ) * costSpan G) * (1 - eta)
  have hβi_nonneg : 0 ≤ β_i :=
    mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (anchorReturnRate_le_one G i_star))
  have hβi_le_βη : β_i ≤ β_η :=
    mul_le_mul_of_nonneg_left (sub_le_sub_left heta_le 1) (Real.exp_pos _).le
  have hβη_lt_one : β_η < 1 :=
    exp_mul_one_sub_lt_one_of_lt_saddleThreshold hspan heta_pos
      (heta_le.trans (anchorReturnRate_le_one G i_star)) htheta
  have hβi_lt_one : β_i < 1 := hβi_le_βη.trans_lt hβη_lt_one
  have hiter_block : ∀ r : ℕ,
      ‖pinnedIter G i_star rho_star (r * cardE + cardE) -
          pinnedIter G i_star rho_star (r * cardE)‖ ≤
        β_i ^ r * ‖pinnedIter G i_star rho_star cardE - pinnedIter G i_star rho_star 0‖ := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
        have hstep_idx : (r + 1) * cardE = r * cardE + cardE := by ring
        rw [hstep_idx]
        calc ‖pinnedIter G i_star rho_star (r * cardE + cardE + cardE) -
                pinnedIter G i_star rho_star (r * cardE + cardE)‖
            ≤ β_i * ‖pinnedIter G i_star rho_star (r * cardE + cardE) -
                pinnedIter G i_star rho_star (r * cardE)‖ :=
              norm_pinnedIter_block_sub_le G i_star hrho_span (r * cardE + cardE) (r * cardE)
          _ ≤ β_i * (β_i ^ r *
                ‖pinnedIter G i_star rho_star cardE - pinnedIter G i_star rho_star 0‖) :=
              mul_le_mul_of_nonneg_left ih hβi_nonneg
          _ = β_i ^ (r + 1) *
                ‖pinnedIter G i_star rho_star cardE - pinnedIter G i_star rho_star 0‖ := by
              rw [pow_succ']; ring
  have hdiff0_le :
      ‖pinnedIter G i_star rho_star cardE - pinnedIter G i_star rho_star 0‖ ≤
        Real.exp ((cardE : ℝ) * G.theta * costSpan G) := by
    have hnorm_diff :
        ‖pinnedIter G i_star rho_star cardE - pinnedIter G i_star rho_star 0‖ ≤
          ‖pinnedIter G i_star rho_star cardE‖ := by
      rw [norm_eq_sup'_abs]
      refine Finset.sup'_le _ _ fun j _ ↦ ?_
      rw [Pi.sub_apply]
      have hge0 : 0 ≤ pinnedIter G i_star rho_star cardE j - pinnedIter G i_star rho_star 0 j :=
        sub_nonneg.mpr (pinnedIter_mono G i_star rho_star (Nat.zero_le cardE) j)
      rw [abs_of_nonneg hge0]
      have h0_nonneg := pinnedIter_mem_nonnegFuncs G i_star rho_star 0 j
      linarith [apply_le_norm (pinnedIter G i_star rho_star cardE) j]
    exact hnorm_diff.trans (norm_pinnedIter_le_exp G i_star hrho_span cardE)
  have hstep_Neps :
      ‖pinnedIter G i_star rho_star (N_eps + cardE) - pinnedIter G i_star rho_star N_eps‖ ≤
        eta * Real.exp (-G.theta * (cardE : ℝ) * costSpan G) * (1 - β_i) *
          (Real.exp (G.theta * ε / 2) - 1) := by
    have hN_eq : N_eps = k_eps * cardE := rfl
    rw [hN_eq]
    have h1 := (hiter_block k_eps).trans
      (mul_le_mul_of_nonneg_left hdiff0_le (pow_nonneg hβi_nonneg k_eps))
    have hpow_le : β_i ^ k_eps ≤ β_η ^ k_eps := pow_le_pow_left₀ hβi_nonneg hβi_le_βη k_eps
    have hexp_comm :
        (cardE : ℝ) * G.theta * costSpan G = G.theta * (cardE : ℝ) * costSpan G := by ring
    rw [hexp_comm] at h1
    have h2 :
        β_i ^ k_eps * Real.exp (G.theta * (cardE : ℝ) * costSpan G) ≤
          β_η ^ k_eps * Real.exp (G.theta * (cardE : ℝ) * costSpan G) :=
      mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le
    have h3 := h1.trans (h2.trans (saddleBlockSteps_contract_bound hspan heta_pos
      (heta_le.trans (anchorReturnRate_le_one G i_star)) hε htheta))
    have h1m_le : 1 - β_η ≤ 1 - β_i := sub_le_sub_left hβi_le_βη 1
    have hβη_comm :
        1 - (1 - eta) * Real.exp (G.theta * (cardE : ℝ) * costSpan G) = 1 - β_η := by
      dsimp [β_η]; ring
    have hexp_half_nonneg : 0 ≤ Real.exp (G.theta * ε / 2) - 1 :=
      sub_nonneg.mpr (Real.one_le_exp (div_nonneg (mul_nonneg G.theta_pos.le hε.le) zero_lt_two.le))
    refine h3.trans (mul_le_mul_of_nonneg_right ?_ hexp_half_nonneg)
    rw [hβη_comm]
    exact mul_le_mul_of_nonneg_left h1m_le (mul_nonneg heta_pos.le (Real.exp_pos _).le)
  have hcontract_h :
      ‖h_norm - pinnedIter G i_star rho_star (N_eps + cardE)‖ ≤
        β_i * ‖h_norm - pinnedIter G i_star rho_star N_eps‖ := by
    rw [norm_eq_sup'_abs]
    refine Finset.sup'_le _ _ fun j _ ↦ ?_
    rw [Pi.sub_apply]
    by_cases hj : j = i_star
    · subst hj
      rw [hself, pinnedIter_self, sub_self, abs_zero]
      exact mul_nonneg hβi_nonneg (norm_nonneg _)
    · rw [abs_sub_le_iff]
      refine ⟨?_, ?_⟩
      · have h1 := pinnedStep_iterate_sub_le G i_star hrho_span hself
          (pinnedIter_self G i_star rho_star N_eps) cardE hj
        rw [hfix cardE, pinnedStep_iterate_pinnedIter] at h1
        have h2 :
            ‖h_norm - pinnedIter G i_star rho_star N_eps‖ *
                Real.exp (G.theta * (cardE : ℝ) * costSpan G) *
                avoidanceProb G i_star cardE j ≤
              β_i * ‖h_norm - pinnedIter G i_star rho_star N_eps‖ := by
          calc ‖h_norm - pinnedIter G i_star rho_star N_eps‖ *
                  Real.exp (G.theta * (cardE : ℝ) * costSpan G) *
                  avoidanceProb G i_star cardE j
              ≤ ‖h_norm - pinnedIter G i_star rho_star N_eps‖ *
                  Real.exp (G.theta * (cardE : ℝ) * costSpan G) *
                  (1 - anchorReturnRate G i_star) :=
                mul_le_mul_of_nonneg_left
                  (avoidanceProb_card_le_one_sub_anchorReturnRate G i_star j)
                  (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
            _ = β_i * ‖h_norm - pinnedIter G i_star rho_star N_eps‖ := by dsimp [β_i]; ring
        linarith
      · have h1 := pinnedStep_iterate_sub_le G i_star hrho_span
          (pinnedIter_self G i_star rho_star N_eps) hself cardE hj
        rw [hfix cardE, pinnedStep_iterate_pinnedIter, norm_sub_rev] at h1
        have h2 :
            ‖h_norm - pinnedIter G i_star rho_star N_eps‖ *
                Real.exp (G.theta * (cardE : ℝ) * costSpan G) *
                avoidanceProb G i_star cardE j ≤
              β_i * ‖h_norm - pinnedIter G i_star rho_star N_eps‖ := by
          calc ‖h_norm - pinnedIter G i_star rho_star N_eps‖ *
                  Real.exp (G.theta * (cardE : ℝ) * costSpan G) *
                  avoidanceProb G i_star cardE j
              ≤ ‖h_norm - pinnedIter G i_star rho_star N_eps‖ *
                  Real.exp (G.theta * (cardE : ℝ) * costSpan G) *
                  (1 - anchorReturnRate G i_star) :=
                mul_le_mul_of_nonneg_left
                  (avoidanceProb_card_le_one_sub_anchorReturnRate G i_star j)
                  (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
            _ = β_i * ‖h_norm - pinnedIter G i_star rho_star N_eps‖ := by dsimp [β_i]; ring
        linarith
  have htri :
      ‖h_norm - pinnedIter G i_star rho_star N_eps‖ ≤
        ‖h_norm - pinnedIter G i_star rho_star (N_eps + cardE)‖ +
          ‖pinnedIter G i_star rho_star (N_eps + cardE) - pinnedIter G i_star rho_star N_eps‖ := by
    simpa [sub_add_sub_cancel] using
      norm_add_le (h_norm - pinnedIter G i_star rho_star (N_eps + cardE))
        (pinnedIter G i_star rho_star (N_eps + cardE) - pinnedIter G i_star rho_star N_eps)
  have h1m_βi_pos : 0 < 1 - β_i := sub_pos.mpr hβi_lt_one
  have hnorm_bound :
      ‖h_norm - pinnedIter G i_star rho_star N_eps‖ ≤
        eta * Real.exp (-G.theta * (cardE : ℝ) * costSpan G) *
          (Real.exp (G.theta * ε / 2) - 1) := by
    have hmul_le :
        (1 - β_i) * ‖h_norm - pinnedIter G i_star rho_star N_eps‖ ≤
          (1 - β_i) *
            (eta * Real.exp (-G.theta * (cardE : ℝ) * costSpan G) *
              (Real.exp (G.theta * ε / 2) - 1)) := by
      linarith
    exact le_of_mul_le_mul_left hmul_le h1m_βi_pos
  have hi_diff :
      h_norm i - pinnedIter G i_star rho_star N_eps i ≤
        ‖h_norm - pinnedIter G i_star rho_star N_eps‖ := by
    simpa [Pi.sub_apply] using apply_le_norm (h_norm - pinnedIter G i_star rho_star N_eps) i
  linarith

/-! #### Step 3: Multiplicative half-accuracy bound
$h^* \le e^{\theta \varepsilon / 2} U_{N_\varepsilon}^*$ -/

private lemma exp_mul_one_sub_avoidanceProb_le_pinnedIter [Nonempty E] [DecidableEq E]
    (G : RiskSensitiveGame E A B) (i_star : E) {rho : ℝ} (hrho : rho - minCost G ≤ costSpan G) :
    ∀ (k : ℕ) {i : E}, i ≠ i_star →
      Real.exp (-(k : ℝ) * G.theta * costSpan G) * (1 - avoidanceProb G i_star k i) ≤
        pinnedIter G i_star rho k i
  | 0, i, hi => by
      simp [avoidanceProb_zero, hi]
  | k + 1, i, hi => by
      have hspan_nonneg : 0 ≤ costSpan G := costSpan_nonneg G
      have hexp_k_le_one : Real.exp (-(k : ℝ) * G.theta * costSpan G) ≤ 1 := by
        refine Real.exp_le_one_iff.mpr ?_
        have hnonneg : 0 ≤ (k : ℝ) * G.theta * costSpan G :=
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _) G.theta_pos.le) hspan_nonneg
        linarith
      have hkern : ∀ a ∈ G.admA i, ∀ b ∈ G.admB i,
          Real.exp (-((k + 1 : ℕ) : ℝ) * G.theta * costSpan G) *
              (1 - avoidanceProb G i_star (k + 1) i) ≤
            Real.exp (-G.theta * rho) *
              shapleyStageKernel G (pinnedIter G i_star rho k) i a b := by
        intro a ha b hb
        have herase_eq :
            Finset.univ.erase i_star = Finset.univ.filter (fun j : E ↦ j ≠ i_star) := by
          ext j; simp [ne_comm]
        have hsum_trans :
            G.transProb i a b i_star +
              ∑ j ∈ Finset.univ.erase i_star, G.transProb i a b j = 1 := by
          rw [Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i_star)]
          exact G.transProb_sum_eq_one i a ha b hb
        have hsum_j :
            Real.exp (-(k : ℝ) * G.theta * costSpan G) *
                (1 - avoidanceProb G i_star (k + 1) i) ≤
              ∑ j : E, pinnedIter G i_star rho k j * G.transProb i a b j := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i_star), pinnedIter_self,
            one_mul]
          have herase_ge :
              ∑ j ∈ Finset.univ.erase i_star,
                  Real.exp (-(k : ℝ) * G.theta * costSpan G) *
                    (1 - avoidanceProb G i_star k j) * G.transProb i a b j ≤
                ∑ j ∈ Finset.univ.erase i_star,
                  pinnedIter G i_star rho k j * G.transProb i a b j :=
            Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right
              (exp_mul_one_sub_avoidanceProb_le_pinnedIter G i_star hrho k
                (Finset.ne_of_mem_erase hj))
              (G.transProb_nonneg i a ha b hb j)
          have h1m_le :
              1 - avoidanceProb G i_star (k + 1) i ≤
                1 - ∑ j ∈ Finset.univ.erase i_star,
                  G.transProb i a b j * avoidanceProb G i_star k j := by
            refine sub_le_sub_left ?_ 1
            rw [herase_eq, avoidanceProb_succ]
            exact Finset.le_sup' (fun ab : A × B ↦
              ∑ j ∈ Finset.univ.filter (· ≠ i_star),
                G.transProb i ab.1 ab.2 j * avoidanceProb G i_star k j)
              (Finset.mem_product.mpr (⟨ha, hb⟩ : (a, b).1 ∈ G.admA i ∧ (a, b).2 ∈ G.admB i))
          calc Real.exp (-(k : ℝ) * G.theta * costSpan G) *
                  (1 - avoidanceProb G i_star (k + 1) i)
              ≤ Real.exp (-(k : ℝ) * G.theta * costSpan G) *
                  (1 - ∑ j ∈ Finset.univ.erase i_star,
                    G.transProb i a b j * avoidanceProb G i_star k j) :=
                mul_le_mul_of_nonneg_left h1m_le (Real.exp_pos _).le
            _ = Real.exp (-(k : ℝ) * G.theta * costSpan G) *
                  (G.transProb i a b i_star +
                    ∑ j ∈ Finset.univ.erase i_star, G.transProb i a b j -
                    ∑ j ∈ Finset.univ.erase i_star,
                      G.transProb i a b j * avoidanceProb G i_star k j) := by rw [hsum_trans]
            _ = Real.exp (-(k : ℝ) * G.theta * costSpan G) * G.transProb i a b i_star +
                  ∑ j ∈ Finset.univ.erase i_star,
                    Real.exp (-(k : ℝ) * G.theta * costSpan G) *
                      (1 - avoidanceProb G i_star k j) * G.transProb i a b j := by
                rw [mul_sub, mul_add, Finset.mul_sum, Finset.mul_sum, add_sub_assoc,
                  ← Finset.sum_sub_distrib]
                congr 1
                exact Finset.sum_congr rfl fun j _ ↦ by ring
            _ ≤ G.transProb i a b i_star +
                  ∑ j ∈ Finset.univ.erase i_star,
                    pinnedIter G i_star rho k j * G.transProb i a b j :=
                add_le_add
                  (mul_le_of_le_one_left (G.transProb_nonneg i a ha b hb i_star) hexp_k_le_one)
                  herase_ge
        have hexp_cost :
            Real.exp (-G.theta * costSpan G) ≤
              Real.exp (-G.theta * rho) * Real.exp (G.theta * G.cost i a b) := by
          rw [← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have h1 : G.theta * (rho - minCost G) ≤ G.theta * costSpan G :=
            mul_le_mul_of_nonneg_left hrho G.theta_pos.le
          have h2 : G.theta * minCost G ≤ G.theta * G.cost i a b :=
            mul_le_mul_of_nonneg_left (minCost_le_cost G ha hb) G.theta_pos.le
          linarith
        have h1m_nonneg : 0 ≤ 1 - avoidanceProb G i_star (k + 1) i :=
          sub_nonneg.mpr (avoidanceProb_le_one G i_star (k + 1) i)
        rw [shapleyStageKernel_apply]
        calc Real.exp (-((k + 1 : ℕ) : ℝ) * G.theta * costSpan G) *
                (1 - avoidanceProb G i_star (k + 1) i)
            = Real.exp (-G.theta * costSpan G) *
                (Real.exp (-(k : ℝ) * G.theta * costSpan G) *
                  (1 - avoidanceProb G i_star (k + 1) i)) := by
              rw [← mul_assoc, ← Real.exp_add]; push_cast; ring_nf
          _ ≤ (Real.exp (-G.theta * rho) * Real.exp (G.theta * G.cost i a b)) *
                (∑ j : E, pinnedIter G i_star rho k j * G.transProb i a b j) :=
              mul_le_mul hexp_cost hsum_j
                (mul_nonneg (Real.exp_pos _).le h1m_nonneg)
                (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
          _ = Real.exp (-G.theta * rho) *
                (Real.exp (G.theta * G.cost i a b) *
                  ∑ j : E, pinnedIter G i_star rho k j * G.transProb i a b j) := by ring
      let L : ℝ :=
        Real.exp (-((k + 1 : ℕ) : ℝ) * G.theta * costSpan G) *
          (1 - avoidanceProb G i_star (k + 1) i)
      have hstage : ∀ {μ : A → ℝ} {ν : B → ℝ},
          μ ∈ probDistSet (G.admA i) → ν ∈ probDistSet (G.admB i) →
          L ≤ Real.exp (-G.theta * rho) *
            shapleyStageOp G μ ν (pinnedIter G i_star rho k) i := by
        intro μ ν hμ hν
        rw [shapleyStageOp_apply, Finset.mul_sum]
        calc L = ∑ a ∈ G.admA i, ∑ b ∈ G.admB i, L * μ a * ν b := by
              have h1 : ∀ a ∈ G.admA i, ∑ b ∈ G.admB i, L * μ a * ν b = L * μ a := fun a _ ↦ by
                rw [← Finset.mul_sum, hν.sum_mem_eq_one, mul_one]
              rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, hμ.sum_mem_eq_one, mul_one]
          _ ≤ ∑ a ∈ G.admA i, ∑ b ∈ G.admB i,
                Real.exp (-G.theta * rho) *
                  shapleyStageKernel G (pinnedIter G i_star rho k) i a b * μ a * ν b :=
              Finset.sum_le_sum fun a ha ↦ Finset.sum_le_sum fun b hb ↦
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hkern a ha b hb)
                  (hμ.nonneg a)) (hν.nonneg b)
          _ = ∑ a ∈ G.admA i, Real.exp (-G.theta * rho) *
                ∑ b ∈ G.admB i,
                  shapleyStageKernel G (pinnedIter G i_star rho k) i a b * μ a * ν b :=
              Finset.sum_congr rfl fun a _ ↦ by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
      calc Real.exp (-((k + 1 : ℕ) : ℝ) * G.theta * costSpan G) *
              (1 - avoidanceProb G i_star (k + 1) i)
          ≤ Real.exp (-G.theta * rho) * shapleyOp G (pinnedIter G i_star rho k) i := by
            rw [shapleyOp_apply, ← div_le_iff₀' (Real.exp_pos (-G.theta * rho))]
            refine le_csInf ((probDistSet_nonempty (G.admA_nonempty i)).image _) ?_
            rintro _ ⟨μ, hμ, rfl⟩
            rw [div_le_iff₀' (Real.exp_pos (-G.theta * rho))]
            obtain ⟨ν₀, hν₀⟩ := probDistSet_nonempty (G.admB_nonempty i)
            exact (hstage hμ hν₀).trans
              (mul_le_mul_of_nonneg_left
                (le_csSup (bddAbove_shapleyStageOp_of_probDist G _ i hμ) ⟨ν₀, hν₀, rfl⟩)
                (Real.exp_pos _).le)
        _ = pinnedIter G i_star rho (k + 1) i :=
            (pinnedIter_succ_of_ne G i_star rho k hi).symm

private lemma normalized_eigenvec_le_exp_half_mul_pinnedIter [Nonempty E] [DecidableEq E]
    (G : RiskSensitiveGame E A B) (hspan : 0 < costSpan G) (i_star : E)
    {eta ε : ℝ} (heta_pos : 0 < eta) (heta_le : eta ≤ anchorReturnRate G i_star) (hε : 0 < ε)
    (htheta : eta < 1 → G.theta < saddleThreshold G eta)
    {h_norm : E → ℝ} (hself : h_norm i_star = 1)
    (hfix : ∀ k : ℕ,
      (pinnedStep G i_star (G.theta⁻¹ * Real.log (perronRoot G)))^[k] h_norm = h_norm)
    (hrho_max : maxCost G - (G.theta⁻¹ * Real.log (perronRoot G)) ≤ costSpan G)
    (hrho_min : (G.theta⁻¹ * Real.log (perronRoot G)) - minCost G ≤ costSpan G)
    (i : E) :
    let rho_star := G.theta⁻¹ * Real.log (perronRoot G)
    let N_eps := saddleTotalSteps G eta ε
    h_norm i ≤ Real.exp (G.theta * ε / 2) * pinnedIter G i_star rho_star N_eps i := by
  let rho_star := G.theta⁻¹ * Real.log (perronRoot G)
  let N_eps := saddleTotalSteps G eta ε
  by_cases hi : i = i_star
  · subst hi
    dsimp only
    rw [hself, pinnedIter_self, mul_one]
    exact Real.one_le_exp (div_nonneg (mul_nonneg G.theta_pos.le hε.le) zero_lt_two.le)
  · have h_add := normalized_eigenvec_le_pinnedIter_add G hspan i_star heta_pos heta_le hε htheta
      hself hfix hrho_max i
    have h_low :
        eta * Real.exp (-G.theta * (Fintype.card E : ℝ) * costSpan G) ≤
          pinnedIter G i_star rho_star N_eps i := by
      have h1 : eta ≤ 1 - avoidanceProb G i_star (Fintype.card E) i := by
        linarith [avoidanceProb_card_le_one_sub_anchorReturnRate G i_star i]
      have h2 := exp_mul_one_sub_avoidanceProb_le_pinnedIter G i_star hrho_min
        (Fintype.card E) hi
      have h3 := pinnedIter_mono G i_star rho_star (card_le_saddleTotalSteps G eta ε) i
      have hexp_comm :
          -(Fintype.card E : ℝ) * G.theta * costSpan G =
            -G.theta * (Fintype.card E : ℝ) * costSpan G := by ring
      rw [hexp_comm] at h2
      calc eta * Real.exp (-G.theta * (Fintype.card E : ℝ) * costSpan G)
          ≤ (1 - avoidanceProb G i_star (Fintype.card E) i) *
              Real.exp (-G.theta * (Fintype.card E : ℝ) * costSpan G) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = Real.exp (-G.theta * (Fintype.card E : ℝ) * costSpan G) *
              (1 - avoidanceProb G i_star (Fintype.card E) i) := mul_comm _ _
        _ ≤ pinnedIter G i_star rho_star (Fintype.card E) i := h2
        _ ≤ pinnedIter G i_star rho_star N_eps i := h3
    have hexp_half_nonneg : 0 ≤ Real.exp (G.theta * ε / 2) - 1 :=
      sub_nonneg.mpr (Real.one_le_exp (div_nonneg (mul_nonneg G.theta_pos.le hε.le) zero_lt_two.le))
    calc h_norm i
        ≤ pinnedIter G i_star rho_star N_eps i +
            eta * Real.exp (-G.theta * (Fintype.card E : ℝ) * costSpan G) *
              (Real.exp (G.theta * ε / 2) - 1) := h_add
      _ ≤ pinnedIter G i_star rho_star N_eps i +
            pinnedIter G i_star rho_star N_eps i * (Real.exp (G.theta * ε / 2) - 1) :=
          add_le_add_right (mul_le_mul_of_nonneg_right h_low hexp_half_nonneg) _
      _ = Real.exp (G.theta * ε / 2) * pinnedIter G i_star rho_star N_eps i := by ring

/-! #### Step 4: Comparison between $U_n^*$ and $U_n^\varepsilon$ -/

private lemma pinnedIter_rho_star_le_exp_mul_rho_eps [Nonempty E] [DecidableEq E]
    (G : RiskSensitiveGame E A B) (i_star : E) {eta ε : ℝ} (hε : 0 < ε)
    {rho_star rho_eps : ℝ}
    (hrho_diff : rho_eps - rho_star ≤ ε / (2 * (saddleTotalSteps G eta ε : ℝ)))
    (n : ℕ) (i : E) :
    let N_eps := saddleTotalSteps G eta ε
    pinnedIter G i_star rho_star n i ≤
      Real.exp ((n : ℝ) * G.theta * ε / (2 * (N_eps : ℝ))) * pinnedIter G i_star rho_eps n i := by
  let N_eps := saddleTotalSteps G eta ε
  have hN_pos : (0 : ℝ) < N_eps := Nat.cast_pos.mpr (one_le_saddleTotalSteps G eta ε)
  induction n generalizing i with
  | zero =>
      simp only [Nat.cast_zero, zero_mul, zero_div, Real.exp_zero, one_mul]
      exact le_rfl
  | succ n ih =>
      by_cases hi : i = i_star
      · subst hi
        dsimp only
        rw [pinnedIter_self, pinnedIter_self, mul_one]
        exact Real.one_le_exp
          (div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) G.theta_pos.le) hε.le)
            (mul_nonneg zero_lt_two.le hN_pos.le))
      · rw [pinnedIter_succ_of_ne G i_star rho_star n hi,
          pinnedIter_succ_of_ne G i_star rho_eps n hi]
        have hexp_n_nonneg : 0 ≤ Real.exp ((n : ℝ) * G.theta * ε / (2 * (N_eps : ℝ))) :=
          (Real.exp_pos _).le
        have hop_le :
            shapleyOp G (pinnedIter G i_star rho_star n) i ≤
              Real.exp ((n : ℝ) * G.theta * ε / (2 * (N_eps : ℝ))) *
                shapleyOp G (pinnedIter G i_star rho_eps n) i := by
          calc shapleyOp G (pinnedIter G i_star rho_star n) i
              ≤ shapleyOp G
                  (Real.exp ((n : ℝ) * G.theta * ε / (2 * (N_eps : ℝ))) •
                    pinnedIter G i_star rho_eps n) i :=
                shapleyOp_mono G ih i
            _ = Real.exp ((n : ℝ) * G.theta * ε / (2 * (N_eps : ℝ))) *
                  shapleyOp G (pinnedIter G i_star rho_eps n) i := by
                rw [shapleyOp_smul G hexp_n_nonneg, Pi.smul_apply, smul_eq_mul]
        have hexp_rho :
            Real.exp (-G.theta * rho_star) ≤
              Real.exp (-G.theta * rho_eps) *
                Real.exp (G.theta * ε / (2 * (N_eps : ℝ))) := by
          rw [← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have h1 : G.theta * (rho_eps - rho_star) ≤ G.theta * (ε / (2 * (N_eps : ℝ))) :=
            mul_le_mul_of_nonneg_left hrho_diff G.theta_pos.le
          linarith [show G.theta * (ε / (2 * (N_eps : ℝ))) =
            G.theta * ε / (2 * (N_eps : ℝ)) by ring]
        calc Real.exp (-G.theta * rho_star) * shapleyOp G (pinnedIter G i_star rho_star n) i
            ≤ (Real.exp (-G.theta * rho_eps) * Real.exp (G.theta * ε / (2 * (N_eps : ℝ)))) *
                (Real.exp ((n : ℝ) * G.theta * ε / (2 * (N_eps : ℝ))) *
                  shapleyOp G (pinnedIter G i_star rho_eps n) i) :=
              mul_le_mul hexp_rho hop_le
                (shapleyOp_mem_nonnegFuncs G (pinnedIter_mem_nonnegFuncs G i_star rho_star n) i)
                (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
          _ = (Real.exp (G.theta * ε / (2 * (N_eps : ℝ))) *
                  Real.exp ((n : ℝ) * G.theta * ε / (2 * (N_eps : ℝ)))) *
                (Real.exp (-G.theta * rho_eps) *
                  shapleyOp G (pinnedIter G i_star rho_eps n) i) := by ring
          _ = Real.exp (((n + 1 : ℕ) : ℝ) * G.theta * ε / (2 * (N_eps : ℝ))) *
                (Real.exp (-G.theta * rho_eps) *
                  shapleyOp G (pinnedIter G i_star rho_eps n) i) := by
              rw [← Real.exp_add]
              congr 2
              push_cast
              field_simp [hN_pos.ne']
              ring

end PinnedIterAnalysis

/-! ### Theorem 4.1, Corollary 4.1, and Algorithm 2 -/

section MainResultsAndAlgo2

variable {E A B : Type*} [Fintype E]

/-- General anchor-state approximation and $\varepsilon$-saddle point theorem for any anchor state
$i_* \in E$ and return-rate lower bound $0 < \eta \le \eta(i_*)$. -/
theorem pinnedIter_approx_and_saddle [Nonempty E] [DecidableEq E] [Finite A] [Finite B]
    [MeasurableSpace E] [MeasurableSingletonClass E]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace B] [MeasurableSingletonClass B]
    {G : RiskSensitiveGame E A B} (hirr : IsIrreducibleGame G) (hc : IsNonnegCost G)
    (hspan : 0 < costSpan G) (i_star : E) {eta : ℝ}
    (heta_pos : 0 < eta) (heta_le : eta ≤ anchorReturnRate G i_star)
    {ε : ℝ} (hε : 0 < ε)
    (htheta : eta < 1 → G.theta < saddleThreshold G eta)
    {rho_eps : ℝ}
    (hrho_low : G.theta⁻¹ * Real.log (perronRoot G) ≤ rho_eps)
    (hrho_high :
      rho_eps - G.theta⁻¹ * Real.log (perronRoot G) ≤
        ε / (2 * (saddleTotalSteps G eta ε : ℝ))) :
    let N_eps := saddleTotalSteps G eta ε
    (∃ h_norm ∈ posFuncs E,
      h_norm i_star = 1 ∧
      IsShapleySolution G (perronRoot G) h_norm ∧
      ∀ i : E,
        pinnedIter G i_star rho_eps N_eps i ≤ h_norm i ∧
          h_norm i ≤ Real.exp (G.theta * ε) * pinnedIter G i_star rho_eps N_eps i) ∧
    (∀ (w_eps v_eps : E → ℝ) (φ_eps : StationaryPolicy1 G) (ψ_eps : StationaryPolicy2 G),
      (∀ i : E, IsPrimalLPOptimal G (pinnedIter G i_star rho_eps N_eps) i (w_eps i)
        (φ_eps.kernel i)) →
      (∀ i : E, IsDualLPOptimal G (pinnedIter G i_star rho_eps N_eps) i (v_eps i)
        (ψ_eps.kernel i)) →
      IsEpsSaddlePoint G ε φ_eps.toPolicy1 ψ_eps.toPolicy2) := by
  let N_eps := saddleTotalSteps G eta ε
  obtain ⟨_, _, hrho_max, hrho_min⟩ := rho_star_bounds hirr hc
  obtain ⟨h_norm, hh_pos, hself, heig, hfix⟩ :=
    exists_normalized_shapley_eigenvec hirr hc i_star
  have hN_pos : (0 : ℝ) < N_eps := Nat.cast_pos.mpr (one_le_saddleTotalSteps G eta ε)
  have hbound : ∀ i : E,
      pinnedIter G i_star rho_eps N_eps i ≤ h_norm i ∧
        h_norm i ≤ Real.exp (G.theta * ε) * pinnedIter G i_star rho_eps N_eps i := by
    intro i
    refine ⟨pinnedIter_le_normalized_eigenvec hc i_star hh_pos heig hself hrho_low N_eps i, ?_⟩
    have h1 := normalized_eigenvec_le_exp_half_mul_pinnedIter G hspan i_star heta_pos heta_le hε
      htheta hself hfix hrho_max hrho_min i
    have h2 := pinnedIter_rho_star_le_exp_mul_rho_eps G i_star hε hrho_high N_eps i
    dsimp only at h2
    have hexp_N :
        Real.exp ((N_eps : ℝ) * G.theta * ε / (2 * (N_eps : ℝ))) =
          Real.exp (G.theta * ε / 2) := by
      congr 1; field_simp [hN_pos.ne']
    rw [hexp_N] at h2
    calc h_norm i
        ≤ Real.exp (G.theta * ε / 2) *
            pinnedIter G i_star (G.theta⁻¹ * Real.log (perronRoot G)) N_eps i := h1
      _ ≤ Real.exp (G.theta * ε / 2) *
            (Real.exp (G.theta * ε / 2) * pinnedIter G i_star rho_eps N_eps i) :=
          mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      _ = Real.exp (G.theta * ε) * pinnedIter G i_star rho_eps N_eps i := by
          rw [← mul_assoc, ← Real.exp_add]
          congr 2; ring
  refine ⟨⟨h_norm, hh_pos, hself, heig, hbound⟩, ?_⟩
  intro w_eps v_eps φ_eps ψ_eps hprimal hdual
  have hsel := isMinimaxSelector_of_lpOptimal G (pinnedIter G i_star rho_eps N_eps) hprimal hdual
  exact pro_var_sd hc hε.le hh_pos heig hbound hsel

/-- **Theorem 4.1**: under Assumption 3.1 (`IsIrreducibleGame G`), for any
anchor state $i_* \in E$, $\varepsilon > 0$, and $\theta \in (0, \frac{-\ln(1 - \gamma)}{|E| M_c})$
(or any $\theta > 0$ when $\gamma = 1$), the $N_\varepsilon$-th pinned Bellman iterate
$U_{N_\varepsilon}^\varepsilon$ satisfies $U_{N_\varepsilon}^\varepsilon \le h^* \le
e^{\theta\varepsilon} U_{N_\varepsilon}^\varepsilon$, and solving the Primal and Dual LPs for
$U_{N_\varepsilon}^\varepsilon$ at every state yields an $\varepsilon$-saddle point. -/
theorem thm_sd [Nonempty E] [DecidableEq E] [Finite A] [Finite B]
    [MeasurableSpace E] [MeasurableSingletonClass E]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace B] [MeasurableSingletonClass B]
    {G : RiskSensitiveGame E A B} (hirr : IsIrreducibleGame G) (hc : IsNonnegCost G)
    (hspan : 0 < costSpan G) (i_star : E) {ε : ℝ} (hε : 0 < ε)
    (htheta : irreducibilityCoeff G < 1 → G.theta < saddleThreshold G (irreducibilityCoeff G))
    {rho_eps : ℝ}
    (hrho_low : G.theta⁻¹ * Real.log (perronRoot G) ≤ rho_eps)
    (hrho_high :
      rho_eps - G.theta⁻¹ * Real.log (perronRoot G) ≤
        ε / (2 * (saddleTotalSteps G (irreducibilityCoeff G) ε : ℝ))) :
    let N_eps := saddleTotalSteps G (irreducibilityCoeff G) ε
    (∃ h_norm ∈ posFuncs E, h_norm i_star = 1 ∧ IsShapleySolution G (perronRoot G) h_norm ∧
      ∀ i, pinnedIter G i_star rho_eps N_eps i ≤ h_norm i ∧
        h_norm i ≤ Real.exp (G.theta * ε) * pinnedIter G i_star rho_eps N_eps i) ∧
    (∀ (w_eps v_eps : E → ℝ) (φ_eps : StationaryPolicy1 G) (ψ_eps : StationaryPolicy2 G),
      (∀ i, IsPrimalLPOptimal G (pinnedIter G i_star rho_eps N_eps) i (w_eps i) (φ_eps.kernel i)) →
      (∀ i, IsDualLPOptimal G (pinnedIter G i_star rho_eps N_eps) i (v_eps i) (ψ_eps.kernel i)) →
      IsEpsSaddlePoint G ε φ_eps.toPolicy1 ψ_eps.toPolicy2) :=
  pinnedIter_approx_and_saddle hirr hc hspan i_star
    ((isIrreducibleGame_iff_irreducibilityCoeff_pos G).mp hirr)
    (irreducibilityCoeff_le_anchorReturnRate G i_star)
    hε htheta hrho_low hrho_high

/-- **Corollary 4.1**: choosing the optimal anchor state
$i_* = \arg\min_{j \in E} \max_{i \in E} V_{|E|}^j(i)$ and replacing $\gamma$ by
$\eta = 1 - \max_{i \in E} V_{|E|}^{i_*}(i)$ enlarges the valid range of $\theta$ to
$(0, \frac{-\ln(1 - \eta)}{|E| M_c})$ while preserving the conclusions of Theorem 4.1. -/
theorem sd_cor [Nonempty E] [DecidableEq E] [Finite A] [Finite B]
    [MeasurableSpace E] [MeasurableSingletonClass E]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace B] [MeasurableSingletonClass B]
    {G : RiskSensitiveGame E A B} (hirr : IsIrreducibleGame G) (hc : IsNonnegCost G)
    (hspan : 0 < costSpan G) {ε : ℝ} (hε : 0 < ε)
    (htheta :
      bestAnchorReturnRate G < 1 → G.theta < saddleThreshold G (bestAnchorReturnRate G))
    {rho_eps : ℝ}
    (hrho_low : G.theta⁻¹ * Real.log (perronRoot G) ≤ rho_eps)
    (hrho_high :
      rho_eps - G.theta⁻¹ * Real.log (perronRoot G) ≤
        ε / (2 * (saddleTotalSteps G (bestAnchorReturnRate G) ε : ℝ))) :
    let i_star := bestAnchorState G
    let N_eps := saddleTotalSteps G (bestAnchorReturnRate G) ε
    (∃ h_norm ∈ posFuncs E, h_norm i_star = 1 ∧ IsShapleySolution G (perronRoot G) h_norm ∧
      ∀ i, pinnedIter G i_star rho_eps N_eps i ≤ h_norm i ∧
        h_norm i ≤ Real.exp (G.theta * ε) * pinnedIter G i_star rho_eps N_eps i) ∧
    (∀ (w_eps v_eps : E → ℝ) (φ_eps : StationaryPolicy1 G) (ψ_eps : StationaryPolicy2 G),
      (∀ i, IsPrimalLPOptimal G (pinnedIter G i_star rho_eps N_eps) i (w_eps i) (φ_eps.kernel i)) →
      (∀ i, IsDualLPOptimal G (pinnedIter G i_star rho_eps N_eps) i (v_eps i) (ψ_eps.kernel i)) →
      IsEpsSaddlePoint G ε φ_eps.toPolicy1 ψ_eps.toPolicy2) :=
  pinnedIter_approx_and_saddle hirr hc hspan (bestAnchorState G)
    (((isIrreducibleGame_iff_irreducibilityCoeff_pos G).mp hirr).trans_le
      (irreducibilityCoeff_le_bestAnchorReturnRate G))
    le_rfl hε htheta hrho_low hrho_high

/-- Stationary policy pair $(\varphi_\varepsilon, \psi_\varepsilon)$ computed by **Algorithm
2**: selects $i_* = \text{bestAnchorState } G$, runs Algorithm 1 at accuracy
$\frac{\varepsilon}{2 N_\varepsilon}$ to obtain $\rho_\varepsilon$, iterates the pinned Bellman
operator $N_\varepsilon$ times to form $U_{N_\varepsilon}^\varepsilon$, and solves the Primal and
Dual linear programs at every state. -/
@[expose] noncomputable def algo2SaddlePair [DecidableEq E] [Nonempty E]
    (G : RiskSensitiveGame E A B) (ε : ℝ) :
    StationaryPolicy1 G × StationaryPolicy2 G :=
  let i_star := bestAnchorState G
  let eta := bestAnchorReturnRate G
  let N_eps := saddleTotalSteps G eta ε
  let rho_eps := algo1Value G (ε / (2 * (N_eps : ℝ)))
  let h_N := pinnedIter G i_star rho_eps N_eps
  let hex := exists_isMinimaxSelector_and_lpOptimal G h_N
  (hex.choose, hex.choose_spec.choose)

lemma algo2SaddlePair_def [DecidableEq E] [Nonempty E]
    (G : RiskSensitiveGame E A B) (ε : ℝ) :
    algo2SaddlePair G ε =
      let i_star := bestAnchorState G
      let eta := bestAnchorReturnRate G
      let N_eps := saddleTotalSteps G eta ε
      let rho_eps := algo1Value G (ε / (2 * (N_eps : ℝ)))
      let h_N := pinnedIter G i_star rho_eps N_eps
      let hex := exists_isMinimaxSelector_and_lpOptimal G h_N
      (hex.choose, hex.choose_spec.choose) := rfl

/-- Finite-time $\varepsilon$-saddle point guarantee for **Algorithm 2**: under
Assumption 3.1, nonnegative costs, $M_c > 0$, and $\theta \in (0, \frac{-\ln(1-\eta)}{|E| M_c})$,
the stationary policy pair output by Algorithm 2 is an $\varepsilon$-saddle point. -/
theorem algo2SaddlePair_isEpsSaddlePoint [Nonempty E] [DecidableEq E] [Finite A] [Finite B]
    [MeasurableSpace E] [MeasurableSingletonClass E]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace B] [MeasurableSingletonClass B]
    {G : RiskSensitiveGame E A B} (hirr : IsIrreducibleGame G) (hc : IsNonnegCost G)
    (hspan : 0 < costSpan G) {ε : ℝ} (hε : 0 < ε)
    (htheta :
      bestAnchorReturnRate G < 1 → G.theta < saddleThreshold G (bestAnchorReturnRate G)) :
    IsEpsSaddlePoint G ε
      (algo2SaddlePair G ε).1.toPolicy1 (algo2SaddlePair G ε).2.toPolicy2 := by
  let i_star := bestAnchorState G
  let eta := bestAnchorReturnRate G
  let N_eps := saddleTotalSteps G eta ε
  have hN_pos : (0 : ℝ) < N_eps := Nat.cast_pos.mpr (one_le_saddleTotalSteps G eta ε)
  have heps_sub_pos : 0 < ε / (2 * (N_eps : ℝ)) := by positivity
  obtain ⟨_, hval_diff, _⟩ := algo1Value_spec hirr hc heps_sub_pos
  obtain ⟨_, hgv, _⟩ := pro_value_gameValue_and_saddle hirr hc
  obtain ⟨i₀⟩ := ‹Nonempty E›
  have hdiff0 := hval_diff i₀
  rw [hgv i₀] at hdiff0
  have hrho_low :
      G.theta⁻¹ * Real.log (perronRoot G) ≤ algo1Value G (ε / (2 * (N_eps : ℝ))) := by
    linarith [hdiff0.1]
  have hrho_high :
      algo1Value G (ε / (2 * (N_eps : ℝ))) - G.theta⁻¹ * Real.log (perronRoot G) ≤
        ε / (2 * (N_eps : ℝ)) := hdiff0.2
  obtain ⟨_, hsaddle_of_lp⟩ := sd_cor hirr hc hspan hε htheta hrho_low hrho_high
  let rho_eps := algo1Value G (ε / (2 * (N_eps : ℝ)))
  let h_N := pinnedIter G i_star rho_eps N_eps
  let hex := exists_isMinimaxSelector_and_lpOptimal G h_N
  have hlp := hex.choose_spec.choose_spec
  rw [algo2SaddlePair_def]
  exact hsaddle_of_lp (fun i ↦ shapleyOp G h_N i) (fun i ↦ shapleyOp G h_N i)
    hex.choose hex.choose_spec.choose hlp.2.1 hlp.2.2

/-- Degenerate constant-cost case ($M_c = 0$) of Algorithm 2: every stationary policy pair, in
particular `algo2SaddlePair G ε`, is an $\varepsilon$-saddle point for any $\varepsilon \ge 0$. -/
theorem algo2SaddlePair_isEpsSaddlePoint_of_costSpan_eq_zero
    [DecidableEq E] [Nonempty E] [Finite A] [Finite B]
    [MeasurableSpace E] [MeasurableSingletonClass E]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace B] [MeasurableSingletonClass B]
    {G : RiskSensitiveGame E A B} (hspan : costSpan G = 0) {ε : ℝ} (hε : 0 ≤ ε) :
    IsEpsSaddlePoint G ε
      (algo2SaddlePair G ε).1.toPolicy1 (algo2SaddlePair G ε).2.toPolicy2 := by
  have hsad := isSaddlePoint_of_costSpan_eq_zero hspan
    (algo2SaddlePair G ε).1.toPolicy1 (algo2SaddlePair G ε).2.toPolicy2
  rw [isSaddlePoint_iff] at hsad
  rw [isEpsSaddlePoint_iff]
  refine ⟨fun i σ ↦ (hsad.1 i σ).trans (le_add_of_nonneg_right hε),
    fun i π ↦ (sub_le_self _ hε).trans (hsad.2 i π)⟩

end MainResultsAndAlgo2

end Papers.arxiv_2505_04546
