module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiffany Y. Y. Lo, Gesine Reinert, Ruihua
   Zhang, "Isolated vertices in two duplication-divergence models with edge deletion",
   arXiv:2501.11077 (v1), https://arxiv.org/abs/2501.11077. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_11077.ModelARecursion

import Papers.arxiv_2501_11077.GammaAsymptotics

/-!
# Expected Degree-Moment Growth Bounds Across Parameter Regimes in Model A

Gamma integrating-factor recursion estimates, first- and second-moment growth bounds across all
`(κ, τ)` parameter regimes, and `O(m^{1 - δ})` isolated-vertex squared increment corollaries for
Model A (`arXiv:2501.11077v1`, under standard Lean axioms).

## Main declarations

* First-moment growth bounds:
  `Papers.«arxiv-2501.11077».ddExpectedMoment_one_le_of_ddKappa_neg`,
  `Papers.«arxiv-2501.11077».ddExpectedMoment_one_le_of_ddKappa_eq_zero`,
  `Papers.«arxiv-2501.11077».ddExpectedMoment_one_le_of_ddKappa_pos`.
* Second-moment growth bounds across all nine `(κ, τ)` regimes:
  `Papers.«arxiv-2501.11077».ddExpectedMoment_two_le_of_ddKappa_neg_of_ddTau_neg`,
  `Papers.«arxiv-2501.11077».ddExpectedMoment_two_le_of_ddKappa_neg_of_ddTau_eq_zero`,
  `Papers.«arxiv-2501.11077».ddExpectedMoment_two_le_of_ddKappa_neg_of_ddTau_pos`,
  `Papers.«arxiv-2501.11077».ddExpectedMoment_two_le_of_ddKappa_eq_zero_of_ddTau_neg`,
  `Papers.«arxiv-2501.11077».ddExpectedMoment_two_le_of_ddKappa_eq_zero_of_ddTau_eq_zero`,
  `Papers.«arxiv-2501.11077».ddExpectedMoment_two_le_of_ddKappa_eq_zero_of_ddTau_pos`,
  `Papers.«arxiv-2501.11077».ddExpectedMoment_two_le_of_ddKappa_pos_of_ddTau_nonpos`,
  `Papers.«arxiv-2501.11077».ddExpectedMoment_two_le_of_ddKappa_pos_of_ddTau_pos_ne`,
  `Papers.«arxiv-2501.11077».ddExpectedMoment_two_le_of_ddKappa_pos_of_ddTau_pos_eq`.
* Power-bounded isolated-vertex squared increment corollaries:
  `Papers.«arxiv-2501.11077».exists_integral_sq_sub_modelADegreeCount_zero_le_rpow`,
  `Papers.«arxiv-2501.11077».exists_integral_sq_sub_modelADegreeCount_zero_le_rpow_of_p_eq_one`.

## Source correspondence

`arXiv:2501.11077v1` (`arxiv_main.tex`):
* Lemma 4.3 (`\label{lemmafirstmoment}`, `\eqref{eq:psi1bd}`, `\eqref{b1}`–`\eqref{b3}`,
  lines 504–543, 1171–1271): `ddExpectedMoment_one_le_of_ddKappa_*` and
  `ddExpectedMoment_two_le_of_ddKappa_*`.
* Proof of Theorem 3.2 and Proof of Theorem 3.4 (`lines 776–780, 806`):
  `exists_integral_sq_sub_modelADegreeCount_zero_le_rpow` and
  `exists_integral_sq_sub_modelADegreeCount_zero_le_rpow_of_p_eq_one`.

-/

public section
noncomputable section

namespace Papers.arxiv_2501_11077

open Finset Filter MeasureTheory Preorder ProbabilityTheory SimpleGraph
open scoped ENNReal NNReal Topology

/-! ### 1. Gamma integrating-factor recursion machinery -/

private lemma rec_prod_bound {y g : ℕ → ℝ} {m₁ : ℕ} {a : ℝ} (hm₁ : 4 ≤ m₁) (ha : -3 ≤ a)
    (hstep : ∀ m ≥ m₁ + 1, y m ≤ (1 + a / ((m - 1 : ℕ) : ℝ)) * y (m - 1) +
      g (m - 1) / ((m - 1 : ℕ) : ℝ)) :
    ∀ m ≥ m₁, y m ≤ y m₁ * (∏ k ∈ Finset.Ico m₁ m, (1 + a / (k : ℝ))) +
      ∑ j ∈ Finset.Ico m₁ m, (g j / (j : ℝ)) * ∏ k ∈ Finset.Ico (j + 1) m, (1 + a / (k : ℝ)) := by
  intro m hm; induction m, hm using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hfac_nn : 0 ≤ 1 + a / (n : ℝ) := by
      rw [show 1 + a / (n : ℝ) = ((n : ℝ) + a) / (n : ℝ) by field_simp [hn_pos.ne']]
      exact div_nonneg (by linarith [show (4 : ℝ) ≤ n by exact_mod_cast hm₁.trans hn]) hn_pos.le
    have h1 := hstep (n + 1) (by omega); simp only [Nat.add_sub_cancel] at h1
    refine h1.trans ((add_le_add (mul_le_mul_of_nonneg_left ih hfac_nn) le_rfl).trans_eq ?_)
    have hsum_eq : (∑ j ∈ Finset.Ico m₁ n,
          (g j / (j : ℝ)) * ∏ k ∈ Finset.Ico (j + 1) (n + 1), (1 + a / (k : ℝ))) =
        (∑ j ∈ Finset.Ico m₁ n, (g j / (j : ℝ)) *
          ∏ k ∈ Finset.Ico (j + 1) n, (1 + a / (k : ℝ))) * (1 + a / (n : ℝ)) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.prod_Ico_succ_top (by have := (Finset.mem_Ico.mp hj).2; omega), mul_assoc]
    rw [Finset.prod_Ico_succ_top hn, Finset.sum_Ico_succ_top hn, Finset.Ico_self,
      Finset.prod_empty, mul_one, hsum_eq]; ring

private lemma inv_succ_rpow_le {a : ℝ} {j : ℕ} (hj : 1 ≤ j) :
    (((j + 1 : ℕ) : ℝ) ^ a)⁻¹ ≤ max 1 ((2 : ℝ) ^ (-a)) * (j : ℝ) ^ (-a) := by
  have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
  have hj1_pos : (0 : ℝ) < (j + 1 : ℕ) := by positivity
  rw [← Real.rpow_neg hj1_pos.le]; rcases le_or_gt 0 (-a) with hna | hna
  · have h2j : ((j + 1 : ℕ) : ℝ) ≤ 2 * (j : ℝ) := by
      push_cast; linarith [(Nat.one_le_cast.mpr hj : (1 : ℝ) ≤ j)]
    exact ((Real.rpow_le_rpow hj1_pos.le h2j hna).trans_eq
      (Real.mul_rpow two_pos.le hj_pos.le)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hj_pos.le _))
  · exact (Real.rpow_le_rpow_of_nonpos hj_pos (by push_cast; linarith) hna.le).trans
      ((one_mul _).symm.trans_le
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hj_pos.le _)))

private lemma moment_rec_bound {y g Φ : ℕ → ℝ} {m₀ : ℕ} {a : ℝ} (hm₀ : 1 ≤ m₀) (ha : -3 ≤ a)
    (hy_nn : ∀ m, 0 ≤ y m) (hy1 : y 1 = 0) (hg_nn : ∀ j ≥ max m₀ 4, 0 ≤ g j)
    (hΦ1 : 0 ≤ Φ 1) (hΦ_pos : ∀ m : ℕ, 2 ≤ m → 0 < Φ m)
    (hstep : ∀ m ≥ m₀ + 1, y m ≤ (1 + a / ((m - 1 : ℕ) : ℝ)) * y (m - 1) +
      g (m - 1) / ((m - 1 : ℕ) : ℝ))
    (hdom : ∃ D > 0, ∀ m ≥ max m₀ 4,
      (m : ℝ) ^ a * (1 + ∑ j ∈ Finset.Ico (max m₀ 4) m, g j * (j : ℝ) ^ (-1 - a)) ≤ D * Φ m) :
    ∃ C > 0, ∀ m ≥ m₀, y m ≤ C * Φ m := by
  let m₁ := max m₀ 4
  have hm₁4 : 4 ≤ m₁ := le_max_right m₀ 4
  have hm₁a_pos : 0 < (m₁ : ℝ) + a := by linarith [show (4 : ℝ) ≤ m₁ by exact_mod_cast hm₁4]
  obtain ⟨c₁, hc₁, c₂, hc₂, hγ⟩ :=
    exists_pos_bounds_gamma_add_div_gamma (by omega : 1 ≤ m₁) hm₁a_pos
  obtain ⟨D, hD, hD_bound⟩ := hdom
  have hprod_le : ∀ {s m : ℕ}, m₁ ≤ s → s ≤ m →
      ∏ k ∈ Finset.Ico s m, (1 + a / (k : ℝ)) ≤
        (c₂ / c₁) * (m : ℝ) ^ a * ((s : ℝ) ^ a)⁻¹ := fun {s m} hs hsm ↦ by
    have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
    have hsa_pos : 0 < (s : ℝ) + a := by linarith [(Nat.cast_le.mpr hs : (m₁ : ℝ) ≤ s)]
    rw [prod_one_add_div_eq_gamma (by omega) hsm hsa_pos]
    have hGs_pos := Real.Gamma_pos_of_pos hs_pos; have hGsa_pos := Real.Gamma_pos_of_pos hsa_pos
    have hs_rp_pos := Real.rpow_pos_of_pos hs_pos a
    rw [show Real.Gamma ((m : ℝ) + a) * Real.Gamma s / (Real.Gamma ((s : ℝ) + a) * Real.Gamma m) =
      (Real.Gamma ((m : ℝ) + a) / Real.Gamma m) / (Real.Gamma ((s : ℝ) + a) / Real.Gamma s) by
      field_simp [hGs_pos.ne', hGsa_pos.ne']]
    exact (div_le_div₀ (by positivity) (hγ m (hs.trans hsm)).2 (by positivity) (hγ s hs).1).trans_eq
      (by ring)
  let K := max 1 ((2 : ℝ) ^ (-a)); have hK_pos : 0 < K := lt_max_of_lt_left zero_lt_one
  have hm₁_rp_pos : 0 < (m₁ : ℝ) ^ a := Real.rpow_pos_of_pos (by positivity) a
  have hym₁ : 0 < y m₁ + 1 := by linarith [hy_nn m₁]
  let C₀ := (y m₁ + 1) * ((c₂ / c₁) * ((m₁ : ℝ) ^ a)⁻¹); let C₁ := c₂ * K / c₁
  let C' := max C₀ C₁ * D
  have htail : ∀ m ≥ m₁, y m ≤ C' * Φ m := fun m hm ↦ by
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hm_rp_nn : 0 ≤ (m : ℝ) ^ a := Real.rpow_nonneg hm_pos.le a
    have hrec := rec_prod_bound hm₁4 ha (fun k hk ↦ hstep k (by omega)) m hm
    have hhead : y m₁ * (∏ k ∈ Finset.Ico m₁ m, (1 + a / (k : ℝ))) ≤ C₀ * (m : ℝ) ^ a := by
      calc y m₁ * (∏ k ∈ Finset.Ico m₁ m, (1 + a / (k : ℝ)))
          ≤ y m₁ * ((c₂ / c₁) * (m : ℝ) ^ a * ((m₁ : ℝ) ^ a)⁻¹) :=
            mul_le_mul_of_nonneg_left (hprod_le le_rfl hm) (hy_nn m₁)
        _ ≤ (y m₁ + 1) * ((c₂ / c₁) * (m : ℝ) ^ a * ((m₁ : ℝ) ^ a)⁻¹) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = C₀ * (m : ℝ) ^ a := by dsimp [C₀]; ring
    have hsum_le : (∑ j ∈ Finset.Ico m₁ m,
          (g j / (j : ℝ)) * ∏ k ∈ Finset.Ico (j + 1) m, (1 + a / (k : ℝ))) ≤
        C₁ * (m : ℝ) ^ a * ∑ j ∈ Finset.Ico m₁ m, g j * (j : ℝ) ^ (-1 - a) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j hj ↦ ?_
      rw [Finset.mem_Ico] at hj; have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
      have hexp : (j : ℝ)⁻¹ * (j : ℝ) ^ (-a) = (j : ℝ) ^ (-1 - a) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hj_pos, ← sub_eq_add_neg]
      calc (g j / (j : ℝ)) * ∏ k ∈ Finset.Ico (j + 1) m, (1 + a / (k : ℝ))
          ≤ (c₂ / c₁) * (m : ℝ) ^ a * (g j / (j : ℝ)) * (((j + 1 : ℕ) : ℝ) ^ a)⁻¹ :=
            (mul_le_mul_of_nonneg_left (hprod_le (s := j + 1) (m := m) (by omega) (by omega))
              (div_nonneg (hg_nn j hj.1) hj_pos.le)).trans_eq (by ring)
        _ ≤ (c₂ / c₁) * (m : ℝ) ^ a * (g j / (j : ℝ)) * (K * (j : ℝ) ^ (-a)) :=
            mul_le_mul_of_nonneg_left (inv_succ_rpow_le (by omega))
              (mul_nonneg (mul_nonneg (by positivity) hm_rp_nn)
                (div_nonneg (hg_nn j hj.1) hj_pos.le))
        _ = C₁ * (m : ℝ) ^ a * (g j * (j : ℝ) ^ (-1 - a)) := by
            rw [show (c₂ / c₁) * (m : ℝ) ^ a * (g j / (j : ℝ)) * (K * (j : ℝ) ^ (-a)) =
              C₁ * (m : ℝ) ^ a * (g j * ((j : ℝ)⁻¹ * (j : ℝ) ^ (-a))) by dsimp [C₁]; ring, hexp]
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.Ico m₁ m, g j * (j : ℝ) ^ (-1 - a) :=
      Finset.sum_nonneg fun j hj ↦ mul_nonneg (hg_nn j (Finset.mem_Ico.mp hj).1)
        (Real.rpow_nonneg j.cast_nonneg _)
    have hcomb : y m ≤ max C₀ C₁ * ((m : ℝ) ^ a *
        (1 + ∑ j ∈ Finset.Ico m₁ m, g j * (j : ℝ) ^ (-1 - a))) := by
      have := hrec.trans (add_le_add hhead hsum_le)
      have h0 := mul_le_mul_of_nonneg_right (le_max_left C₀ C₁) hm_rp_nn
      have h1 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right C₀ C₁) hm_rp_nn) hsum_nn
      linarith
    exact hcomb.trans ((mul_le_mul_of_nonneg_left (hD_bound m hm)
      (le_trans (by positivity : (0 : ℝ) ≤ C₀) (le_max_left _ _))).trans_eq (by dsimp [C']; ring))
  have hC' : 0 < C' := mul_pos (lt_max_of_lt_left (by positivity)) hD
  have hinit_nn : 0 ≤ ∑ k ∈ Finset.Icc 2 m₁, y k / Φ k :=
    Finset.sum_nonneg fun k hk ↦ div_nonneg (hy_nn k) (hΦ_pos k (Finset.mem_Icc.mp hk).1).le
  refine ⟨C' + ∑ k ∈ Finset.Icc 2 m₁, y k / Φ k, by linarith, fun m hm ↦ ?_⟩
  rcases eq_or_lt_of_le (hm₀.trans hm) with rfl | hm2
  · rw [hy1]; exact mul_nonneg (by linarith) hΦ1
  · have hΦm : 0 < Φ m := hΦ_pos m hm2
    by_cases hm_le : m ≤ m₁
    · have hdiv := Finset.single_le_sum
        (fun k hk ↦ div_nonneg (hy_nn k) (hΦ_pos k (Finset.mem_Icc.mp hk).1).le)
        (Finset.mem_Icc.mpr ⟨hm2, hm_le⟩)
      exact (div_le_iff₀ hΦm).mp (by linarith)
    · exact (htail m (by omega)).trans (mul_le_mul_of_nonneg_right (by linarith) hΦm.le)

private def iteRate (a : ℝ) (m : ℕ) : ℝ :=
  if a < 0 then 1 else if a = 0 then Real.log m else (m : ℝ) ^ a

private lemma iteRate_of_neg {a : ℝ} (ha : a < 0) (m : ℕ) : iteRate a m = 1 := by simp [iteRate, ha]
private lemma iteRate_zero (m : ℕ) : iteRate 0 m = Real.log m := by simp [iteRate]
private lemma iteRate_of_pos {a : ℝ} (ha : 0 < a) (m : ℕ) : iteRate a m = (m : ℝ) ^ a := by
  simp [iteRate, not_lt.mpr ha.le, ha.ne']
private lemma iteRate_nonneg_one (a : ℝ) : 0 ≤ iteRate a 1 := by dsimp [iteRate]; split_ifs <;> simp

private lemma iteRate_pos (a : ℝ) {m : ℕ} (hm : 2 ≤ m) : 0 < iteRate a m := by
  dsimp [iteRate]; split_ifs
  · exact zero_lt_one
  · exact Real.log_pos (by exact_mod_cast (show 1 < m by omega))
  · exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) a

private lemma one_le_log_div_log_two {m : ℕ} (hm : 2 ≤ m) : 1 ≤ Real.log (m : ℝ) / Real.log 2 :=
  (one_le_div (Real.log_pos one_lt_two)).mpr (Real.log_le_log two_pos (by exact_mod_cast hm))

private lemma rpow_one_add_sum_iteRate (a : ℝ) :
    ∃ D > 0, ∀ m : ℕ, 2 ≤ m →
      (m : ℝ) ^ a * (1 + ∑ j ∈ Finset.Icc 1 m, (j : ℝ) ^ (-1 - a)) ≤ D * iteRate a m := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · obtain ⟨B, hB, hB_sum⟩ := exists_sum_Icc_rpow_le_of_neg ha
    refine ⟨1 + B, by positivity, fun m hm ↦ ?_⟩
    rw [iteRate_of_neg ha, mul_one, mul_add, mul_one]
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hm_a : (m : ℝ) ^ a ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (show 1 ≤ m by omega)) ha.le
    have hb := mul_le_mul_of_nonneg_left (hB_sum m (by omega)) (Real.rpow_nonneg hm_pos.le a)
    have hc : (m : ℝ) ^ a * (B * (m : ℝ) ^ (-a)) = B := by
      rw [show (m : ℝ) ^ a * (B * (m : ℝ) ^ (-a)) = B * ((m : ℝ) ^ a * (m : ℝ) ^ (-a)) by ring,
        ← Real.rpow_add hm_pos, add_neg_cancel, Real.rpow_zero, mul_one]
    linarith
  · obtain ⟨B, hB, hB_sum⟩ := exists_sum_Icc_inv_le_log
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    refine ⟨1 / Real.log 2 + B, by positivity, fun m hm ↦ ?_⟩
    rw [iteRate_zero, Real.rpow_zero, one_mul]; simp_rw [sub_zero, Real.rpow_neg_one]
    linarith [one_le_log_div_log_two hm, hB_sum m hm,
      show 1 / Real.log 2 * Real.log m = Real.log m / Real.log 2 by ring]
  · obtain ⟨B, hB, hB_sum⟩ := exists_sum_Icc_rpow_le_const ha
    refine ⟨1 + B, by positivity, fun m hm ↦ ?_⟩; rw [iteRate_of_pos ha]
    linarith [mul_le_mul_of_nonneg_left (hB_sum m (by omega))
      (Real.rpow_nonneg (Nat.cast_nonneg m) a)]

private lemma weighted_dom_upgrade {g w Φ : ℕ → ℝ} {m₀ s : ℕ} {a M : ℝ}
    (hs : s ≤ 4) (hM : 1 ≤ M) (hw : ∀ j ≥ s, 0 ≤ w j) (hg_le : ∀ j ≥ max m₀ 4, g j ≤ M * w j)
    (hbase : ∃ D > 0, ∀ m : ℕ, 4 ≤ m →
      (m : ℝ) ^ a * (1 + ∑ j ∈ Finset.Icc s m, (j : ℝ) ^ (-1 - a) * w j) ≤ D * Φ m) :
    ∃ D > 0, ∀ m ≥ max m₀ 4,
      (m : ℝ) ^ a * (1 + ∑ j ∈ Finset.Ico (max m₀ 4) m, g j * (j : ℝ) ^ (-1 - a)) ≤ D * Φ m := by
  obtain ⟨D, hD, hD_bound⟩ := hbase
  refine ⟨M * D, by positivity, fun m hm ↦ ?_⟩
  have hm4 : 4 ≤ m := (le_max_right m₀ 4).trans hm
  have hsub : ∑ j ∈ Finset.Ico (max m₀ 4) m, (j : ℝ) ^ (-1 - a) * w j ≤
      ∑ j ∈ Finset.Icc s m, (j : ℝ) ^ (-1 - a) * w j :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun j hj ↦ by
        rw [Finset.mem_Ico] at hj
        exact Finset.mem_Icc.mpr ⟨by have := le_max_right m₀ 4; omega, by omega⟩)
      fun j hj _ ↦ mul_nonneg (Real.rpow_nonneg j.cast_nonneg _) (hw j (Finset.mem_Icc.mp hj).1)
  have hpt : ∑ j ∈ Finset.Ico (max m₀ 4) m, g j * (j : ℝ) ^ (-1 - a) ≤
      M * ∑ j ∈ Finset.Icc s m, (j : ℝ) ^ (-1 - a) * w j :=
    ((Finset.sum_le_sum fun j hj ↦ (mul_le_mul_of_nonneg_right (hg_le j (Finset.mem_Ico.mp hj).1)
      (Real.rpow_nonneg j.cast_nonneg _)).trans_eq (by ring)).trans_eq
      (Finset.mul_sum _ _ _).symm).trans (mul_le_mul_of_nonneg_left hsub (by positivity))
  have hsum_w_nn : 0 ≤ ∑ j ∈ Finset.Icc s m, (j : ℝ) ^ (-1 - a) * w j :=
    Finset.sum_nonneg fun j hj ↦
      mul_nonneg (Real.rpow_nonneg j.cast_nonneg _) (hw j (Finset.mem_Icc.mp hj).1)
  have h1M : 1 + ∑ j ∈ Finset.Ico (max m₀ 4) m, g j * (j : ℝ) ^ (-1 - a) ≤
      M * (1 + ∑ j ∈ Finset.Icc s m, (j : ℝ) ^ (-1 - a) * w j) := by
    nlinarith
  calc (m : ℝ) ^ a * (1 + ∑ j ∈ Finset.Ico (max m₀ 4) m, g j * (j : ℝ) ^ (-1 - a))
      ≤ (m : ℝ) ^ a * (M * (1 + ∑ j ∈ Finset.Icc s m, (j : ℝ) ^ (-1 - a) * w j)) :=
        mul_le_mul_of_nonneg_left h1M (Real.rpow_nonneg m.cast_nonneg a)
    _ = M * ((m : ℝ) ^ a * (1 + ∑ j ∈ Finset.Icc s m, (j : ℝ) ^ (-1 - a) * w j)) := by ring
    _ ≤ M * (D * Φ m) := mul_le_mul_of_nonneg_left (hD_bound m hm4) (by positivity)
    _ = M * D * Φ m := by ring

private lemma psi2_bound {m₀ : ℕ} (hm₀ : 1 ≤ m₀) {p q r : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (G₀ : SimpleGraph (Fin m₀)) {Φ : ℕ → ℝ} (hΦ1 : 0 ≤ Φ 1) (hΦ_pos : ∀ m : ℕ, 2 ≤ m → 0 < Φ m)
    (hdom : ∃ D > 0, ∀ m ≥ max m₀ 4, (m : ℝ) ^ ddTau p q * (1 + ∑ j ∈ Finset.Ico (max m₀ 4) m,
      (ddLambda p q r * ddExpectedMoment G₀ p q r 1 j + 2 * q * r) *
        (j : ℝ) ^ (-1 - ddTau p q)) ≤ D * Φ m) :
    ∃ C > 0, ∀ m ≥ m₀, ddExpectedMoment G₀ p q r 2 m ≤ C * Φ m :=
  moment_rec_bound hm₀ (by rw [ddTau_def]; nlinarith [sq_nonneg (p - 2)])
    (ddExpectedMoment_nonneg G₀ p q r 2) (ddExpectedMoment_one_right G₀ p q r (by omega))
    (fun j _ ↦ add_nonneg (mul_nonneg (ddLambda_nonneg hp₀ hp₁ hq₀ hq₁ hr₀)
      (ddExpectedMoment_nonneg G₀ p q r 1 j)) (by positivity)) hΦ1 hΦ_pos
    (fun m hm ↦ (ddExpectedMoment_two_step_le hm₀ hm hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ G₀).trans_eq (by ring))
    hdom

private lemma psi1_ite_bound {m₀ : ℕ} (hm₀ : 1 ≤ m₀) {p q r : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (G₀ : SimpleGraph (Fin m₀)) :
    ∃ C > 0, ∀ m ≥ m₀, ddExpectedMoment G₀ p q r 1 m ≤ C * iteRate (ddKappa p q) m := by
  obtain ⟨D, hD, hD_sum⟩ := rpow_one_add_sum_iteRate (ddKappa p q)
  exact moment_rec_bound (a := ddKappa p q) (g := fun _ ↦ 2 * q * r) hm₀
    (by rw [ddKappa_def]; nlinarith) (ddExpectedMoment_nonneg G₀ p q r 1)
    (ddExpectedMoment_one_right G₀ p q r le_rfl) (fun _ _ ↦ by positivity)
    (iteRate_nonneg_one _) (fun _ hm ↦ iteRate_pos _ hm)
    (fun m hm ↦ ddExpectedMoment_one_step_le hm₀ hm hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ G₀)
    (weighted_dom_upgrade (s := 1) (w := fun _ ↦ 1) (M := 2) (by omega) (by norm_num)
      (fun _ _ ↦ zero_le_one) (fun _ _ ↦ by nlinarith)
      ⟨D, hD, fun m hm ↦ by simpa only [mul_one] using hD_sum m (by omega)⟩)

/-! ### 2. Regime bounds for `ψ_1(m)` and `ψ_2(m)` and increment corollaries -/

/-- Boundedness `ψ_1(m) ≤ C` of the first expected degree moment in Model A when
`ddKappa p q < 0`. -/
theorem ddExpectedMoment_one_le_of_ddKappa_neg {m₀ : ℕ} (hm₀ : 1 ≤ m₀) {p q r : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (G₀ : SimpleGraph (Fin m₀)) (hκ : ddKappa p q < 0) :
    ∃ C > 0, ∀ m ≥ m₀, ddExpectedMoment G₀ p q r 1 m ≤ C := by
  obtain ⟨C, hC, h⟩ := psi1_ite_bound hm₀ hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ G₀
  exact ⟨C, hC, fun m hm ↦ by simpa only [iteRate_of_neg hκ, mul_one] using h m hm⟩

/-- Logarithmic upper bound `ψ_1(m) ≤ C * log m` on the first expected degree moment in Model A
when `ddKappa p q = 0`. -/
theorem ddExpectedMoment_one_le_of_ddKappa_eq_zero {m₀ : ℕ} (hm₀ : 1 ≤ m₀) {p q r : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (G₀ : SimpleGraph (Fin m₀)) (hκ : ddKappa p q = 0) :
    ∃ C > 0, ∀ m ≥ m₀, ddExpectedMoment G₀ p q r 1 m ≤ C * Real.log m := by
  obtain ⟨C, hC, h⟩ := psi1_ite_bound hm₀ hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ G₀
  exact ⟨C, hC, fun m hm ↦ by simpa only [hκ, iteRate_zero] using h m hm⟩

/-- Power-law upper bound `ψ_1(m) ≤ C * m^κ` on the first expected degree moment in Model A when
`0 < ddKappa p q`. -/
theorem ddExpectedMoment_one_le_of_ddKappa_pos {m₀ : ℕ} (hm₀ : 1 ≤ m₀) {p q r : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (G₀ : SimpleGraph (Fin m₀)) (hκ : 0 < ddKappa p q) :
    ∃ C > 0, ∀ m ≥ m₀, ddExpectedMoment G₀ p q r 1 m ≤ C * (m : ℝ) ^ ddKappa p q := by
  obtain ⟨C, hC, h⟩ := psi1_ite_bound hm₀ hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ G₀
  exact ⟨C, hC, fun m hm ↦ by simpa only [iteRate_of_pos hκ] using h m hm⟩

private lemma psi2_ite_of_ddKappa_neg {m₀ : ℕ} (hm₀ : 1 ≤ m₀) {p q r : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (G₀ : SimpleGraph (Fin m₀)) (hκ : ddKappa p q < 0) :
    ∃ C > 0, ∀ m ≥ m₀, ddExpectedMoment G₀ p q r 2 m ≤ C * iteRate (ddTau p q) m := by
  obtain ⟨C₁, hC₁, hψ₁⟩ :=
    ddExpectedMoment_one_le_of_ddKappa_neg hm₀ hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ G₀ hκ
  obtain ⟨D, hD, hD_sum⟩ := rpow_one_add_sum_iteRate (ddTau p q)
  have hlam := ddLambda_nonneg hp₀ hp₁ hq₀ hq₁ hr₀
  exact psi2_bound hm₀ hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ G₀
    (iteRate_nonneg_one _) (fun _ hm ↦ iteRate_pos _ hm)
    (weighted_dom_upgrade (s := 1) (w := fun _ ↦ 1) (M := ddLambda p q r * C₁ + 2)
      (by omega) (by linarith [mul_nonneg hlam hC₁.le]) (fun _ _ ↦ zero_le_one)
      (fun j hj ↦ by
        have := mul_le_mul_of_nonneg_left (hψ₁ j (le_trans (le_max_left m₀ 4) hj)) hlam; nlinarith)
      ⟨D, hD, fun m hm ↦ by simpa only [mul_one] using hD_sum m (by omega)⟩)

/-- Boundedness `ψ_2(m) ≤ C` of the second expected degree moment in Model A when
`ddKappa p q < 0` and `ddTau p q < 0`. -/
theorem ddExpectedMoment_two_le_of_ddKappa_neg_of_ddTau_neg {m₀ : ℕ} (hm₀ : 1 ≤ m₀) {p q r : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (G₀ : SimpleGraph (Fin m₀)) (hκ : ddKappa p q < 0) (hτ : ddTau p q < 0) :
    ∃ C > 0, ∀ m ≥ m₀, ddExpectedMoment G₀ p q r 2 m ≤ C := by
  obtain ⟨C, hC, h⟩ := psi2_ite_of_ddKappa_neg hm₀ hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ G₀ hκ
  exact ⟨C, hC, fun m hm ↦ by simpa only [iteRate_of_neg hτ, mul_one] using h m hm⟩

/-- Logarithmic upper bound `ψ_2(m) ≤ C * log m` on the second expected degree moment in Model A
when `ddKappa p q < 0` and `ddTau p q = 0`. -/
theorem ddExpectedMoment_two_le_of_ddKappa_neg_of_ddTau_eq_zero {m₀ : ℕ} (hm₀ : 1 ≤ m₀) {p q r : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (G₀ : SimpleGraph (Fin m₀)) (hκ : ddKappa p q < 0) (hτ : ddTau p q = 0) :
    ∃ C > 0, ∀ m ≥ m₀, ddExpectedMoment G₀ p q r 2 m ≤ C * Real.log m := by
  obtain ⟨C, hC, h⟩ := psi2_ite_of_ddKappa_neg hm₀ hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ G₀ hκ
  exact ⟨C, hC, fun m hm ↦ by simpa only [hτ, iteRate_zero] using h m hm⟩

/-- Power-law upper bound `ψ_2(m) ≤ C * m^τ` on the second expected degree moment in Model A when
`ddKappa p q < 0` and `0 < ddTau p q`. -/
theorem ddExpectedMoment_two_le_of_ddKappa_neg_of_ddTau_pos {m₀ : ℕ} (hm₀ : 1 ≤ m₀) {p q r : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (G₀ : SimpleGraph (Fin m₀)) (hκ : ddKappa p q < 0) (hτ : 0 < ddTau p q) :
    ∃ C > 0, ∀ m ≥ m₀, ddExpectedMoment G₀ p q r 2 m ≤ C * (m : ℝ) ^ ddTau p q := by
  obtain ⟨C, hC, h⟩ := psi2_ite_of_ddKappa_neg hm₀ hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ G₀ hκ
  exact ⟨C, hC, fun m hm ↦ by simpa only [iteRate_of_pos hτ] using h m hm⟩

private lemma psi2_ite_of_ddKappa_eq_zero {m₀ : ℕ} (hm₀ : 1 ≤ m₀) {p q r : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (G₀ : SimpleGraph (Fin m₀)) (hκ : ddKappa p q = 0) :
    ∃ C > 0, ∀ m ≥ m₀, ddExpectedMoment G₀ p q r 2 m ≤
      C * (if ddTau p q < 0 then Real.log m
        else if ddTau p q = 0 then (Real.log m) ^ 2 else (m : ℝ) ^ ddTau p q) := by
  obtain ⟨Cψ, hCψ, hψ₁⟩ :=
    ddExpectedMoment_one_le_of_ddKappa_eq_zero hm₀ hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ G₀ hκ
  obtain ⟨B, hB, hB_sum⟩ := exists_sum_Icc_rpow_mul_log_le (ddTau p q)
  have hlam := ddLambda_nonneg hp₀ hp₁ hq₀ hq₁ hr₀
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let Φ : ℕ → ℝ := fun m ↦ if ddTau p q < 0 then Real.log m
    else if ddTau p q = 0 then (Real.log m) ^ 2 else (m : ℝ) ^ ddTau p q
  let M := ddLambda p q r * Cψ + 2 / Real.log 2 + 1
  have hM1 : 1 ≤ M := by
    have : 0 ≤ ddLambda p q r * Cψ + 2 / Real.log 2 := by positivity
    dsimp [M]; linarith
  let K₀ := 1 + 1 / Real.log 2 + 1 / (Real.log 2) ^ 2
  refine psi2_bound (Φ := Φ) hm₀ hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ G₀ (by dsimp [Φ]; split_ifs <;> simp)
    (fun m hm ↦ by
      have hlg : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < m by omega))
      dsimp [Φ]; split_ifs; exacts [hlg, pow_pos hlg 2, Real.rpow_pos_of_pos (by positivity) _])
    (weighted_dom_upgrade (s := 2) (w := fun j ↦ Real.log j) (M := M) (by omega) hM1
      (fun j hj ↦ Real.log_nonneg (by exact_mod_cast (show 1 ≤ j by omega)))
      (fun j hj ↦ ?_) ⟨K₀ + B, by positivity, fun m hm ↦ ?_⟩)
  · have hj2 : 2 ≤ j := by have := le_max_right m₀ 4; omega
    have h1 := mul_le_mul_of_nonneg_left (hψ₁ j (le_trans (le_max_left m₀ 4) hj)) hlam
    have h2 : 2 * q * r ≤ (2 / Real.log 2) * Real.log j := by
      have hlj := (le_div_iff₀ hlog2).mp (one_le_log_div_log_two hj2)
      have hqr : q * r ≤ 1 := by nlinarith
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]; nlinarith
    have hlg : 0 ≤ Real.log (j : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ j by omega))
    dsimp [M]; linarith
  · have hm2 : 2 ≤ m := by omega
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hlg : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < m by omega))
    have hb : (m : ℝ) ^ ddTau p q *
        ∑ j ∈ Finset.Icc 2 m, (j : ℝ) ^ (-1 - ddTau p q) * Real.log j ≤ B * Φ m := by
      refine (mul_le_mul_of_nonneg_left (hB_sum m hm2) (Real.rpow_nonneg hm_pos.le _)).trans_eq ?_
      dsimp only [Φ]; rcases lt_trichotomy (ddTau p q) 0 with hτ | hτ | hτ
      · simp only [hτ, ↓reduceIte]
        rw [show (m : ℝ) ^ ddTau p q * (B * ((m : ℝ) ^ (-ddTau p q) * Real.log m)) =
          B * ((m : ℝ) ^ ddTau p q * (m : ℝ) ^ (-ddTau p q)) * Real.log m by ring,
          ← Real.rpow_add hm_pos, add_neg_cancel, Real.rpow_zero, mul_one]
      · simp [hτ]
      · simp only [not_lt.mpr hτ.le, hτ.ne', ↓reduceIte]; ring
    have hhead : (m : ℝ) ^ ddTau p q ≤ K₀ * Φ m := by
      have h1 : 1 ≤ 1 / Real.log 2 * Real.log m := (one_le_log_div_log_two hm2).trans_eq (by ring)
      have hd1 : 0 ≤ 1 / Real.log 2 := by positivity
      have hd2 : 0 ≤ 1 / (Real.log 2) ^ 2 := by positivity
      dsimp only [Φ, K₀]; rcases lt_trichotomy (ddTau p q) 0 with hτ | hτ | hτ
      · simp only [hτ, ↓reduceIte]
        exact ((Real.rpow_le_one_of_one_le_of_nonpos
          (by exact_mod_cast (show 1 ≤ m by omega)) hτ.le).trans h1).trans
          (mul_le_mul_of_nonneg_right (by linarith) hlg.le)
      · simp only [hτ, lt_self_iff_false, ↓reduceIte, Real.rpow_zero]
        have hsq : 1 ≤ 1 / (Real.log 2) ^ 2 * (Real.log m) ^ 2 := by
          nlinarith [show (1 / Real.log 2 * Real.log m) ^ 2 =
            1 / (Real.log 2) ^ 2 * (Real.log m) ^ 2 by ring]
        exact hsq.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
      · simp only [not_lt.mpr hτ.le, hτ.ne', ↓reduceIte]
        exact le_mul_of_one_le_left (Real.rpow_nonneg hm_pos.le _) (by linarith)
    exact (by ring : (m : ℝ) ^ ddTau p q * (1 + _) = _ + _).trans_le
      ((add_le_add hhead hb).trans_eq (by ring))

/-- Logarithmic upper bound `ψ_2(m) ≤ C * log m` on the second expected degree moment in Model A
when `ddKappa p q = 0` and `ddTau p q < 0`. -/
theorem ddExpectedMoment_two_le_of_ddKappa_eq_zero_of_ddTau_neg {m₀ : ℕ} (hm₀ : 1 ≤ m₀) {p q r : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (G₀ : SimpleGraph (Fin m₀)) (hκ : ddKappa p q = 0) (hτ : ddTau p q < 0) :
    ∃ C > 0, ∀ m ≥ m₀, ddExpectedMoment G₀ p q r 2 m ≤ C * Real.log m := by
  obtain ⟨C, hC, h⟩ := psi2_ite_of_ddKappa_eq_zero hm₀ hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ G₀ hκ
  exact ⟨C, hC, fun m hm ↦ by simpa only [hτ, ↓reduceIte] using h m hm⟩

/-- Squared-logarithmic upper bound `ψ_2(m) ≤ C * (log m)^2` on the second expected degree moment
in Model A when `ddKappa p q = 0` and `ddTau p q = 0`. -/
theorem ddExpectedMoment_two_le_of_ddKappa_eq_zero_of_ddTau_eq_zero {m₀ : ℕ} (hm₀ : 1 ≤ m₀)
    {p q r : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hr₀ : 0 ≤ r)
    (hr₁ : r ≤ 1) (G₀ : SimpleGraph (Fin m₀)) (hκ : ddKappa p q = 0) (hτ : ddTau p q = 0) :
    ∃ C > 0, ∀ m ≥ m₀, ddExpectedMoment G₀ p q r 2 m ≤ C * (Real.log m) ^ 2 := by
  obtain ⟨C, hC, h⟩ := psi2_ite_of_ddKappa_eq_zero hm₀ hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ G₀ hκ
  exact ⟨C, hC, fun m hm ↦ by simpa only [hτ, lt_self_iff_false, ↓reduceIte] using h m hm⟩

/-- Power-law upper bound `ψ_2(m) ≤ C * m^τ` on the second expected degree moment in Model A when
`ddKappa p q = 0` and `0 < ddTau p q`. -/
theorem ddExpectedMoment_two_le_of_ddKappa_eq_zero_of_ddTau_pos {m₀ : ℕ} (hm₀ : 1 ≤ m₀) {p q r : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (G₀ : SimpleGraph (Fin m₀)) (hκ : ddKappa p q = 0) (hτ : 0 < ddTau p q) :
    ∃ C > 0, ∀ m ≥ m₀, ddExpectedMoment G₀ p q r 2 m ≤ C * (m : ℝ) ^ ddTau p q := by
  obtain ⟨C, hC, h⟩ := psi2_ite_of_ddKappa_eq_zero hm₀ hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ G₀ hκ
  exact ⟨C, hC, fun m hm ↦ by simpa only [not_lt.mpr hτ.le, hτ.ne', ↓reduceIte] using h m hm⟩

private lemma psi2_bound_of_ddKappa_pos {m₀ : ℕ} (hm₀ : 1 ≤ m₀) {p q r : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (G₀ : SimpleGraph (Fin m₀)) (hκ : 0 < ddKappa p q) (Φ : ℕ → ℝ)
    (hΦ1 : 0 ≤ Φ 1) (hΦ_pos : ∀ m : ℕ, 2 ≤ m → 0 < Φ m)
    (hbase : ∃ D > 0, ∀ m : ℕ, 4 ≤ m → (m : ℝ) ^ ddTau p q *
      (1 + ∑ j ∈ Finset.Icc 1 m, ((j : ℝ) ^ (-1 - (ddTau p q - ddKappa p q)) +
        (j : ℝ) ^ (-1 - ddTau p q))) ≤ D * Φ m) :
    ∃ C > 0, ∀ m ≥ m₀, ddExpectedMoment G₀ p q r 2 m ≤ C * Φ m := by
  obtain ⟨Cψ, hCψ, hψ₁⟩ :=
    ddExpectedMoment_one_le_of_ddKappa_pos hm₀ hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ G₀ hκ
  obtain ⟨D, hD, hD_sum⟩ := hbase
  have hlam := ddLambda_nonneg hp₀ hp₁ hq₀ hq₁ hr₀
  let M := ddLambda p q r * Cψ + 2
  refine psi2_bound hm₀ hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ G₀ hΦ1 hΦ_pos
    (weighted_dom_upgrade (s := 1) (w := fun j ↦ (j : ℝ) ^ ddKappa p q + 1) (M := M)
      (by omega) (by dsimp [M]; linarith [mul_nonneg hlam hCψ.le])
      (fun j _ ↦ by positivity) (fun j hj ↦ ?_) ⟨D, hD, fun m hm ↦ ?_⟩)
  · have := mul_le_mul_of_nonneg_left (hψ₁ j (le_trans (le_max_left m₀ 4) hj)) hlam
    have := Real.rpow_nonneg j.cast_nonneg (ddKappa p q); dsimp [M]; nlinarith
  · have hsum_eq : ∑ j ∈ Finset.Icc 1 m,
          (j : ℝ) ^ (-1 - ddTau p q) * ((j : ℝ) ^ ddKappa p q + 1) =
        ∑ j ∈ Finset.Icc 1 m,
          ((j : ℝ) ^ (-1 - (ddTau p q - ddKappa p q)) + (j : ℝ) ^ (-1 - ddTau p q)) :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [mul_add, mul_one, ← Real.rpow_add (Nat.cast_pos.mpr (Finset.mem_Icc.mp hj).1)]
        congr 2; ring
    rw [hsum_eq]; exact hD_sum m hm

/-- Power-law upper bound `ψ_2(m) ≤ C * m^κ` on the second expected degree moment in Model A when
`0 < ddKappa p q` and `ddTau p q ≤ 0`. -/
theorem ddExpectedMoment_two_le_of_ddKappa_pos_of_ddTau_nonpos {m₀ : ℕ} (hm₀ : 1 ≤ m₀) {p q r : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (G₀ : SimpleGraph (Fin m₀)) (hκ : 0 < ddKappa p q) (hτ : ddTau p q ≤ 0) :
    ∃ C > 0, ∀ m ≥ m₀, ddExpectedMoment G₀ p q r 2 m ≤ C * (m : ℝ) ^ ddKappa p q := by
  obtain ⟨D, hD, hD_sum⟩ := rpow_one_add_sum_iteRate (ddTau p q - ddKappa p q)
  refine psi2_bound_of_ddKappa_pos hm₀ hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ G₀ hκ
    (fun m ↦ (m : ℝ) ^ ddKappa p q) (by simp) (fun _ _ ↦ Real.rpow_pos_of_pos (by positivity) _)
    ⟨2 * D, by positivity, fun m hm ↦ ?_⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hd : (m : ℝ) ^ (ddTau p q - ddKappa p q) *
      (1 + ∑ j ∈ Finset.Icc 1 m, (j : ℝ) ^ (-1 - (ddTau p q - ddKappa p q))) ≤ D := by
    simpa only [iteRate_of_neg (by linarith : ddTau p q - ddKappa p q < 0), mul_one] using
      hD_sum m (by omega)
  have hmul := mul_le_mul_of_nonneg_right hd (Real.rpow_nonneg hm_pos.le (ddKappa p q))
  rw [mul_right_comm, ← Real.rpow_add hm_pos, sub_add_cancel] at hmul
  have hsum2 := Finset.sum_le_sum (s := Finset.Icc 1 m) fun j hj ↦ Real.rpow_le_rpow_of_exponent_le
    (Nat.one_le_cast.mpr (Finset.mem_Icc.mp hj).1) (by linarith : -1 - ddTau p q ≤
      -1 - (ddTau p q - ddKappa p q))
  rw [Finset.sum_add_distrib]; nlinarith [Real.rpow_nonneg hm_pos.le (ddTau p q)]

/-- Power-law upper bound `ψ_2(m) ≤ C * m^{max τ κ}` on the second expected degree moment in
Model A when `0 < ddKappa p q`, `0 < ddTau p q`, and `ddTau p q ≠ ddKappa p q`. -/
theorem ddExpectedMoment_two_le_of_ddKappa_pos_of_ddTau_pos_ne {m₀ : ℕ} (hm₀ : 1 ≤ m₀) {p q r : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (G₀ : SimpleGraph (Fin m₀)) (hκ : 0 < ddKappa p q) (hτ : 0 < ddTau p q)
    (hτκ : ddTau p q ≠ ddKappa p q) :
    ∃ C > 0, ∀ m ≥ m₀,
      ddExpectedMoment G₀ p q r 2 m ≤ C * (m : ℝ) ^ max (ddTau p q) (ddKappa p q) := by
  obtain ⟨B₂, hB₂, hB₂_sum⟩ := exists_sum_Icc_rpow_le_const hτ
  obtain ⟨D₁, hD₁, hD₁_sum⟩ := rpow_one_add_sum_iteRate (ddTau p q - ddKappa p q)
  refine psi2_bound_of_ddKappa_pos hm₀ hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ G₀ hκ
    (fun m ↦ (m : ℝ) ^ max (ddTau p q) (ddKappa p q)) (by simp)
    (fun _ _ ↦ Real.rpow_pos_of_pos (by positivity) _) ⟨D₁ + B₂, by positivity, fun m hm ↦ ?_⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hb2 := mul_le_mul_of_nonneg_left (hB₂_sum m (by omega))
    (Real.rpow_nonneg hm_pos.le (ddTau p q))
  have hm_le_max : (m : ℝ) ^ ddTau p q ≤ (m : ℝ) ^ max (ddTau p q) (ddKappa p q) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ m by omega)) (le_max_left _ _)
  rw [Finset.sum_add_distrib, ← add_assoc, mul_add]
  rcases lt_or_gt_of_ne hτκ with hlt | hgt
  · have hd : (m : ℝ) ^ (ddTau p q - ddKappa p q) *
        (1 + ∑ j ∈ Finset.Icc 1 m, (j : ℝ) ^ (-1 - (ddTau p q - ddKappa p q))) ≤ D₁ := by
      simpa only [iteRate_of_neg (sub_neg.mpr hlt), mul_one] using hD₁_sum m (by omega)
    have hmul := mul_le_mul_of_nonneg_right hd (Real.rpow_nonneg hm_pos.le (ddKappa p q))
    rw [mul_right_comm, ← Real.rpow_add hm_pos, sub_add_cancel] at hmul
    have hbm : (m : ℝ) ^ ddTau p q * B₂ ≤ B₂ * (m : ℝ) ^ max (ddTau p q) (ddKappa p q) :=
      (mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left hm_le_max hB₂.le)
    rw [max_eq_right hlt.le] at hbm ⊢; linarith
  · have hd : (m : ℝ) ^ (ddTau p q - ddKappa p q) *
        (1 + ∑ j ∈ Finset.Icc 1 m, (j : ℝ) ^ (-1 - (ddTau p q - ddKappa p q))) ≤
        D₁ * (m : ℝ) ^ (ddTau p q - ddKappa p q) := by
      simpa only [iteRate_of_pos (sub_pos.mpr hgt)] using hD₁_sum m (by omega)
    have hmul := mul_le_mul_of_nonneg_right hd (Real.rpow_nonneg hm_pos.le (ddKappa p q))
    rw [mul_right_comm, ← Real.rpow_add hm_pos, mul_assoc, ← Real.rpow_add hm_pos,
      sub_add_cancel] at hmul
    rw [max_eq_left hgt.le]
    linarith [show (m : ℝ) ^ ddTau p q * B₂ = B₂ * (m : ℝ) ^ ddTau p q by ring]

/-- Power-logarithmic upper bound `ψ_2(m) ≤ C * m^τ * log m` on the second expected degree moment
in Model A when `0 < ddKappa p q`, `0 < ddTau p q`, and `ddTau p q = ddKappa p q`. -/
theorem ddExpectedMoment_two_le_of_ddKappa_pos_of_ddTau_pos_eq {m₀ : ℕ} (hm₀ : 1 ≤ m₀) {p q r : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (G₀ : SimpleGraph (Fin m₀)) (hκ : 0 < ddKappa p q) (hτ : 0 < ddTau p q)
    (hτκ : ddTau p q = ddKappa p q) :
    ∃ C > 0, ∀ m ≥ m₀, ddExpectedMoment G₀ p q r 2 m ≤ C * (m : ℝ) ^ ddTau p q * Real.log m := by
  obtain ⟨D₁, hD₁, hD₁_sum⟩ := rpow_one_add_sum_iteRate 0
  obtain ⟨B₂, hB₂, hB₂_sum⟩ := exists_sum_Icc_rpow_le_const hτ
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hmain : ∃ C > 0, ∀ m ≥ m₀,
      ddExpectedMoment G₀ p q r 2 m ≤ C * ((m : ℝ) ^ ddTau p q * Real.log m) := by
    refine psi2_bound_of_ddKappa_pos hm₀ hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ G₀ hκ
      (fun m ↦ (m : ℝ) ^ ddTau p q * Real.log m) (by simp)
      (fun m hm ↦ mul_pos (Real.rpow_pos_of_pos (by positivity) _)
        (Real.log_pos (by exact_mod_cast (show 1 < m by omega))))
      ⟨D₁ + B₂ / Real.log 2, by positivity, fun m hm ↦ ?_⟩
    have hd1 : 1 + ∑ j ∈ Finset.Icc 1 m, (j : ℝ) ^ (-1 - (ddTau p q - ddKappa p q)) ≤
        D₁ * Real.log m := by
      simpa only [hτκ, sub_self, iteRate_zero, Real.rpow_zero, one_mul] using hD₁_sum m (by omega)
    have hb2 : ∑ j ∈ Finset.Icc 1 m, (j : ℝ) ^ (-1 - ddTau p q) ≤
        (B₂ / Real.log 2) * Real.log m :=
      ((hB₂_sum m (by omega)).trans (le_mul_of_one_le_right hB₂.le
        (one_le_log_div_log_two (m := m) (by omega)))).trans_eq (by ring)
    rw [Finset.sum_add_distrib, ← add_assoc]
    exact (mul_le_mul_of_nonneg_left (add_le_add hd1 hb2)
      (Real.rpow_nonneg m.cast_nonneg _)).trans_eq (by ring)
  obtain ⟨C, hC, h⟩ := hmain; exact ⟨C, hC, fun m hm ↦ (h m hm).trans_eq (mul_assoc _ _ _).symm⟩

private lemma upgrade_psi2 {y : ℕ → ℝ} {m₀ d : ℕ} {β μ : ℝ} (hm₀ : 1 ≤ m₀) (hβ : β ≤ μ)
    (hd : d ≤ 2) (hb : ∃ C > 0, ∀ n ≥ m₀, y n ≤ C * ((n : ℝ) ^ β * (Real.log n) ^ d)) :
    ∃ C > 0, ∀ n ≥ m₀, y n ≤ C * ((n : ℝ) ^ μ * (1 + Real.log n) ^ 2) := by
  obtain ⟨C, hC, h⟩ := hb
  refine ⟨C, hC, fun n hn ↦ (h n hn).trans (mul_le_mul_of_nonneg_left ?_ hC.le)⟩
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (hm₀.trans hn)
  have hlg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
  exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hn1 hβ)
    (by interval_cases d <;> nlinarith) (pow_nonneg hlg d) (by positivity)

private lemma upgrade_rpow {y : ℕ → ℝ} {m₀ : ℕ} {β μ : ℝ} (hm₀ : 1 ≤ m₀) (hβ : β ≤ μ)
    (hb : ∃ C > 0, ∀ n ≥ m₀, y n ≤ C * (n : ℝ) ^ β) :
    ∃ C > 0, ∀ n ≥ m₀, y n ≤ C * ((n : ℝ) ^ μ * (1 + Real.log n) ^ 2) := by
  obtain ⟨C, hC, h⟩ := hb
  exact upgrade_psi2 (d := 0) hm₀ hβ (by omega) ⟨C, hC, fun n hn ↦ by simpa using h n hn⟩

private lemma upgrade_log {y : ℕ → ℝ} {m₀ : ℕ} {μ : ℝ} (hm₀ : 1 ≤ m₀) (h0 : 0 ≤ μ)
    (hb : ∃ C > 0, ∀ n ≥ m₀, y n ≤ C * Real.log n) :
    ∃ C > 0, ∀ n ≥ m₀, y n ≤ C * ((n : ℝ) ^ μ * (1 + Real.log n) ^ 2) := by
  obtain ⟨C, hC, h⟩ := hb
  exact upgrade_psi2 (β := 0) (d := 1) hm₀ h0 (by omega) ⟨C, hC, fun n hn ↦ by simpa using h n hn⟩

private lemma ddExpectedMoment_two_le_rpow_mul_sq_log {m₀ : ℕ} (hm₀ : 1 ≤ m₀) {p q r : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (G₀ : SimpleGraph (Fin m₀)) :
    ∃ C > 0, ∀ n ≥ m₀, ddExpectedMoment G₀ p q r 2 n ≤
      C * ((n : ℝ) ^ max 0 (max (ddTau p q) (ddKappa p q)) * (1 + Real.log n) ^ 2) := by
  let μ := max (0 : ℝ) (max (ddTau p q) (ddKappa p q)); have h0 : 0 ≤ μ := le_max_left _ _
  have hτ_le : ddTau p q ≤ μ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hκ_le : ddKappa p q ≤ μ := le_trans (le_max_right _ _) (le_max_right _ _)
  rcases lt_trichotomy (ddKappa p q) 0 with hκ | hκ | hκ
  · rcases lt_trichotomy (ddTau p q) 0 with hτ | hτ | hτ
    · obtain ⟨C, hC, h⟩ :=
        ddExpectedMoment_two_le_of_ddKappa_neg_of_ddTau_neg hm₀ hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ G₀ hκ hτ
      exact upgrade_rpow (β := 0) hm₀ h0 ⟨C, hC, fun n hn ↦ by simpa using h n hn⟩
    · exact upgrade_log hm₀ h0 (ddExpectedMoment_two_le_of_ddKappa_neg_of_ddTau_eq_zero
        hm₀ hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ G₀ hκ hτ)
    · exact upgrade_rpow hm₀ hτ_le
        (ddExpectedMoment_two_le_of_ddKappa_neg_of_ddTau_pos hm₀ hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ G₀ hκ hτ)
  · rcases lt_trichotomy (ddTau p q) 0 with hτ | hτ | hτ
    · exact upgrade_log hm₀ h0 (ddExpectedMoment_two_le_of_ddKappa_eq_zero_of_ddTau_neg
        hm₀ hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ G₀ hκ hτ)
    · obtain ⟨C, hC, h⟩ := ddExpectedMoment_two_le_of_ddKappa_eq_zero_of_ddTau_eq_zero
        hm₀ hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ G₀ hκ hτ
      exact upgrade_psi2 (β := 0) (d := 2) hm₀ h0 le_rfl ⟨C, hC, fun n hn ↦ by simpa using h n hn⟩
    · exact upgrade_rpow hm₀ hτ_le (ddExpectedMoment_two_le_of_ddKappa_eq_zero_of_ddTau_pos
        hm₀ hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ G₀ hκ hτ)
  · rcases le_or_gt (ddTau p q) 0 with hτ | hτ
    · exact upgrade_rpow hm₀ hκ_le (ddExpectedMoment_two_le_of_ddKappa_pos_of_ddTau_nonpos
        hm₀ hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ G₀ hκ hτ)
    · rcases eq_or_ne (ddTau p q) (ddKappa p q) with hτκ | hτκ
      · obtain ⟨C, hC, h⟩ := ddExpectedMoment_two_le_of_ddKappa_pos_of_ddTau_pos_eq
          hm₀ hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ G₀ hκ hτ hτκ
        exact upgrade_psi2 (d := 1) hm₀ hτ_le (by omega)
          ⟨C, hC, fun n hn ↦ by simpa [mul_assoc] using h n hn⟩
      · exact upgrade_rpow hm₀ (le_max_right _ _)
          (ddExpectedMoment_two_le_of_ddKappa_pos_of_ddTau_pos_ne
            hm₀ hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ G₀ hκ hτ hτκ)

/-- Combined isolated-vertex second-moment increment bound `𝔼[(N_{m, 0} - N_{m - 1, 0})^2] ≤
C̃ * m^{1 - δ}` for Model A whenever `ddTau p q < 1` and `0 < δ < min 1 (1 - max τ κ)`. -/
theorem exists_integral_sq_sub_modelADegreeCount_zero_le_rpow {m₀ : ℕ} (hm₀ : 1 ≤ m₀)
    {p q r δ : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hr₀ : 0 ≤ r)
    (hr₁ : r ≤ 1) (G₀ : SimpleGraph (Fin m₀)) (hτ : ddTau p q < 1) (hδ₀ : 0 < δ)
    (hδ₁ : δ < min 1 (1 - max (ddTau p q) (ddKappa p q))) :
    ∃ Ctilde > 0, ∀ m ≥ m₀ + 1,
      ∫ ω, ((modelADegreeCount G₀ m 0 ω : ℝ) - (modelADegreeCount G₀ (m - 1) 0 ω : ℝ)) ^ 2
        ∂modelAMeasure m₀ p q r ≤ Ctilde * (m : ℝ) ^ (1 - δ) := by
  obtain ⟨Cψ, hCψ, hψ₂⟩ :=
    ddExpectedMoment_two_le_rpow_mul_sq_log hm₀ hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ G₀
  let μ_exp := max (0 : ℝ) (max (ddTau p q) (ddKappa p q))
  have hmax_lt_one : max (ddTau p q) (ddKappa p q) < 1 :=
    max_lt hτ (ddKappa_lt_one_of_ddTau_lt_one hp₁ hτ)
  have hδ_lt_one : δ < 1 := lt_of_lt_of_le hδ₁ (min_le_left _ _)
  have hδ_lt_sub : δ < 1 - max (ddTau p q) (ddKappa p q) := lt_of_lt_of_le hδ₁ (min_le_right _ _)
  let s := min δ ((1 - δ) - μ_exp) / 2
  have hs_pos : 0 < s :=
    half_pos (lt_min hδ₀ (sub_pos.mpr (max_lt (by linarith) (by linarith [hmax_lt_one]))))
  have h2s_le : 2 * s ≤ (1 - δ) - μ_exp := by
    dsimp [s]; linarith [min_le_right δ ((1 - δ) - μ_exp)]
  let Ctilde := 5 * Cψ * (1 + 1 / s) ^ 2 + 5
  refine ⟨Ctilde, by positivity, fun m hm ↦ ?_⟩
  have hsq_int := integral_sq_sub_modelADegreeCount_zero_le hm₀ hm hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ G₀
  have hm_pred_ge : m₀ ≤ m - 1 := by omega
  have hx1 : (1 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (hm₀.trans hm_pred_ge)
  have hx_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := lt_of_lt_of_le zero_lt_one hx1
  have hlog_le : 1 + Real.log ((m - 1 : ℕ) : ℝ) ≤ (1 + 1 / s) * (((m - 1 : ℕ) : ℝ)) ^ s := by
    have hrp_ge : 1 ≤ (((m - 1 : ℕ) : ℝ)) ^ s := Real.one_le_rpow hx1 hs_pos.le
    have hsub := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos s)
    rw [Real.log_rpow hx_pos] at hsub
    have hdiv := (le_div_iff₀ hs_pos).mpr
      (by linarith : Real.log ((m - 1 : ℕ) : ℝ) * s ≤ (((m - 1 : ℕ) : ℝ)) ^ s - 1)
    rw [sub_div] at hdiv
    have hs_inv : 0 ≤ 1 / s := by positivity
    linarith [show (((m - 1 : ℕ) : ℝ)) ^ s + (((m - 1 : ℕ) : ℝ)) ^ s / s =
      (1 + 1 / s) * (((m - 1 : ℕ) : ℝ)) ^ s by ring]
  have hsq_log : (1 + Real.log ((m - 1 : ℕ) : ℝ)) ^ 2 ≤
      (1 + 1 / s) ^ 2 * (((m - 1 : ℕ) : ℝ)) ^ ((1 - δ) - μ_exp) := by
    calc (1 + Real.log ((m - 1 : ℕ) : ℝ)) ^ 2
        ≤ ((1 + 1 / s) * (((m - 1 : ℕ) : ℝ)) ^ s) ^ 2 :=
          pow_le_pow_left₀ (by linarith [Real.log_nonneg hx1]) hlog_le 2
      _ = (1 + 1 / s) ^ 2 * (((m - 1 : ℕ) : ℝ)) ^ (2 * s) := by
          rw [mul_pow, ← Real.rpow_natCast ((((m - 1 : ℕ) : ℝ)) ^ s) 2, ← Real.rpow_mul hx_pos.le]
          congr 2; ring
      _ ≤ (1 + 1 / s) ^ 2 * (((m - 1 : ℕ) : ℝ)) ^ ((1 - δ) - μ_exp) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 h2s_le) (by positivity)
  have hψ_bound : ddExpectedMoment G₀ p q r 2 (m - 1) ≤
      Cψ * (1 + 1 / s) ^ 2 * (m : ℝ) ^ (1 - δ) := by
    calc ddExpectedMoment G₀ p q r 2 (m - 1)
        ≤ Cψ * ((((m - 1 : ℕ) : ℝ)) ^ μ_exp *
            ((1 + 1 / s) ^ 2 * (((m - 1 : ℕ) : ℝ)) ^ ((1 - δ) - μ_exp))) :=
          (hψ₂ (m - 1) hm_pred_ge).trans (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsq_log (by positivity)) hCψ.le)
      _ = Cψ * (1 + 1 / s) ^ 2 * (((m - 1 : ℕ) : ℝ)) ^ (1 - δ) := by
          rw [show Cψ * ((((m - 1 : ℕ) : ℝ)) ^ μ_exp * ((1 + 1 / s) ^ 2 *
            (((m - 1 : ℕ) : ℝ)) ^ ((1 - δ) - μ_exp))) = Cψ * (1 + 1 / s) ^ 2 *
            ((((m - 1 : ℕ) : ℝ)) ^ μ_exp * (((m - 1 : ℕ) : ℝ)) ^ ((1 - δ) - μ_exp)) by ring,
            ← Real.rpow_add hx_pos]; congr 2; ring
      _ ≤ Cψ * (1 + 1 / s) ^ 2 * (m : ℝ) ^ (1 - δ) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hx_pos.le (Nat.cast_le.mpr (by omega)) (by linarith)) (by positivity)
  have hm_rpow_ge : 1 ≤ (m : ℝ) ^ (1 - δ) :=
    Real.one_le_rpow (Nat.one_le_cast.mpr (by omega)) (by linarith)
  have h5 : 5 * (1 - q) * ddExpectedMoment G₀ p q r 2 (m - 1) ≤
      5 * (Cψ * (1 + 1 / s) ^ 2 * (m : ℝ) ^ (1 - δ)) :=
    (mul_le_mul_of_nonneg_right (by linarith : 5 * (1 - q) ≤ 5)
      (ddExpectedMoment_nonneg G₀ p q r 2 (m - 1))).trans
      (mul_le_mul_of_nonneg_left hψ_bound (by norm_num))
  dsimp [Ctilde]; linarith

/-- Specialization of `exists_integral_sq_sub_modelADegreeCount_zero_le_rpow` to `p = 1`. -/
theorem exists_integral_sq_sub_modelADegreeCount_zero_le_rpow_of_p_eq_one {m₀ : ℕ} (hm₀ : 1 ≤ m₀)
    {q r δ : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (G₀ : SimpleGraph (Fin m₀)) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    ∃ Ctilde > 0, ∀ m ≥ m₀ + 1,
      ∫ ω, ((modelADegreeCount G₀ m 0 ω : ℝ) - (modelADegreeCount G₀ (m - 1) 0 ω : ℝ)) ^ 2
        ∂modelAMeasure m₀ 1 q r ≤ Ctilde * (m : ℝ) ^ (1 - δ) := by
  have hτ : ddTau 1 q ≤ 0 := by rw [ddTau_one_left]; linarith
  have hκ : ddKappa 1 q ≤ 0 := by rw [ddKappa_one_left]; linarith
  have hmax : max (ddTau 1 q) (ddKappa 1 q) ≤ 0 := max_le hτ hκ
  exact exists_integral_sq_sub_modelADegreeCount_zero_le_rpow hm₀ zero_le_one le_rfl
    hq₀ hq₁ hr₀ hr₁ G₀ (by linarith) hδ₀ (lt_min hδ₁ (by linarith))

end Papers.arxiv_2501_11077
