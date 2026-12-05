module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Jonathan Chapman, "Large-order
   perturbation theory of linear eigenvalue problems", arXiv:2509.14763,
   https://arxiv.org/abs/2509.14763. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_14763.BlackHoleFiniteCheck

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Nonlinear Recurrence Convergence for Section 2 (`arXiv:2509.14763`)

Global inductive majorant (`n ≥ 45`) and sharp Lyapunov squeeze `p(n, 2) / bhTemplate n 2 → 1` ⇒
`p(n, 1) / bhTemplate n 1 → 1` for the sign-normalized inner-region recurrence of Section 2.
-/

public section

noncomputable section

open Filter Finset Set Topology
open scoped Real

namespace Papers.arxiv_2509_14763

section SeqBounds

variable {p : ℕ → ℕ → ℝ}

private theorem p_abs_le_cap
    (hp11 : p 1 1 = 1 / 2)
    (hdiag : ∀ {n : ℕ}, 2 ≤ n → 2 * (n : ℝ) * p n n = (2 * (n : ℝ) - 3) * p (n - 1) (n - 1))
    (hint : ∀ {n j : ℕ}, 2 ≤ j → j ≤ n - 1 →
      2 * (j : ℝ) * p n j =
        ((j + 1 : ℕ) : ℝ) ^ 2 * p n (j + 1) + (2 * (j : ℝ) - 3) * p (n - 1) (j - 1) -
          (∑ r ∈ Finset.Icc 1 (n - j), p r 1 * p (n - 1 - r) (j - 1)) +
          ∑ r ∈ Finset.Icc 1 (n - j), p r 1 * p (n - r) j)
    (hone : ∀ {n : ℕ}, 2 ≤ n →
      2 * p n 1 = 4 * p n 2 + p (n - 1) 1 + ∑ r ∈ Finset.Icc 1 (n - 1), p r 1 * p (n - r) 1)
    (n : ℕ) (hn1 : 1 ≤ n) :
    (|p n 1| ≤ (18 / 5 : ℝ) * bhTemplate n 1) ∧
      (∀ j ∈ Finset.Icc 2 n, |p n j| ≤ 3 * bhTemplate n j) ∧
      (44 ≤ n → ∀ j ∈ Finset.Icc 2 n,
        |p n j| ≤ (1 + (9 / 10 : ℝ) * bhError n j) * bhTemplate n j) := by
  induction n using Nat.strongRecOn with
  | ind n ih_n =>
    by_cases hn44 : n ≤ 44
    · exact bhSeq_bounds_le44 hp11 hdiag hint hone hn1 hn44
    · have hn45 : 45 ≤ n := by omega
      have hp11_abs : |p 1 1| = bhTemplate 1 1 := by
        rw [hp11, bhTemplate_one_one]; norm_num
      have hbar : ∀ j, 2 ≤ j → j ≤ n →
          |p n j| ≤ (1 + (9 / 10 : ℝ) * bhError n j) * bhTemplate n j := by
        intro j hj2 hjn
        obtain ⟨d, hd⟩ : ∃ d, j = n - d := ⟨n - j, by omega⟩
        induction d generalizing j with
        | zero =>
          rw [Nat.sub_zero] at hd
          rw [hd, bhSeq_diag_eq hp11 hdiag hn1, bhError_diag,
            abs_of_pos (bhTemplate_pos (by omega) le_rfl)]
          ring_nf; exact le_rfl
        | succ d ih_d =>
          have hjn1 : j ≤ n - 1 := by omega
          have ht_pos : 0 < bhTemplate n j := bhTemplate_pos (by omega) hjn
          have h2j_pos : 0 < 2 * (j : ℝ) * bhTemplate n j := mul_pos (by positivity) ht_pos
          have htri := bhSeq_interior_abs_div_le hint hj2 hjn1
          have hnext : |p n (j + 1)| / bhTemplate n (j + 1) ≤
              1 + (9 / 10 : ℝ) * bhError n (j + 1) :=
            (div_le_iff₀ (bhTemplate_pos (by omega) (by omega))).mpr
              (ih_d (j := j + 1) (by omega) (by omega) (by omega))
          rw [← div_le_iff₀ ht_pos]
          rcases eq_or_lt_of_le hj2 with rfl | hj3
          · have hprev1 := (div_le_iff₀ (bhTemplate_pos le_rfl (by omega))).mpr
              (ih_n (n - 1) (by omega) (by omega)).1
            have hm_1 :
                (|p 1 1| * |p (n - 2) 1|) / (2 * ((2 : ℕ) : ℝ) * bhTemplate n 2) +
                  (|p 1 1| * |p (n - 1) 2|) / (2 * ((2 : ℕ) : ℝ) * bhTemplate n 2) ≤
                (18 / 5 : ℝ) *
                  ((bhTemplate 1 1 * bhTemplate (n - 2) 1) /
                      (2 * ((2 : ℕ) : ℝ) * bhTemplate n 2) +
                    (bhTemplate 1 1 * bhTemplate (n - 1) 2) /
                      (2 * ((2 : ℕ) : ℝ) * bhTemplate n 2)) := by
              rw [hp11_abs]
              have hb1 := (ih_n (n - 2) (by omega) (by omega)).1
              have hb2 : |p (n - 1) 2| ≤ (18 / 5 : ℝ) * bhTemplate (n - 1) 2 :=
                ((ih_n (n - 1) (by omega) (by omega)).2.1 2
                  (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)).trans
                  (mul_le_mul_of_nonneg_right (by norm_num)
                    (bhTemplate_pos (by omega) (by omega)).le)
              have hm1 := div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hb1 (bhTemplate_pos le_rfl le_rfl).le) h2j_pos.le
              have hm2 := div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hb2 (bhTemplate_pos le_rfl le_rfl).le) h2j_pos.le
              linarith [show (bhTemplate 1 1 * ((18 / 5 : ℝ) * bhTemplate (n - 2) 1)) /
                    (2 * ((2 : ℕ) : ℝ) * bhTemplate n 2) +
                  (bhTemplate 1 1 * ((18 / 5 : ℝ) * bhTemplate (n - 1) 2)) /
                    (2 * ((2 : ℕ) : ℝ) * bhTemplate n 2) =
                (18 / 5 : ℝ) *
                  ((bhTemplate 1 1 * bhTemplate (n - 2) 1) /
                      (2 * ((2 : ℕ) : ℝ) * bhTemplate n 2) +
                    (bhTemplate 1 1 * bhTemplate (n - 1) 2) /
                      (2 * ((2 : ℕ) : ℝ) * bhTemplate n 2)) by ring]
            have hrest_2 :
                (∑ r ∈ Finset.Icc 2 (n - 2), |p r 1| * |p (n - 1 - r) 1|) /
                  (2 * ((2 : ℕ) : ℝ) * bhTemplate n 2) +
                (∑ r ∈ Finset.Icc 2 (n - 2), |p r 1| * |p (n - r) 2|) /
                  (2 * ((2 : ℕ) : ℝ) * bhTemplate n 2) ≤
                (18 / 5 : ℝ) ^ 2 *
                  ((∑ r ∈ Finset.Icc 2 (n - 2), bhTemplate r 1 * bhTemplate (n - 1 - r) 1) /
                      (2 * ((2 : ℕ) : ℝ) * bhTemplate n 2) +
                    (∑ r ∈ Finset.Icc 2 (n - 2), bhTemplate r 1 * bhTemplate (n - r) 2) /
                      (2 * ((2 : ℕ) : ℝ) * bhTemplate n 2)) := by
              have hs1 :
                  ∑ r ∈ Finset.Icc 2 (n - 2), |p r 1| * |p (n - 1 - r) 1| ≤
                    (18 / 5 : ℝ) ^ 2 *
                      ∑ r ∈ Finset.Icc 2 (n - 2), bhTemplate r 1 * bhTemplate (n - 1 - r) 1 := by
                rw [Finset.mul_sum]
                refine Finset.sum_le_sum fun r hr ↦ ?_
                rw [Finset.mem_Icc] at hr
                exact (mul_le_mul (ih_n r (by omega) (by omega)).1
                  (ih_n (n - 1 - r) (by omega) (by omega)).1
                  (abs_nonneg _)
                  (mul_nonneg (by norm_num) (bhTemplate_pos le_rfl (by omega)).le)).trans_eq
                  (by ring)
              have hs2 :
                  ∑ r ∈ Finset.Icc 2 (n - 2), |p r 1| * |p (n - r) 2| ≤
                    (18 / 5 : ℝ) ^ 2 *
                      ∑ r ∈ Finset.Icc 2 (n - 2), bhTemplate r 1 * bhTemplate (n - r) 2 := by
                rw [Finset.mul_sum]
                refine Finset.sum_le_sum fun r hr ↦ ?_
                rw [Finset.mem_Icc] at hr
                have hb2 : |p (n - r) 2| ≤ (18 / 5 : ℝ) * bhTemplate (n - r) 2 :=
                  ((ih_n (n - r) (by omega) (by omega)).2.1 2
                    (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)).trans
                    (mul_le_mul_of_nonneg_right (by norm_num)
                      (bhTemplate_pos (by omega) (by omega)).le)
                exact (mul_le_mul (ih_n r (by omega) (by omega)).1 hb2
                  (abs_nonneg _)
                  (mul_nonneg (by norm_num) (bhTemplate_pos le_rfl (by omega)).le)).trans_eq
                  (by ring)
              have hd1 := div_le_div_of_nonneg_right hs1 h2j_pos.le
              have hd2 := div_le_div_of_nonneg_right hs2 h2j_pos.le
              linarith [show ((18 / 5 : ℝ) ^ 2 *
                    ∑ r ∈ Finset.Icc 2 (n - 2), bhTemplate r 1 * bhTemplate (n - 1 - r) 1) /
                  (2 * ((2 : ℕ) : ℝ) * bhTemplate n 2) +
                ((18 / 5 : ℝ) ^ 2 *
                    ∑ r ∈ Finset.Icc 2 (n - 2), bhTemplate r 1 * bhTemplate (n - r) 2) /
                  (2 * ((2 : ℕ) : ℝ) * bhTemplate n 2) =
                (18 / 5 : ℝ) ^ 2 *
                  ((∑ r ∈ Finset.Icc 2 (n - 2), bhTemplate r 1 * bhTemplate (n - 1 - r) 1) /
                      (2 * ((2 : ℕ) : ℝ) * bhTemplate n 2) +
                    (∑ r ∈ Finset.Icc 2 (n - 2), bhTemplate r 1 * bhTemplate (n - r) 2) /
                      (2 * ((2 : ℕ) : ℝ) * bhTemplate n 2)) by ring]
            have hw1 := mul_le_mul_of_nonneg_left hnext (bhWeight₁_pos le_rfl hjn1).le
            have hw2 := mul_le_mul_of_nonneg_left hprev1 (bhWeight₂_pos le_rfl hjn1).le
            have hcap := bhCap_step_ge45_j2 hn45
            linarith [htri, hw1, hw2, hm_1, hrest_2, hcap]
          · have hprev_bar : |p (n - 1) (j - 1)| / bhTemplate (n - 1) (j - 1) ≤
                1 + (9 / 10 : ℝ) * bhError (n - 1) (j - 1) :=
              (div_le_iff₀ (bhTemplate_pos (by omega) (by omega))).mpr
                ((ih_n (n - 1) (by omega) (by omega)).2.2 (by omega) (j - 1)
                  (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
            have hm_1 :
                (|p 1 1| * |p (n - 2) (j - 1)|) / (2 * (j : ℝ) * bhTemplate n j) +
                  (|p 1 1| * |p (n - 1) j|) / (2 * (j : ℝ) * bhTemplate n j) ≤
                (3 : ℝ) *
                  ((bhTemplate 1 1 * bhTemplate (n - 2) (j - 1)) /
                      (2 * (j : ℝ) * bhTemplate n j) +
                    (bhTemplate 1 1 * bhTemplate (n - 1) j) /
                      (2 * (j : ℝ) * bhTemplate n j)) := by
              rw [hp11_abs]
              have hb1 := (ih_n (n - 2) (by omega) (by omega)).2.1 (j - 1)
                (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
              have hb2 := (ih_n (n - 1) (by omega) (by omega)).2.1 j
                (Finset.mem_Icc.mpr ⟨by omega, hjn1⟩)
              have hm1 := div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hb1 (bhTemplate_pos le_rfl le_rfl).le) h2j_pos.le
              have hm2 := div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hb2 (bhTemplate_pos le_rfl le_rfl).le) h2j_pos.le
              linarith [show (bhTemplate 1 1 * (3 * bhTemplate (n - 2) (j - 1))) /
                    (2 * (j : ℝ) * bhTemplate n j) +
                  (bhTemplate 1 1 * (3 * bhTemplate (n - 1) j)) /
                    (2 * (j : ℝ) * bhTemplate n j) =
                (3 : ℝ) *
                  ((bhTemplate 1 1 * bhTemplate (n - 2) (j - 1)) /
                      (2 * (j : ℝ) * bhTemplate n j) +
                    (bhTemplate 1 1 * bhTemplate (n - 1) j) /
                      (2 * (j : ℝ) * bhTemplate n j)) by ring]
            have hrest_ge3 :
                (∑ r ∈ Finset.Icc 2 (n - j), |p r 1| * |p (n - 1 - r) (j - 1)|) /
                  (2 * (j : ℝ) * bhTemplate n j) +
                (∑ r ∈ Finset.Icc 2 (n - j), |p r 1| * |p (n - r) j|) /
                  (2 * (j : ℝ) * bhTemplate n j) ≤
                (18 / 5 : ℝ) * (3 : ℝ) *
                  ((∑ r ∈ Finset.Icc 2 (n - j), bhTemplate r 1 * bhTemplate (n - 1 - r) (j - 1)) /
                      (2 * (j : ℝ) * bhTemplate n j) +
                    (∑ r ∈ Finset.Icc 2 (n - j), bhTemplate r 1 * bhTemplate (n - r) j) /
                      (2 * (j : ℝ) * bhTemplate n j)) := by
              have hs1 :
                  ∑ r ∈ Finset.Icc 2 (n - j), |p r 1| * |p (n - 1 - r) (j - 1)| ≤
                    (18 / 5 : ℝ) * 3 *
                      ∑ r ∈ Finset.Icc 2 (n - j),
                        bhTemplate r 1 * bhTemplate (n - 1 - r) (j - 1) := by
                rw [Finset.mul_sum]
                refine Finset.sum_le_sum fun r hr ↦ ?_
                rw [Finset.mem_Icc] at hr
                exact (mul_le_mul (ih_n r (by omega) (by omega)).1
                  ((ih_n (n - 1 - r) (by omega) (by omega)).2.1 (j - 1)
                    (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
                  (abs_nonneg _)
                  (mul_nonneg (by norm_num) (bhTemplate_pos le_rfl (by omega)).le)).trans_eq
                  (by ring)
              have hs2 :
                  ∑ r ∈ Finset.Icc 2 (n - j), |p r 1| * |p (n - r) j| ≤
                    (18 / 5 : ℝ) * 3 *
                      ∑ r ∈ Finset.Icc 2 (n - j), bhTemplate r 1 * bhTemplate (n - r) j := by
                rw [Finset.mul_sum]
                refine Finset.sum_le_sum fun r hr ↦ ?_
                rw [Finset.mem_Icc] at hr
                exact (mul_le_mul (ih_n r (by omega) (by omega)).1
                  ((ih_n (n - r) (by omega) (by omega)).2.1 j
                    (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
                  (abs_nonneg _)
                  (mul_nonneg (by norm_num) (bhTemplate_pos le_rfl (by omega)).le)).trans_eq
                  (by ring)
              have hd1 := div_le_div_of_nonneg_right hs1 h2j_pos.le
              have hd2 := div_le_div_of_nonneg_right hs2 h2j_pos.le
              linarith [show ((18 / 5 : ℝ) * 3 *
                    ∑ r ∈ Finset.Icc 2 (n - j), bhTemplate r 1 * bhTemplate (n - 1 - r) (j - 1)) /
                  (2 * (j : ℝ) * bhTemplate n j) +
                ((18 / 5 : ℝ) * 3 *
                    ∑ r ∈ Finset.Icc 2 (n - j), bhTemplate r 1 * bhTemplate (n - r) j) /
                  (2 * (j : ℝ) * bhTemplate n j) =
                (18 / 5 : ℝ) * (3 : ℝ) *
                  ((∑ r ∈ Finset.Icc 2 (n - j), bhTemplate r 1 * bhTemplate (n - 1 - r) (j - 1)) /
                      (2 * (j : ℝ) * bhTemplate n j) +
                    (∑ r ∈ Finset.Icc 2 (n - j), bhTemplate r 1 * bhTemplate (n - r) j) /
                      (2 * (j : ℝ) * bhTemplate n j)) by ring]
            have hw1 := mul_le_mul_of_nonneg_left hnext (bhWeight₁_pos hj2 hjn1).le
            have hw2 := mul_le_mul_of_nonneg_left hprev_bar (bhWeight₂_pos hj2 hjn1).le
            have hcap := bhCap_step_ge45_j_ge3 hn45 hj3 hjn1
            linarith [htri, hw1, hw2, hm_1, hrest_ge3, hcap]
      have hge2_3 : ∀ j ∈ Finset.Icc 2 n, |p n j| ≤ 3 * bhTemplate n j := by
        intro j hj
        rw [Finset.mem_Icc] at hj
        exact (hbar j hj.1 hj.2).trans
          (mul_le_mul_of_nonneg_right (bhError_le_of_ge45 hn45 hj.1 hj.2)
            (bhTemplate_pos (by omega) hj.2).le)
      refine ⟨?_, hge2_3, fun _ j hj ↦ ?_⟩
      · have hrec := bhSeq_one_rec_ge3 hp11 hone (by omega : 3 ≤ n)
        have ht1_pos : 0 < bhTemplate n 1 := bhTemplate_pos le_rfl hn1
        have h2t1_pos : 0 < 2 * bhTemplate n 1 := mul_pos zero_lt_two ht1_pos
        have habs_lhs : 2 * |p n 1| ≤
            4 * |p n 2| + 2 * |p (n - 1) 1| +
              ∑ r ∈ Finset.Icc 2 (n - 2), |p r 1| * |p (n - r) 1| := by
          have hl : |2 * p n 1| = 2 * |p n 1| := by rw [abs_mul, abs_of_pos zero_lt_two]
          have h4p : |4 * p n 2| = 4 * |p n 2| := by rw [abs_mul, abs_of_pos zero_lt_four]
          have h2p : |2 * p (n - 1) 1| = 2 * |p (n - 1) 1| := by
            rw [abs_mul, abs_of_pos zero_lt_two]
          have hs_abs :
              |∑ r ∈ Finset.Icc 2 (n - 2), p r 1 * p (n - r) 1| ≤
                ∑ r ∈ Finset.Icc 2 (n - 2), |p r 1| * |p (n - r) 1| :=
            (Finset.abs_sum_le_sum_abs _ _).trans_eq
              (Finset.sum_congr rfl fun r _ ↦ abs_mul _ _)
          rw [← hl, hrec]
          linarith [abs_add_le (4 * p n 2 + 2 * p (n - 1) 1)
            (∑ r ∈ Finset.Icc 2 (n - 2), p r 1 * p (n - r) 1),
            abs_add_le (4 * p n 2) (2 * p (n - 1) 1), h4p, h2p, hs_abs]
        have hdiv := div_le_div_of_nonneg_right habs_lhs h2t1_pos.le
        have hrat := bhJ1_ratios_eq (n := n) (by omega)
        have hn_ge : (45 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn45
        have hb2 := hge2_3 2 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
        have hb_prev := (ih_n (n - 1) (by omega) (by omega)).1
        have ht_21 : (4 * |p n 2|) / (2 * bhTemplate n 1) ≤ 3 := by
          have h1 : (4 * |p n 2|) / (2 * bhTemplate n 1) ≤
              ((2 * bhTemplate n 2) / bhTemplate n 1) * 3 :=
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb2 zero_le_four)
              h2t1_pos.le).trans_eq (by ring)
          rw [hrat.1] at h1
          have hr1_le :
              (8 * (n : ℝ) ^ 2 - 16 * (n : ℝ) + 8) / (8 * (n : ℝ) ^ 2 - 14 * (n : ℝ) + 5) ≤ 1 := by
            rw [div_le_one (by nlinarith)]; nlinarith
          nlinarith
        have ht_n1 : (2 * |p (n - 1) 1|) / (2 * bhTemplate n 1) ≤ 9 / 50 := by
          have h1 : (2 * |p (n - 1) 1|) / (2 * bhTemplate n 1) ≤
              2 * (bhTemplate (n - 1) 1 / (2 * bhTemplate n 1)) * (18 / 5 : ℝ) :=
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb_prev zero_le_two)
              h2t1_pos.le).trans_eq (by ring)
          rw [hrat.2] at h1
          have hr2_le :
              (8 * ((n : ℝ) - 1) * (2 * (n : ℝ) - 3)) /
                ((2 * (n : ℝ) - 1) * (4 * (n : ℝ) - 5) * (4 * (n : ℝ) - 7)) ≤ 1 / 40 := by
            have hd_pos : 0 < (2 * (n : ℝ) - 1) * (4 * (n : ℝ) - 5) * (4 * (n : ℝ) - 7) :=
              mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
            rw [div_le_div_iff₀ hd_pos (by norm_num)]
            have hu : 0 ≤ (n : ℝ) - 45 := by linarith
            have hid :
                (2 * (n : ℝ) - 1) * (4 * (n : ℝ) - 5) * (4 * (n : ℝ) - 7) -
                  40 * (8 * ((n : ℝ) - 1) * (2 * (n : ℝ) - 3)) =
                32 * ((n : ℝ) - 45) ^ 3 + 3568 * ((n : ℝ) - 45) ^ 2 +
                  128438 * ((n : ℝ) - 45) + 1469515 := by ring
            linarith only [hid, show (0 : ℝ) ≤ 32 * ((n : ℝ) - 45) ^ 3 +
              3568 * ((n : ℝ) - 45) ^ 2 + 128438 * ((n : ℝ) - 45) + 1469515 by positivity]
          linarith
        have ht_int :
            (∑ r ∈ Finset.Icc 2 (n - 2), |p r 1| * |p (n - r) 1|) / (2 * bhTemplate n 1) ≤
              1 / 100 := by
          have hsum_le :
              ∑ r ∈ Finset.Icc 2 (n - 2), |p r 1| * |p (n - r) 1| ≤
                (18 / 5 : ℝ) ^ 2 *
                  ∑ r ∈ Finset.Icc 2 (n - 2), bhTemplate r 1 * bhTemplate (n - r) 1 := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun r hr ↦ ?_
            rw [Finset.mem_Icc] at hr
            exact (mul_le_mul (ih_n r (by omega) (by omega)).1
              (ih_n (n - r) (by omega) (by omega)).1
              (abs_nonneg _)
              (mul_nonneg (by norm_num) (bhTemplate_pos le_rfl (by omega)).le)).trans_eq (by ring)
          have h1 := (div_le_div_of_nonneg_right hsum_le h2t1_pos.le).trans_eq
            (mul_div_assoc _ _ _)
          have h2 := h1.trans (mul_le_mul_of_nonneg_left (bhS1_int_le (by omega)) (by positivity))
          refine h2.trans ?_
          rw [show (18 / 5 : ℝ) ^ 2 * (1 / (((n : ℝ) - 1) * ((n : ℝ) - 2))) =
            (324 / 25 : ℝ) / (((n : ℝ) - 1) * ((n : ℝ) - 2)) by ring,
            div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by norm_num)]
          nlinarith
        have hl_eq : (2 * |p n 1|) / (2 * bhTemplate n 1) = |p n 1| / bhTemplate n 1 := by
          field_simp [ht1_pos.ne']
        have hr_eq :
            (4 * |p n 2| + 2 * |p (n - 1) 1| +
              ∑ r ∈ Finset.Icc 2 (n - 2), |p r 1| * |p (n - r) 1|) / (2 * bhTemplate n 1) =
            (4 * |p n 2|) / (2 * bhTemplate n 1) +
              (2 * |p (n - 1) 1|) / (2 * bhTemplate n 1) +
              (∑ r ∈ Finset.Icc 2 (n - 2), |p r 1| * |p (n - r) 1|) /
                (2 * bhTemplate n 1) := by ring
        rw [hl_eq, hr_eq] at hdiv
        rw [← div_le_iff₀ ht1_pos]
        linarith
      · rw [Finset.mem_Icc] at hj
        exact hbar j hj.1 hj.2

private lemma bhRest_conv_le
    (hcap_all : ∀ k i, 1 ≤ i → i ≤ k → |p k i| ≤ (18 / 5 : ℝ) * bhTemplate k i)
    {n j : ℕ} (hn6 : 6 ≤ n) (hj2 : 2 ≤ j) (hjn1 : j ≤ n - 1) :
    (∑ r ∈ Finset.Icc 2 (n - j), |p r 1| * |p (n - 1 - r) (j - 1)|) /
        (2 * (j : ℝ) * bhTemplate n j) +
      (∑ r ∈ Finset.Icc 2 (n - j), |p r 1| * |p (n - r) j|) /
        (2 * (j : ℝ) * bhTemplate n j) ≤
      18 / (((2 * n - j : ℕ) : ℝ) * ((j : ℝ) - 1)) := by
  set S := 2 * n - j
  have hS_ge : (7 : ℝ) ≤ (S : ℝ) := Nat.ofNat_le_cast.mpr (by omega)
  have hS_pos : (0 : ℝ) < (S : ℝ) := by linarith
  have hj_ge : (2 : ℝ) ≤ (j : ℝ) := Nat.ofNat_le_cast.mpr hj2
  have hn_ge : (6 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn6
  have ht_pos : 0 < bhTemplate n j := bhTemplate_pos (by omega) (by omega)
  have h2j_pos : 0 < 2 * (j : ℝ) * bhTemplate n j := mul_pos (by positivity) ht_pos
  by_cases hm2 : 2 ≤ n - j
  · have hs1 :
        ∑ r ∈ Finset.Icc 2 (n - j), |p r 1| * |p (n - 1 - r) (j - 1)| ≤
          (18 / 5 : ℝ) ^ 2 *
            ∑ r ∈ Finset.Icc 2 (n - j),
              bhTemplate r 1 * bhTemplate (n - 1 - r) (j - 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun r hr ↦ ?_
      rw [Finset.mem_Icc] at hr
      exact (mul_le_mul (hcap_all r 1 le_rfl (by omega))
        (hcap_all (n - 1 - r) (j - 1) (by omega) (by omega))
        (abs_nonneg _)
        (mul_nonneg (by norm_num) (bhTemplate_pos le_rfl (by omega)).le)).trans_eq (by ring)
    have hs2 :
        ∑ r ∈ Finset.Icc 2 (n - j), |p r 1| * |p (n - r) j| ≤
          (18 / 5 : ℝ) ^ 2 *
            ∑ r ∈ Finset.Icc 2 (n - j), bhTemplate r 1 * bhTemplate (n - r) j := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun r hr ↦ ?_
      rw [Finset.mem_Icc] at hr
      exact (mul_le_mul (hcap_all r 1 le_rfl (by omega))
        (hcap_all (n - r) j (by omega) (by omega))
        (abs_nonneg _)
        (mul_nonneg (by norm_num) (bhTemplate_pos le_rfl (by omega)).le)).trans_eq (by ring)
    have hd1 := (div_le_div_of_nonneg_right hs1 h2j_pos.le).trans_eq (mul_div_assoc _ _ _)
    have hd2 := (div_le_div_of_nonneg_right hs2 h2j_pos.le).trans_eq (mul_div_assoc _ _ _)
    have hsm := bhSm_rest_le (by omega) hj2 hjn1
    have hsp := bhSp_rest_le (by omega) hj2 hjn1
    have hc1 : (3 : ℝ) / ((n : ℝ) - 3) ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    have hc2 : (45 / 32 : ℝ) / ((n : ℝ) - 2) ≤ 45 / 128 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have hd_nn : (0 : ℝ) ≤ 1 / ((S : ℝ) * ((j : ℝ) - 1)) :=
      div_nonneg zero_le_one (mul_nonneg hS_pos.le (by linarith))
    have hc1m := mul_le_mul_of_nonneg_right hc1 hd_nn
    have hc2m := mul_le_mul_of_nonneg_right hc2 hd_nn
    have h173 :
        1 * (1 / ((S : ℝ) * ((j : ℝ) - 1))) +
          (45 / 128 : ℝ) * (1 / ((S : ℝ) * ((j : ℝ) - 1))) =
        (173 / 128 : ℝ) / ((S : ℝ) * ((j : ℝ) - 1)) := by ring
    have hsum_c :
        (3 : ℝ) / ((n : ℝ) - 3) * (1 / ((S : ℝ) * ((j : ℝ) - 1))) +
          (45 / 32 : ℝ) / ((n : ℝ) - 2) * (1 / ((S : ℝ) * ((j : ℝ) - 1))) ≤
        (173 / 128 : ℝ) / ((S : ℝ) * ((j : ℝ) - 1)) := by
      linarith only [hc1m, hc2m, h173]
    have htot :
        (18 / 5 : ℝ) ^ 2 *
          ((∑ r ∈ Finset.Icc 2 (n - j), bhTemplate r 1 * bhTemplate (n - 1 - r) (j - 1)) /
              (2 * (j : ℝ) * bhTemplate n j) +
            (∑ r ∈ Finset.Icc 2 (n - j), bhTemplate r 1 * bhTemplate (n - r) j) /
              (2 * (j : ℝ) * bhTemplate n j)) ≤
          18 / ((S : ℝ) * ((j : ℝ) - 1)) := by
      refine (mul_le_mul_of_nonneg_left ((add_le_add hsm hsp).trans hsum_c)
        (by positivity : (0 : ℝ) ≤ (18 / 5 : ℝ) ^ 2)).trans ?_
      rw [show (18 / 5 : ℝ) ^ 2 * ((173 / 128 : ℝ) / ((S : ℝ) * ((j : ℝ) - 1))) =
        (14013 / 800 : ℝ) / ((S : ℝ) * ((j : ℝ) - 1)) by ring]
      exact div_le_div_of_nonneg_right (by norm_num) (mul_nonneg hS_pos.le (by linarith))
    have hlin_eq :
        (18 / 5 : ℝ) ^ 2 *
            ((∑ r ∈ Finset.Icc 2 (n - j), bhTemplate r 1 * bhTemplate (n - 1 - r) (j - 1)) /
              (2 * (j : ℝ) * bhTemplate n j)) +
          (18 / 5 : ℝ) ^ 2 *
            ((∑ r ∈ Finset.Icc 2 (n - j), bhTemplate r 1 * bhTemplate (n - r) j) /
              (2 * (j : ℝ) * bhTemplate n j)) =
          (18 / 5 : ℝ) ^ 2 *
            ((∑ r ∈ Finset.Icc 2 (n - j), bhTemplate r 1 * bhTemplate (n - 1 - r) (j - 1)) /
                (2 * (j : ℝ) * bhTemplate n j) +
              (∑ r ∈ Finset.Icc 2 (n - j), bhTemplate r 1 * bhTemplate (n - r) j) /
                (2 * (j : ℝ) * bhTemplate n j)) := by ring
    linarith only [hd1, hd2, htot, hlin_eq]
  · have hempty : Finset.Icc 2 (n - j) = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hempty]; simp only [Finset.sum_empty, zero_div, add_zero]
    exact div_nonneg (by norm_num) (mul_nonneg hS_pos.le (by linarith))

private theorem p_sub_template_le
    (hp11 : p 1 1 = 1 / 2)
    (hdiag : ∀ {n : ℕ}, 2 ≤ n → 2 * (n : ℝ) * p n n = (2 * (n : ℝ) - 3) * p (n - 1) (n - 1))
    (hint : ∀ {n j : ℕ}, 2 ≤ j → j ≤ n - 1 →
      2 * (j : ℝ) * p n j =
        ((j + 1 : ℕ) : ℝ) ^ 2 * p n (j + 1) + (2 * (j : ℝ) - 3) * p (n - 1) (j - 1) -
          (∑ r ∈ Finset.Icc 1 (n - j), p r 1 * p (n - 1 - r) (j - 1)) +
          ∑ r ∈ Finset.Icc 1 (n - j), p r 1 * p (n - r) j)
    (hone : ∀ {n : ℕ}, 2 ≤ n →
      2 * p n 1 = 4 * p n 2 + p (n - 1) 1 + ∑ r ∈ Finset.Icc 1 (n - 1), p r 1 * p (n - r) 1)
    {n j : ℕ} (hj2 : 2 ≤ j) (hjn : j ≤ n) :
    |p n j / bhTemplate n j - 1| ≤ 36 * bhError n j := by
  have hcap_all : ∀ k i, 1 ≤ i → i ≤ k → |p k i| ≤ (18 / 5 : ℝ) * bhTemplate k i := by
    intro k i hi1 hik
    have hc := p_abs_le_cap hp11 hdiag hint hone k (by omega)
    rcases eq_or_lt_of_le hi1 with rfl | hi2
    · exact hc.1
    · exact (hc.2.1 i (Finset.mem_Icc.mpr ⟨hi2, hik⟩)).trans
        (mul_le_mul_of_nonneg_right (by norm_num) (bhTemplate_pos hi1 hik).le)
  induction n using Nat.strongRecOn generalizing j with
  | ind n ih_n =>
    obtain ⟨d, hd⟩ : ∃ d, j = n - d := ⟨n - j, by omega⟩
    induction d generalizing j with
    | zero =>
      rw [Nat.sub_zero] at hd
      rw [hd, bhSeq_diag_eq hp11 hdiag (by omega), div_self (bhTemplate_pos (by omega) le_rfl).ne',
        sub_self, abs_zero, bhError_diag, mul_zero]
    | succ d ih_d =>
      have hjn1 : j ≤ n - 1 := by omega
      by_cases hn5 : n ≤ 5
      · have h1 : |p n j / bhTemplate n j - 1| ≤ 4 := by
          have hb := (p_abs_le_cap hp11 hdiag hint hone n (by omega)).2.1 j
            (Finset.mem_Icc.mpr ⟨hj2, hjn⟩)
          have hdiv := (div_le_iff₀ (bhTemplate_pos (by omega) hjn)).mpr hb
          have habs_div : |p n j / bhTemplate n j| = |p n j| / bhTemplate n j := by
            rw [abs_div, abs_of_pos (bhTemplate_pos (by omega) hjn)]
          have htri := (abs_sub (p n j / bhTemplate n j) 1).trans_eq (by rw [habs_div, abs_one])
          linarith
        set S := 2 * n - j
        have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr (by omega)
        have hsqS : Real.sqrt (S : ℝ) ≤ 3 := by
          rw [Real.sqrt_le_iff]; refine ⟨by norm_num, ?_⟩
          have : (S : ℝ) ≤ 9 := by exact_mod_cast (show S ≤ 9 by omega)
          linarith
        have hqS : qroot (S : ℝ) ≤ 2 := by
          refine le_of_pow_le_pow_left₀ (by omega : 4 ≠ 0) (by norm_num) ?_
          rw [qroot_pow_four hS_pos.le]
          have : (S : ℝ) ≤ 16 := by exact_mod_cast (show S ≤ 16 by omega)
          linarith
        have hden_le : Real.sqrt (S : ℝ) * qroot (S : ℝ) ≤ 6 :=
          (mul_le_mul hsqS hqS (qroot_nonneg _) (by norm_num)).trans_eq (by norm_num)
        have hden_pos : 0 < Real.sqrt (S : ℝ) * qroot (S : ℝ) :=
          mul_pos (Real.sqrt_pos.mpr hS_pos) (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hS_pos))
        have hsqm : (1 : ℝ) ≤ Real.sqrt ((n - j : ℕ) : ℝ) := by
          rw [Real.le_sqrt zero_le_one (Nat.cast_nonneg _)]; norm_num; omega
        have ht1 : (2 / 3 : ℝ) ≤
            (4 * Real.sqrt ((n - j : ℕ) : ℝ)) / (Real.sqrt (S : ℝ) * qroot (S : ℝ)) := by
          rw [le_div_iff₀ hden_pos]; linarith
        have hd_nn : 0 ≤ (2 * (harmonicReal (n - 1) - harmonicReal (j - 1))) / Real.sqrt (S : ℝ) :=
          div_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr (harmonicReal_mono (by omega))))
            (Real.sqrt_nonneg _)
        rw [bhError_def]
        change _ ≤ 36 *
          ((4 * Real.sqrt ((n - j : ℕ) : ℝ)) / (Real.sqrt (S : ℝ) * qroot (S : ℝ)) +
            (2 * (harmonicReal (n - 1) - harmonicReal (j - 1))) / Real.sqrt (S : ℝ))
        linarith
      · have hn6 : 6 ≤ n := by omega
        set S := 2 * n - j
        have hS_ge : (7 : ℝ) ≤ (S : ℝ) := Nat.ofNat_le_cast.mpr (by omega)
        have hS_pos : (0 : ℝ) < (S : ℝ) := by linarith
        have hj_ge : (2 : ℝ) ≤ (j : ℝ) := Nat.ofNat_le_cast.mpr hj2
        have hn_ge : (6 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn6
        have ht_pos : 0 < bhTemplate n j := bhTemplate_pos (by omega) hjn
        have h2j_pos : 0 < 2 * (j : ℝ) * bhTemplate n j := mul_pos (by positivity) ht_pos
        have hrec := hint hj2 hjn1
        have hIcc_m : Finset.Icc 1 (n - j) = insert 1 (Finset.Icc 2 (n - j)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc_m, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
          show n - 1 - 1 = n - 2 by omega] at hrec
        have herr_id :
            p n j / bhTemplate n j - 1 =
              bhWeight₁ n j * (p n (j + 1) / bhTemplate n (j + 1) - 1) +
                bhWeight₂ n j * (p (n - 1) (j - 1) / bhTemplate (n - 1) (j - 1) - 1) +
                (bhWeight₁ n j + bhWeight₂ n j - 1) -
                (p 1 1 * p (n - 2) (j - 1)) / (2 * (j : ℝ) * bhTemplate n j) +
                (p 1 1 * p (n - 1) j) / (2 * (j : ℝ) * bhTemplate n j) -
                (∑ r ∈ Finset.Icc 2 (n - j), p r 1 * p (n - 1 - r) (j - 1)) /
                  (2 * (j : ℝ) * bhTemplate n j) +
                (∑ r ∈ Finset.Icc 2 (n - j), p r 1 * p (n - r) j) /
                  (2 * (j : ℝ) * bhTemplate n j) := by
          have hdiv := congrArg (· / (2 * (j : ℝ) * bhTemplate n j)) hrec
          have hl : (2 * (j : ℝ) * p n j) / (2 * (j : ℝ) * bhTemplate n j) =
              p n j / bhTemplate n j := by
            field_simp [(show (j : ℝ) ≠ 0 by linarith), ht_pos.ne']
          rw [hl] at hdiv
          rw [hdiv, bhWeight₁_def, bhWeight₂_def]
          have ht1 : bhTemplate n (j + 1) ≠ 0 := (bhTemplate_pos (by omega) (by omega)).ne'
          have ht2 : bhTemplate (n - 1) (j - 1) ≠ 0 := (bhTemplate_pos (by omega) (by omega)).ne'
          field_simp [(show (j : ℝ) ≠ 0 by linarith), ht_pos.ne', ht1, ht2]
          ring
        have htri :
            |p n j / bhTemplate n j - 1| ≤
              bhWeight₁ n j * |p n (j + 1) / bhTemplate n (j + 1) - 1| +
                bhWeight₂ n j * |p (n - 1) (j - 1) / bhTemplate (n - 1) (j - 1) - 1| +
                |bhWeight₁ n j + bhWeight₂ n j - 1| +
                (|p 1 1| * |p (n - 2) (j - 1)|) / (2 * (j : ℝ) * bhTemplate n j) +
                (|p 1 1| * |p (n - 1) j|) / (2 * (j : ℝ) * bhTemplate n j) +
                (∑ r ∈ Finset.Icc 2 (n - j), |p r 1| * |p (n - 1 - r) (j - 1)|) /
                  (2 * (j : ℝ) * bhTemplate n j) +
                (∑ r ∈ Finset.Icc 2 (n - j), |p r 1| * |p (n - r) j|) /
                  (2 * (j : ℝ) * bhTemplate n j) := by
          rw [herr_id]
          have hw1_abs :
              |bhWeight₁ n j * (p n (j + 1) / bhTemplate n (j + 1) - 1)| =
                bhWeight₁ n j * |p n (j + 1) / bhTemplate n (j + 1) - 1| := by
            rw [abs_mul, abs_of_pos (bhWeight₁_pos hj2 hjn1)]
          have hw2_abs :
              |bhWeight₂ n j * (p (n - 1) (j - 1) / bhTemplate (n - 1) (j - 1) - 1)| =
                bhWeight₂ n j * |p (n - 1) (j - 1) / bhTemplate (n - 1) (j - 1) - 1| := by
            rw [abs_mul, abs_of_pos (bhWeight₂_pos hj2 hjn1)]
          have hm1_abs :
              |(p 1 1 * p (n - 2) (j - 1)) / (2 * (j : ℝ) * bhTemplate n j)| =
                (|p 1 1| * |p (n - 2) (j - 1)|) / (2 * (j : ℝ) * bhTemplate n j) := by
            rw [abs_div, abs_mul, abs_of_pos h2j_pos]
          have hp1_abs :
              |(p 1 1 * p (n - 1) j) / (2 * (j : ℝ) * bhTemplate n j)| =
                (|p 1 1| * |p (n - 1) j|) / (2 * (j : ℝ) * bhTemplate n j) := by
            rw [abs_div, abs_mul, abs_of_pos h2j_pos]
          have hs1_abs :
              |(∑ r ∈ Finset.Icc 2 (n - j), p r 1 * p (n - 1 - r) (j - 1)) /
                  (2 * (j : ℝ) * bhTemplate n j)| ≤
                (∑ r ∈ Finset.Icc 2 (n - j), |p r 1| * |p (n - 1 - r) (j - 1)|) /
                  (2 * (j : ℝ) * bhTemplate n j) := by
            rw [abs_div, abs_of_pos h2j_pos]
            exact div_le_div_of_nonneg_right
              ((Finset.abs_sum_le_sum_abs _ _).trans_eq
                (Finset.sum_congr rfl fun r _ ↦ abs_mul _ _)) h2j_pos.le
          have hs2_abs :
              |(∑ r ∈ Finset.Icc 2 (n - j), p r 1 * p (n - r) j) /
                  (2 * (j : ℝ) * bhTemplate n j)| ≤
                (∑ r ∈ Finset.Icc 2 (n - j), |p r 1| * |p (n - r) j|) /
                  (2 * (j : ℝ) * bhTemplate n j) := by
            rw [abs_div, abs_of_pos h2j_pos]
            exact div_le_div_of_nonneg_right
              ((Finset.abs_sum_le_sum_abs _ _).trans_eq
                (Finset.sum_congr rfl fun r _ ↦ abs_mul _ _)) h2j_pos.le
          set t1 := bhWeight₁ n j * (p n (j + 1) / bhTemplate n (j + 1) - 1)
          set t2 := bhWeight₂ n j * (p (n - 1) (j - 1) / bhTemplate (n - 1) (j - 1) - 1)
          set t3 := bhWeight₁ n j + bhWeight₂ n j - 1
          set t4 := (p 1 1 * p (n - 2) (j - 1)) / (2 * (j : ℝ) * bhTemplate n j)
          set t5 := (p 1 1 * p (n - 1) j) / (2 * (j : ℝ) * bhTemplate n j)
          set t6 := (∑ r ∈ Finset.Icc 2 (n - j), p r 1 * p (n - 1 - r) (j - 1)) /
            (2 * (j : ℝ) * bhTemplate n j)
          set t7 := (∑ r ∈ Finset.Icc 2 (n - j), p r 1 * p (n - r) j) /
            (2 * (j : ℝ) * bhTemplate n j)
          linarith [abs_add_le (t1 + t2 + t3 - t4 + t5 - t6) t7,
            abs_sub (t1 + t2 + t3 - t4 + t5) t6,
            abs_add_le (t1 + t2 + t3 - t4) t5,
            abs_sub (t1 + t2 + t3) t4,
            abs_add_le (t1 + t2) t3, abs_add_le t1 t2,
            hw1_abs, hw2_abs, hm1_abs, hp1_abs, hs1_abs, hs2_abs]
        have hb_next := mul_le_mul_of_nonneg_left
          (ih_d (j := j + 1) (by omega) (by omega) (by omega)) (bhWeight₁_pos hj2 hjn1).le
        have hb_prev :
            bhWeight₂ n j * |p (n - 1) (j - 1) / bhTemplate (n - 1) (j - 1) - 1| ≤
              bhWeight₂ n j * (36 * bhError (n - 1) (j - 1)) +
                6 / ((S : ℝ) * ((j : ℝ) - 1)) := by
          rcases eq_or_lt_of_le hj2 with rfl | hj3
          · have he1 : |p (n - 1) 1 / bhTemplate (n - 1) 1 - 1| ≤ 23 / 5 := by
              have hc1 := (div_le_iff₀ (bhTemplate_pos le_rfl (by omega))).mpr
                (hcap_all (n - 1) 1 le_rfl (by omega))
              have habs_d : |p (n - 1) 1 / bhTemplate (n - 1) 1| =
                  |p (n - 1) 1| / bhTemplate (n - 1) 1 := by
                rw [abs_div, abs_of_pos (bhTemplate_pos le_rfl (by omega))]
              have ht := (abs_sub (p (n - 1) 1 / bhTemplate (n - 1) 1) 1).trans_eq
                (by rw [habs_d, abs_one])
              linarith
            have hw2_le : bhWeight₂ n 2 ≤ (8 / 7 : ℝ) / (S : ℝ) := by
              rw [bhWeight₂_eq le_rfl hjn1]
              have hcS1 : ((2 * n - 2 - 1 : ℕ) : ℝ) = (S : ℝ) - 1 := by
                rw [Nat.cast_sub (by omega : 1 ≤ 2 * n - 2), Nat.cast_one]
              change ((2 * ((2 : ℕ) : ℝ) - 3) * (((2 * n - 2 - 1 : ℕ) : ℝ) * ((2 : ℕ) : ℝ))) /
                ((S : ℝ) * (2 * (S : ℝ) - 3) * (((2 : ℕ) : ℝ) - 1)) ≤ _
              rw [hcS1]; norm_num
              have hS10 : (10 : ℝ) ≤ (S : ℝ) := Nat.ofNat_le_cast.mpr (by omega)
              rw [div_le_div_iff₀ (mul_pos hS_pos (by linarith)) hS_pos]
              nlinarith
            have hm :
                bhWeight₂ n 2 * |p (n - 1) (2 - 1) / bhTemplate (n - 1) (2 - 1) - 1| ≤
                  6 / ((S : ℝ) * (((2 : ℕ) : ℝ) - 1)) := by
              have hm0 :
                  bhWeight₂ n 2 * |p (n - 1) 1 / bhTemplate (n - 1) 1 - 1| ≤
                    ((8 / 7 : ℝ) / (S : ℝ)) * (23 / 5 : ℝ) :=
                mul_le_mul hw2_le he1 (abs_nonneg _) (div_nonneg (by norm_num) hS_pos.le)
              refine hm0.trans ?_
              rw [show ((8 / 7 : ℝ) / (S : ℝ)) * (23 / 5 : ℝ) = (184 / 35 : ℝ) / (S : ℝ) by ring,
                show ((S : ℝ) * (((2 : ℕ) : ℝ) - 1)) = (S : ℝ) by norm_num]
              exact div_le_div_of_nonneg_right (by norm_num : (184 / 35 : ℝ) ≤ 6) hS_pos.le
            have hnn : 0 ≤ bhWeight₂ n 2 * (36 * bhError (n - 1) (2 - 1)) :=
              mul_nonneg (bhWeight₂_pos le_rfl hjn1).le
                (mul_nonneg (by norm_num) (bhError_nonneg (by omega)))
            linarith only [hm, hnn]
          · have hih := ih_n (n - 1) (by omega) (j := j - 1) (by omega) (by omega)
            have hm := mul_le_mul_of_nonneg_left hih (bhWeight₂_pos hj2 hjn1).le
            have hnn : (0 : ℝ) ≤ 6 / ((S : ℝ) * ((j : ℝ) - 1)) :=
              div_nonneg (by norm_num) (mul_nonneg hS_pos.le (by linarith))
            linarith only [hm, hnn]
        have hb_def : |bhWeight₁ n j + bhWeight₂ n j - 1| ≤ 1 / ((S : ℝ) * ((j : ℝ) - 1)) := by
          rw [bhWeight_sum_eq hj2 hjn1]
          have hsub :
              1 - (2 * ((n - j : ℕ) : ℝ)) / ((S : ℝ) * (2 * (S : ℝ) - 3) * ((j : ℝ) - 1)) - 1 =
              -((2 * ((n - j : ℕ) : ℝ)) / ((S : ℝ) * (2 * (S : ℝ) - 3) * ((j : ℝ) - 1))) := by ring
          rw [hsub, abs_neg, abs_of_nonneg
            (div_nonneg (by positivity) (mul_nonneg (mul_nonneg hS_pos.le (by linarith))
              (by linarith)))]
          have hm_le : 2 * ((n - j : ℕ) : ℝ) ≤ 2 * (S : ℝ) - 3 := by
            have : 2 * (n - j) ≤ S := by omega
            have hc : 2 * ((n - j : ℕ) : ℝ) ≤ (S : ℝ) := by exact_mod_cast this
            linarith
          rw [div_le_div_iff₀ (mul_pos (mul_pos hS_pos (by linarith)) (by linarith))
            (mul_pos hS_pos (by linarith))]
          nlinarith [mul_le_mul_of_nonneg_right hm_le (mul_nonneg hS_pos.le (by linarith :
            (0 : ℝ) ≤ (j : ℝ) - 1))]
        have hp11_abs : |p 1 1| = bhTemplate 1 1 := by
          rw [hp11, bhTemplate_one_one]; norm_num
        have hb_r1 :
            (|p 1 1| * |p (n - 2) (j - 1)|) / (2 * (j : ℝ) * bhTemplate n j) +
              (|p 1 1| * |p (n - 1) j|) / (2 * (j : ℝ) * bhTemplate n j) ≤
            (18 / 5 : ℝ) / ((S : ℝ) * ((j : ℝ) - 1)) := by
          rw [hp11_abs]
          have hm1 := (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hcap_all (n - 2) (j - 1) (by omega) (by omega))
              (bhTemplate_pos le_rfl le_rfl).le) h2j_pos.le).trans_eq
            (show (bhTemplate 1 1 * ((18 / 5 : ℝ) * bhTemplate (n - 2) (j - 1))) /
                (2 * (j : ℝ) * bhTemplate n j) =
              (18 / 5 : ℝ) * ((bhTemplate 1 1 * bhTemplate (n - 2) (j - 1)) /
                (2 * (j : ℝ) * bhTemplate n j)) by ring)
          have hm2 := (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hcap_all (n - 1) j (by omega) hjn1)
              (bhTemplate_pos le_rfl le_rfl).le) h2j_pos.le).trans_eq
            (show (bhTemplate 1 1 * ((18 / 5 : ℝ) * bhTemplate (n - 1) j)) /
                (2 * (j : ℝ) * bhTemplate n j) =
              (18 / 5 : ℝ) * ((bhTemplate 1 1 * bhTemplate (n - 1) j) /
                (2 * (j : ℝ) * bhTemplate n j)) by ring)
          have hs1 :
              (18 / 5 : ℝ) * ((bhTemplate 1 1 * bhTemplate (n - 2) (j - 1)) /
                (2 * (j : ℝ) * bhTemplate n j)) ≤
              (18 / 5 : ℝ) * ((1 / 2 : ℝ) / ((S : ℝ) * ((j : ℝ) - 1))) :=
            mul_le_mul_of_nonneg_left (bhSm1_le (by omega) hj2 hjn1)
              (by norm_num : (0 : ℝ) ≤ 18 / 5)
          have hs2 :
              (18 / 5 : ℝ) * ((bhTemplate 1 1 * bhTemplate (n - 1) j) /
                (2 * (j : ℝ) * bhTemplate n j)) ≤
              (18 / 5 : ℝ) * ((1 / 2 : ℝ) / ((S : ℝ) * ((j : ℝ) - 1))) :=
            mul_le_mul_of_nonneg_left (bhSp1_le (by omega) hj2 hjn1)
              (by norm_num : (0 : ℝ) ≤ 18 / 5)
          have hsum18 :
              (18 / 5 : ℝ) * ((1 / 2 : ℝ) / ((S : ℝ) * ((j : ℝ) - 1))) +
                (18 / 5 : ℝ) * ((1 / 2 : ℝ) / ((S : ℝ) * ((j : ℝ) - 1))) =
              (18 / 5 : ℝ) / ((S : ℝ) * ((j : ℝ) - 1)) := by ring
          linarith only [hm1, hm2, hs1, hs2, hsum18]
        have hb_rest := bhRest_conv_le hcap_all hn6 hj2 hjn1
        have hgain := mul_le_mul_of_nonneg_left (bhError_step_gain_general (by omega) hj2 hjn1)
          (by norm_num : (0 : ℝ) ≤ 36)
        have hcmp :
            (143 / 5 : ℝ) / ((S : ℝ) * ((j : ℝ) - 1)) ≤
              36 * ((4 / 5 : ℝ) / ((S : ℝ) * ((j : ℝ) - 1))) := by
          rw [show 36 * ((4 / 5 : ℝ) / ((S : ℝ) * ((j : ℝ) - 1))) =
            (144 / 5 : ℝ) / ((S : ℝ) * ((j : ℝ) - 1)) by ring]
          exact div_le_div_of_nonneg_right (by norm_num) (mul_nonneg hS_pos.le (by linarith))
        have h143 :
            6 / ((S : ℝ) * ((j : ℝ) - 1)) + 1 / ((S : ℝ) * ((j : ℝ) - 1)) +
              (18 / 5 : ℝ) / ((S : ℝ) * ((j : ℝ) - 1)) + 18 / ((S : ℝ) * ((j : ℝ) - 1)) =
            (143 / 5 : ℝ) / ((S : ℝ) * ((j : ℝ) - 1)) := by ring
        have hmul_dist :
            36 *
              (bhWeight₁ n j * bhError n (j + 1) + bhWeight₂ n j * bhError (n - 1) (j - 1) +
                (4 / 5 : ℝ) / ((S : ℝ) * ((j : ℝ) - 1))) =
            bhWeight₁ n j * (36 * bhError n (j + 1)) +
              bhWeight₂ n j * (36 * bhError (n - 1) (j - 1)) +
              36 * ((4 / 5 : ℝ) / ((S : ℝ) * ((j : ℝ) - 1))) := by ring
        linarith only [htri, hb_next, hb_prev, hb_def, hb_r1, hb_rest, hgain, hcmp, h143,
          hmul_dist]

/-- Sharp leading asymptotic `p n 1 / bhTemplate n 1 → 1` as `n → ∞` for any sequence `p`
satisfying the sign-normalized Section 2 inner recurrence. -/
theorem tendsto_bhPosSeq_one_div_bhTemplate
    (hp11 : p 1 1 = 1 / 2)
    (hdiag : ∀ {n : ℕ}, 2 ≤ n → 2 * (n : ℝ) * p n n = (2 * (n : ℝ) - 3) * p (n - 1) (n - 1))
    (hint : ∀ {n j : ℕ}, 2 ≤ j → j ≤ n - 1 →
      2 * (j : ℝ) * p n j =
        ((j + 1 : ℕ) : ℝ) ^ 2 * p n (j + 1) + (2 * (j : ℝ) - 3) * p (n - 1) (j - 1) -
          (∑ r ∈ Finset.Icc 1 (n - j), p r 1 * p (n - 1 - r) (j - 1)) +
          ∑ r ∈ Finset.Icc 1 (n - j), p r 1 * p (n - r) j)
    (hone : ∀ {n : ℕ}, 2 ≤ n →
      2 * p n 1 = 4 * p n 2 + p (n - 1) 1 + ∑ r ∈ Finset.Icc 1 (n - 1), p r 1 * p (n - r) 1) :
    Tendsto (fun n : ℕ ↦ p n 1 / bhTemplate n 1) atTop (𝓝 1) := by
  have hp2 : Tendsto (fun n : ℕ ↦ p n 2 / bhTemplate n 2) atTop (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Tendsto (fun n : ℕ ↦ 36 * bhError n 2) atTop (𝓝 0) := by
      simpa using tendsto_bhError_two_zero.const_mul 36
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0 ?_ ?_
    · filter_upwards with n; exact norm_nonneg _
    · filter_upwards [eventually_ge_atTop 2] with n hn
      rw [Real.norm_eq_abs]
      exact p_sub_template_le hp11 hdiag hint hone le_rfl hn
  have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) - 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
      (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    refine (h1.comp (tendsto_sub_atTop_nat 3)).congr' ?_
    filter_upwards [eventually_ge_atTop 3] with n hn
    simp only [Function.comp_apply, Nat.cast_sub hn]; push_cast; ring_nf
  have hr21 : Tendsto (fun n : ℕ ↦ (2 * bhTemplate n 2) / bhTemplate n 1) atTop (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv ?_ ?_
    · filter_upwards with n; exact norm_nonneg _
    · filter_upwards [eventually_ge_atTop 3] with n hn
      have hn_ge : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
      rw [Real.norm_eq_abs, (bhJ1_ratios_eq hn).1]
      have hsub :
          (8 * (n : ℝ) ^ 2 - 16 * (n : ℝ) + 8) / (8 * (n : ℝ) ^ 2 - 14 * (n : ℝ) + 5) - 1 =
            -((2 * (n : ℝ) - 3) / (8 * (n : ℝ) ^ 2 - 14 * (n : ℝ) + 5)) := by
        rw [div_sub_one (show 8 * (n : ℝ) ^ 2 - 14 * (n : ℝ) + 5 ≠ 0 by nlinarith), ← neg_div]
        congr 1; ring
      rw [hsub, abs_neg, abs_of_nonneg (div_nonneg (by linarith) (by nlinarith)),
        div_le_div_iff₀ (by nlinarith) (by linarith)]
      nlinarith
  have hcap1 : ∀ r, 1 ≤ r → |p r 1| ≤ (18 / 5 : ℝ) * bhTemplate r 1 := fun r hr ↦
    (p_abs_le_cap hp11 hdiag hint hone r hr).1
  have hrem :
      Tendsto (fun n : ℕ ↦
        2 * (bhTemplate (n - 1) 1 / (2 * bhTemplate n 1)) *
          (p (n - 1) 1 / bhTemplate (n - 1) 1) +
        (∑ r ∈ Finset.Icc 2 (n - 2), p r 1 * p (n - r) 1) / (2 * bhTemplate n 1))
        atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h25 : Tendsto (fun n : ℕ ↦ 25 * (1 / ((n : ℝ) - 2))) atTop (𝓝 0) := by
      simpa using hinv.const_mul 25
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h25 ?_ ?_
    · filter_upwards with n; exact norm_nonneg _
    · filter_upwards [eventually_ge_atTop 5] with n hn
      have hn_ge : (5 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
      rw [sub_zero, Real.norm_eq_abs]
      refine (abs_add_le _ _).trans ?_
      have ht1_pos : 0 < bhTemplate n 1 := bhTemplate_pos le_rfl (by omega)
      have h2t1_pos : 0 < 2 * bhTemplate n 1 := mul_pos zero_lt_two ht1_pos
      have hb_n1 :
          |2 * (bhTemplate (n - 1) 1 / (2 * bhTemplate n 1)) *
              (p (n - 1) 1 / bhTemplate (n - 1) 1)| ≤ 12 * (1 / ((n : ℝ) - 2)) := by
        rw [abs_mul, abs_mul, abs_of_pos zero_lt_two,
          abs_of_pos (div_pos (bhTemplate_pos le_rfl (by omega)) h2t1_pos),
          abs_div, abs_of_pos (bhTemplate_pos le_rfl (by omega)),
          (bhJ1_ratios_eq (by omega)).2]
        have hp_div : |p (n - 1) 1| / bhTemplate (n - 1) 1 ≤ 18 / 5 :=
          (div_le_iff₀ (bhTemplate_pos le_rfl (by omega))).mpr (hcap1 (n - 1) (by omega))
        have hr_le :
            (8 * ((n : ℝ) - 1) * (2 * (n : ℝ) - 3)) /
              ((2 * (n : ℝ) - 1) * (4 * (n : ℝ) - 5) * (4 * (n : ℝ) - 7)) ≤
              (3 / 2 : ℝ) / ((n : ℝ) - 2) := by
          have hd_pos : 0 < (2 * (n : ℝ) - 1) * (4 * (n : ℝ) - 5) * (4 * (n : ℝ) - 7) :=
            mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
          rw [div_le_div_iff₀ hd_pos (by linarith)]
          have hu : 0 ≤ (n : ℝ) - 5 := by linarith
          have hid :
              (3 / 2 : ℝ) * ((2 * (n : ℝ) - 1) * (4 * (n : ℝ) - 5) * (4 * (n : ℝ) - 7)) -
                8 * ((n : ℝ) - 1) * (2 * (n : ℝ) - 3) * ((n : ℝ) - 2) =
              32 * ((n : ℝ) - 5) ^ 3 + 384 * ((n : ℝ) - 5) ^ 2 +
                1513 * ((n : ℝ) - 5) + (3921 / 2 : ℝ) := by ring
          linarith only [hid, show (0 : ℝ) ≤ 32 * ((n : ℝ) - 5) ^ 3 + 384 * ((n : ℝ) - 5) ^ 2 +
            1513 * ((n : ℝ) - 5) + (3921 / 2 : ℝ) by positivity]
        have hm := mul_le_mul hr_le hp_div
          (div_nonneg (abs_nonneg _) (bhTemplate_pos le_rfl (by omega)).le)
          (div_nonneg (by norm_num) (by linarith))
        linarith [show 2 * (((3 / 2 : ℝ) / ((n : ℝ) - 2)) * (18 / 5 : ℝ)) =
          (54 / 5 : ℝ) * (1 / ((n : ℝ) - 2)) by ring,
          div_nonneg zero_le_one (show (0 : ℝ) ≤ (n : ℝ) - 2 by linarith)]
      have hb_int :
          |(∑ r ∈ Finset.Icc 2 (n - 2), p r 1 * p (n - r) 1) / (2 * bhTemplate n 1)| ≤
            13 * (1 / ((n : ℝ) - 2)) := by
        rw [abs_div, abs_of_pos h2t1_pos]
        have hs_abs :
            |∑ r ∈ Finset.Icc 2 (n - 2), p r 1 * p (n - r) 1| ≤
              (18 / 5 : ℝ) ^ 2 *
                ∑ r ∈ Finset.Icc 2 (n - 2), bhTemplate r 1 * bhTemplate (n - r) 1 := by
          refine ((Finset.abs_sum_le_sum_abs _ _).trans ?_).trans_eq (Finset.mul_sum _ _ _).symm
          refine Finset.sum_le_sum fun r hr ↦ ?_
          rw [Finset.mem_Icc] at hr; rw [abs_mul]
          exact (mul_le_mul (hcap1 r (by omega)) (hcap1 (n - r) (by omega))
            (abs_nonneg _)
            (mul_nonneg (by norm_num) (bhTemplate_pos le_rfl (by omega)).le)).trans_eq (by ring)
        have h1 := ((div_le_div_of_nonneg_right hs_abs h2t1_pos.le).trans_eq
          (mul_div_assoc _ _ _)).trans
          (mul_le_mul_of_nonneg_left (bhS1_int_le hn) (by positivity))
        refine h1.trans ?_
        rw [show (18 / 5 : ℝ) ^ 2 * (1 / (((n : ℝ) - 1) * ((n : ℝ) - 2))) =
            (324 / 25 : ℝ) / (((n : ℝ) - 1) * ((n : ℝ) - 2)) by ring,
          show 13 * (1 / ((n : ℝ) - 2)) = 13 / ((n : ℝ) - 2) by ring,
          div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
        nlinarith
      linarith
  have hmain :
      Tendsto (fun n : ℕ ↦
        ((2 * bhTemplate n 2) / bhTemplate n 1) * (p n 2 / bhTemplate n 2) +
          (2 * (bhTemplate (n - 1) 1 / (2 * bhTemplate n 1)) *
              (p (n - 1) 1 / bhTemplate (n - 1) 1) +
            (∑ r ∈ Finset.Icc 2 (n - 2), p r 1 * p (n - r) 1) / (2 * bhTemplate n 1)))
        atTop (𝓝 (1 * 1 + 0)) :=
    (hr21.mul hp2).add hrem
  rw [mul_one, add_zero] at hmain
  refine hmain.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hrec := bhSeq_one_rec_ge3 hp11 hone hn
  have ht1_ne : bhTemplate n 1 ≠ 0 := (bhTemplate_pos le_rfl (by omega)).ne'
  have ht2_ne : bhTemplate n 2 ≠ 0 := (bhTemplate_pos (by omega) (by omega)).ne'
  have htn1_ne : bhTemplate (n - 1) 1 ≠ 0 := (bhTemplate_pos le_rfl (by omega)).ne'
  have hp_eq : p n 1 =
      2 * p n 2 + p (n - 1) 1 +
        (∑ r ∈ Finset.Icc 2 (n - 2), p r 1 * p (n - r) 1) / 2 := by linarith
  rw [hp_eq]
  field_simp [ht1_ne, ht2_ne, htn1_ne]
  ring

end SeqBounds

end Papers.arxiv_2509_14763

end
