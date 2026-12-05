module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prabhat Tamrakar, Bismark Bimpong, S. K.
   Katiyar, Sayandip Pandit, Mrinal Kanti Roychowdhury, "Optimal Sets and Quantization Errors
   under Geometric Constraints for Discrete Distributions", arXiv:2507.07923v2,
   https://arxiv.org/abs/2507.07923v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import PaperLib.Probability.StochasticGeometry.VoronoiTessellation
public import Papers.arxiv_2507_07923.Basic
public import Papers.arxiv_2507_07923.RealQuantization
public import Papers.arxiv_2507_07923.HarmonicInfinite
public import Papers.arxiv_2507_07923.HarmonicInfiniteTail

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Papers.arxiv_2507_07923.HarmonicInfiniteCluster

/-!
# Dyadic Harmonic Distribution: Universal Unconstrained `n`-Means (`§5.2`)

This module formalizes the universal unconstrained `n`-mean classification for the dyadic harmonic
measure (`§5.2`, `\label{sec3}` of `arXiv:2507.07923v2`), using the cluster/tail bounds in
`Papers.arxiv_2507_07923.HarmonicInfiniteTail` and `HarmonicInfiniteCluster`:

- **Universal unconstrained optimal `n`-means for all `n ≥ 1` (resolving `n ≥ 2001`)**:
  `canonRealSet`, `canonRealErr`, `harmUnconstrained_error_all`, `harmUnconstrained_opt_all`,
  and `harmUnconstrained_eq_canonRealSet_of_error_eq`.

These feed directly into `Papers.arxiv_2507_07923.HarmonicInfiniteMain` and
`HarmonicInfiniteResults`, which establish the repaired bridge and constrained
theorems (`\label{propD2}`–`\label{theo1}`).
-/

open MeasureTheory Filter Topology Set

@[expose] public section

namespace Papers.arxiv_2507_07923

/-! ### 1. Measurability and unconstrained optimality helpers -/

private theorem isUnconstrainedOptimalSet_singleton_harm {b : ℝ}
    (hq : realDistortionError harmMeasureℝ (({b} : Finset ℝ) : Set ℝ) =
      unconstrainedQuantizationError harmMeasureℝ 1) :
    IsUnconstrainedOptimalSet harmMeasureℝ 1 ({b} : Finset ℝ) := by
  refine ⟨le_rfl, Finset.card_singleton b, hq, fun d hd ↦ ?_⟩
  rw [Finset.mem_singleton.1 hd, Finset.coe_singleton, Metric.openVoronoiCell_singleton_self,
    measure_univ]
  exact zero_lt_one

private theorem isUnconstrainedOptimalSet_of_lt_prev_harm {n : ℕ} (hn : 2 ≤ n)
    (hlt : unconstrainedQuantizationError harmMeasureℝ n <
      unconstrainedQuantizationError harmMeasureℝ (n - 1))
    {β : Finset ℝ} (h1 : 1 ≤ β.card) (hle : β.card ≤ n)
    (hq : realDistortionError harmMeasureℝ (β : Set ℝ) =
      unconstrainedQuantizationError harmMeasureℝ n) :
    IsUnconstrainedOptimalSet harmMeasureℝ n β := by
  have hcard : β.card = n := by
    by_contra hne
    have hge := unconstrainedQuantizationError_le
      (μℝ := harmMeasureℝ) h1 (by omega : β.card ≤ n - 1)
    linarith
  refine ⟨by omega, hcard, hq, fun b hb ↦ ?_⟩
  by_contra hnot
  have hzero : harmMeasureℝ (Metric.openVoronoiCell (β : Set ℝ) b) = 0 :=
    le_antisymm (not_lt.1 hnot) bot_le
  have hsq_eq : ∀ u v : ℝ, sqDist2D (toPlane u) (toPlane v) = (u - v) ^ 2 := fun u v ↦ by
    rw [← sqDistReal_def, toPlane_def, sqDistReal_mkPlane]; ring
  have hzero_plane : harmMeasure (Metric.openVoronoiCell
      ((β.image toPlane : Finset _) : Set (EuclideanSpace ℝ (Fin 2))) (toPlane b)) = 0 := by
    rw [harmMeasure_def, Measure.map_apply measurable_toPlane
      (Metric.isOpen_openVoronoiCell_of_finite (β.image toPlane).finite_toSet
        (toPlane b)).measurableSet]
    have hpre : toPlane ⁻¹' Metric.openVoronoiCell
        ((β.image toPlane : Finset _) : Set (EuclideanSpace ℝ (Fin 2))) (toPlane b) =
        Metric.openVoronoiCell (β : Set ℝ) b := by
      ext x
      simp only [mem_preimage, mem_openVoronoiCell_iff_sqDist2D,
        mem_openVoronoiCell_real_iff_sq, Finset.mem_coe, Finset.mem_image]
      constructor
      · intro hx d hd hdb
        have hlt2 := hx (toPlane d) ⟨d, hd, rfl⟩ fun heq ↦ hdb (toPlane_injective heq)
        rwa [hsq_eq, hsq_eq] at hlt2
      · rintro hx p ⟨d, hd, rfl⟩ hpb
        have hdb : d ≠ b := fun heq ↦ hpb (heq ▸ rfl)
        rw [hsq_eq, hsq_eq]
        exact hx d hd hdb
    rw [hpre, hzero]
  have himg_card : 2 ≤ (β.image toPlane).card := by
    rw [Finset.card_image_of_injective β toPlane_injective, hcard]
    exact hn
  have herase := distortionError_erase_eq_of_measure_openVoronoiCell_eq_zero himg_card
    (Finset.mem_image_of_mem toPlane hb) hzero_plane
  have himg_erase : (β.image toPlane).erase (toPlane b) = (β.erase b).image toPlane := by
    ext p
    simp only [Finset.mem_erase, Finset.mem_image]
    constructor
    · rintro ⟨h1', a, h2', rfl⟩
      exact ⟨a, ⟨fun heq ↦ h1' (heq ▸ rfl), h2'⟩, rfl⟩
    · rintro ⟨a, ⟨h1', h2'⟩, rfl⟩
      exact ⟨fun heq ↦ h1' (toPlane_injective heq), a, h2', rfl⟩
  have hbe_ne : (β.erase b).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hb, hcard]; omega
  have himg_dist : ∀ s : Finset ℝ, s.Nonempty →
      realDistortionError harmMeasureℝ (s : Set ℝ) =
        distortionError harmMeasure
          ((s.image toPlane : Finset _) : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro s hs
    rw [realDistortionError_harmMeasureℝ hs, distortionError_harmMeasure (hs.image toPlane)]
    exact tsum_congr fun k ↦ by rw [realPointSqDistToSet_eq_pointSqDistToSet]
  rw [himg_erase, ← himg_dist _ hbe_ne, ← himg_dist _ ⟨b, hb⟩] at herase
  have hge := unconstrainedQuantizationError_le (μℝ := harmMeasureℝ)
    (Finset.card_pos.2 hbe_ne) (by rw [Finset.card_erase_of_mem hb, hcard])
  linarith

/-! ### 2. Inductive partition reduction & universal unconstrained `n`-means (`n ≥ 1`) -/

private inductive HarmBlocks : ℕ → ℕ → Type
  | tail (a : ℕ) : HarmBlocks 0 a
  | cons {k : ℕ} (a b : ℕ) (hab : a ≤ b) (rest : HarmBlocks k (b + 1)) :
      HarmBlocks (k + 1) a

private noncomputable def harmBlocksErr : {k a : ℕ} → HarmBlocks k a → ℝ
  | 0, _, .tail a => harmTailEr a
  | _ + 1, _, .cons a b _ rest => harmClusterEr a b + harmBlocksErr rest

private def canonBlocks : (k a : ℕ) → HarmBlocks k a
  | 0, a => .tail a
  | 1, a => if _ : a ≤ 4 then .cons a a le_rfl (.tail (a + 1))
            else .cons a (a + 1) (Nat.le_succ a) (.tail (a + 2))
  | m + 2, a => .cons a a le_rfl (canonBlocks (m + 1) (a + 1))

private theorem harmBlocksErr_canonBlocks_one_eq (a : ℕ) :
    harmBlocksErr (canonBlocks 1 a) =
      if a ≤ 4 then harmTailEr (a + 1) else harmClusterEr a (a + 1) + harmTailEr (a + 2) := by
  by_cases h : a ≤ 4
  · rw [canonBlocks, dite_eq_left h, harmBlocksErr, harmClusterEr_singleton, zero_add,
      harmBlocksErr, ite_eq_left h]
  · rw [canonBlocks, dite_eq_right h, harmBlocksErr, harmBlocksErr, ite_eq_right h]

private theorem harmBlocksErr_canonBlocks_add_two :
    ∀ (m x : ℕ), harmBlocksErr (canonBlocks (m + 2) x) =
      harmBlocksErr (canonBlocks 1 (x + m + 1))
  | 0, x => by
    rw [show canonBlocks 2 x = .cons x x le_rfl (canonBlocks 1 (x + 1)) from rfl,
      harmBlocksErr, harmClusterEr_singleton, zero_add, add_zero]
  | m + 1, x => by
    have heq : canonBlocks (m + 3) x = .cons x x le_rfl (canonBlocks (m + 2) (x + 1)) := rfl
    rw [heq, harmBlocksErr, harmClusterEr_singleton, zero_add,
      harmBlocksErr_canonBlocks_add_two m (x + 1),
      show x + 1 + m + 1 = x + (m + 1) + 1 by omega]

private theorem harmTailEr_sub_succ_lt_opt {k : ℕ} (hk : 1 ≤ k) :
    harmTailEr k - harmTailEr (k + 1) <
      (1 / 2 : ℝ) ^ k * (2 / ((k : ℝ) ^ 2 * ((k : ℝ) + 2) ^ 2)) := by
  have hstep := harmTailEr_eq_succ hk
  have hd := one_div_sub_harmTailAv_succ_lt_opt hk
  have hd_nn : 0 ≤ 1 / (k : ℝ) - harmTailAv (k + 1) := by
    have hlt := harmTailAv_lt_one_div_opt (by omega : 1 ≤ k + 1)
    have hle : 1 / ((k : ℝ) + 1) ≤ 1 / (k : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    push_cast at hlt; linarith
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
  have hsq : (1 / (k : ℝ) - harmTailAv (k + 1)) ^ 2 <
      4 / ((k : ℝ) ^ 2 * ((k : ℝ) + 2) ^ 2) := by
    have hsq0 : (2 / ((k : ℝ) * ((k : ℝ) + 2))) ^ 2 =
        4 / ((k : ℝ) ^ 2 * ((k : ℝ) + 2) ^ 2) := by field_simp [hk0, hk2]; ring
    nlinarith
  have hpow : (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by rw [pow_succ']
  have hid : (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k * (4 / ((k : ℝ) ^ 2 * ((k : ℝ) + 2) ^ 2)) =
      (1 / 2 : ℝ) ^ k * (2 / ((k : ℝ) ^ 2 * ((k : ℝ) + 2) ^ 2)) := by
    field_simp [hk0, hk2]; ring
  have hmul := mul_lt_mul_of_pos_left hsq (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1))
  rw [hstep, hpow]
  rw [hpow] at hmul
  linarith

private theorem harmBlocksErr_canonBlocks_succ_lt (k a : ℕ) (ha : 1 ≤ a) :
    harmBlocksErr (canonBlocks (k + 1) a) < harmBlocksErr (canonBlocks k a) := by
  induction k generalizing a with
  | zero =>
    rw [canonBlocks, harmBlocksErr_canonBlocks_one_eq, harmBlocksErr]
    by_cases ha4 : a ≤ 4
    · rw [ite_eq_left ha4]
      have hstep := harmTailEr_eq_succ ha
      have hlt : harmTailAv (a + 1) < 1 / (a : ℝ) := by
        have h1 := harmTailAv_lt_one_div_opt (k := a + 1) (by omega)
        have h2 : 1 / ((a : ℝ) + 1) < 1 / (a : ℝ) :=
          one_div_lt_one_div_of_lt (by positivity) (by linarith)
        push_cast at h1; linarith
      have hpos : 0 < (1 / 2 : ℝ) ^ (a + 1) * (1 / (a : ℝ) - harmTailAv (a + 1)) ^ 2 :=
        mul_pos (by positivity) (sq_pos_of_pos (sub_pos.2 hlt))
      linarith
    · rw [ite_eq_right ha4]
      have h1 := harmClusterEr_tail_succ_lt (n := a + 1) (by omega)
      have hstep := harmTailEr_eq_succ ha
      have hnn : 0 ≤ (1 / 2 : ℝ) ^ (a + 1) * (1 / (a : ℝ) - harmTailAv (a + 1)) ^ 2 := by
        positivity
      rw [Nat.add_sub_cancel] at h1
      linarith
  | succ m ih =>
    rw [canonBlocks, harmBlocksErr, harmClusterEr_singleton, zero_add]
    rcases m with _ | m'
    · rw [harmBlocksErr_canonBlocks_one_eq, harmBlocksErr_canonBlocks_one_eq]
      by_cases ha4 : a ≤ 4
      · rw [ite_eq_left ha4]
        rcases eq_or_lt_of_le ha4 with rfl | ha3
        · rw [ite_eq_right (by omega)]
          have h6 := harmClusterEr_tail_succ_lt (n := 6) (by omega)
          have hstep := harmTailEr_eq_succ (k := 5) (by omega)
          have hnn : 0 ≤ (1 / 2 : ℝ) ^ (5 + 1) * (1 / (5 : ℝ) - harmTailAv (5 + 1)) ^ 2 := by
            positivity
          linarith
        · rw [ite_eq_left (by omega)]
          have hstep := harmTailEr_eq_succ (by omega : 1 ≤ a + 1)
          have hlt : harmTailAv (a + 2) < 1 / ((a : ℝ) + 1) := by
            have h1 := harmTailAv_lt_one_div_opt (k := a + 2) (by omega)
            have h2 : 1 / ((a : ℝ) + 2) < 1 / ((a : ℝ) + 1) :=
              one_div_lt_one_div_of_lt (by positivity) (by linarith)
            push_cast at h1; linarith
          have hpos : 0 < (1 / 2 : ℝ) ^ (a + 2) *
              (1 / ((a : ℝ) + 1) - harmTailAv (a + 2)) ^ 2 :=
            mul_pos (by positivity) (sq_pos_of_pos (sub_pos.2 hlt))
          push_cast at hstep; linarith
      · rw [ite_eq_right ha4, ite_eq_right (by omega)]
        have hp := harmClusterEr_pair_succ_lt ha
        have hstep := harmTailEr_eq_succ (k := a + 2) (by omega)
        have hnn : 0 ≤ (1 / 2 : ℝ) ^ (a + 2 + 1) *
            (1 / ((a + 2 : ℕ) : ℝ) - harmTailAv (a + 2 + 1)) ^ 2 := by positivity
        linarith
    · have ih' := ih (a + 1) (by omega)
      have heq1 : canonBlocks (m' + 2) a = .cons a a le_rfl (canonBlocks (m' + 1) (a + 1)) := rfl
      rw [heq1, harmBlocksErr, harmClusterEr_singleton, zero_add]
      exact ih'

private theorem harmClusterEr_pair_ge_lt_of_le {a k : ℕ} (ha : 1 ≤ a) (hak : a ≤ k) :
    harmClusterEr k (k + 1) ≤ harmClusterEr a (a + 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hak
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 := ih (by omega)
    have h2 := harmClusterEr_pair_succ_lt (by omega : 1 ≤ d + a)
    rw [show d + 1 + a = d + a + 1 by omega]
    linarith

private theorem harmBlocksErr_canonBlocks_one_lt_pair_add {a : ℕ} (ha : 1 ≤ a) :
    harmBlocksErr (canonBlocks 1 (a + 1)) <
      harmClusterEr a (a + 1) + harmBlocksErr (canonBlocks 1 (a + 2)) := by
  rw [harmBlocksErr_canonBlocks_one_eq, harmBlocksErr_canonBlocks_one_eq]
  by_cases ha4 : 4 ≤ a
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    simpa only [add_assoc] using harmPair_shift_lt_two_pairs ha
  · have hp : harmClusterEr a (a + 1) =
        (1 / 2 : ℝ) ^ a * (1 / (3 * (a : ℝ) ^ 2 * ((a : ℝ) + 1) ^ 2)) := by
      rw [harmClusterEr_pair ha]; ring
    have hsub1 := harmTailEr_sub_succ_lt_opt (k := a + 2) (by omega)
    push_cast at hsub1
    have hpow2 : (1 / 2 : ℝ) ^ (a + 2) = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ a := by rw [pow_add]; ring
    have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ a := by positivity
    have ha3 : a = 1 ∨ a = 2 ∨ a = 3 := by omega
    rcases ha3 with rfl | rfl | rfl
    · rw [ite_eq_left (by omega), ite_eq_left (by omega)]
      norm_num at hsub1 hp
      linarith
    · rw [ite_eq_left (by omega), ite_eq_left (by omega)]
      norm_num at hsub1 hp
      linarith
    · rw [ite_eq_left (by omega), ite_eq_right (by omega)]
      have hsub2 := harmTailEr_sub_succ_lt_opt (k := 6) (by omega)
      have hp5 : 0 < harmClusterEr 5 6 := by rw [harmClusterEr_pair (by omega)]; positivity
      norm_num at hsub1 hsub2 hp
      linarith

private def harmBlocksFirstEnd : {k a : ℕ} → HarmBlocks k a → ℕ
  | 0, a, .tail _ => a
  | _ + 1, _, .cons _ b _ _ => b

private theorem harmBlocksErr_canonBlocks_lt {k a : ℕ} (ha : 1 ≤ a) (B : HarmBlocks k a)
    (hne : B ≠ canonBlocks k a) :
    harmBlocksErr (canonBlocks k a) < harmBlocksErr B := by
  induction k using Nat.strong_induction_on generalizing a with
  | ind k ih =>
    rcases k with _ | _ | m
    · cases B
      exact absurd rfl hne
    · rcases B with _ | ⟨_, b, hab, rest⟩
      cases rest
      rw [harmBlocksErr, harmBlocksErr_canonBlocks_one_eq]
      have hb_min : (if a ≤ 4 then harmTailEr (a + 1)
          else harmClusterEr a (a + 1) + harmTailEr (a + 2)) <
          harmClusterEr a b + harmTailEr (b + 1) ∨
          (b = a ∧ a ≤ 4) ∨ (b = a + 1 ∧ 5 ≤ a) := by
        rcases eq_or_lt_of_le hab with rfl | hab1
        · by_cases ha4 : a ≤ 4
          · exact Or.inr (Or.inl ⟨rfl, ha4⟩)
          · rw [ite_eq_right ha4, harmClusterEr_singleton, zero_add]
            have h1 := harmClusterEr_tail_succ_lt (n := a + 1) (by omega)
            rw [Nat.add_sub_cancel] at h1
            exact Or.inl h1
        · rcases (by omega : b = a + 1 ∨ a + 2 ≤ b) with rfl | hab2
          · by_cases ha4 : a ≤ 4
            · rw [ite_eq_left ha4]
              exact Or.inl (harmTailEr_lt_harmClusterEr_tail_succ (by omega) (by omega))
            · exact Or.inr (Or.inr ⟨rfl, by omega⟩)
          · have hmono : ∀ d : ℕ, (if a ≤ 4 then harmTailEr (a + 1)
                else harmClusterEr a (a + 1) + harmTailEr (a + 2)) ≤
                harmClusterEr a (a + 1 + d) + harmTailEr (a + 2 + d) := by
              intro d
              induction d with
              | zero =>
                simp only [add_zero]
                by_cases ha4 : a ≤ 4
                · rw [ite_eq_left ha4]
                  exact (harmTailEr_lt_harmClusterEr_tail_succ (by omega) (by omega)).le
                · rw [ite_eq_right ha4]
              | succ d ih_d =>
                have hstep := (harmClusterEr_sub_prev_gt_both ha
                  (by omega : a + 2 ≤ a + 2 + d) le_rfl).1
                rw [show a + 2 + d - 1 = a + 1 + d by omega,
                  show a + 2 + d + 1 = a + 3 + d by omega] at hstep
                rw [show a + 1 + (d + 1) = a + 2 + d by omega,
                  show a + 2 + (d + 1) = a + 3 + d by omega]
                linarith
            have hd := hmono (b - (a + 2))
            rw [show a + 1 + (b - (a + 2)) = b - 1 by omega,
              show a + 2 + (b - (a + 2)) = b by omega] at hd
            have hstep := (harmClusterEr_sub_prev_gt_both ha hab2 le_rfl).1
            exact Or.inl (by linarith)
      rcases hb_min with hlt | ⟨rfl, ha4⟩ | ⟨rfl, ha5⟩
      · exact hlt
      · exfalso; apply hne; rw [canonBlocks, dite_eq_left ha4]
      · exfalso; apply hne; rw [canonBlocks, dite_eq_right (by omega : ¬ a ≤ 4)]
    · rcases B with _ | ⟨_, b, hab, rest⟩
      have hcons : ∀ (b : ℕ) (hab : a ≤ b) (rest : HarmBlocks (m + 1) (b + 1)),
          .cons a b hab rest ≠ canonBlocks (m + 2) a →
          harmBlocksErr (canonBlocks (m + 2) a) < harmBlocksErr (.cons a b hab rest) := by
        intro b
        induction b using Nat.strong_induction_on with
        | ind b ih_b =>
          intro hab rest hne_b
          have hrest_le : harmBlocksErr (canonBlocks (m + 1) (b + 1)) ≤ harmBlocksErr rest := by
            by_cases hrc : rest = canonBlocks (m + 1) (b + 1)
            · rw [hrc]
            · exact (ih (m + 1) (by omega) (by omega) rest hrc).le
          rcases eq_or_lt_of_le hab with rfl | hab1
          · have hne_rest : rest ≠ canonBlocks (m + 1) (a + 1) :=
              fun hrc ↦ hne_b (by rw [canonBlocks, hrc])
            have hlt_rest := ih (m + 1) (by omega) (by omega) rest hne_rest
            rw [canonBlocks, harmBlocksErr, harmBlocksErr]
            linarith
          · rw [canonBlocks, harmBlocksErr, harmClusterEr_singleton, zero_add]
            have hstep1 : harmBlocksErr (canonBlocks (m + 1) (a + 1)) <
                harmClusterEr a (a + 1) + harmBlocksErr (canonBlocks (m + 1) (a + 2)) := by
              have hpos_pair : 0 < harmClusterEr a (a + 1) := by
                rw [harmClusterEr_pair ha]; positivity
              rcases m with _ | m'
              · exact harmBlocksErr_canonBlocks_one_lt_pair_add ha
              · rw [harmBlocksErr_canonBlocks_add_two m' (a + 1),
                  harmBlocksErr_canonBlocks_add_two m' (a + 2),
                  harmBlocksErr_canonBlocks_one_eq, harmBlocksErr_canonBlocks_one_eq]
                set k' := a + m' + 2
                have hk_eq1 : a + 1 + m' + 1 = k' := by omega
                have hk_eq2 : a + 2 + m' + 1 = k' + 1 := by omega
                rw [hk_eq1, hk_eq2]
                by_cases hk3 : k' ≤ 3
                · obtain rfl : a = 1 := by omega
                  obtain rfl : m' = 0 := by omega
                  have hk_val : k' = 3 := by omega
                  rw [hk_val]
                  rw [ite_eq_left (by omega), ite_eq_left (by omega)]
                  have hsub4 := harmTailEr_sub_succ_lt_opt (k := 4) (by omega)
                  have hp1 : harmClusterEr 1 2 = 1 / 24 := by
                    rw [harmClusterEr_pair le_rfl]; norm_num
                  norm_num at hsub4
                  linarith
                · rcases eq_or_lt_of_le (by omega : 4 ≤ k') with hk4 | hk5
                  · rw [← hk4, ite_eq_left (by omega), ite_eq_right (by omega)]
                    have hsub5 := harmTailEr_sub_succ_lt_opt (k := 5) (by omega)
                    have hsub6 := harmTailEr_sub_succ_lt_opt (k := 6) (by omega)
                    have hp56 : 0 < harmClusterEr 5 6 := by
                      rw [harmClusterEr_pair (by omega)]; positivity
                    have ha2 : a = 1 ∨ a = 2 := by omega
                    have hpa : 1 / 432 ≤ harmClusterEr a (a + 1) := by
                      rcases ha2 with rfl | rfl <;> rw [harmClusterEr_pair ha] <;> norm_num
                    norm_num at hsub5 hsub6
                    linarith
                  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
                    have hk_ge : a + 2 ≤ k' := by omega
                    have hpair_k := harmClusterEr_pair_ge_lt_of_le
                      (by omega : 1 ≤ a + 2) hk_ge
                    have hpa2 : harmClusterEr (a + 2) (a + 3) <
                        (1 / 4 : ℝ) * harmClusterEr a (a + 1) := by
                      rw [harmClusterEr_pair (by omega : 1 ≤ a + 2), harmClusterEr_pair ha]
                      have ha_pos : (0 : ℝ) < a := by positivity
                      have ha1_pos : (0 : ℝ) < (a : ℝ) + 1 := by positivity
                      have hpow2 : (1 / 2 : ℝ) ^ (a + 2) = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ a := by
                        rw [pow_add]; ring
                      have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ a := by positivity
                      have hrat : 1 / (3 * ((a : ℝ) + 2) ^ 2 * ((a : ℝ) + 2 + 1) ^ 2) <
                          1 / (3 * (a : ℝ) ^ 2 * ((a : ℝ) + 1) ^ 2) := by
                        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
                        nlinarith [sq_nonneg (a : ℝ)]
                      have hmul := mul_lt_mul_of_pos_left hrat
                        (by positivity : (0 : ℝ) < (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ a)
                      push_cast at hmul ⊢
                      rw [hpow2]
                      have hid1 : (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ a /
                          (3 * ((a : ℝ) + 2) ^ 2 * ((a : ℝ) + 2 + 1) ^ 2) =
                          (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ a *
                            (1 / (3 * ((a : ℝ) + 2) ^ 2 * ((a : ℝ) + 2 + 1) ^ 2)) := by ring
                      have hid2 : (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ a /
                          (3 * (a : ℝ) ^ 2 * ((a : ℝ) + 1) ^ 2)) =
                          (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ a *
                            (1 / (3 * (a : ℝ) ^ 2 * ((a : ℝ) + 1) ^ 2)) := by ring
                      linarith
                    have htail_lt := harmTailEr_sub_succ_lt_opt (k := k' + 2) (by omega)
                    have htail_bd : (1 / 2 : ℝ) ^ (k' + 2) *
                        (2 / (((k' + 2 : ℕ) : ℝ) ^ 2 * (((k' + 2 : ℕ) : ℝ) + 2) ^ 2)) <
                        (1 / 2 : ℝ) * harmClusterEr a (a + 1) := by
                      have hpow_le : (1 / 2 : ℝ) ^ (k' + 2) ≤ (1 / 2 : ℝ) ^ (a + 4) :=
                        pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
                      have hpow4 : (1 / 2 : ℝ) ^ (a + 4) = (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ a := by
                        rw [pow_add]; ring
                      have hden_le : 2 / (((k' + 2 : ℕ) : ℝ) ^ 2 * (((k' + 2 : ℕ) : ℝ) + 2) ^ 2) ≤
                          2 / (((a : ℝ) + 4) ^ 2 * ((a : ℝ) + 6) ^ 2) := by
                        have hka : (a : ℝ) + 4 ≤ ((k' + 2 : ℕ) : ℝ) := by
                          exact_mod_cast (by omega : a + 4 ≤ k' + 2)
                        have hka2 : (a : ℝ) + 6 ≤ ((k' + 2 : ℕ) : ℝ) + 2 := by linarith
                        gcongr
                      have h1 : (1 / 2 : ℝ) ^ (k' + 2) *
                          (2 / (((k' + 2 : ℕ) : ℝ) ^ 2 * (((k' + 2 : ℕ) : ℝ) + 2) ^ 2)) ≤
                          (1 / 2 : ℝ) ^ (a + 4) *
                            (2 / (((a : ℝ) + 4) ^ 2 * ((a : ℝ) + 6) ^ 2)) :=
                        mul_le_mul hpow_le hden_le (by positivity) (by positivity)
                      have hrat2 : (1 / 16 : ℝ) * (2 / (((a : ℝ) + 4) ^ 2 * ((a : ℝ) + 6) ^ 2)) <
                          1 / (6 * (a : ℝ) ^ 2 * ((a : ℝ) + 1) ^ 2) := by
                        have ha46 : ((a : ℝ) + 4) ^ 2 * ((a : ℝ) + 6) ^ 2 ≠ 0 := by positivity
                        have hid : (1 / 16 : ℝ) * (2 / (((a : ℝ) + 4) ^ 2 * ((a : ℝ) + 6) ^ 2)) =
                            1 / (8 * ((a : ℝ) + 4) ^ 2 * ((a : ℝ) + 6) ^ 2) := by
                          field_simp [ha46]; ring
                        rw [hid, div_lt_div_iff₀ (by positivity) (by positivity)]
                        have hha : (1 : ℝ) ≤ a := by exact_mod_cast ha
                        nlinarith [sq_nonneg (a : ℝ), sq_nonneg ((a : ℝ) ^ 2)]
                      have hmul2 := mul_lt_mul_of_pos_left hrat2
                        (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ a)
                      rw [harmClusterEr_pair ha]
                      rw [hpow4] at h1
                      have hid3 : (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ a /
                          (3 * (a : ℝ) ^ 2 * ((a : ℝ) + 1) ^ 2)) =
                          (1 / 2 : ℝ) ^ a * (1 / (6 * (a : ℝ) ^ 2 * ((a : ℝ) + 1) ^ 2)) := by
                        have ha0 : (a : ℝ) ≠ 0 := by positivity
                        have ha1 : (a : ℝ) + 1 ≠ 0 := by positivity
                        field_simp [ha0, ha1]; ring
                      have hid4 : (1 / 2 : ℝ) ^ a *
                          ((1 / 16 : ℝ) * (2 / (((a : ℝ) + 4) ^ 2 * ((a : ℝ) + 6) ^ 2))) =
                          (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ a *
                            (2 / (((a : ℝ) + 4) ^ 2 * ((a : ℝ) + 6) ^ 2)) := by ring
                      linarith
                    have hp_next : 0 < harmClusterEr (k' + 1) (k' + 2) := by
                      rw [harmClusterEr_pair (by omega)]; positivity
                    linarith
            rcases (by omega : b = a + 1 ∨ a + 2 ≤ b) with rfl | hab2
            · rw [harmBlocksErr]
              linarith
            · obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
              have hpair_lt : harmClusterEr a b' + harmClusterEr (b' + 1) (b' + 2) +
                    harmBlocksErr (canonBlocks m (b' + 3)) <
                    harmClusterEr a (b' + 1) + harmBlocksErr (canonBlocks (m + 1) (b' + 2)) := by
                rcases m with _ | m'
                · have h0 : harmBlocksErr (canonBlocks 0 (b' + 3)) = harmTailEr (b' + 3) := rfl
                  rw [h0, harmBlocksErr_canonBlocks_one_eq]
                  by_cases hb3 : b' + 2 ≤ 4
                  · rw [ite_eq_left hb3]
                    have hsub2 := (harmClusterEr_sub_prev_gt_both ha
                      (by omega : a + 2 ≤ b' + 1) (le_rfl : b' + 1 ≤ b' + 1)).2
                    rw [Nat.add_sub_cancel] at hsub2
                    linarith
                  · rw [ite_eq_right hb3]
                    have hsub2 := harmClusterEr_sub_prev_gt_pair_plus_tail ha
                      (by omega : a + 2 ≤ b' + 1)
                    rw [Nat.add_sub_cancel] at hsub2
                    rw [show b' + 1 + 1 = b' + 2 by omega,
                      show b' + 1 + 2 = b' + 3 by omega,
                      show b' + 1 + 3 = b' + 4 by omega] at hsub2
                    rw [show b' + 2 + 1 = b' + 3 by omega,
                      show b' + 2 + 2 = b' + 4 by omega]
                    have hp_nn : 0 ≤ harmClusterEr (b' + 2) (b' + 3) := by
                      rw [harmClusterEr_pair (by omega)]; positivity
                    linarith
                · have heq_c : canonBlocks (m' + 2) (b' + 2) =
                      .cons (b' + 2) (b' + 2) le_rfl (canonBlocks (m' + 1) (b' + 3)) := rfl
                  rw [heq_c, harmBlocksErr, harmClusterEr_singleton, zero_add]
                  have hsub2 := (harmClusterEr_sub_prev_gt_both ha
                    (by omega : a + 2 ≤ b' + 1) (le_rfl : b' + 1 ≤ b' + 1)).2
                  rw [Nat.add_sub_cancel] at hsub2
                  linarith
              let rest' : HarmBlocks (m + 1) (b' + 1) :=
                .cons (b' + 1) (b' + 2) (Nat.le_succ _) (canonBlocks m (b' + 3))
              have hB'_ne : HarmBlocks.cons a b' (by omega) rest' ≠ canonBlocks (m + 2) a := by
                intro heq
                have hfe := congrArg harmBlocksFirstEnd heq
                change b' = a at hfe
                omega
              have hmerged_lt := ih_b b' (Nat.lt_succ_self b') (by omega) rest' hB'_ne
              have hB'_err : harmBlocksErr (HarmBlocks.cons a b' (by omega) rest') =
                  harmClusterEr a b' + harmClusterEr (b' + 1) (b' + 2) +
                    harmBlocksErr (canonBlocks m (b' + 3)) := by
                simp only [rest', harmBlocksErr, add_assoc]
              have hcanon_eq : harmBlocksErr (canonBlocks (m + 2) a) =
                  harmBlocksErr (canonBlocks (m + 1) (a + 1)) := by
                rw [canonBlocks, harmBlocksErr, harmClusterEr_singleton, zero_add]
              rw [hB'_err, hcanon_eq] at hmerged_lt
              rw [harmBlocksErr]
              linarith
      exact hcons b hab rest hne

/-- Canonical unconstrained optimal set of `n`-means for `harmMeasureℝ` (`n ≥ 1`):
- `n = 1`: `{log 2}`
- `2 ≤ n ≤ 5`: `{1, 1/2, ..., 1/(n - 1), Av[n, ∞)}`
- `6 ≤ n`: `{1, 1/2, ..., 1/(n - 2), Av[n - 1, n], Av[n + 1, ∞)}`. -/
noncomputable def canonRealSet (n : ℕ) : Finset ℝ :=
  if n ≤ 1 then {harmTailAv 1}
  else if n ≤ 5 then
    ((Finset.Icc 1 (n - 1)).image (fun j : ℕ ↦ 1 / (j : ℝ))) ∪ {harmTailAv n}
  else
    ((Finset.Icc 1 (n - 2)).image (fun j : ℕ ↦ 1 / (j : ℝ))) ∪
      {harmClusterAv (n - 1) n, harmTailAv (n + 1)}

/-- Definitional equation for `canonRealSet`. -/
theorem canonRealSet_def (n : ℕ) :
    canonRealSet n =
      if n ≤ 1 then {harmTailAv 1}
      else if n ≤ 5 then
        ((Finset.Icc 1 (n - 1)).image (fun j : ℕ ↦ 1 / (j : ℝ))) ∪ {harmTailAv n}
      else
        ((Finset.Icc 1 (n - 2)).image (fun j : ℕ ↦ 1 / (j : ℝ))) ∪
          {harmClusterAv (n - 1) n, harmTailAv (n + 1)} :=
  rfl

/-- Canonical `n`th unconstrained quantization error `Q_n^{(u)}` for `harmMeasureℝ` (`n ≥ 1`):
- `1 ≤ n ≤ 5`: `Er[n, ∞)`
- `6 ≤ n`: `Er[n - 1, n] + Er[n + 1, ∞)`. -/
noncomputable def canonRealErr (n : ℕ) : ℝ :=
  if n ≤ 5 then harmTailEr n else harmClusterEr (n - 1) n + harmTailEr (n + 1)

/-- Definitional equation for `canonRealErr`. -/
theorem canonRealErr_def (n : ℕ) :
    canonRealErr n =
      if n ≤ 5 then harmTailEr n else harmClusterEr (n - 1) n + harmTailEr (n + 1) :=
  rfl

private theorem harmBlocksErr_canonBlocks_add :
    ∀ (m x : ℕ), harmBlocksErr (canonBlocks (m + 5) x) =
      harmBlocksErr (canonBlocks 1 (x + m + 4))
  | 0, x => by
    rw [harmBlocksErr_canonBlocks_add_two 3 x]
  | m + 1, x => by
    have heq : canonBlocks (m + 6) x = .cons x x le_rfl (canonBlocks (m + 5) (x + 1)) := rfl
    rw [heq, harmBlocksErr, harmClusterEr_singleton, zero_add,
      harmBlocksErr_canonBlocks_add m (x + 1),
      show x + 1 + m + 4 = x + (m + 1) + 4 by omega]

private theorem canonRealErr_eq_harmBlocksErr {n : ℕ} (hn : 1 ≤ n) :
    canonRealErr n = harmBlocksErr (canonBlocks (n - 1) 1) := by
  rw [canonRealErr_def]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rcases k with _ | _ | _ | _ | _ | m
  · simp [canonBlocks, harmBlocksErr]
  · simp [canonBlocks, harmBlocksErr]
  · simp [canonBlocks, harmBlocksErr]
  · simp [canonBlocks, harmBlocksErr]
  · simp [canonBlocks, harmBlocksErr]
  · have hge : ¬ m + 5 + 1 ≤ 5 := by omega
    rw [show m + 1 + 1 + 1 + 1 + 1 + 1 = m + 5 + 1 by omega, ite_eq_right hge,
      Nat.add_sub_cancel, harmBlocksErr_canonBlocks_add m 1,
      show 1 + m + 4 = m + 5 by omega, harmBlocksErr_canonBlocks_one_eq,
      ite_eq_right (by omega : ¬ m + 5 ≤ 4)]

/-- Strict decrease `canonRealErr n < canonRealErr m` for `1 ≤ m < n`. -/
theorem canonRealErr_strictAnti {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    canonRealErr n < canonRealErr m := by
  rw [canonRealErr_eq_harmBlocksErr hm, canonRealErr_eq_harmBlocksErr (by omega : 1 ≤ n)]
  obtain ⟨d, hd⟩ : ∃ d, n - 1 = (m - 1) + (d + 1) := ⟨n - m - 1, by omega⟩
  rw [hd]
  clear hd hmn
  induction d with
  | zero => exact harmBlocksErr_canonBlocks_succ_lt (m - 1) 1 le_rfl
  | succ d ih =>
    exact (harmBlocksErr_canonBlocks_succ_lt ((m - 1) + (d + 1)) 1 le_rfl).trans ih

/-- Nonemptiness of `canonRealSet n`. -/
theorem canonRealSet_nonempty (n : ℕ) : (canonRealSet n).Nonempty := by
  rw [canonRealSet_def]
  split_ifs
  · exact Finset.singleton_nonempty _
  · exact ⟨harmTailAv n, Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩
  · exact ⟨harmTailAv (n + 1), Finset.mem_union_right _
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩

/-- Cardinality upper bound `(canonRealSet n).card ≤ n` for `n ≥ 1`. -/
theorem canonRealSet_card_le {n : ℕ} (hn : 1 ≤ n) : (canonRealSet n).card ≤ n := by
  rw [canonRealSet_def]
  by_cases hn1 : n ≤ 1
  · rw [ite_eq_left hn1]; simp; omega
  · rw [ite_eq_right hn1]
    by_cases hn5 : n ≤ 5
    · rw [ite_eq_left hn5]
      refine (Finset.card_union_le _ _).trans ?_
      have h1 : ((Finset.Icc 1 (n - 1)).image (fun j : ℕ ↦ 1 / (j : ℝ))).card ≤ n - 1 :=
        Finset.card_image_le.trans (by simp)
      simp only [Finset.card_singleton]; omega
    · rw [ite_eq_right hn5]
      refine (Finset.card_union_le _ _).trans ?_
      have h1 : ((Finset.Icc 1 (n - 2)).image (fun j : ℕ ↦ 1 / (j : ℝ))).card ≤ n - 2 :=
        Finset.card_image_le.trans (by simp)
      have h2 : ({harmClusterAv (n - 1) n, harmTailAv (n + 1)} : Finset ℝ).card ≤ 2 :=
        Finset.card_le_two
      omega

/-- Exact squared distance from `1 / (k + 1)` to `canonRealSet n` (`n ≥ 1`). -/
theorem realPointSqDistToSet_canonRealSet {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    realPointSqDistToSet (1 / ((k : ℝ) + 1)) (canonRealSet n : Set ℝ) =
      if n ≤ 1 then (1 / ((k : ℝ) + 1) - harmTailAv 1) ^ 2
      else if n ≤ 5 then
        if k + 1 ≤ n - 1 then 0 else (1 / ((k : ℝ) + 1) - harmTailAv n) ^ 2
      else
        if k + 1 ≤ n - 2 then 0
        else if k + 1 ≤ n then (1 / ((k : ℝ) + 1) - harmClusterAv (n - 1) n) ^ 2
        else (1 / ((k : ℝ) + 1) - harmTailAv (n + 1)) ^ 2 := by
  have hne := canonRealSet_nonempty n
  obtain ⟨b, hb, hmin⟩ := (canonRealSet n).exists_min_image
    (fun y : ℝ ↦ (1 / ((k : ℝ) + 1) - y) ^ 2) hne
  have hpt : realPointSqDistToSet (1 / ((k : ℝ) + 1)) (canonRealSet n : Set ℝ) =
      (1 / ((k : ℝ) + 1) - b) ^ 2 := by
    rw [realPointSqDistToSet_def]
    refine le_antisymm (csInf_le ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ sq_nonneg _⟩ ⟨b, hb, rfl⟩)
      (le_csInf ⟨_, ⟨b, hb, rfl⟩⟩ ?_)
    rintro _ ⟨d, hd, rfl⟩
    exact hmin d hd
  rw [hpt]
  by_cases hn1 : n ≤ 1
  · obtain rfl : n = 1 := by omega
    rw [ite_eq_left hn1]
    have hmem : b = harmTailAv 1 := by
      have hb' := hb
      rw [canonRealSet_def, ite_eq_left hn1, Finset.mem_singleton] at hb'
      exact hb'
    rw [hmem]
  · rw [ite_eq_right hn1]
    by_cases hn5 : n ≤ 5
    · rw [ite_eq_left hn5]
      by_cases hk : k + 1 ≤ n - 1
      · rw [ite_eq_left hk]
        have hmem : 1 / ((k : ℝ) + 1) ∈ canonRealSet n := by
          rw [canonRealSet_def, ite_eq_right hn1, ite_eq_left hn5]
          exact Finset.mem_union_left _ (Finset.mem_image.2
            ⟨k + 1, Finset.mem_Icc.2 ⟨by omega, hk⟩, by push_cast; rfl⟩)
        have hle0 := hmin (1 / ((k : ℝ) + 1)) hmem
        simp at hle0
        simp [hle0]
      · rw [ite_eq_right hk]
        have hmem_av : harmTailAv n ∈ canonRealSet n := by
          rw [canonRealSet_def, ite_eq_right hn1, ite_eq_left hn5]
          exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
        have hle := hmin (harmTailAv n) hmem_av
        refine le_antisymm hle ?_
        rw [canonRealSet_def, ite_eq_right hn1, ite_eq_left hn5, Finset.mem_union,
          Finset.mem_image, Finset.mem_singleton] at hb
        rcases hb with ⟨m, hm, rfl⟩ | rfl
        · obtain ⟨_, hmn⟩ := Finset.mem_Icc.1 hm
          have hx_le : 1 / ((k : ℝ) + 1) ≤ 1 / (n : ℝ) :=
            one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : n ≤ k + 1))
          have hm_ge : 1 / (n : ℝ) + 1 / ((n : ℝ) * ((n : ℝ) - 1)) ≤ 1 / (m : ℝ) := by
            have h1 : 1 / ((n : ℝ) - 1) ≤ 1 / (m : ℝ) :=
              one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hmn)
            have hn0 : (n : ℝ) ≠ 0 := by positivity
            have hn1' : (n : ℝ) - 1 ≠ 0 := by
              have : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
              linarith
            have hid : 1 / (n : ℝ) + 1 / ((n : ℝ) * ((n : ℝ) - 1)) = 1 / ((n : ℝ) - 1) := by
              field_simp [hn0, hn1']; ring
            linarith
          have hav_succ := one_div_sub_harmTailAv_succ_lt_opt hn
          have hav_eq := harmTailAv_eq_succ hn
          have hav_lt : harmTailAv n < 1 / (n : ℝ) := harmTailAv_lt_one_div_opt hn
          have hav_diff : 1 / (n : ℝ) - harmTailAv n < 1 / ((n : ℝ) * ((n : ℝ) - 1)) := by
            have hn2' : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
            have hn_sub1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
            have hdiv_eq : (1 / 2 : ℝ) * (2 / ((n : ℝ) * ((n : ℝ) + 2))) =
                1 / ((n : ℝ) * ((n : ℝ) + 2)) := by ring
            have h1 : 1 / (n : ℝ) - harmTailAv n < 1 / ((n : ℝ) * ((n : ℝ) + 2)) := by linarith
            have h2 : 1 / ((n : ℝ) * ((n : ℝ) + 2)) ≤ 1 / ((n : ℝ) * ((n : ℝ) - 1)) :=
              one_div_le_one_div_of_le (mul_pos (by positivity) hn_sub1_pos) (by nlinarith)
            linarith
          have hrhs : |1 / ((k : ℝ) + 1) - 1 / (m : ℝ)| =
              1 / (m : ℝ) - 1 / ((k : ℝ) + 1) := by
            rw [abs_of_neg (by linarith)]; ring
          have habs : |1 / ((k : ℝ) + 1) - harmTailAv n| ≤ |1 / ((k : ℝ) + 1) - 1 / (m : ℝ)| := by
            rw [hrhs, abs_le]
            constructor <;> linarith
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
        · exact le_rfl
    · rw [ite_eq_right hn5]
      have hn6 : 6 ≤ n := by omega
      by_cases hk1 : k + 1 ≤ n - 2
      · rw [ite_eq_left hk1]
        have hmem : 1 / ((k : ℝ) + 1) ∈ canonRealSet n := by
          rw [canonRealSet_def, ite_eq_right hn1, ite_eq_right hn5]
          exact Finset.mem_union_left _ (Finset.mem_image.2
            ⟨k + 1, Finset.mem_Icc.2 ⟨by omega, hk1⟩, by push_cast; rfl⟩)
        have hle0 := hmin (1 / ((k : ℝ) + 1)) hmem
        simp at hle0
        simp [hle0]
      · rw [ite_eq_right hk1]
        have hpair_av : harmClusterAv (n - 1) n =
            (3 * (n : ℝ) - 1) / (3 * (n : ℝ) * ((n : ℝ) - 1)) := by
          have hp := harmClusterAv_pair (k := n - 1) (by omega)
          rw [show n - 1 + 1 = n by omega] at hp
          have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by simp [Nat.cast_sub (by omega : 1 ≤ n)]
          rw [hp, hcast]
          have hn0 : (n : ℝ) ≠ 0 := by positivity
          have hn1' : (n : ℝ) - 1 ≠ 0 := by
            have : (6 : ℝ) ≤ n := by exact_mod_cast hn6
            linarith
          field_simp [hn0, hn1']; ring
        have htail_lt : harmTailAv (n + 1) < 1 / ((n : ℝ) + 1) := by
          simpa using harmTailAv_lt_one_div_opt (k := n + 1) (by omega)
        have hnR : (6 : ℝ) ≤ n := by exact_mod_cast hn6
        have hn0 : (n : ℝ) ≠ 0 := by positivity
        have hn_sub1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
        have hn_sub2_pos : (0 : ℝ) < (n : ℝ) - 2 := by linarith
        have hn1' : (n : ℝ) - 1 ≠ 0 := hn_sub1_pos.ne'
        have hn2' : (n : ℝ) - 2 ≠ 0 := hn_sub2_pos.ne'
        have hnp1 : (n : ℝ) + 1 ≠ 0 := by positivity
        by_cases hk2 : k + 1 ≤ n
        · rw [ite_eq_left hk2]
          have hmem_pair : harmClusterAv (n - 1) n ∈ canonRealSet n := by
            rw [canonRealSet_def, ite_eq_right hn1, ite_eq_right hn5]
            exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
          refine le_antisymm (hmin (harmClusterAv (n - 1) n) hmem_pair) ?_
          have hx_ge : 1 / (n : ℝ) ≤ 1 / ((k : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hk2)
          have hx_le : 1 / ((k : ℝ) + 1) ≤ 1 / ((n : ℝ) - 1) := by
            have h1 : ((n - 1 : ℕ) : ℝ) ≤ (k : ℝ) + 1 := by
              exact_mod_cast (by omega : n - 1 ≤ k + 1)
            have h2 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by simp [Nat.cast_sub (by omega : 1 ≤ n)]
            rw [h2] at h1
            exact one_div_le_one_div_of_le hn_sub1_pos h1
          have hpair_bd : |1 / ((k : ℝ) + 1) - harmClusterAv (n - 1) n| ≤
              2 / (3 * (n : ℝ) * ((n : ℝ) - 1)) := by
            rw [hpair_av, abs_le]
            constructor
            · have h1 : -(2 / (3 * (n : ℝ) * ((n : ℝ) - 1))) =
                  1 / (n : ℝ) - (3 * (n : ℝ) - 1) / (3 * (n : ℝ) * ((n : ℝ) - 1)) := by
                field_simp [hn0, hn1']; ring
              linarith
            · have h1 : 1 / ((n : ℝ) - 1) - (3 * (n : ℝ) - 1) / (3 * (n : ℝ) * ((n : ℝ) - 1)) =
                  1 / (3 * (n : ℝ) * ((n : ℝ) - 1)) := by
                field_simp [hn0, hn1']; ring
              have h2 : (1 : ℝ) / (3 * (n : ℝ) * ((n : ℝ) - 1)) ≤
                  2 / (3 * (n : ℝ) * ((n : ℝ) - 1)) :=
                div_le_div_of_nonneg_right (by norm_num) (mul_pos (by positivity) hn_sub1_pos).le
              linarith
          have hpos_bd : 0 < 2 / (3 * (n : ℝ) * ((n : ℝ) - 1)) := by positivity
          rw [canonRealSet_def, ite_eq_right hn1, ite_eq_right hn5, Finset.mem_union,
            Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at hb
          rcases hb with ⟨m, hm, rfl⟩ | rfl | rfl
          · obtain ⟨_, hmn2⟩ := Finset.mem_Icc.1 hm
            have hm_ge : 1 / ((n : ℝ) - 2) ≤ 1 / (m : ℝ) := by
              have h1 : (m : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := by exact_mod_cast hmn2
              have h2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
                simp [Nat.cast_sub (by omega : 2 ≤ n)]
              rw [h2] at h1
              exact one_div_le_one_div_of_le (by positivity) h1
            have hgap : 2 / (3 * (n : ℝ) * ((n : ℝ) - 1)) <
                1 / ((n : ℝ) - 2) - 1 / ((n : ℝ) - 1) := by
              rw [div_sub_div _ _ hn2' hn1',
                div_lt_div_iff₀ (mul_pos (by positivity) hn_sub1_pos)
                  (mul_pos hn_sub2_pos hn_sub1_pos)]
              nlinarith
            have hle_m : 2 / (3 * (n : ℝ) * ((n : ℝ) - 1)) < 1 / (m : ℝ) - 1 / ((k : ℝ) + 1) := by
              linarith
            have hrhs : |1 / ((k : ℝ) + 1) - 1 / (m : ℝ)| =
                1 / (m : ℝ) - 1 / ((k : ℝ) + 1) := by
              rw [abs_of_neg (by linarith)]; ring
            have habs : |1 / ((k : ℝ) + 1) - harmClusterAv (n - 1) n| ≤
                |1 / ((k : ℝ) + 1) - 1 / (m : ℝ)| := by
              rw [hrhs]
              linarith [hpair_bd]
            simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
          · exact le_rfl
          · have hgap : 2 / (3 * (n : ℝ) * ((n : ℝ) - 1)) < 1 / (n : ℝ) - harmTailAv (n + 1) := by
              have h1 : 2 / (3 * (n : ℝ) * ((n : ℝ) - 1)) < 1 / (n : ℝ) - 1 / ((n : ℝ) + 1) := by
                rw [div_sub_div _ _ hn0 hnp1,
                  div_lt_div_iff₀ (mul_pos (by positivity) hn_sub1_pos) (by positivity)]
                nlinarith
              linarith
            have hle_t : 2 / (3 * (n : ℝ) * ((n : ℝ) - 1)) <
                1 / ((k : ℝ) + 1) - harmTailAv (n + 1) := by linarith
            have hrhs : |1 / ((k : ℝ) + 1) - harmTailAv (n + 1)| =
                1 / ((k : ℝ) + 1) - harmTailAv (n + 1) := abs_of_pos (by linarith)
            have habs : |1 / ((k : ℝ) + 1) - harmClusterAv (n - 1) n| ≤
                |1 / ((k : ℝ) + 1) - harmTailAv (n + 1)| := by
              rw [hrhs]
              linarith [hpair_bd]
            simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
        · rw [ite_eq_right hk2]
          have hmem_tail : harmTailAv (n + 1) ∈ canonRealSet n := by
            rw [canonRealSet_def, ite_eq_right hn1, ite_eq_right hn5]
            exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          refine le_antisymm (hmin (harmTailAv (n + 1)) hmem_tail) ?_
          have hx_le : 1 / ((k : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : n + 1 ≤ k + 1))
          have hlt_pair : harmTailAv (n + 1) < harmClusterAv (n - 1) n := by
            have h1 : 1 / ((n : ℝ) + 1) < (3 * (n : ℝ) - 1) / (3 * (n : ℝ) * ((n : ℝ) - 1)) := by
              rw [div_lt_div_iff₀ (by positivity) (mul_pos (by positivity) hn_sub1_pos)]
              nlinarith
            linarith
          have hdiff_tail : 1 / ((n : ℝ) + 1) - harmTailAv (n + 1) <
              harmClusterAv (n - 1) n - 1 / ((n : ℝ) + 1) := by
            have hs := one_div_sub_harmTailAv_succ_lt_opt (k := n + 1) (by omega)
            have heq := harmTailAv_eq_succ (k := n + 1) (by omega)
            push_cast at hs heq
            have hdiv_eq : (1 / 2 : ℝ) * (2 / (((n : ℝ) + 1) * ((n : ℝ) + 1 + 2))) =
                1 / (((n : ℝ) + 1) * ((n : ℝ) + 3)) := by ring
            have h1 : 1 / ((n : ℝ) + 1) - harmTailAv (n + 1) <
                1 / (((n : ℝ) + 1) * ((n : ℝ) + 3)) := by linarith
            have h2 : 1 / (((n : ℝ) + 1) * ((n : ℝ) + 3)) <
                (3 * (n : ℝ) - 1) / (3 * (n : ℝ) * ((n : ℝ) - 1)) - 1 / ((n : ℝ) + 1) := by
              have hid : (3 * (n : ℝ) - 1) / (3 * (n : ℝ) * ((n : ℝ) - 1)) - 1 / ((n : ℝ) + 1) =
                  (5 * (n : ℝ) - 1) / (3 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) + 1)) := by
                field_simp [hn0, hn1', hnp1]; ring
              rw [hid, div_lt_div_iff₀ (by positivity)
                (mul_pos (mul_pos (by positivity) hn_sub1_pos) (by positivity))]
              have hfac : 1 * (3 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) + 1)) <
                  (5 * (n : ℝ) - 1) * (((n : ℝ) + 1) * ((n : ℝ) + 3)) := by
                have hdiff_fac :
                    (5 * (n : ℝ) - 1) * (((n : ℝ) + 1) * ((n : ℝ) + 3)) -
                      1 * (3 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) + 1)) =
                      ((n : ℝ) + 1) * (2 * (n : ℝ) ^ 2 + 17 * (n : ℝ) - 3) := by ring
                have hq_pos : 0 < 2 * (n : ℝ) ^ 2 + 17 * (n : ℝ) - 3 := by nlinarith
                have hprod_pos : 0 < ((n : ℝ) + 1) * (2 * (n : ℝ) ^ 2 + 17 * (n : ℝ) - 3) :=
                  mul_pos (by positivity) hq_pos
                linarith
              exact hfac
            linarith [hpair_av]
          have hrhs : |1 / ((k : ℝ) + 1) - harmClusterAv (n - 1) n| =
              harmClusterAv (n - 1) n - 1 / ((k : ℝ) + 1) := by
            rw [abs_of_neg (by linarith)]; ring
          have habs_pair : |1 / ((k : ℝ) + 1) - harmTailAv (n + 1)| ≤
              |1 / ((k : ℝ) + 1) - harmClusterAv (n - 1) n| := by
            rw [hrhs, abs_le]
            constructor <;> linarith
          rw [canonRealSet_def, ite_eq_right hn1, ite_eq_right hn5, Finset.mem_union,
            Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at hb
          rcases hb with ⟨m, hm, rfl⟩ | rfl | rfl
          · obtain ⟨_, hmn2⟩ := Finset.mem_Icc.1 hm
            have hpair_lt_m : harmClusterAv (n - 1) n < 1 / (m : ℝ) := by
              have h1 : 1 / ((n : ℝ) - 2) ≤ 1 / (m : ℝ) := by
                have ha' : (m : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := by exact_mod_cast hmn2
                have hb' : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
                  simp [Nat.cast_sub (by omega : 2 ≤ n)]
                rw [hb'] at ha'
                exact one_div_le_one_div_of_le (by positivity) ha'
              have h2 : (3 * (n : ℝ) - 1) / (3 * (n : ℝ) * ((n : ℝ) - 1)) < 1 / ((n : ℝ) - 2) := by
                rw [div_lt_div_iff₀ (mul_pos (by positivity) hn_sub1_pos) hn_sub2_pos]
                nlinarith
              linarith [hpair_av]
            have hrhs_m : |1 / ((k : ℝ) + 1) - 1 / (m : ℝ)| =
                1 / (m : ℝ) - 1 / ((k : ℝ) + 1) := by
              rw [abs_of_neg (by linarith)]; ring
            have habs_m : |1 / ((k : ℝ) + 1) - harmClusterAv (n - 1) n| ≤
                |1 / ((k : ℝ) + 1) - 1 / (m : ℝ)| := by
              rw [hrhs, hrhs_m]
              linarith
            simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (habs_pair.trans habs_m) 2
          · simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs_pair 2
          · exact le_rfl

/-- Unconstrained distortion error of `canonRealSet n` equals `canonRealErr n` (`n ≥ 1`). -/
theorem realDistortionError_canonRealSet {n : ℕ} (hn : 1 ≤ n) :
    realDistortionError harmMeasureℝ (canonRealSet n : Set ℝ) = canonRealErr n := by
  rw [realDistortionError_harmMeasureℝ (canonRealSet_nonempty n)]
  simp_rw [realPointSqDistToSet_canonRealSet hn]
  rw [canonRealErr_def]
  by_cases hn1 : n ≤ 1
  · obtain rfl : n = 1 := by omega
    simp_rw [ite_eq_left hn1, ite_eq_left (by omega : 1 ≤ 5)]
    have h := tsum_harm_tail_sq_sub (k := 1) le_rfl (harmTailAv 1)
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero] at h
    simpa using h
  · simp_rw [ite_eq_right hn1]
    by_cases hn5 : n ≤ 5
    · simp_rw [ite_eq_left hn5]
      let f : ℕ → ℝ := fun k ↦ if k + 1 ≤ n - 1 then 0 else (1 / ((k : ℝ) + 1) - harmTailAv n) ^ 2
      change (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * f k) = harmTailEr n
      have hsf : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1) * f k) := by
        refine .of_norm_bounded (summable_harm_tail_sq_sub 1 (harmTailAv n)) fun k ↦ ?_
        rw [Real.norm_of_nonneg (by positivity)]
        dsimp only [f]
        split_ifs
        · rw [mul_zero]; positivity
        · simp only [Nat.cast_one, le_rfl]
      rw [← hsf.sum_add_tsum_nat_add (n - 1)]
      have hpref : (∑ k ∈ Finset.range (n - 1), (1 / 2 : ℝ) ^ (k + 1) * f k) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hk' : k + 1 ≤ n - 1 := by have := Finset.mem_range.1 hk; omega
        dsimp only [f]
        rw [ite_eq_left hk', mul_zero]
      have htail : (∑' j : ℕ, (1 / 2 : ℝ) ^ (j + (n - 1) + 1) * f (j + (n - 1))) =
          harmTailEr n := by
        have heq : (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + (n - 1) + 1) * f (j + (n - 1))) =
            fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + n) * (1 / ((j : ℝ) + n) - harmTailAv n) ^ 2 := by
          ext j
          have hnot : ¬ j + (n - 1) + 1 ≤ n - 1 := by omega
          dsimp only [f]
          rw [ite_eq_right hnot]
          have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by simp [Nat.cast_sub hn]
          rw [show j + (n - 1) + 1 = j + n by omega]
          push_cast
          rw [hcast]
          ring_nf
        have h := tsum_harm_tail_sq_sub hn (harmTailAv n)
        simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
          add_zero] at h
        rw [heq, h]
      rw [hpref, zero_add, htail]
    · simp_rw [ite_eq_right hn5]
      have hn6 : 6 ≤ n := by omega
      let f : ℕ → ℝ := fun k ↦
        if k + 1 ≤ n - 2 then 0
        else if k + 1 ≤ n then (1 / ((k : ℝ) + 1) - harmClusterAv (n - 1) n) ^ 2
        else (1 / ((k : ℝ) + 1) - harmTailAv (n + 1)) ^ 2
      change (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * f k) = harmClusterEr (n - 1) n + harmTailEr (n + 1)
      have hsf : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1) * f k) := by
        refine ((summable_harm_tail_sq_sub 1 (harmTailAv (n + 1))).add
          (summable_harm_tail_sq_sub 1 (harmClusterAv (n - 1) n))).of_norm_bounded fun k ↦ ?_
        rw [Real.norm_of_nonneg (by positivity)]
        dsimp only [f]
        simp only [Nat.cast_one]
        split_ifs
        · rw [mul_zero]; positivity
        · exact le_add_of_nonneg_left (by positivity)
        · exact le_add_of_nonneg_right (by positivity)
      rw [← hsf.sum_add_tsum_nat_add (n - 2)]
      have hpref : (∑ k ∈ Finset.range (n - 2), (1 / 2 : ℝ) ^ (k + 1) * f k) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hk' : k + 1 ≤ n - 2 := by have := Finset.mem_range.1 hk; omega
        dsimp only [f]
        rw [ite_eq_left hk', mul_zero]
      have hs_tail : Summable (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + (n - 2) + 1) * f (j + (n - 2))) :=
        ((summable_nat_add_iff (n - 2)).2 hsf).congr fun j ↦ by ring_nf
      rw [hpref, zero_add, ← hs_tail.sum_add_tsum_nat_add 2]
      have hmid : (∑ j ∈ Finset.range 2,
          (1 / 2 : ℝ) ^ (j + (n - 2) + 1) * f (j + (n - 2))) =
          harmClusterEr (n - 1) n := by
        rw [Finset.sum_range_succ, Finset.sum_range_one]
        have hnot0 : ¬ (0 + (n - 2) + 1 ≤ n - 2) := by omega
        have hle0 : 0 + (n - 2) + 1 ≤ n := by omega
        have hnot1 : ¬ (1 + (n - 2) + 1 ≤ n - 2) := by omega
        have hle1 : 1 + (n - 2) + 1 ≤ n := by omega
        dsimp only [f]
        rw [ite_eq_right hnot0, ite_eq_left hle0, ite_eq_right hnot1, ite_eq_left hle1]
        rw [harmClusterEr_def, show Finset.Icc (n - 1) n = {n - 1, n} by ext m; simp; omega,
          Finset.sum_pair (by omega)]
        have hcast1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by simp [Nat.cast_sub (by omega : 1 ≤ n)]
        have hcast2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by simp [Nat.cast_sub (by omega : 2 ≤ n)]
        rw [show 0 + (n - 2) + 1 = n - 1 by omega, show 1 + (n - 2) + 1 = n by omega]
        push_cast
        rw [hcast1, hcast2]
        ring_nf
      have hrem : (∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 2 + (n - 2) + 1) * f (j + 2 + (n - 2))) =
          harmTailEr (n + 1) := by
        have heq : (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + 2 + (n - 2) + 1) * f (j + 2 + (n - 2))) =
            fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + (n + 1)) *
              (1 / ((j : ℝ) + ↑(n + 1)) - harmTailAv (n + 1)) ^ 2 := by
          ext j
          have hnot1 : ¬ (j + 2 + (n - 2) + 1 ≤ n - 2) := by omega
          have hnot2 : ¬ (j + 2 + (n - 2) + 1 ≤ n) := by omega
          dsimp only [f]
          rw [ite_eq_right hnot1, ite_eq_right hnot2]
          have hcast2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := Nat.cast_sub (by omega)
          rw [show j + 2 + (n - 2) + 1 = j + (n + 1) by omega]
          push_cast
          rw [hcast2]
          ring_nf
        have h := tsum_harm_tail_sq_sub (by omega : 1 ≤ n + 1) (harmTailAv (n + 1))
        simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
          add_zero] at h
        rw [heq, h]
      rw [hmid, hrem]

private noncomputable def harmBlocksMeans : {k a : ℕ} → HarmBlocks k a → Finset ℝ
  | 0, _, .tail a => {harmTailAv a}
  | _ + 1, _, .cons a b _ rest => insert (harmClusterAv a b) (harmBlocksMeans rest)

private theorem harmBlocksMeans_canonBlocks {n : ℕ} (hn : 1 ≤ n) :
    harmBlocksMeans (canonBlocks (n - 1) 1) = canonRealSet n := by
  rw [canonRealSet_def]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rcases k with _ | _ | _ | _ | _ | m
  · simp [canonBlocks, harmBlocksMeans]
  · simp [canonBlocks, harmBlocksMeans]
  · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    simp [canonBlocks, harmBlocksMeans, hIcc]
  · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
    ext x
    simp [canonBlocks, harmBlocksMeans, hIcc]
  · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    have hIcc : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
    ext x
    simp [canonBlocks, harmBlocksMeans, hIcc]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    have hdecomp : ∀ m a : ℕ, 1 ≤ a →
        harmBlocksMeans (canonBlocks (m + 5) a) =
          ((Finset.Icc a (a + m + 3)).image (fun j : ℕ ↦ 1 / (j : ℝ))) ∪
            {harmClusterAv (a + m + 4) (a + m + 5), harmTailAv (a + m + 6)} := by
      intro m
      induction m with
      | zero =>
        intro a ha
        have hnot : ¬ a + 4 ≤ 4 := by omega
        have heq1 : canonBlocks 5 a =
            .cons a a le_rfl (.cons (a + 1) (a + 1) le_rfl
              (.cons (a + 2) (a + 2) le_rfl (.cons (a + 3) (a + 3) le_rfl
                (.cons (a + 4) (a + 5) (Nat.le_succ _) (.tail (a + 6)))))) := by
          simp [canonBlocks, hnot]
        rw [heq1]
        simp only [harmBlocksMeans, harmClusterAv_singleton ha,
          harmClusterAv_singleton (by omega : 1 ≤ a + 1),
          harmClusterAv_singleton (by omega : 1 ≤ a + 2),
          harmClusterAv_singleton (by omega : 1 ≤ a + 3)]
        have hIcc : Finset.Icc a (a + 0 + 3) = {a, a + 1, a + 2, a + 3} := by
          ext j; simp; omega
        rw [hIcc, show a + 3 + 1 = a + 0 + 4 by omega, show a + 5 = a + 0 + 5 by omega,
          show a + 5 + 1 = a + 0 + 6 by omega, Finset.image_insert, Finset.image_insert,
          Finset.image_insert, Finset.image_singleton]
        push_cast
        ext x
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
        tauto
      | succ m ih_m =>
        intro a ha
        have heq : canonBlocks (m + 1 + 5) a =
            .cons a a le_rfl (canonBlocks (m + 5) (a + 1)) := rfl
        rw [heq, harmBlocksMeans, harmClusterAv_singleton ha, ih_m (a + 1) (by omega)]
        have hIcc : Finset.Icc a (a + (m + 1) + 3) =
            insert a (Finset.Icc (a + 1) (a + 1 + m + 3)) := by
          ext j; simp; omega
        rw [hIcc, show a + 1 + m + 4 = a + (m + 1) + 4 by omega,
          show a + 1 + m + 5 = a + (m + 1) + 5 by omega,
          show a + 1 + m + 6 = a + (m + 1) + 6 by omega, Finset.image_insert]
        ext x
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
        tauto
    have hm1 : m + 5 = m + 1 + 1 + 1 + 1 + 1 := by omega
    have hm2 : 1 + m + 3 = m + 4 := by omega
    have hm3 : 1 + m + 4 = m + 1 + 1 + 1 + 1 + 1 := by omega
    have hm4 : 1 + m + 5 = m + 1 + 1 + 1 + 1 + 1 + 1 := by omega
    have hm5 : 1 + m + 6 = m + 1 + 1 + 1 + 1 + 1 + 1 + 1 := by omega
    have hd := hdecomp m 1 le_rfl
    rw [hm1, hm2, hm3, hm4, hm5] at hd
    exact hd

private theorem antitone_partition_spec :
    ∀ (v a : ℕ), 1 ≤ a → ∀ (f : ℕ → ℕ), Antitone f → (∀ j, f j ≤ v) →
      ∀ (y : ℕ → ℝ),
        ∃ k ≤ v, ∃ (B : HarmBlocks k a),
          harmBlocksErr B ≤ ∑' j : ℕ, (1 / 2 : ℝ) ^ (j + a) *
            (1 / ((j : ℝ) + a) - y (f j)) ^ 2 ∧
          (f 0 = v → (∀ u ≤ v, ∃ j, f j = u) →
            k = v ∧
            (harmBlocksErr B = ∑' j : ℕ, (1 / 2 : ℝ) ^ (j + a) *
              (1 / ((j : ℝ) + a) - y (f j)) ^ 2 →
              harmBlocksMeans B = (Finset.range (v + 1)).image y)) := by
  intro v
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    intro a ha f hf hle y
    by_cases hconst : ∀ j : ℕ, f j = f 0
    · refine ⟨0, Nat.zero_le _, .tail a, ?_, fun hf0 hsurj ↦ ?_⟩
      · rw [harmBlocksErr]
        have heq : (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + a) * (1 / ((j : ℝ) + a) - y (f j)) ^ 2) =
            fun j ↦ (1 / 2 : ℝ) ^ (j + a) * (1 / ((j : ℝ) + a) - y (f 0)) ^ 2 := by
          ext j; rw [hconst j]
        rw [heq, tsum_harm_tail_sq_sub ha (y (f 0))]
        have hw : 0 ≤ harmTailWeight a * (harmTailAv a - y (f 0)) ^ 2 :=
          mul_nonneg (by rw [harmTailWeight_eq ha]; positivity) (sq_nonneg _)
        linarith
      · obtain ⟨j0, hj0⟩ := hsurj 0 (Nat.zero_le v)
        obtain rfl : v = 0 := by have := hconst j0; omega
        refine ⟨rfl, fun heq ↦ ?_⟩
        rw [harmBlocksErr] at heq
        have heq' : (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + a) * (1 / ((j : ℝ) + a) - y (f j)) ^ 2) =
            fun j ↦ (1 / 2 : ℝ) ^ (j + a) * (1 / ((j : ℝ) + a) - y 0) ^ 2 := by
          ext j; rw [hconst j, hf0]
        rw [heq', tsum_harm_tail_sq_sub ha (y 0)] at heq
        have hw_pos : 0 < harmTailWeight a := by rw [harmTailWeight_eq ha]; positivity
        have hsq0 : (harmTailAv a - y 0) ^ 2 = 0 :=
          (mul_eq_zero.1 (by linarith)).resolve_left hw_pos.ne'
        have hy0 : harmTailAv a = y 0 := sub_eq_zero.1 (sq_eq_zero_iff.1 hsq0)
        simp [harmBlocksMeans, hy0]
    · push Not at hconst
      have hex : ∃ j : ℕ, f j < f 0 := by
        obtain ⟨j, hj⟩ := hconst
        exact ⟨j, lt_of_le_of_ne (hf (Nat.zero_le j)) hj⟩
      let j₀ := Nat.find hex
      have hj₀_lt : f j₀ < f 0 := Nat.find_spec hex
      have hj₀_pos : 1 ≤ j₀ := by
        by_contra h0
        have hj₀_eq : j₀ = 0 := by omega
        rw [hj₀_eq] at hj₀_lt
        exact lt_irrefl _ hj₀_lt
      have hj₀_const : ∀ j < j₀, f j = f 0 := fun j hj ↦
        le_antisymm (hf (Nat.zero_le j)) (not_lt.1 (Nat.find_min hex hj))
      let b := a + j₀ - 1
      have hab : a ≤ b := by omega
      let f' : ℕ → ℕ := fun j ↦ f (j + j₀)
      have hf'_anti : Antitone f' := fun i₁ i₂ h12 ↦ hf (by omega)
      have hf'_le : ∀ j, f' j ≤ f j₀ := fun j ↦ hf (by omega)
      obtain ⟨k', hk', rest, hle_rest, hsurj_rest⟩ :=
        ih (f j₀) (lt_of_lt_of_le hj₀_lt (hle 0)) (b + 1) (by omega) f' hf'_anti hf'_le y
      have hsumm : Summable (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + a) *
          (1 / ((j : ℝ) + a) - y (f j)) ^ 2) := by
        have hS_nn : 0 ≤ ∑ r ∈ Finset.range (v + 1), |y r| :=
          Finset.sum_nonneg fun r (_ : r ∈ Finset.range (v + 1)) ↦ abs_nonneg (y r)
        have hbd : ∀ j : ℕ, ‖(1 / 2 : ℝ) ^ (j + a) * (1 / ((j : ℝ) + a) - y (f j)) ^ 2‖ ≤
            (1 / 2 : ℝ) ^ j * (1 + ∑ r ∈ Finset.range (v + 1), |y r|) ^ 2 := by
          intro j
          rw [Real.norm_of_nonneg (by positivity)]
          have hpow : (1 / 2 : ℝ) ^ (j + a) ≤ (1 / 2 : ℝ) ^ j := by
            rw [pow_add]
            exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
          have hy_le : |y (f j)| ≤ ∑ r ∈ Finset.range (v + 1), |y r| :=
            Finset.single_le_sum (fun r (_ : r ∈ Finset.range (v + 1)) ↦ abs_nonneg (y r))
              (Finset.mem_range.2 (Nat.lt_succ_of_le (hle j)))
          have hx_le : (1 : ℝ) / ((j : ℝ) + a) ≤ 1 := by
            have h1 : (1 : ℝ) ≤ (j : ℝ) + a := by exact_mod_cast (by omega : 1 ≤ j + a)
            exact div_le_one_of_le₀ h1 (by positivity)
          have hdiff : |1 / ((j : ℝ) + a) - y (f j)| ≤ 1 + ∑ r ∈ Finset.range (v + 1), |y r| := by
            calc |1 / ((j : ℝ) + a) - y (f j)|
                ≤ |1 / ((j : ℝ) + a)| + |y (f j)| := abs_sub _ _
              _ ≤ 1 + ∑ r ∈ Finset.range (v + 1), |y r| := by
                  rw [abs_of_pos (by positivity)]; linarith
          have hsq : (1 / ((j : ℝ) + a) - y (f j)) ^ 2 ≤
              (1 + ∑ r ∈ Finset.range (v + 1), |y r|) ^ 2 := by
            simpa [sq_abs] using sq_le_sq'
              (by linarith [abs_nonneg (1 / ((j : ℝ) + a) - y (f j))]) hdiff
          exact mul_le_mul hpow hsq (sq_nonneg _) (by positivity)
        exact .of_norm_bounded ((summable_geometric_of_lt_one (by norm_num)
          (by norm_num : (1 / 2 : ℝ) < 1)).mul_right _) hbd
      have hpref : (∑ j ∈ Finset.range j₀, (1 / 2 : ℝ) ^ (j + a) *
          (1 / ((j : ℝ) + a) - y (f j)) ^ 2) =
          harmClusterEr a b + harmClusterWeight a b * (harmClusterAv a b - y (f 0)) ^ 2 := by
        rw [← sum_harm_cluster_sq_sub hab (y (f 0))]
        refine Finset.sum_bij' (fun j _ ↦ j + a) (fun m _ ↦ m - a)
          (fun j hj ↦ Finset.mem_Icc.2 (by have := Finset.mem_range.1 hj; omega))
          (fun m hm ↦ Finset.mem_range.2 (by have := Finset.mem_Icc.1 hm; omega))
          (fun j _ ↦ by omega)
          (fun m hm ↦ by have := Finset.mem_Icc.1 hm; omega)
          (fun j hj ↦ ?_)
        have hj' : j < j₀ := Finset.mem_range.1 hj
        rw [hj₀_const j hj']
        push_cast
        ring_nf
      have htail_eq : (∑' j : ℕ, (1 / 2 : ℝ) ^ ((j + j₀) + a) *
          (1 / (((j + j₀ : ℕ) : ℝ) + a) - y (f (j + j₀))) ^ 2) =
          ∑' j : ℕ, (1 / 2 : ℝ) ^ (j + (b + 1)) * (1 / ((j : ℝ) + ↑(b + 1)) - y (f' j)) ^ 2 := by
        refine tsum_congr fun j ↦ ?_
        have hcast : (b : ℝ) + 1 = (j₀ : ℝ) + a := by exact_mod_cast (by omega : b + 1 = j₀ + a)
        rw [show (j + j₀) + a = j + (b + 1) by omega]
        congr 2
        dsimp only [f']
        push_cast
        rw [hcast]
        ring_nf
      have hw_pos : 0 < harmClusterWeight a b := harmClusterWeight_pos hab
      have hw_nn : 0 ≤ harmClusterWeight a b * (harmClusterAv a b - y (f 0)) ^ 2 :=
        mul_nonneg hw_pos.le (sq_nonneg _)
      have hle0 := hle 0
      refine ⟨k' + 1, by omega, .cons a b hab rest, ?_, fun hf0 hsurj ↦ ?_⟩
      · rw [← hsumm.sum_add_tsum_nat_add j₀, harmBlocksErr, hpref, htail_eq]
        linarith
      · obtain ⟨v', rfl⟩ : ∃ v', v = v' + 1 := ⟨v - 1, by omega⟩
        have hfj₀_eq : f j₀ = v' := by
          obtain ⟨j₁, hj₁⟩ := hsurj v' (Nat.le_succ v')
          have hj₀1 : j₀ ≤ j₁ := Nat.find_min' hex (by omega)
          have h1 : f j₁ ≤ f j₀ := hf hj₀1
          omega
        have hf'_surj : ∀ u ≤ f j₀, ∃ j, f' j = u := fun u hu ↦ by
          obtain ⟨j₁, hj₁⟩ := hsurj u (by omega)
          have hj₀1 : j₀ ≤ j₁ := Nat.find_min' hex (by omega)
          refine ⟨j₁ - j₀, ?_⟩
          dsimp only [f']
          rw [Nat.sub_add_cancel hj₀1, hj₁]
        obtain ⟨hk'_eq, hmeans_rest⟩ := hsurj_rest (by simp [f']) hf'_surj
        refine ⟨by omega, fun heq ↦ ?_⟩
        rw [← hsumm.sum_add_tsum_nat_add j₀, harmBlocksErr, hpref, htail_eq, hf0] at heq
        have hw_nn' : 0 ≤ harmClusterWeight a b * (harmClusterAv a b - y (v' + 1)) ^ 2 :=
          hf0 ▸ hw_nn
        have heq_rest : harmBlocksErr rest =
            ∑' j : ℕ, (1 / 2 : ℝ) ^ (j + (b + 1)) *
              (1 / ((j : ℝ) + ↑(b + 1)) - y (f' j)) ^ 2 := by
          linarith
        have hsq0 : (harmClusterAv a b - y (v' + 1)) ^ 2 = 0 :=
          (mul_eq_zero.1 (by linarith)).resolve_left hw_pos.ne'
        have hy_eq : harmClusterAv a b = y (v' + 1) := sub_eq_zero.1 (sq_eq_zero_iff.1 hsq0)
        rw [harmBlocksMeans, hy_eq, hmeans_rest heq_rest, hfj₀_eq]
        symm
        rw [Finset.range_add_one, Finset.image_insert]

private theorem exists_antitone_nearest_index {β : Finset ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hcard : β.card = m) :
    ∃ (g : Fin m ↪o ℝ) (idx : ℕ → Fin m),
      g = β.orderEmbOfFin hcard ∧
      Antitone idx ∧
      (∀ k : ℕ, ∀ j : Fin m,
        (1 / ((k : ℝ) + 1) - g (idx k)) ^ 2 ≤ (1 / ((k : ℝ) + 1) - g j) ^ 2) ∧
      (∀ k : ℕ, realPointSqDistToSet (1 / ((k : ℝ) + 1)) (β : Set ℝ) =
        (1 / ((k : ℝ) + 1) - g (idx k)) ^ 2) := by
  let g : Fin m ↪o ℝ := β.orderEmbOfFin hcard
  have hex : ∀ k : ℕ, ∃ i : ℕ, ∃ hi : i < m,
      ∀ j : Fin m, (1 / ((k : ℝ) + 1) - g ⟨i, hi⟩) ^ 2 ≤ (1 / ((k : ℝ) + 1) - g j) ^ 2 := by
    intro k
    obtain ⟨j, _, hj⟩ := (Finset.univ : Finset (Fin m)).exists_min_image
      (fun i : Fin m ↦ (1 / ((k : ℝ) + 1) - g i) ^ 2) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    exact ⟨j.1, j.isLt, fun i ↦ hj i (Finset.mem_univ i)⟩
  let idx : ℕ → Fin m := fun k ↦ ⟨Nat.find (hex k), (Nat.find_spec (hex k)).fst⟩
  have hidx_min : ∀ k : ℕ, ∀ j : Fin m,
      (1 / ((k : ℝ) + 1) - g (idx k)) ^ 2 ≤ (1 / ((k : ℝ) + 1) - g j) ^ 2 :=
    fun k ↦ (Nat.find_spec (hex k)).snd
  have hidx_anti : Antitone idx := by
    intro k₁ k₂ h12
    by_contra hlt
    have hlt' : idx k₁ < idx k₂ := not_le.1 hlt
    have hy : g (idx k₁) < g (idx k₂) := g.strictMono hlt'
    have hx2 : 2 / ((k₂ : ℝ) + 1) ≤ 2 / ((k₁ : ℝ) + 1) :=
      div_le_div_of_nonneg_left zero_le_two (by positivity)
        (by exact_mod_cast Nat.succ_le_succ h12)
    have h1' := hidx_min k₁ (idx k₂)
    have h2' : (1 / ((k₂ : ℝ) + 1) - g (idx k₂)) ^ 2 <
        (1 / ((k₂ : ℝ) + 1) - g (idx k₁)) ^ 2 := by
      have hne : (1 / ((k₂ : ℝ) + 1) - g (idx k₂)) ^ 2 ≠
          (1 / ((k₂ : ℝ) + 1) - g (idx k₁)) ^ 2 := by
        intro heq
        have hlt_find := Nat.find_min (hex k₂) (show (idx k₁).1 < (idx k₂).1 from hlt')
        push Not at hlt_find
        obtain ⟨j, hj⟩ := hlt_find (idx k₁).isLt
        exact absurd (heq ▸ hidx_min k₂ j) (not_le.2 hj)
      exact lt_of_le_of_ne (hidx_min k₂ (idx k₁)) hne
    have hfac1 : (1 / ((k₁ : ℝ) + 1) - g (idx k₂)) ^ 2 -
        (1 / ((k₁ : ℝ) + 1) - g (idx k₁)) ^ 2 =
        (g (idx k₂) - g (idx k₁)) * (g (idx k₁) + g (idx k₂) - 2 / ((k₁ : ℝ) + 1)) := by ring
    have hfac2 : (1 / ((k₂ : ℝ) + 1) - g (idx k₂)) ^ 2 -
        (1 / ((k₂ : ℝ) + 1) - g (idx k₁)) ^ 2 =
        (g (idx k₂) - g (idx k₁)) * (g (idx k₁) + g (idx k₂) - 2 / ((k₂ : ℝ) + 1)) := by ring
    have hs1 : 0 ≤ (g (idx k₂) - g (idx k₁)) *
        (g (idx k₁) + g (idx k₂) - 2 / ((k₁ : ℝ) + 1)) := by linarith
    have hs2 : (g (idx k₂) - g (idx k₁)) *
        (g (idx k₁) + g (idx k₂) - 2 / ((k₂ : ℝ) + 1)) < 0 := by linarith
    have hdiff_pos : 0 < g (idx k₂) - g (idx k₁) := sub_pos.2 hy
    have hb1 : 2 / ((k₁ : ℝ) + 1) ≤ g (idx k₁) + g (idx k₂) := by nlinarith
    have hb2 : g (idx k₁) + g (idx k₂) < 2 / ((k₂ : ℝ) + 1) := by nlinarith
    linarith
  refine ⟨g, idx, rfl, hidx_anti, hidx_min, fun k ↦ ?_⟩
  rw [realPointSqDistToSet_def]
  refine le_antisymm (csInf_le ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ sq_nonneg _⟩
    ⟨g (idx k), Finset.orderEmbOfFin_mem β hcard (idx k), rfl⟩)
    (le_csInf ⟨_, ⟨g (idx k), Finset.orderEmbOfFin_mem β hcard (idx k), rfl⟩⟩ ?_)
  rintro _ ⟨b, hb, rfl⟩
  have hb' : b ∈ Set.range g := (Finset.range_orderEmbOfFin β hcard).symm ▸ (Finset.mem_coe.1 hb)
  obtain ⟨i, rfl⟩ := hb'
  exact hidx_min k i

private theorem realDistortionError_ge_canonRealErr {n : ℕ} (hn : 1 ≤ n) {β : Finset ℝ}
    (h1 : 1 ≤ β.card) (hle : β.card ≤ n) :
    canonRealErr n ≤ realDistortionError harmMeasureℝ (β : Set ℝ) := by
  have hβ : β.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨g, idx, hg, hidx_anti, _, hpt⟩ := exists_antitone_nearest_index h1 rfl
  let f : ℕ → ℕ := fun k ↦ (idx k).1
  let y : ℕ → ℝ := fun r ↦ if hr : r < β.card then g ⟨r, hr⟩ else 0
  have hlt_card : ∀ j : ℕ, (idx j).1 ≤ β.card - 1 := fun j ↦
    Nat.lt_succ_iff.1 ((idx j).isLt.trans_eq (Nat.succ_pred_eq_of_pos h1).symm)
  obtain ⟨k', hk', B, hle_B, _⟩ :=
    antitone_partition_spec (β.card - 1) 1 le_rfl f (fun a b hab ↦ hidx_anti hab) hlt_card y
  have hcanon_le : canonRealErr n ≤ harmBlocksErr B := by
    have hk'n : k' + 1 ≤ n := by omega
    rw [canonRealErr_eq_harmBlocksErr hn]
    have h1' : harmBlocksErr (canonBlocks (n - 1) 1) ≤ harmBlocksErr (canonBlocks k' 1) := by
      obtain ⟨d, hd⟩ : ∃ d, n - 1 = k' + d := ⟨n - 1 - k', by omega⟩
      rw [hd]
      clear hd
      induction d with
      | zero => simp
      | succ d ih_d =>
        exact (harmBlocksErr_canonBlocks_succ_lt (k' + d) 1 le_rfl).le.trans ih_d
    have h2' : harmBlocksErr (canonBlocks k' 1) ≤ harmBlocksErr B := by
      by_cases hB : B = canonBlocks k' 1
      · rw [hB]
      · exact (harmBlocksErr_canonBlocks_lt le_rfl B hB).le
    exact h1'.trans h2'
  have hsum_eq : (∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 1) * (1 / ((j : ℝ) + 1) - y (f j)) ^ 2) =
      realDistortionError harmMeasureℝ (β : Set ℝ) := by
    rw [realDistortionError_harmMeasureℝ hβ]
    refine tsum_congr fun j ↦ ?_
    dsimp only [y, f]
    rw [dite_eq_left (idx j).isLt, hpt j]
  linarith

/-- Universal unconstrained quantization error `Q_n^{(u)}` for `harmMeasureℝ` (`n ≥ 1`):
- `1 ≤ n ≤ 5`: `Er[n, ∞)`
- `6 ≤ n`: `Er[n - 1, n] + Er[n + 1, ∞)`. -/
theorem harmUnconstrained_error_all {n : ℕ} (hn : 1 ≤ n) :
    unconstrainedQuantizationError harmMeasureℝ n = canonRealErr n := by
  refine le_antisymm ?_ (le_unconstrainedQuantizationError hn fun β h1 hle ↦
    realDistortionError_ge_canonRealErr hn h1 hle)
  rw [← realDistortionError_canonRealSet hn]
  exact unconstrainedQuantizationError_le (Finset.card_pos.2 (canonRealSet_nonempty n))
    (canonRealSet_card_le hn)

/-- Universal characterization of the unique unconstrained optimal set of `n`-means for
`harmMeasureℝ` for **all** `n ≥ 1` (including `n = 1`, `2 ≤ n ≤ 5`, and `n ≥ 6` / `n ≥ 2001`). -/
theorem harmUnconstrained_opt_all {n : ℕ} (hn : 1 ≤ n) (β : Finset ℝ) :
    IsUnconstrainedOptimalSet harmMeasureℝ n β ↔ β = canonRealSet n := by
  constructor
  · rintro ⟨_, hcard, hdist, hvor⟩
    rw [harmUnconstrained_error_all hn] at hdist
    obtain ⟨g, idx, hg, hidx_anti, hidx_min, hpt⟩ := exists_antitone_nearest_index hn hcard
    have hidx_surj : Function.Surjective idx := by
      intro i
      have hpos := hvor (g i) (hg ▸ Finset.orderEmbOfFin_mem β hcard i)
      by_contra hnot
      push Not at hnot
      have hmeas : MeasurableSet (Metric.openVoronoiCell (β : Set ℝ) (g i)) :=
        (Metric.isOpen_openVoronoiCell_of_finite β.finite_toSet (g i)).measurableSet
      have hzero : harmMeasureℝ (Metric.openVoronoiCell (β : Set ℝ) (g i)) = 0 := by
        rw [harmMeasureℝ_def, Measure.sum_apply _ hmeas]
        have hz : (fun k : ℕ ↦
            (ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) • Measure.dirac (1 / ((k : ℝ) + 1)))
              (Metric.openVoronoiCell (β : Set ℝ) (g i))) = fun _ ↦ 0 := funext fun k ↦ by
          rw [smul_apply, Measure.dirac_apply' _ hmeas]
          have hnotin : 1 / ((k : ℝ) + 1) ∉ Metric.openVoronoiCell (β : Set ℝ) (g i) := by
            intro hmem
            have hne_i : idx k ≠ i := hnot k
            have hsq := mem_openVoronoiCell_real_iff_sq.1 hmem (g (idx k))
              (hg ▸ Finset.orderEmbOfFin_mem β hcard (idx k))
              (fun heq ↦ hne_i (g.injective heq))
            exact absurd (hidx_min k i) (not_le.2 hsq)
          rw [Set.indicator_of_notMem hnotin, smul_zero]
        rw [hz, tsum_zero]
      rw [hzero] at hpos
      exact lt_irrefl _ hpos
    let f : ℕ → ℕ := fun k ↦ (idx k).1
    let y : ℕ → ℝ := fun r ↦ if hr : r < n then g ⟨r, hr⟩ else 0
    have hf0 : f 0 = n - 1 := by
      obtain ⟨k0, hk0⟩ := hidx_surj ⟨n - 1, by omega⟩
      have hle1 : (idx k0).1 ≤ (idx 0).1 := hidx_anti (Nat.zero_le k0)
      have hle2 : (idx 0).1 ≤ n - 1 :=
        Nat.lt_succ_iff.1 ((idx 0).isLt.trans_eq (Nat.succ_pred_eq_of_pos hn).symm)
      have hk0' : (idx k0).1 = n - 1 := congrArg Fin.val hk0
      dsimp only [f]
      omega
    have hfsurj : ∀ u ≤ n - 1, ∃ j, f j = u := fun u hu ↦ by
      obtain ⟨j, hj⟩ := hidx_surj ⟨u, by omega⟩
      exact ⟨j, congrArg Fin.val hj⟩
    have hlt_n : ∀ j : ℕ, f j ≤ n - 1 := fun j ↦
      Nat.lt_succ_iff.1 ((idx j).isLt.trans_eq (Nat.succ_pred_eq_of_pos hn).symm)
    obtain ⟨k', _, B, hle_B, hspec⟩ :=
      antitone_partition_spec (n - 1) 1 le_rfl f (fun a b hab ↦ hidx_anti hab) hlt_n y
    obtain ⟨rfl, hmeans⟩ := hspec hf0 hfsurj
    have hsum_eq : (∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 1) * (1 / ((j : ℝ) + 1) - y (f j)) ^ 2) =
        realDistortionError harmMeasureℝ (β : Set ℝ) := by
      rw [realDistortionError_harmMeasureℝ (Finset.card_pos.1 (by omega))]
      refine tsum_congr fun j ↦ ?_
      dsimp only [y, f]
      rw [dite_eq_left (idx j).isLt, hpt j]
    have hB_canon : B = canonBlocks (n - 1) 1 := by
      by_contra hne
      have hlt := harmBlocksErr_canonBlocks_lt le_rfl B hne
      rw [← canonRealErr_eq_harmBlocksErr hn] at hlt
      linarith
    have heq_B : harmBlocksErr B =
        ∑' j : ℕ, (1 / 2 : ℝ) ^ (j + (1 : ℕ)) *
          (1 / ((j : ℝ) + ((1 : ℕ) : ℝ)) - y (f j)) ^ 2 := by
      have h1' : harmBlocksErr B = canonRealErr n := by
        rw [hB_canon, ← canonRealErr_eq_harmBlocksErr hn]
      simpa only [Nat.cast_one] using h1'.trans (hdist.symm.trans hsum_eq.symm)
    have himg_B := hmeans heq_B
    rw [hB_canon, harmBlocksMeans_canonBlocks hn] at himg_B
    have himg_β : (Finset.range (n - 1 + 1)).image y = β := by
      have hrange : (β : Set ℝ) = Set.range g :=
        hg ▸ (Finset.range_orderEmbOfFin β hcard).symm
      ext x
      simp only [Finset.mem_image, Finset.mem_range, y]
      constructor
      · rintro ⟨r, hr, rfl⟩
        rw [dite_eq_left (by omega : r < n)]
        exact hg ▸ Finset.orderEmbOfFin_mem β hcard ⟨r, by omega⟩
      · intro hx
        have hx' : x ∈ Set.range g := hrange ▸ Finset.mem_coe.2 hx
        obtain ⟨i, rfl⟩ := hx'
        exact ⟨i.1, by omega, by rw [dite_eq_left i.isLt]⟩
    exact himg_β.symm.trans himg_B.symm
  · rintro rfl
    rcases eq_or_lt_of_le hn with rfl | hn2
    · have hcanon1 : canonRealSet 1 = {harmTailAv 1} := by simp [canonRealSet_def]
      rw [hcanon1]
      refine isUnconstrainedOptimalSet_singleton_harm ?_
      rw [← hcanon1, harmUnconstrained_error_all le_rfl, realDistortionError_canonRealSet le_rfl]
    · have hlt : unconstrainedQuantizationError harmMeasureℝ n <
          unconstrainedQuantizationError harmMeasureℝ (n - 1) := by
        rw [harmUnconstrained_error_all hn, harmUnconstrained_error_all (by omega : 1 ≤ n - 1)]
        exact canonRealErr_strictAnti (by omega) (by omega)
      exact isUnconstrainedOptimalSet_of_lt_prev_harm hn2 hlt
        (Finset.card_pos.2 (canonRealSet_nonempty n)) (canonRealSet_card_le hn)
        ((realDistortionError_canonRealSet hn).trans (harmUnconstrained_error_all hn).symm)

/-- Exact cardinality `(canonRealSet n).card = n` for all `n ≥ 1`. -/
theorem canonRealSet_card {n : ℕ} (hn : 1 ≤ n) : (canonRealSet n).card = n :=
  ((harmUnconstrained_opt_all hn (canonRealSet n)).2 rfl).2.1

/-- Any nonempty finite `β` with `β.card ≤ n` achieving `canonRealErr n` equals
`canonRealSet n`. -/
theorem harmUnconstrained_eq_canonRealSet_of_error_eq {n : ℕ} (hn : 1 ≤ n) {β : Finset ℝ}
    (h1 : 1 ≤ β.card) (hle : β.card ≤ n)
    (hq : realDistortionError harmMeasureℝ (β : Set ℝ) = canonRealErr n) :
    β = canonRealSet n := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · obtain ⟨b, rfl⟩ := Finset.card_eq_one.1 (le_antisymm hle h1)
    exact (harmUnconstrained_opt_all le_rfl {b}).1
      (isUnconstrainedOptimalSet_singleton_harm
        (hq.trans (harmUnconstrained_error_all le_rfl).symm))
  · have hlt : unconstrainedQuantizationError harmMeasureℝ n <
        unconstrainedQuantizationError harmMeasureℝ (n - 1) := by
      rw [harmUnconstrained_error_all hn, harmUnconstrained_error_all (by omega : 1 ≤ n - 1)]
      exact canonRealErr_strictAnti (by omega) (by omega)
    exact (harmUnconstrained_opt_all hn β).1
      (isUnconstrainedOptimalSet_of_lt_prev_harm hn2 hlt h1 hle
        (hq.trans (harmUnconstrained_error_all hn).symm))

end Papers.arxiv_2507_07923
