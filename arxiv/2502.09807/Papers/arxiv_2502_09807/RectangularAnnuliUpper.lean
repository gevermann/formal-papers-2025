module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mumtaz Hussain, Benjamin Ward, "A note on
   limsup sets of annuli", arXiv:2502.09807, https://arxiv.org/abs/2502.09807v1, DOI:
   https://doi.org/10.1112/mtk.70023. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_09807.Defs

import PaperLib.MeasureTheory.Geometric.GaugeHausdorff
import Mathlib.Analysis.PSeries

/-!
# Covering Upper Bound and Water-Filling Threshold for Rectangular Annuli

This module formalizes the Section 4 covering upper bound and water-filling threshold for
rectangular limsup sets of annuli from Mumtaz Hussain and Benjamin Ward, *A note on limsup sets
of annuli* (`arXiv:2502.09807`, *Mathematika*, DOI `10.1112/mtk.70023`):

- **Section 4 upper bound** (`main.tex:602-628`): `dimH_rectAnnulusApproxSet_rpow_le`, covering
  each decomposed shifted hyperrectangle `R^{j,±}_{p,q}(Ψ, Φ)` (`0 ≤ p_i ≤ q`) by balls of
  optimal scale `q^{-(1 + τ_{k(j)})}`.
- **Water-filling threshold** (`main.tex:662-677`): `waterFillThreshold`,
  `waterFillThreshold_spec`, and `waterFillThreshold_le_of_inv_dim_le`.

## Main declarations

- `Papers.arxiv_2502_09807.dimH_rectAnnulusApproxSet_rpow_le`
- `Papers.arxiv_2502_09807.waterFillThreshold`
- `Papers.arxiv_2502_09807.waterFillThreshold_spec`
- `Papers.arxiv_2502_09807.waterFillThreshold_le_of_inv_dim_le`
-/

@[expose] public section

open Filter Finset Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2502_09807

/-! ### Grid Ball Cover for Open Axis-Aligned Hyperrectangles -/

private lemma exists_closedBall_grid_cover_rect' {d : ℕ} (center R : Fin d → ℝ)
    {η : ℝ} (hη : 0 < η) (hR : ∀ i, 0 < R i) :
    ∃ G : Finset (Fin d → ℝ), (G.card : ℝ) ≤ ∏ i : Fin d, (R i / η + 1) ∧
      {x : Fin d → ℝ | ∀ i, |x i - center i| < R i} ⊆ ⋃ z ∈ G, Metric.closedBall z η := by
  classical
  let m : Fin d → ℕ := fun i ↦ Nat.ceil (R i / η)
  let pt : (∀ i : Fin d, Fin (m i)) → (Fin d → ℝ) :=
    fun q i ↦ center i - R i + (2 * (q i : ℝ) + 1) * η
  refine ⟨Finset.univ.image pt, (Nat.cast_le.mpr Finset.card_image_le).trans <| by
    simp only [Finset.card_univ, Fintype.card_pi, Fintype.card_fin, Nat.cast_prod]
    gcongr with i
    exact (Nat.ceil_lt_add_one (div_pos (hR i) hη).le).le, fun x hx ↦ ?_⟩
  have hcoord : ∀ i : Fin d,
      ∃ q : Fin (m i), |x i - (center i - R i + (2 * (q : ℝ) + 1) * η)| ≤ η := fun i ↦ by
    have hxi := abs_lt.mp (hx i)
    let k : ℕ := Nat.floor ((x i - (center i - R i)) / (2 * η))
    have hk_nn : 0 ≤ (x i - (center i - R i)) / (2 * η) := div_nonneg (by linarith) (by positivity)
    have hk_lt : k < m i := by
      rw [← @Nat.cast_lt ℝ]
      calc (k : ℝ) ≤ (x i - (center i - R i)) / (2 * η) := Nat.floor_le hk_nn
        _ < (2 * R i) / (2 * η) := (div_lt_div_iff_of_pos_right (by positivity)).mpr (by linarith)
        _ = R i / η := by field_simp [hη.ne']
        _ ≤ m i := Nat.le_ceil _
    refine ⟨⟨k, hk_lt⟩, abs_le.mpr ⟨?_, ?_⟩⟩
    · have := (le_div_iff₀ (show (0 : ℝ) < 2 * η by positivity)).mp (Nat.floor_le hk_nn)
      nlinarith
    · have := (div_lt_iff₀ (show (0 : ℝ) < 2 * η by positivity)).mp
        (Nat.lt_floor_add_one ((x i - (center i - R i)) / (2 * η)))
      nlinarith
  choose q hq using hcoord
  refine mem_iUnion₂.mpr ⟨pt q, Finset.mem_image_of_mem pt (Finset.mem_univ q), ?_⟩
  rw [Metric.mem_closedBall, dist_pi_le_iff hη.le]; intro i; simpa [Real.dist_eq, pt] using hq i

/-! ### Section 4 Upper Bound for Rectangular Annuli -/

private lemma rectAnnulusDimFormula_pos {n : ℕ} (hn : 1 ≤ n) {τ_ψ τ_φ : Fin n → ℝ}
    (hψ : ∀ i, 0 < τ_ψ i) (hφ : ∀ i, 0 < τ_φ i) :
    0 < rectAnnulusDimFormula n τ_ψ τ_φ := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  obtain ⟨j₀⟩ := ‹Nonempty (Fin n)›
  refine lt_of_lt_of_le ?_ (rectAnnulusDimForCoord_le_rectAnnulusDimFormula τ_ψ τ_φ j₀)
  simp only [rectAnnulusDimForCoord_def, Finset.lt_inf'_iff]; intro k _
  have hτk_pos : 0 < rectAnnulusTau τ_ψ τ_φ j₀ k := by
    by_cases hkj : k = j₀
    · subst hkj; rw [rectAnnulusTau_self]; linarith [hψ k, hφ k]
    · rw [rectAnnulusTau_of_ne _ _ hkj]; exact hψ k
  have hsum_nn : 0 ≤ ∑ i ∈ Finset.univ.filter
      (fun i : Fin n ↦ i ≠ j₀ ∧ τ_ψ i < rectAnnulusTau τ_ψ τ_φ j₀ k),
      (rectAnnulusTau τ_ψ τ_φ j₀ k - τ_ψ i) :=
    Finset.sum_nonneg fun i hi ↦ sub_nonneg.mpr (Finset.mem_filter.mp hi).2.2.le
  exact div_pos (by linarith [le_max_left (0 : ℝ) (rectAnnulusTau τ_ψ τ_φ j₀ k - τ_ψ j₀ - τ_φ j₀)])
    (by linarith)

/-- **Section 4 upper bound (`main.tex:602-628`)**: for `1 ≤ n` and positive exponents `τ_ψ, τ_φ`,
`dimH (rectAnnulusApproxSet n (fun i q ↦ q ^ (-τ_ψ i)) (fun i q ↦ q ^ (-τ_φ i))) ≤
ENNReal.ofReal (rectAnnulusDimFormula n τ_ψ τ_φ)`. -/
theorem dimH_rectAnnulusApproxSet_rpow_le {n : ℕ} (hn : 1 ≤ n) {τ_ψ τ_φ : Fin n → ℝ}
    (hψ : ∀ i, 0 < τ_ψ i) (hφ : ∀ i, 0 < τ_φ i) :
    dimH (rectAnnulusApproxSet n (fun i q ↦ (q : ℝ) ^ (-τ_ψ i)) (fun i q ↦ (q : ℝ) ^ (-τ_φ i))) ≤
      ENNReal.ofReal (rectAnnulusDimFormula n τ_ψ τ_φ) := by
  classical
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let Ψ : Fin n → ℕ → ℝ := fun i q ↦ (q : ℝ) ^ (-τ_ψ i)
  let Φ : Fin n → ℕ → ℝ := fun i q ↦ (q : ℝ) ^ (-τ_φ i)
  have hΨ_tend : ∀ i, Filter.Tendsto (Ψ i) Filter.atTop (𝓝 0) := fun i ↦
    (tendsto_rpow_neg_atTop (hψ i)).comp tendsto_natCast_atTop_atTop
  have hΨΦ_pos : ∀ q : ℕ, 1 ≤ q → ∀ i : Fin n, 0 < Ψ i q ∧ 0 < Φ i q ∧ Φ i q ≤ 1 := by
    intro q hq i
    have hqR : (0 : ℝ) < (q : ℝ) := by positivity
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    exact ⟨Real.rpow_pos_of_pos hqR _, Real.rpow_pos_of_pos hqR _,
      Real.rpow_le_one_of_one_le_of_nonpos hq1 (by linarith [hφ i])⟩
  have hdim_pos : 0 < rectAnnulusDimFormula n τ_ψ τ_φ := rectAnnulusDimFormula_pos hn hψ hφ
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  let s : ℝ := rectAnnulusDimFormula n τ_ψ τ_φ + (ε : ℝ)
  have hs_gt : rectAnnulusDimFormula n τ_ψ τ_φ < s := by
    dsimp only [s]; linarith [show (0 : ℝ) < (ε : ℝ) from mod_cast hε]
  have hs_pos : 0 < s := hdim_pos.trans hs_gt
  let s_nn : ℝ≥0 := ⟨s, hs_pos.le⟩
  rw [show ENNReal.ofReal (rectAnnulusDimFormula n τ_ψ τ_φ) + ε = (s_nn : ℝ≥0∞) by
    rw [← ENNReal.ofReal_coe_nnreal (p := s_nn),
      show (s_nn : ℝ) = rectAnnulusDimFormula n τ_ψ τ_φ + (ε : ℝ) from rfl,
      ENNReal.ofReal_add hdim_pos.le ε.coe_nonneg, ENNReal.ofReal_coe_nnreal]]
  suffices hzero : μH[s_nn] (rectAnnulusApproxSet n Ψ Φ) = 0 by
    rw [dimH_eq_iInf]; exact iInf₂_le s_nn hzero
  have hk_ex : ∀ j : Fin n, ∃ k : Fin n, rectAnnulusDimForCoord τ_ψ τ_φ j =
      ((n : ℝ) + 1 +
        (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ≠ j ∧ τ_ψ i < rectAnnulusTau τ_ψ τ_φ j k),
          (rectAnnulusTau τ_ψ τ_φ j k - τ_ψ i)) +
        max 0 (rectAnnulusTau τ_ψ τ_φ j k - τ_ψ j - τ_φ j)) /
        (1 + rectAnnulusTau τ_ψ τ_φ j k) := fun j ↦ by
    obtain ⟨k, -, hk_min⟩ := Finset.exists_min_image Finset.univ
      (fun k : Fin n ↦ ((n : ℝ) + 1 +
        (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ≠ j ∧ τ_ψ i < rectAnnulusTau τ_ψ τ_φ j k),
          (rectAnnulusTau τ_ψ τ_φ j k - τ_ψ i)) +
        max 0 (rectAnnulusTau τ_ψ τ_φ j k - τ_ψ j - τ_φ j)) /
        (1 + rectAnnulusTau τ_ψ τ_φ j k)) Finset.univ_nonempty
    exact ⟨k, le_antisymm (rectAnnulusDimForCoord_le τ_ψ τ_φ j k) (by
      rw [rectAnnulusDimForCoord_def]
      exact Finset.le_inf' Finset.univ_nonempty _ fun m hm ↦ hk_min m hm)⟩
  choose k hk_eq using hk_ex
  let τk : Fin n → ℝ := fun j ↦ rectAnnulusTau τ_ψ τ_φ j (k j)
  let Sj : Fin n → ℝ := fun j ↦
    (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ≠ j ∧ τ_ψ i < τk j), (τk j - τ_ψ i)) +
      max 0 (τk j - τ_ψ j - τ_φ j)
  have hτk_pos : ∀ j, 0 < τk j := fun j ↦ by
    dsimp only [τk]; by_cases h : k j = j
    · rw [h, rectAnnulusTau_self]; linarith [hψ j, hφ j]
    · rw [rectAnnulusTau_of_ne _ _ h]; exact hψ (k j)
  have hexp_lt : ∀ j, (n : ℝ) + Sj j - s * (1 + τk j) < -1 := fun j ↦ by
    have hle : ((n : ℝ) + 1 + Sj j) / (1 + τk j) ≤ rectAnnulusDimFormula n τ_ψ τ_φ := by
      dsimp only [Sj, τk]
      rw [← add_assoc]
      exact (hk_eq j).symm.le.trans (rectAnnulusDimForCoord_le_rectAnnulusDimFormula τ_ψ τ_φ j)
    have hmul : (n : ℝ) + 1 + Sj j ≤ rectAnnulusDimFormula n τ_ψ τ_φ * (1 + τk j) :=
      (div_le_iff₀ (by linarith [hτk_pos j])).mp hle
    have hlt : rectAnnulusDimFormula n τ_ψ τ_φ * (1 + τk j) < s * (1 + τk j) :=
      mul_lt_mul_of_pos_right hs_gt (by linarith [hτk_pos j])
    linarith
  have hcover_single : ∀ (m : ℕ) (j : Fin n) (c : Fin n → ℝ)
      (hR : ∀ i : Fin n, 0 < if i = j then Φ j (m + 1) * Ψ j (m + 1) / (2 * ((m + 1 : ℕ) : ℝ))
        else Ψ i (m + 1) / ((m + 1 : ℕ) : ℝ)),
      ∃ G : Finset (Fin n → ℝ), (G.card : ℝ) ≤ (2 : ℝ) ^ n * ((m + 1 : ℕ) : ℝ) ^ Sj j ∧
        {x : Fin n → ℝ | ∀ i, |x i - c i| <
          if i = j then Φ j (m + 1) * Ψ j (m + 1) / (2 * ((m + 1 : ℕ) : ℝ))
          else Ψ i (m + 1) / ((m + 1 : ℕ) : ℝ)} ⊆
          ⋃ z ∈ G, Metric.closedBall z (((m + 1 : ℕ) : ℝ) ^ (-(1 + τk j))) := fun m j c hR ↦ by
    have hq_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hq_ge1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by norm_cast; omega
    obtain ⟨G, hG_card, hG_cov⟩ := exists_closedBall_grid_cover_rect' c _
      (Real.rpow_pos_of_pos hq_pos _) hR
    refine ⟨G, hG_card.trans ?_, hG_cov⟩
    let e_exp : Fin n → ℝ := fun i ↦
      if i = j then max 0 (τk j - τ_ψ j - τ_φ j)
      else if τ_ψ i < τk j then τk j - τ_ψ i else 0
    have hprod_le : ∏ i : Fin n, ((if i = j then
          Φ j (m + 1) * Ψ j (m + 1) / (2 * ((m + 1 : ℕ) : ℝ))
        else Ψ i (m + 1) / ((m + 1 : ℕ) : ℝ)) / ((m + 1 : ℕ) : ℝ) ^ (-(1 + τk j)) + 1) ≤
        ∏ i : Fin n, (2 * ((m + 1 : ℕ) : ℝ) ^ e_exp i) := by
      gcongr with i
      by_cases hij : i = j
      · subst hij; simp only [ite_true, e_exp, Ψ, Φ]
        have hle_side : ((m + 1 : ℕ) : ℝ) ^ (-τ_φ i) * ((m + 1 : ℕ) : ℝ) ^ (-τ_ψ i) /
            (2 * ((m + 1 : ℕ) : ℝ)) ≤
            ((m + 1 : ℕ) : ℝ) ^ (-(1 + τ_ψ i + τ_φ i)) := by
          have hpow : ((m + 1 : ℕ) : ℝ) ^ (-τ_φ i) * ((m + 1 : ℕ) : ℝ) ^ (-τ_ψ i) /
              ((m + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) ^ (-(1 + τ_ψ i + τ_φ i)) := by
            rw [← Real.rpow_add hq_pos, ← Real.rpow_sub_one hq_pos.ne']; congr 1; ring
          rw [show ((m + 1 : ℕ) : ℝ) ^ (-τ_φ i) * ((m + 1 : ℕ) : ℝ) ^ (-τ_ψ i) /
              (2 * ((m + 1 : ℕ) : ℝ)) =
              (((m + 1 : ℕ) : ℝ) ^ (-τ_φ i) * ((m + 1 : ℕ) : ℝ) ^ (-τ_ψ i) /
                ((m + 1 : ℕ) : ℝ)) / 2 by ring, hpow]
          exact div_le_self (Real.rpow_nonneg hq_pos.le _) (by norm_num : (1 : ℝ) ≤ 2)
        have hdiv_le : ((m + 1 : ℕ) : ℝ) ^ (-(1 + τ_ψ i + τ_φ i)) /
            ((m + 1 : ℕ) : ℝ) ^ (-(1 + τk i)) ≤
            ((m + 1 : ℕ) : ℝ) ^ max 0 (τk i - τ_ψ i - τ_φ i) := by
          rw [← Real.rpow_sub hq_pos,
            show -(1 + τ_ψ i + τ_φ i) - -(1 + τk i) = τk i - τ_ψ i - τ_φ i by ring]
          exact Real.rpow_le_rpow_of_exponent_le hq_ge1 (le_max_right _ _)
        have h1_le : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ max 0 (τk i - τ_ψ i - τ_φ i) :=
          Real.one_le_rpow hq_ge1 (le_max_left _ _)
        have hpos_den : 0 < ((m + 1 : ℕ) : ℝ) ^ (-(1 + τk i)) := Real.rpow_pos_of_pos hq_pos _
        linarith [div_le_div_of_nonneg_right hle_side hpos_den.le]
      · simp only [hij, ite_false, e_exp, Ψ]
        have hpow : ((m + 1 : ℕ) : ℝ) ^ (-τ_ψ i) / ((m + 1 : ℕ) : ℝ) /
            ((m + 1 : ℕ) : ℝ) ^ (-(1 + τk j)) =
            ((m + 1 : ℕ) : ℝ) ^ (τk j - τ_ψ i) := by
          rw [← Real.rpow_sub_one hq_pos.ne', ← Real.rpow_sub hq_pos]; congr 1; ring
        rw [hpow]
        split_ifs with hlt
        · linarith [Real.one_le_rpow hq_ge1 (show 0 ≤ τk j - τ_ψ i by linarith)]
        · rw [Real.rpow_zero]
          linarith [Real.rpow_le_one_of_one_le_of_nonpos hq_ge1
            (show τk j - τ_ψ i ≤ 0 by linarith [not_lt.mp hlt])]
    refine hprod_le.trans_eq ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.rpow_sum_of_pos hq_pos]
    congr 2; dsimp only [e_exp, Sj]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), add_comm]
    simp only [ite_true]
    congr 1
    have hsub : ∑ i ∈ Finset.univ.erase j,
        (if i = j then max 0 (τk j - τ_ψ j - τ_φ j) else if τ_ψ i < τk j then τk j - τ_ψ i else 0) =
        ∑ i ∈ Finset.univ.erase j, (if τ_ψ i < τk j then τk j - τ_ψ i else 0) :=
      Finset.sum_congr rfl fun i hi ↦ by simp [Finset.ne_of_mem_erase hi]
    have hfilt : (Finset.univ.erase j).filter (fun i : Fin n ↦ τ_ψ i < τk j) =
        Finset.univ.filter (fun i : Fin n ↦ i ≠ j ∧ τ_ψ i < τk j) := by
      ext i; simp [and_comm]
    rw [hsub, ← Finset.sum_filter, hfilt]
  let idxType := Fin n × Bool × (Fin n → ℤ) × (Fin n → ℝ)
  have hlevel : ∀ m : ℕ, ∃ (I_m : Finset idxType) (B_m : idxType → Set (Fin n → ℝ))
      (r_m : idxType → ℝ),
      (∀ u ∈ I_m, 0 < r_m u) ∧
      (∀ u ∈ I_m, Metric.ediam (B_m u) ≤ ENNReal.ofReal (r_m u)) ∧
      (⋃ (p : Fin n → ℤ) (_ : ∀ i : Fin n, 0 ≤ p i ∧ p i ≤ ((m + 1 : ℕ) : ℤ)),
        rectAnnulus p (m + 1) Ψ Φ) ⊆ ⋃ u ∈ I_m, B_m u ∧
      ∑ u ∈ I_m, (r_m u) ^ s ≤
        ∑ j : Fin n, (2 : ℝ) ^ ((2 : ℝ) * (n : ℝ) + 1 + s) *
          ((m + 1 : ℕ) : ℝ) ^ ((n : ℝ) + Sj j - s * (1 + τk j)) := fun m ↦ by
    let q : ℕ := m + 1
    have hq1 : 1 ≤ q := Nat.succ_pos m
    have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
    let box : Finset (Fin n → ℤ) := Fintype.piFinset fun _ : Fin n ↦ Finset.Icc 0 (q : ℤ)
    have hbox_card : (box.card : ℝ) ≤ (2 : ℝ) ^ n * (q : ℝ) ^ n := by
      simp only [box, Fintype.card_piFinset, Int.card_Icc, sub_zero, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, Nat.cast_pow]
      rw [← mul_pow]
      refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ n
      have hcast : (((q : ℤ) + 1).toNat : ℝ) = (q : ℝ) + 1 := by
        exact_mod_cast (by omega : ((q : ℤ) + 1).toNat = (q : ℤ) + 1)
      rw [hcast]; linarith [show (1 : ℝ) ≤ (q : ℝ) by exact_mod_cast hq1]
    let centerOf : Fin n → Bool → (Fin n → ℤ) → (Fin n → ℝ) := fun j sign p i ↦
      if i = j then
        (p j : ℝ) / (q : ℝ) + (if sign then 1 else -1) *
          ((2 - Φ j q) * Ψ j q / (2 * (q : ℝ)))
      else (p i : ℝ) / (q : ℝ)
    let radVec : Fin n → Fin n → ℝ := fun j i ↦
      if i = j then Φ j q * Ψ j q / (2 * (q : ℝ)) else Ψ i q / (q : ℝ)
    have hrad_pos : ∀ j i, 0 < radVec j i := fun j i ↦ by
      dsimp only [radVec]; split_ifs
      · exact div_pos (mul_pos (hΨΦ_pos q hq1 j).2.1 (hΨΦ_pos q hq1 j).1) (by positivity)
      · exact div_pos (hΨΦ_pos q hq1 i).1 hq_pos
    choose G_of hG_card hG_cov using fun (j : Fin n) (sign : Bool) (p : Fin n → ℤ) ↦
      hcover_single m j (centerOf j sign p) (hrad_pos j)
    let I_m : Finset idxType :=
      Finset.univ.biUnion fun j : Fin n ↦
        ({true, false} : Finset Bool).biUnion fun sign ↦
          box.biUnion fun p ↦
            (G_of j sign p).image fun z ↦ (j, sign, p, z)
    let B_m : idxType → Set (Fin n → ℝ) := fun u ↦
      Metric.closedBall u.2.2.2 ((q : ℝ) ^ (-(1 + τk u.1)))
    let r_m : idxType → ℝ := fun u ↦ 2 * (q : ℝ) ^ (-(1 + τk u.1))
    refine ⟨I_m, B_m, r_m,
      fun u _ ↦ mul_pos two_pos (Real.rpow_pos_of_pos hq_pos _),
      fun u _ ↦ Metric.ediam_le_of_forall_dist_le fun x hx y hy ↦ by
        rw [Metric.mem_closedBall] at hx hy; linarith [dist_triangle_right x y u.2.2.2],
      fun x hx ↦ ?_, ?_⟩
    · rcases mem_iUnion₂.mp hx with ⟨p, hp, hxp⟩
      rw [rectAnnulus_eq_iUnion_shiftedRect p hq1 (fun i ↦ (hΨΦ_pos q hq1 i).1)
        (fun i ↦ (hΨΦ_pos q hq1 i).2)] at hxp
      rcases Set.mem_iUnion.mp hxp with ⟨j, hpos | hneg⟩
      · have hx_rect : x ∈ {y : Fin n → ℝ | ∀ i, |y i - centerOf j true p i| < radVec j i} := by
          intro i
          by_cases hij : i = j
          · subst hij; simp only [centerOf, radVec, ite_true, one_mul]; exact hpos.2
          · simp only [centerOf, radVec, hij, ite_false]; exact hpos.1 i hij
        rcases mem_iUnion₂.mp (hG_cov j true p hx_rect) with ⟨z, hzG, hxz⟩
        refine mem_iUnion₂.mpr ⟨(j, true, p, z), ?_, hxz⟩
        refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
          Finset.mem_biUnion.mpr ⟨true, by simp, Finset.mem_biUnion.mpr ⟨p, ?_,
            Finset.mem_image.mpr ⟨z, hzG, rfl⟩⟩⟩⟩
        exact Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr (hp i)
      · have hx_rect : x ∈ {y : Fin n → ℝ | ∀ i, |y i - centerOf j false p i| < radVec j i} := by
          intro i
          by_cases hij : i = j
          · subst hij
            simp only [centerOf, radVec, ite_true, Bool.false_eq_true, ite_false, neg_one_mul]
            simpa [sub_eq_add_neg] using hneg.2
          · simp only [centerOf, radVec, hij, ite_false]; exact hneg.1 i hij
        rcases mem_iUnion₂.mp (hG_cov j false p hx_rect) with ⟨z, hzG, hxz⟩
        refine mem_iUnion₂.mpr ⟨(j, false, p, z), ?_, hxz⟩
        refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
          Finset.mem_biUnion.mpr ⟨false, by simp, Finset.mem_biUnion.mpr ⟨p, ?_,
            Finset.mem_image.mpr ⟨z, hzG, rfl⟩⟩⟩⟩
        exact Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr (hp i)
    · calc ∑ u ∈ I_m, (r_m u) ^ s
          = ∑ j : Fin n, ∑ sign ∈ ({true, false} : Finset Bool), ∑ p ∈ box,
              ∑ _z ∈ G_of j sign p, (2 * (q : ℝ) ^ (-(1 + τk j))) ^ s := by
            dsimp only [I_m]
            rw [Finset.sum_biUnion]
            · refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.sum_biUnion]
              · refine Finset.sum_congr rfl fun sign _ ↦ ?_
                rw [Finset.sum_biUnion]
                · refine Finset.sum_congr rfl fun p _ ↦ ?_
                  rw [Finset.sum_image (fun z₁ _ z₂ _ h ↦ congrArg (fun x : idxType ↦ x.2.2.2) h)]
                · intro p₁ _ p₂ _ hp12
                  refine Finset.disjoint_left.mpr fun u hu1 hu2 ↦ hp12 ?_
                  rcases Finset.mem_image.mp hu1 with ⟨z₁, _, rfl⟩
                  rcases Finset.mem_image.mp hu2 with ⟨z₂, _, h⟩
                  exact (congrArg (fun x : idxType ↦ x.2.2.1) h).symm
              · intro s₁ _ s₂ _ hs12
                refine Finset.disjoint_left.mpr fun u hu1 hu2 ↦ hs12 ?_
                rcases Finset.mem_biUnion.mp hu1 with ⟨p₁, _, hp1⟩
                rcases Finset.mem_biUnion.mp hu2 with ⟨p₂, _, hp2⟩
                rcases Finset.mem_image.mp hp1 with ⟨z₁, _, rfl⟩
                rcases Finset.mem_image.mp hp2 with ⟨z₂, _, h⟩
                exact (congrArg (fun x : idxType ↦ x.2.1) h).symm
            · intro j₁ _ j₂ _ hj12
              refine Finset.disjoint_left.mpr fun u hu1 hu2 ↦ hj12 ?_
              rcases Finset.mem_biUnion.mp hu1 with ⟨s₁, _, hs1⟩
              rcases Finset.mem_biUnion.mp hu2 with ⟨s₂, _, hs2⟩
              rcases Finset.mem_biUnion.mp hs1 with ⟨p₁, _, hp1⟩
              rcases Finset.mem_biUnion.mp hs2 with ⟨p₂, _, hp2⟩
              rcases Finset.mem_image.mp hp1 with ⟨z₁, _, rfl⟩
              rcases Finset.mem_image.mp hp2 with ⟨z₂, _, h⟩
              exact (congrArg (fun x : idxType ↦ x.1) h).symm
        _ ≤ ∑ j : Fin n, (2 : ℝ) ^ ((2 : ℝ) * (n : ℝ) + 1 + s) *
              (q : ℝ) ^ ((n : ℝ) + Sj j - s * (1 + τk j)) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hterm_j : ∀ (sign : Bool) (p : Fin n → ℤ),
                (∑ _z ∈ G_of j sign p, (2 * (q : ℝ) ^ (-(1 + τk j))) ^ s) ≤
                  ((2 : ℝ) ^ n * (q : ℝ) ^ Sj j) * (2 * (q : ℝ) ^ (-(1 + τk j))) ^ s :=
              fun sign p ↦ by
                rw [Finset.sum_const, nsmul_eq_mul]
                exact mul_le_mul_of_nonneg_right (hG_card j sign p) (by positivity)
            have hsum_p : ∀ sign : Bool,
                (∑ p ∈ box, ∑ _z ∈ G_of j sign p, (2 * (q : ℝ) ^ (-(1 + τk j))) ^ s) ≤
                  ((2 : ℝ) ^ n * (q : ℝ) ^ n) *
                    (((2 : ℝ) ^ n * (q : ℝ) ^ Sj j) * (2 * (q : ℝ) ^ (-(1 + τk j))) ^ s) :=
              fun sign ↦ (Finset.sum_le_sum fun p _ ↦ hterm_j sign p).trans <| by
                rw [Finset.sum_const, nsmul_eq_mul]
                exact mul_le_mul_of_nonneg_right hbox_card (by positivity)
            have h2b : ({true, false} : Finset Bool).card = 2 := by decide
            calc ∑ sign ∈ ({true, false} : Finset Bool), ∑ p ∈ box,
                  ∑ _z ∈ G_of j sign p, (2 * (q : ℝ) ^ (-(1 + τk j))) ^ s
                ≤ 2 * (((2 : ℝ) ^ n * (q : ℝ) ^ n) *
                    (((2 : ℝ) ^ n * (q : ℝ) ^ Sj j) * (2 * (q : ℝ) ^ (-(1 + τk j))) ^ s)) := by
                  refine (Finset.sum_le_sum fun sign _ ↦ hsum_p sign).trans ?_
                  rw [Finset.sum_const, h2b, nsmul_eq_mul, Nat.cast_ofNat]
              _ = (2 : ℝ) ^ ((2 : ℝ) * (n : ℝ) + 1 + s) *
                    (q : ℝ) ^ ((n : ℝ) + Sj j - s * (1 + τk j)) := by
                  rw [Real.mul_rpow zero_le_two (by positivity), ← Real.rpow_mul hq_pos.le,
                    ← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_natCast (q : ℝ) n,
                    show (2 : ℝ) * (((2 : ℝ) ^ (n : ℝ) * (q : ℝ) ^ (n : ℝ)) *
                        (((2 : ℝ) ^ (n : ℝ) * (q : ℝ) ^ Sj j) *
                          ((2 : ℝ) ^ s * (q : ℝ) ^ (-(1 + τk j) * s)))) =
                      ((2 : ℝ) ^ (n : ℝ) * (2 : ℝ) ^ (n : ℝ) * 2 * (2 : ℝ) ^ s) *
                        ((q : ℝ) ^ (n : ℝ) * (q : ℝ) ^ Sj j *
                          (q : ℝ) ^ (-(1 + τk j) * s)) by ring,
                    ← Real.rpow_add two_pos, ← Real.rpow_add_one two_pos.ne',
                    ← Real.rpow_add two_pos, ← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos]
                  congr 2 <;> ring
  choose I_m B_m r_m hr_pos hdiam hcov hsum_le using hlevel
  have hsub_lim : rectAnnulusApproxSet n Ψ Φ ⊆
      Filter.limsup (fun m ↦ ⋃ u ∈ I_m m, B_m m u) Filter.atTop := by
    rw [rectAnnulusApproxSet_eq_limsup_biUnion Φ hΨ_tend]
    intro x hx
    rw [Filter.mem_limsup_iff_frequently_mem, Filter.frequently_atTop] at hx ⊢
    intro M
    obtain ⟨q, hq_ge, hxq⟩ := hx (M + 1)
    have hq1 : 1 ≤ q := by omega
    refine ⟨q - 1, by omega, hcov (q - 1) ?_⟩
    have hq_eq : q - 1 + 1 = q := Nat.sub_add_cancel hq1
    rwa [hq_eq]
  rw [show (μH[s_nn] : Measure (Fin n → ℝ)) _ = μH[(s_nn : ℝ)] _ from rfl,
    show (s_nn : ℝ) = s from rfl, ← gaugeHausdorffMeasure_rpow hs_pos]
  refine measure_mono_null hsub_lim ?_
  refine gaugeHausdorffMeasure_limsup_eq_zero_of_summable
    (X := Fin n → ℝ) (ι := idxType) (f := fun r : ℝ ↦ r ^ s)
    (isDimensionFunction_rpow hs_pos).monotoneOn (fun t ht ↦ Real.rpow_pos_of_pos ht s)
    I_m B_m r_m hr_pos hdiam ?_
  have hsum_rhs : Summable fun m : ℕ ↦
      ∑ j : Fin n, (2 : ℝ) ^ ((2 : ℝ) * (n : ℝ) + 1 + s) *
        ((m + 1 : ℕ) : ℝ) ^ ((n : ℝ) + Sj j - s * (1 + τk j)) := by
    refine summable_sum fun j _ ↦ ?_
    exact (((summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (hexp_lt j))).congr
      fun m ↦ by push_cast; rfl).mul_left ((2 : ℝ) ^ ((2 : ℝ) * (n : ℝ) + 1 + s))
  exact Summable.of_nonneg_of_le (fun m ↦ Finset.sum_nonneg fun u hu ↦
    Real.rpow_nonneg (hr_pos m u hu).le s) hsum_le hsum_rhs

/-! ### Water-Filling Threshold, Breakpoint Analysis, and Counterexample Witness -/

/-- Existence of the water-filling threshold in `(0, max_i τ_i)` when `1 < ∑ i, τ i`. -/
lemma exists_waterFillThreshold_aux {n : ℕ} (hn : 1 ≤ n) {τ : Fin n → ℝ}
    (hτ_pos : ∀ i, 0 < τ i) (hτ_sum : 1 < ∑ i : Fin n, τ i) :
    ∃ D : ℝ, 0 < D ∧ (let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn;
      D < Finset.univ.sup' Finset.univ_nonempty τ) ∧
      ∑ i : Fin n, min D (τ i) = 1 := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty τ
  have hM_ge : ∀ i, τ i ≤ M := fun i ↦ Finset.le_sup' τ (Finset.mem_univ i)
  have hM_pos : 0 < M := (hτ_pos (Classical.arbitrary (Fin n))).trans_le (hM_ge _)
  let φ : ℝ → ℝ := fun x ↦ ∑ i : Fin n, min x (τ i)
  obtain ⟨D, hD_Icc, hφD⟩ := intermediate_value_Icc hM_pos.le
    (show Continuous φ by dsimp only [φ]; fun_prop).continuousOn
    (⟨by simp [φ, fun i ↦ min_eq_left (hτ_pos i).le],
      by simp [φ, fun i ↦ min_eq_right (hM_ge i), hτ_sum.le]⟩ :
      (1 : ℝ) ∈ Set.Icc (φ 0) (φ M))
  have hD_pos : 0 < D := lt_of_le_of_ne hD_Icc.1 fun h ↦ by
    simp [φ, ← h, fun i ↦ min_eq_left (hτ_pos i).le] at hφD
  have hD_lt_M : D < M := lt_of_le_of_ne hD_Icc.2 fun h ↦ by
    simp [φ, h, fun i ↦ min_eq_right (hM_ge i)] at hφD; linarith
  exact ⟨D, hD_pos, hD_lt_M, hφD⟩

/-- Water-filling threshold `D` for a tuple `τ : Fin n → ℝ` with `0 < τ i` and `1 ≤ ∑ i, τ i`:
equals `max_i τ_i` when `∑ i, τ_i ≤ 1` (so `∑ i, min D τ_i = ∑ i, τ_i = 1`), and the unique
`D ∈ (0, max_i τ_i)` with `∑ i, min D τ_i = 1` when `1 < ∑ i, τ_i`. -/
noncomputable def waterFillThreshold {n : ℕ} (τ : Fin n → ℝ) : ℝ :=
  if hn : n = 0 then 0
  else
    let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
    if ∑ i : Fin n, τ i ≤ 1 then Finset.univ.sup' Finset.univ_nonempty τ
    else if hpos : (∀ i, 0 < τ i) ∧ 1 < ∑ i : Fin n, τ i then
      (exists_waterFillThreshold_aux (Nat.one_le_iff_ne_zero.mpr hn) hpos.1 hpos.2).choose
    else 0

/-- Specification of `waterFillThreshold τ` for `1 ≤ n`, `0 < τ i`, and `1 ≤ ∑ i, τ i`. -/
theorem waterFillThreshold_spec {n : ℕ} (hn : 1 ≤ n) {τ : Fin n → ℝ}
    (hτ_pos : ∀ i, 0 < τ i) (hτ_sum : 1 ≤ ∑ i : Fin n, τ i) :
    0 < waterFillThreshold τ ∧
      (let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn;
        waterFillThreshold τ ≤ Finset.univ.sup' Finset.univ_nonempty τ) ∧
      ∑ i : Fin n, min (waterFillThreshold τ) (τ i) = 1 := by
  have hn0 : n ≠ 0 := by omega
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  by_cases hle : ∑ i : Fin n, τ i ≤ 1
  · have heq_sum : ∑ i : Fin n, τ i = 1 := le_antisymm hle hτ_sum
    have hD_eq : waterFillThreshold τ = Finset.univ.sup' Finset.univ_nonempty τ := by
      simp [waterFillThreshold, hn0, hle]
    rw [hD_eq]
    have hM_ge : ∀ i, τ i ≤ Finset.univ.sup' Finset.univ_nonempty τ := fun i ↦
      Finset.le_sup' τ (Finset.mem_univ i)
    refine ⟨(hτ_pos (Classical.arbitrary (Fin n))).trans_le (hM_ge _), le_rfl, ?_⟩
    simp [fun i ↦ min_eq_right (hM_ge i), heq_sum]
  · push Not at hle
    have hD_eq : waterFillThreshold τ =
        (exists_waterFillThreshold_aux hn hτ_pos hle).choose := by
      simp [waterFillThreshold, hn0, not_le.mpr hle, hτ_pos, hle]
    rw [hD_eq]
    exact ⟨(exists_waterFillThreshold_aux hn hτ_pos hle).choose_spec.1,
      (exists_waterFillThreshold_aux hn hτ_pos hle).choose_spec.2.1.le,
      (exists_waterFillThreshold_aux hn hτ_pos hle).choose_spec.2.2⟩

/-- When `1 ≤ n` and `1 / n ≤ τ i` for every coordinate `i`, the water-filling threshold
`waterFillThreshold τ` is at most `1 / n`. -/
theorem waterFillThreshold_le_of_inv_dim_le {n : ℕ} (hn : 1 ≤ n) {τ : Fin n → ℝ}
    (hτ : ∀ i : Fin n, 1 / (n : ℝ) ≤ τ i) :
    waterFillThreshold τ ≤ 1 / (n : ℝ) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hnR : (0 : ℝ) < (n : ℝ) := by positivity
  have hτ_pos : ∀ i, 0 < τ i := fun i ↦ (div_pos one_pos hnR).trans_le (hτ i)
  have hτ_sum : 1 ≤ ∑ i : Fin n, τ i := by
    calc (1 : ℝ) = ∑ _i : Fin n, (1 / (n : ℝ)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hnR.ne']
      _ ≤ ∑ i : Fin n, τ i := Finset.sum_le_sum fun i _ ↦ hτ i
  obtain ⟨_, hD_le_max, hsum_eq⟩ := waterFillThreshold_spec hn hτ_pos hτ_sum
  by_contra hgt; push Not at hgt
  obtain ⟨i_max, -, hi_max⟩ := Finset.exists_max_image Finset.univ τ Finset.univ_nonempty
  have hM_eq : Finset.univ.sup' Finset.univ_nonempty τ = τ i_max :=
    le_antisymm (Finset.sup'_le Finset.univ_nonempty τ fun i _ ↦ hi_max i (Finset.mem_univ i))
      (Finset.le_sup' τ (Finset.mem_univ i_max))
  have hD_imax : waterFillThreshold τ ≤ τ i_max := hM_eq ▸ hD_le_max
  have hstrict : (1 : ℝ) < ∑ i : Fin n, min (waterFillThreshold τ) (τ i) := by
    calc (1 : ℝ) = ∑ _i : Fin n, (1 / (n : ℝ)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hnR.ne']
      _ < ∑ i : Fin n, min (waterFillThreshold τ) (τ i) := by
          refine Finset.sum_lt_sum (fun i _ ↦ le_min hgt.le (hτ i))
            ⟨i_max, Finset.mem_univ i_max, lt_min hgt (hgt.trans_le hD_imax)⟩
  linarith


end Papers.arxiv_2502_09807
