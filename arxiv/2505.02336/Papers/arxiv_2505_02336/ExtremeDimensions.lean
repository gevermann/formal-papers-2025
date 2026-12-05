module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Derong Kong, Beibei Sun, Zhiqiang Wang,
   "Open dynamical systems with a moving hole", arXiv:2505.02336,
   https://arxiv.org/abs/2505.02336. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Geometric.CompactDimension
public import Papers.arxiv_2505_02336.PisotRoots
public import Papers.arxiv_2505_02336.Symbolic

import Papers.arxiv_2505_02336.GeneralDimension
import Papers.arxiv_2505_02336.OverlapBounds

/-!
# Extreme Fractal Dimensions of Moving-Hole Survivor Sets

This module establishes universal lower-dimension and Assouad-dimension bounds for moving-hole
survivor sets `MovingHole.survivorSet b ω` (`arXiv:2505.02336`), together with exact evaluations of
Assouad and lower dimensions whenever the hole sequence `ω` exhibits arbitrarily long consecutive
progressively overlapping or totally distinct stretches.

## Main declarations

- `MovingHole.exists_hasLowerDimScaling_survivorSet`, `MovingHole.le_lowerDim_survivorSet`:
  uniform `(c, log η / log b)`-lower scaling across all hole sequences `ω` and the universal lower
  bound `ENNReal.ofReal (Real.log (tdRoot b m) / Real.log b) ≤ Metric.lowerDim (survivorSet b ω)`.
- `MovingHole.exists_isAssouadHomogeneous_survivorSet`, `MovingHole.assouadDim_survivorSet_le`:
  uniform `(C, log λ / log b)`-Assouad homogeneity across all hole sequences `ω` at all positive
  scales `0 < r ≤ R` and the universal upper bound
  `Metric.assouadDim (survivorSet b ω) ≤ ENNReal.ofReal (Real.log (poRoot b m) / Real.log b)`.
- `MovingHole.survivorSet_dimension_bounds`, `MovingHole.survivorSet_six_dimension_bounds`:
  universal sandwich chains for the four and six fractal dimensions of `survivorSet b ω` between
  `log (tdRoot b m) / log b` and `log (poRoot b m) / log b`.
- `MovingHole.assouadDim_survivorSet_eq_of_unbounded_po`,
  `MovingHole.lowerDim_survivorSet_eq_of_unbounded_td`,
  `MovingHole.lowerDim_and_assouadDim_survivorSet_eq_of_unbounded_td_po`:
  exact extremal evaluations of `Metric.assouadDim` and `Metric.lowerDim` under arbitrarily long
  local progressively overlapping or totally distinct stretches.

## Source correspondence

- `Revision-Kong-Sun-Wang-2025.tex`:
  - Theorem `\label{thm:intermediate value}` (i) and Proposition `\label{prop:bound-dimension}`:
    `MovingHole.le_lowerDim_survivorSet`, `MovingHole.assouadDim_survivorSet_le`,
    `MovingHole.survivorSet_dimension_bounds`, `MovingHole.survivorSet_six_dimension_bounds`.
  - Proposition `\label{prop:dim-L-A}` and Section `\label{sec:regularity}` remark:
    `MovingHole.assouadDim_survivorSet_eq_of_unbounded_po`,
    `MovingHole.lowerDim_survivorSet_eq_of_unbounded_td`,
    `MovingHole.lowerDim_and_assouadDim_survivorSet_eq_of_unbounded_td_po`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Metric Set
open scoped BigOperators ENNReal NNReal Topology

namespace MovingHole

/-! ### 1. Scale bracketing, shift invariance of local patterns, and covering helpers -/

section ScaleAndShiftHelpers

private lemma nat_rpow_log_div_log {b : ℕ} (hb : 2 ≤ b) {r : ℝ} (hr : 0 < r) :
    (b : ℝ) ^ (Real.log r / Real.log b) = r := by
  have hb_pos : (0 : ℝ) < b := by positivity
  have hlogb : Real.log b ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < b))).ne'
  rw [Real.rpow_def_of_pos hb_pos, mul_div_cancel₀ _ hlogb, Real.exp_log hr]

private lemma nat_pow_rpow_log_div_log {b : ℕ} (hb : 2 ≤ b) {r : ℝ} (hr : 0 < r) (k : ℕ) :
    ((b : ℝ) ^ k) ^ (Real.log r / Real.log b) = r ^ k := by
  have hb_nn : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  rw [← Real.rpow_natCast, ← Real.rpow_mul hb_nn, mul_comm (k : ℝ), Real.rpow_mul hb_nn,
    Real.rpow_natCast, nat_rpow_log_div_log hb hr]

private lemma exists_inv_pow_bracket {b k₀ : ℕ} (hb : 2 ≤ b) {x : ℝ}
    (hx0 : 0 < x) (hx1 : x < ((b : ℝ) ^ k₀)⁻¹) :
    ∃ k : ℕ, k₀ ≤ k ∧ ((b : ℝ) ^ (k + 1))⁻¹ ≤ x ∧ x < ((b : ℝ) ^ k)⁻¹ := by
  classical
  have hb_inv_lt1 : (b : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < b))
  have hlim : Tendsto (fun k : ℕ ↦ ((b : ℝ) ^ k)⁻¹) atTop (𝓝 0) := by
    simpa only [inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hb_inv_lt1
  have hex : ∃ K : ℕ, ((b : ℝ) ^ K)⁻¹ ≤ x :=
    let ⟨K, hK⟩ := (hlim.eventually (gt_mem_nhds hx0)).exists; ⟨K, hK.le⟩
  let K : ℕ := Nat.find hex
  have hK_le : ((b : ℝ) ^ K)⁻¹ ≤ x := Nat.find_spec hex
  have hk₀_lt_K : k₀ < K := by
    by_contra! hle
    linarith [inv_anti₀ (by positivity) (pow_le_pow_right₀
      (by exact_mod_cast (by omega : 1 ≤ b) : (1 : ℝ) ≤ b) hle)]
  exact ⟨K - 1, by omega, by rw [Nat.sub_add_cancel (by omega)]; exact hK_le,
    not_le.mp (Nat.find_min hex (by omega))⟩

private lemma isProgressivelyOverlappingAt_shift {b m : ℕ} {ω : ℕ → Fin m → Fin b}
    {M t : ℕ} (h : IsProgressivelyOverlappingAt ω (M + t)) :
    IsProgressivelyOverlappingAt (fun r ↦ ω (M + r)) t := by
  rw [isProgressivelyOverlappingAt_iff] at h ⊢
  intro j hj1 hj2 i hi
  have hj_le : j ≤ t := hj2.trans (min_le_left _ _)
  have hsub : M + t - j = M + (t - j) := by omega
  simpa only [hsub] using h j hj1 (le_min (by omega) (hj2.trans (min_le_right _ _))) i hi

private lemma isTotallyDistinctAt_shift {b m : ℕ} {ω : ℕ → Fin m → Fin b}
    {M t : ℕ} (h : IsTotallyDistinctAt ω (M + t)) :
    IsTotallyDistinctAt (fun r ↦ ω (M + r)) t := by
  rw [isTotallyDistinctAt_iff] at h ⊢
  intro j hj1 hj2
  have hj_le : j ≤ t := hj2.trans (min_le_left _ _)
  obtain ⟨i, hi, hne⟩ := h j hj1 (le_min (by omega) (hj2.trans (min_le_right _ _)))
  refine ⟨i, hi, ?_⟩
  have hsub : M + t - j = M + (t - j) := by omega
  rwa [← hsub]

private lemma basicInterval_subset_ball_of_mem {b k : ℕ} {c : Fin k → Fin b} {x ρ : ℝ}
    (hx : x ∈ basicInterval b c) (hρ : ((b : ℝ) ^ k)⁻¹ < ρ) :
    basicInterval b c ⊆ ball x ρ := by
  intro y hy
  rw [mem_basicInterval_iff] at hx hy
  rw [mem_ball, Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

private lemma basicInterval_subset_closedBall_of_mem {b k : ℕ} {c : Fin k → Fin b} {x R : ℝ}
    (hx : x ∈ basicInterval b c) (hR : ((b : ℝ) ^ k)⁻¹ ≤ R) :
    basicInterval b c ⊆ closedBall x R := by
  intro y hy
  rw [mem_basicInterval_iff] at hx hy
  rw [mem_closedBall, Real.dist_eq, abs_le]
  exact ⟨by linarith, by linarith⟩

private lemma basicInterval_subset_closedBall_midpoint {b k : ℕ} (c : Fin k → Fin b) {r : ℝ}
    (hr : ((b : ℝ) ^ k)⁻¹ ≤ 2 * r) :
    basicInterval b c ⊆ closedBall (basicLeftEnd b c + (2 : ℝ)⁻¹ * ((b : ℝ) ^ k)⁻¹) r := by
  intro y hy
  rw [mem_basicInterval_iff] at hy
  rw [mem_closedBall, Real.dist_eq, abs_le]
  exact ⟨by linarith, by linarith⟩

private lemma externalCoveringNumber_survivorSet_le_card {b m : ℕ}
    (ω : ℕ → Fin m → Fin b) (k : ℕ) {r : ℝ≥0} (hr : ((b : ℝ) ^ k)⁻¹ ≤ 2 * (r : ℝ)) :
    externalCoveringNumber r (survivorSet b ω) ≤ (survivorWords ω k).card := by
  classical
  let mid : (Fin k → Fin b) → ℝ := fun w ↦ basicLeftEnd b w + (2 : ℝ)⁻¹ * ((b : ℝ) ^ k)⁻¹
  let C : Finset ℝ := (survivorWords ω k).image mid
  have hcov : IsCover r (survivorSet b ω) (C : Set ℝ) := by
    rw [isCover_iff_subset_iUnion_closedBall]
    intro y hy
    obtain ⟨w, hw, hyw⟩ := (mem_survivorSet_iff b ω y).mp hy k
    exact mem_iUnion₂.mpr ⟨mid w, Finset.mem_coe.mpr (Finset.mem_image_of_mem mid hw),
      basicInterval_subset_closedBall_midpoint w hr hyw⟩
  exact hcov.externalCoveringNumber_le_encard.trans
    ((Set.encard_coe_eq_coe_finsetCard C).trans_le (Nat.cast_le.mpr Finset.card_image_le))

private lemma externalCoveringNumber_inter_closedBall_le_sum_ext {b m : ℕ} (hb : 0 < b)
    (ω : ℕ → Fin m → Fin b) (k₁ n : ℕ) (x : ℝ) {R : ℝ} (hR : R < ((b : ℝ) ^ k₁)⁻¹)
    {r : ℝ≥0} (hr : ((b : ℝ) ^ (k₁ + n))⁻¹ ≤ 2 * (r : ℝ)) :
    ∃ S : Finset (Fin k₁ → Fin b), S ⊆ survivorWords ω k₁ ∧ S.card ≤ 3 ∧
      externalCoveringNumber r (survivorSet b ω ∩ closedBall x R) ≤
        ((∑ c ∈ S, (survivorWordsExt ω c n).card : ℕ) : ℕ∞) := by
  classical
  let S : Finset (Fin k₁ → Fin b) :=
    (survivorWords ω k₁).filter fun c ↦ (closedBall x R ∩ basicInterval b c).Nonempty
  have hS_sub : S ⊆ survivorWords ω k₁ := Finset.filter_subset _ _
  have hS_card : S.card ≤ 3 :=
    (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans
      (card_filter_closedBall_inter_basicInterval_le_three hb x hR)
  let W : Finset (Fin (k₁ + n) → Fin b) :=
    S.biUnion fun c ↦ (survivorWordsExt ω c n).image (wordAppend c)
  let mid : (Fin (k₁ + n) → Fin b) → ℝ :=
    fun w ↦ basicLeftEnd b w + (2 : ℝ)⁻¹ * ((b : ℝ) ^ (k₁ + n))⁻¹
  let C : Finset ℝ := W.image mid
  have hcov : IsCover r (survivorSet b ω ∩ closedBall x R) (C : Set ℝ) := by
    rw [isCover_iff_subset_iUnion_closedBall]
    rintro y ⟨hyK, hyB⟩
    obtain ⟨w, hw, hyw⟩ := (mem_survivorSet_iff b ω y).mp hyK (k₁ + n)
    let c : Fin k₁ → Fin b := wordSubword w 0 k₁ (by omega)
    let d : Fin n → Fin b := wordSubword w k₁ n (by omega)
    have hcd : wordAppend c d = w := funext fun i ↦ by
      by_cases hi : i.1 < k₁
      · simp [c, wordAppend_apply_lt _ _ hi]
      · rw [wordAppend_apply_ge c d (by omega) i.2]; dsimp only [d]; rw [wordSubword_apply]
        exact congrArg w (Fin.ext (by simp; omega))
    have hc_surv : c ∈ survivorWords ω k₁ := mem_survivorWords_of_wordAppend (hcd ▸ hw)
    have hd_ext : d ∈ survivorWordsExt ω c n := (mem_survivorWordsExt_iff ω c d).mpr (hcd ▸ hw)
    have hyc : y ∈ basicInterval b c :=
      basicInterval_wordAppend_subset hb c d (hcd.symm ▸ hyw)
    have hcS : c ∈ S := Finset.mem_filter.mpr ⟨hc_surv, ⟨y, hyB, hyc⟩⟩
    have hwW : w ∈ W := Finset.mem_biUnion.mpr
      ⟨c, hcS, hcd ▸ Finset.mem_image_of_mem (wordAppend c) hd_ext⟩
    exact mem_iUnion₂.mpr ⟨mid w, Finset.mem_coe.mpr (Finset.mem_image_of_mem mid hwW),
      basicInterval_subset_closedBall_midpoint w hr hyw⟩
  have hcard_C : C.card ≤ ∑ c ∈ S, (survivorWordsExt ω c n).card :=
    Finset.card_image_le.trans <| Finset.card_biUnion_le.trans <|
      Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
  refine ⟨S, hS_sub, hS_card, ?_⟩
  exact hcov.externalCoveringNumber_le_encard.trans
    ((Set.encard_coe_eq_coe_finsetCard C).trans_le (Nat.cast_le.mpr hcard_C))

private lemma ofReal_half_card_survivorWordsExt_le_externalCoveringNumber
    {b m k : ℕ} (hb : 2 ≤ b) (hm : 1 ≤ m) {ω : ℕ → Fin m → Fin b}
    (c : Fin k → Fin b) (n : ℕ) {r : ℝ≥0}
    (hr : 4 * (r : ℝ) < ((b : ℝ) ^ (k + n))⁻¹) :
    ENNReal.ofReal (((survivorWordsExt ω c n).card : ℝ) / 2) ≤
      (externalCoveringNumber r (survivorSet b ω ∩ basicInterval b c) : ℝ≥0∞) := by
  classical
  let A : Set ℝ := survivorSet b ω ∩ basicInterval b c
  have hnat_bound :
      (((survivorWordsExt ω c n).card + 1) / 2 : ℕ) ≤ externalCoveringNumber r A := by
    refine le_trans ?_ (coveringNumber_two_mul_le_externalCoveringNumber r A)
    by_cases htop : coveringNumber (2 * r) A = ⊤
    · rw [htop]; exact le_top
    · obtain ⟨C, _, hCfin, hCcov, hCenc⟩ := exists_set_encard_eq_coveringNumber htop
      rw [isCover_iff_subset_iUnion_closedBall] at hCcov
      let F : Finset ℝ := hCfin.toFinset
      let W : Finset (Fin (k + n) → Fin b) := (survivorWordsExt ω c n).image (wordAppend c)
      have hW_card : W.card = (survivorWordsExt ω c n).card :=
        Finset.card_image_of_injective _ fun _ _ h ↦ (wordAppend_eq_iff.mp h).2
      let fib : ℝ → Finset (Fin (k + n) → Fin b) := fun y ↦
        Finset.univ.filter fun w ↦ (closedBall y ((2 * r : ℝ≥0) : ℝ) ∩ basicInterval b w).Nonempty
      have hW_sub : W ⊆ F.biUnion fib := by
        intro w hw
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hw
        have hcd_surv : wordAppend c d ∈ survivorWords ω (k + n) :=
          (mem_survivorWordsExt_iff ω c d).mp hd
        obtain ⟨z, hz, hz_pre⟩ := exists_mem_symbolicSurvivor_prefixWord hb hm hcd_surv
        have hzK : baseProj b z ∈ survivorSet b ω :=
          (survivorSet_eq_image_baseProj hb hm ω).symm ▸ ⟨z, hz, rfl⟩
        have hzw : baseProj b z ∈ basicInterval b (wordAppend c d) :=
          hz_pre ▸ baseProj_mem_basicInterval b z (k + n)
        have hzc : baseProj b z ∈ basicInterval b c :=
          basicInterval_wordAppend_subset (by omega) c d hzw
        obtain ⟨y, hyC, hyB⟩ := mem_iUnion₂.mp (hCcov ⟨hzK, hzc⟩)
        exact Finset.mem_biUnion.mpr
          ⟨y, hCfin.mem_toFinset.mpr hyC, Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, hyB, hzw⟩⟩
      have hfib_le : ∀ y ∈ F, (fib y).card ≤ 2 := fun y _ ↦
        card_filter_inter_basicInterval_le_two (by omega) (closedBall y ((2 * r : ℝ≥0) : ℝ))
          fun u hu v hv ↦ by
            rw [mem_closedBall, NNReal.coe_mul, NNReal.coe_ofNat] at hu hv
            have htri := dist_triangle u y v
            rw [dist_comm y v] at htri
            linarith
      have hcard_le : (survivorWordsExt ω c n).card ≤ 2 * F.card := by
        rw [← hW_card]
        exact (Finset.card_le_card hW_sub).trans <| Finset.card_biUnion_le.trans <|
          (Finset.sum_le_sum hfib_le).trans_eq (by simp [mul_comm])
      have hdiv_le : ((survivorWordsExt ω c n).card + 1) / 2 ≤ F.card := by omega
      exact (Nat.cast_le.mpr hdiv_le).trans_eq
        (by rw [← Set.encard_coe_eq_coe_finsetCard F, hCfin.coe_toFinset, hCenc])
  have hreal_le : ((survivorWordsExt ω c n).card : ℝ) / 2 ≤
      ((((survivorWordsExt ω c n).card + 1) / 2 : ℕ) : ℝ) := by
    have hnat : (survivorWordsExt ω c n).card ≤ 2 * (((survivorWordsExt ω c n).card + 1) / 2) := by
      omega
    have hcast : ((survivorWordsExt ω c n).card : ℝ) ≤
        2 * ((((survivorWordsExt ω c n).card + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  exact (ENNReal.ofReal_le_ofReal hreal_le).trans
    ((ENNReal.ofReal_natCast _).trans_le (by simpa using ENat.toENNReal_mono hnat_bound))

end ScaleAndShiftHelpers

/-! ### 2. Universal lower-dimension and Assouad-dimension bounds -/

section UniversalDimensionBounds

variable {b m : ℕ}

/-- Uniform lower scaling of moving-hole survivor sets: for `3 ≤ b` and `2 ≤ m`, there exists a
positive constant `c : ℝ≥0` depending only on `b` and `m` such that for every hole sequence
`ω : ℕ → Fin m → Fin b`, `survivorSet b ω` satisfies `(c, log (tdRoot b m) / log b)`-lower scaling
across all scales `ε, ρ ∈ (0, 1)`. -/
theorem exists_hasLowerDimScaling_survivorSet (hb : 3 ≤ b) (hm : 2 ≤ m) :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ ω : ℕ → Fin m → Fin b,
      HasLowerDimScaling c (Real.toNNReal (Real.log (tdRoot b m) / Real.log b))
        (survivorSet b ω) := by
  have hb2 : 2 ≤ b := by omega
  have hm1 : 1 ≤ m := by omega
  let η : ℝ := tdRoot b m
  have hη1 : 1 < η := one_lt_tdRoot hb hm
  have hη_pos : 0 < η := zero_lt_one.trans hη1
  let s₁_r : ℝ := Real.log η / Real.log b
  have hs₁_pos : 0 < s₁_r := div_log_tdRoot_pos hb hm
  let s₁ : ℝ≥0 := Real.toNNReal s₁_r
  have hs₁_coe : (s₁ : ℝ) = s₁_r := Real.coe_toNNReal _ hs₁_pos.le
  obtain ⟨C₂, hC₂, hext_univ⟩ := exists_card_survivorWordsExt_universal_bounds hb hm
  have hC₂_pos : 0 < C₂ := zero_lt_one.trans hC₂
  let c_r : ℝ := (2 * C₂ * η ^ (m + 5))⁻¹
  have hc_r_pos : 0 < c_r := by dsimp [c_r]; positivity
  let c : ℝ≥0 := Real.toNNReal c_r
  have hc_coe : (c : ℝ) = c_r := Real.coe_toNNReal _ hc_r_pos.le
  have hc_pos : 0 < c := Real.toNNReal_pos.mpr hc_r_pos
  refine ⟨c, hc_pos, fun ω ↦ ?_⟩
  rw [hasLowerDimScaling_iff]
  refine ⟨survivorSet_nonempty hb2 hm1 ω, hc_pos, fun x hx ε ρ hε0 hε1 hρ0 hρ1 ↦ ?_⟩
  have hb_pos : (0 : ℝ) < b := by positivity
  have hb3_r : (3 : ℝ) ≤ b := by exact_mod_cast hb
  by_cases hε_big : ((b : ℝ) ^ (m + 5))⁻¹ ≤ (ε : ℝ)
  · have hne : (survivorSet b ω ∩ ball x ρ).Nonempty :=
      ⟨x, hx, mem_ball_self (NNReal.coe_pos.mpr hρ0)⟩
    have h1_le :
        (1 : ℝ≥0∞) ≤ (externalCoveringNumber (ε * ρ) (survivorSet b ω ∩ ball x ρ) : ℝ≥0∞) := by
      have h1 : (1 : ℕ∞) ≤ externalCoveringNumber (ε * ρ) (survivorSet b ω ∩ ball x ρ) :=
        Order.one_le_iff_pos.mpr (externalCoveringNumber_pos_iff.mpr hne)
      simpa using ENat.toENNReal_mono h1
    have hε_inv_le : (ε : ℝ)⁻¹ ≤ (b : ℝ) ^ (m + 5) :=
      (inv_le_comm₀ (pow_pos hb_pos (m + 5)) (NNReal.coe_pos.mpr hε0)).mp hε_big
    have hrpow_le : ((ε : ℝ)⁻¹) ^ s₁_r ≤ η ^ (m + 5) := by
      calc
        ((ε : ℝ)⁻¹) ^ s₁_r ≤ ((b : ℝ) ^ (m + 5)) ^ s₁_r :=
          Real.rpow_le_rpow (by positivity) hε_inv_le hs₁_pos.le
        _ = η ^ (m + 5) := nat_pow_rpow_log_div_log hb2 hη_pos (m + 5)
    have hle_one : ((c * ε⁻¹ ^ (s₁ : ℝ) : ℝ≥0) : ℝ) ≤ 1 := by
      rw [NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_inv, hc_coe, hs₁_coe]
      dsimp only [c_r]
      calc
        (2 * C₂ * η ^ (m + 5))⁻¹ * ((ε : ℝ)⁻¹) ^ s₁_r
          ≤ (2 * C₂ * η ^ (m + 5))⁻¹ * η ^ (m + 5) :=
            mul_le_mul_of_nonneg_left hrpow_le (by positivity)
        _ = (2 * C₂)⁻¹ := by
            rw [mul_inv, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hη_pos.ne'), mul_one]
        _ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    exact ((ENNReal.coe_le_coe.mpr (NNReal.coe_le_coe.mp hle_one)).trans_eq ENNReal.coe_one).trans
      h1_le
  · push Not at hε_big
    obtain ⟨k₁, -, hk₁_lo, hk₁_hi⟩ := exists_inv_pow_bracket (k₀ := 0) hb2
      (NNReal.coe_pos.mpr hρ0) (by simpa using NNReal.coe_lt_coe.mpr hρ1)
    have hk₁2_lt : ((b : ℝ) ^ (k₁ + 2))⁻¹ < (ρ : ℝ) := by
      have hlt_pow : (b : ℝ) ^ (k₁ + 1) < (b : ℝ) ^ (k₁ + 2) :=
        pow_lt_pow_right₀ (by linarith : (1 : ℝ) < b) (by omega)
      exact (inv_strictAnti₀ (by positivity) hlt_pow).trans_le hk₁_lo
    obtain ⟨w₀, hw₀, hxw₀⟩ := (mem_survivorSet_iff b ω x).mp hx (k₁ + 2)
    have hsub_ball : survivorSet b ω ∩ basicInterval b w₀ ⊆ survivorSet b ω ∩ ball x ρ :=
      inter_subset_inter_right _ (basicInterval_subset_ball_of_mem hxw₀ hk₁2_lt)
    have hερ_lt : ((ε * ρ : ℝ≥0) : ℝ) < ((b : ℝ) ^ (k₁ + m + 5))⁻¹ := by
      rw [NNReal.coe_mul, show k₁ + m + 5 = (m + 5) + k₁ by omega, pow_add, mul_inv]
      exact mul_lt_mul'' hε_big hk₁_hi (NNReal.coe_nonneg ε) (NNReal.coe_nonneg ρ)
    obtain ⟨k₂, hk₂_ge, hk₂_lo, hk₂_hi⟩ := exists_inv_pow_bracket hb2
      (NNReal.coe_pos.mpr (mul_pos hε0 hρ0)) hερ_lt
    let n : ℕ := k₂ - k₁ - 4
    have hn_ge : m ≤ n := by omega
    have hk_sum : (k₁ + 2) + n = k₂ - 2 := by omega
    have h4r_lt : 4 * ((ε * ρ : ℝ≥0) : ℝ) < ((b : ℝ) ^ ((k₁ + 2) + n))⁻¹ := by
      rw [hk_sum]
      have hk₂_split : k₂ = (k₂ - 2) + 2 := by omega
      have hb2_gt4 : (4 : ℝ) < (b : ℝ) ^ 2 := by nlinarith
      calc
        4 * ((ε * ρ : ℝ≥0) : ℝ) < 4 * ((b : ℝ) ^ k₂)⁻¹ :=
          mul_lt_mul_of_pos_left hk₂_hi (by norm_num)
        _ = (4 * ((b : ℝ) ^ 2)⁻¹) * ((b : ℝ) ^ (k₂ - 2))⁻¹ := by
          nth_rw 1 [hk₂_split]; rw [pow_add, mul_inv]; ring
        _ < 1 * ((b : ℝ) ^ (k₂ - 2))⁻¹ :=
          mul_lt_mul_of_pos_right ((mul_inv_lt_iff₀ (by positivity)).mpr (by linarith))
            (by positivity)
        _ = ((b : ℝ) ^ (k₂ - 2))⁻¹ := one_mul _
    have hcov_lo :
        ENNReal.ofReal (((survivorWordsExt ω w₀ n).card : ℝ) / 2) ≤
          (externalCoveringNumber (ε * ρ) (survivorSet b ω ∩ ball x ρ) : ℝ≥0∞) :=
      (ofReal_half_card_survivorWordsExt_le_externalCoveringNumber hb2 hm1 w₀ n h4r_lt).trans
        (ENat.toENNReal_mono (externalCoveringNumber_mono_set hsub_ball))
    have hext_lo := (hext_univ ω (k₁ + 2) n hn_ge w₀ hw₀).1
    have hε_inv_le : (ε : ℝ)⁻¹ ≤ (b : ℝ) ^ (k₂ + 1 - k₁) := by
      have hε_pos : (0 : ℝ) < ε := hε0
      have hmul : ((b : ℝ) ^ (k₂ + 1))⁻¹ ≤ (ε : ℝ) * ((b : ℝ) ^ k₁)⁻¹ :=
        hk₂_lo.trans (by rw [NNReal.coe_mul]; exact mul_le_mul_of_nonneg_left hk₁_hi.le hε_pos.le)
      have hsplit : (b : ℝ) ^ (k₂ + 1) = (b : ℝ) ^ (k₂ + 1 - k₁) * (b : ℝ) ^ k₁ := by
        rw [← pow_add]; congr 1; omega
      rw [inv_le_iff_one_le_mul₀ hε_pos]
      have h1 := mul_le_mul_of_nonneg_left hmul (pow_nonneg hb_pos.le (k₂ + 1))
      rwa [mul_inv_cancel₀ (by positivity), hsplit, mul_assoc, mul_left_comm _ (ε : ℝ),
        mul_inv_cancel₀ (by positivity), mul_one] at h1
    have hrpow_le : ((ε : ℝ)⁻¹) ^ s₁_r ≤ η ^ (k₂ + 1 - k₁) := by
      calc
        ((ε : ℝ)⁻¹) ^ s₁_r ≤ ((b : ℝ) ^ (k₂ + 1 - k₁)) ^ s₁_r :=
          Real.rpow_le_rpow (by positivity) hε_inv_le hs₁_pos.le
        _ = η ^ (k₂ + 1 - k₁) := nat_pow_rpow_log_div_log hb2 hη_pos _
    have hexp_le : k₂ + 1 - k₁ ≤ (n - m + 1) + (m + 5) := by omega
    have hη_pow : η ^ (k₂ + 1 - k₁) ≤ η ^ (n - m + 1) * η ^ (m + 5) :=
      (pow_le_pow_right₀ hη1.le hexp_le).trans_eq (pow_add η _ _)
    have hreal_bound :
        ((c * ε⁻¹ ^ (s₁ : ℝ) : ℝ≥0) : ℝ) ≤ ((survivorWordsExt ω w₀ n).card : ℝ) / 2 := by
      rw [NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_inv, hc_coe, hs₁_coe]
      dsimp only [c_r]
      calc
        (2 * C₂ * η ^ (m + 5))⁻¹ * ((ε : ℝ)⁻¹) ^ s₁_r
          ≤ (2 * C₂ * η ^ (m + 5))⁻¹ * (η ^ (n - m + 1) * η ^ (m + 5)) :=
            mul_le_mul_of_nonneg_left (hrpow_le.trans hη_pow) (by positivity)
        _ = (C₂⁻¹ * η ^ (n - m + 1)) / 2 := by
            field_simp [hC₂_pos.ne', (pow_pos hη_pos (m + 5)).ne']
        _ ≤ ((survivorWordsExt ω w₀ n).card : ℝ) / 2 :=
            div_le_div_of_nonneg_right hext_lo zero_le_two
    rw [← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_le_ofReal hreal_bound).trans hcov_lo

/-- Universal lower-dimension bound for moving-hole survivor sets: for `3 ≤ b`, `2 ≤ m`, and any
hole sequence `ω : ℕ → Fin m → Fin b`,
`ENNReal.ofReal (Real.log (tdRoot b m) / Real.log b) ≤ Metric.lowerDim (survivorSet b ω)`. -/
theorem le_lowerDim_survivorSet (hb : 3 ≤ b) (hm : 2 ≤ m) (ω : ℕ → Fin m → Fin b) :
    ENNReal.ofReal (Real.log (tdRoot b m) / Real.log b) ≤ lowerDim (survivorSet b ω) := by
  obtain ⟨c, -, hlow⟩ := exists_hasLowerDimScaling_survivorSet hb hm
  exact le_lowerDim_of_hasLowerDimScaling (hlow ω)

private lemma assouad_bound_small_R_of_ratio_ge (hb : 3 ≤ b) (hm : 2 ≤ m)
    {C₂ : ℝ} (hC₂ : 1 < C₂)
    (hext_univ : ∀ (ω : ℕ → Fin m → Fin b) (k n : ℕ), m ≤ n → ∀ c ∈ survivorWords ω k,
      C₂⁻¹ * (tdRoot b m) ^ (n - m + 1) ≤ ((survivorWordsExt ω c n).card : ℝ) ∧
        ((survivorWordsExt ω c n).card : ℝ) ≤
          C₂ * (b : ℝ) ^ (m - 1) * (poRoot b m) ^ (n - m + 1))
    (ω : ℕ → Fin m → Fin b) (x : ℝ) {r R : ℝ≥0} (hr : 0 < r) (hrR : r ≤ R)
    (hratio : (b : ℝ) ^ (m + 1) ≤ (R : ℝ) / (r : ℝ)) (hR_lt1 : (R : ℝ) < 1) :
    (externalCoveringNumber r (survivorSet b ω ∩ closedBall x R) : ℝ≥0∞) ≤
      ENNReal.ofReal ((3 * C₂ * (b : ℝ) ^ (m - 1) * poRoot b m) *
        ((R : ℝ) / (r : ℝ)) ^ (Real.log (poRoot b m) / Real.log b)) := by
  have hb2 : 2 ≤ b := by omega
  have hb0 : 0 < b := by omega
  let lam : ℝ := poRoot b m
  have hlam1 : 1 < lam := one_lt_poRoot hb hm
  have hlam_pos : 0 < lam := zero_lt_one.trans hlam1
  have hs₂_pos : 0 < Real.log lam / Real.log b :=
    div_pos (Real.log_pos hlam1) (Real.log_pos (by exact_mod_cast (by omega : 1 < b)))
  have hr_pos : (0 : ℝ) < r := hr
  have hR_pos : (0 : ℝ) < R := hr_pos.trans_le (NNReal.coe_le_coe.mpr hrR)
  obtain ⟨k₁, -, hk₁_lo, hk₁_hi⟩ := exists_inv_pow_bracket (k₀ := 0) hb2 hR_pos
    (by simpa using hR_lt1)
  have hr_lt_k₁ : (r : ℝ) < ((b : ℝ) ^ (k₁ + m + 1))⁻¹ := by
    have hmul := (le_div_iff₀ hr_pos).mp hratio
    have hb_pow_pos : (0 : ℝ) < (b : ℝ) ^ (m + 1) := by positivity
    have hr_le : (r : ℝ) ≤ (R : ℝ) * ((b : ℝ) ^ (m + 1))⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hb_pow_pos]; linarith
    exact hr_le.trans_lt <| (mul_lt_mul_of_pos_right hk₁_hi (by positivity)).trans_eq
      (by rw [← mul_inv, ← pow_add, ← add_assoc])
  obtain ⟨k₂, hk₂_ge, hk₂_lo, hk₂_hi⟩ := exists_inv_pow_bracket hb2 hr_pos hr_lt_k₁
  let n : ℕ := k₂ + 1 - k₁
  have hn_ge : m ≤ n := by omega
  have hk₁n : k₁ + n = k₂ + 1 := by omega
  obtain ⟨S, hS_sub, hS_card, hcov_S⟩ :=
    externalCoveringNumber_inter_closedBall_le_sum_ext hb0 ω k₁ n x hk₁_hi
      (r := r) (by rw [hk₁n]; linarith)
  have hC₂_pos : 0 < C₂ := zero_lt_one.trans hC₂
  have hsum_le :
      ((∑ c ∈ S, (survivorWordsExt ω c n).card : ℕ) : ℝ) ≤
        3 * C₂ * (b : ℝ) ^ (m - 1) * lam ^ (n - m + 1) := by
    rw [Nat.cast_sum]
    calc
      ∑ c ∈ S, ((survivorWordsExt ω c n).card : ℝ)
        ≤ ∑ _c ∈ S, C₂ * (b : ℝ) ^ (m - 1) * lam ^ (n - m + 1) :=
          Finset.sum_le_sum fun c hcS ↦ (hext_univ ω k₁ n hn_ge c (hS_sub hcS)).2
      _ = (S.card : ℝ) * (C₂ * (b : ℝ) ^ (m - 1) * lam ^ (n - m + 1)) := by simp
      _ ≤ 3 * (C₂ * (b : ℝ) ^ (m - 1) * lam ^ (n - m + 1)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hS_card) (by positivity)
      _ = 3 * C₂ * (b : ℝ) ^ (m - 1) * lam ^ (n - m + 1) := by ring
  have hRr_ge : (b : ℝ) ^ (k₂ - k₁ - 1) ≤ (R : ℝ) / (r : ℝ) := by
    have hdiv : ((b : ℝ) ^ (k₁ + 1))⁻¹ / ((b : ℝ) ^ k₂)⁻¹ ≤ (R : ℝ) / (r : ℝ) :=
      div_le_div₀ (NNReal.coe_nonneg R) hk₁_lo hr_pos hk₂_hi.le
    have hpow_eq : (b : ℝ) ^ k₂ = (b : ℝ) ^ (k₂ - k₁ - 1) * (b : ℝ) ^ (k₁ + 1) := by
      rw [← pow_add]; congr 1; omega
    refine le_trans ?_ hdiv
    rw [div_inv_eq_mul, inv_mul_eq_div, hpow_eq, mul_div_cancel_right₀ _ (by positivity)]
  have hrpow_ge : lam ^ (k₂ - k₁ - 1) ≤ ((R : ℝ) / (r : ℝ)) ^ (Real.log lam / Real.log b) := by
    rw [← nat_pow_rpow_log_div_log hb2 hlam_pos (k₂ - k₁ - 1)]
    exact Real.rpow_le_rpow (by positivity) hRr_ge hs₂_pos.le
  have hexp_le : n - m + 1 ≤ (k₂ - k₁ - 1) + 1 := by omega
  have hlam_pow : lam ^ (n - m + 1) ≤ lam * lam ^ (k₂ - k₁ - 1) :=
    (pow_le_pow_right₀ hlam1.le hexp_le).trans_eq (by rw [pow_succ'])
  refine (ENat.toENNReal_mono hcov_S).trans ?_
  rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ?_
  calc
    ((∑ c ∈ S, (survivorWordsExt ω c n).card : ℕ) : ℝ)
      ≤ 3 * C₂ * (b : ℝ) ^ (m - 1) * lam ^ (n - m + 1) := hsum_le
    _ ≤ 3 * C₂ * (b : ℝ) ^ (m - 1) * (lam * lam ^ (k₂ - k₁ - 1)) :=
        mul_le_mul_of_nonneg_left hlam_pow (by positivity)
    _ = (3 * C₂ * (b : ℝ) ^ (m - 1) * lam) * lam ^ (k₂ - k₁ - 1) := by ring
    _ ≤ (3 * C₂ * (b : ℝ) ^ (m - 1) * lam) *
          ((R : ℝ) / (r : ℝ)) ^ (Real.log lam / Real.log b) :=
        mul_le_mul_of_nonneg_left hrpow_ge (by positivity)

/-- Uniform Assouad homogeneity of moving-hole survivor sets: for `3 ≤ b` and `2 ≤ m`, there exists
a positive constant `C : ℝ≥0` depending only on `b` and `m` such that for every hole sequence
`ω : ℕ → Fin m → Fin b`, `survivorSet b ω` is `(C, log (poRoot b m) / log b)`-Assouad homogeneous
across all positive scales `0 < r ≤ R`. -/
theorem exists_isAssouadHomogeneous_survivorSet (hb : 3 ≤ b) (hm : 2 ≤ m) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ ω : ℕ → Fin m → Fin b,
      IsAssouadHomogeneous C (Real.toNNReal (Real.log (poRoot b m) / Real.log b))
        (survivorSet b ω) := by
  have hb2 : 2 ≤ b := by omega
  have hb0 : 0 < b := by omega
  let lam : ℝ := poRoot b m
  have hlam1 : 1 < lam := one_lt_poRoot hb hm
  have hlam_pos : 0 < lam := zero_lt_one.trans hlam1
  let s₂_r : ℝ := Real.log lam / Real.log b
  have hs₂_pos : 0 < s₂_r :=
    div_pos (Real.log_pos hlam1) (Real.log_pos (by exact_mod_cast (by omega : 1 < b)))
  let s₂ : ℝ≥0 := Real.toNNReal s₂_r
  have hs₂_coe : (s₂ : ℝ) = s₂_r := Real.coe_toNNReal _ hs₂_pos.le
  obtain ⟨C₁, hC₁, hcard_univ⟩ := exists_card_survivorWords_universal_bounds hb hm
  obtain ⟨C₂, hC₂, hext_univ⟩ := exists_card_survivorWordsExt_universal_bounds hb hm
  let C_r : ℝ := max (max (2 * (b : ℝ) ^ (m + 1)) (C₁ * lam)) (3 * C₂ * (b : ℝ) ^ (m - 1) * lam)
  have hC1_part : 2 * (b : ℝ) ^ (m + 1) ≤ C_r := (le_max_left _ _).trans (le_max_left _ _)
  have hC2_part : C₁ * lam ≤ C_r := (le_max_right _ _).trans (le_max_left _ _)
  have hC3_part : 3 * C₂ * (b : ℝ) ^ (m - 1) * lam ≤ C_r := le_max_right _ _
  have h1_le_Cr : 1 ≤ C_r := by
    have hb_ge1 : (1 : ℝ) ≤ (b : ℝ) ^ (m + 1) :=
      one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ b))
    linarith
  have hCr_pos : 0 < C_r := zero_lt_one.trans_le h1_le_Cr
  let C : ℝ≥0 := Real.toNNReal C_r
  have hC_coe : (C : ℝ) = C_r := Real.coe_toNNReal _ hCr_pos.le
  refine ⟨C, Real.toNNReal_pos.mpr hCr_pos, fun ω ↦ ?_⟩
  rw [isAssouadHomogeneous_iff]
  intro x hx r R hr hrR
  have hr_pos : (0 : ℝ) < r := hr
  have h1_le_Rr : (1 : ℝ) ≤ (R : ℝ) / (r : ℝ) := (one_le_div hr_pos).mpr (NNReal.coe_le_coe.mpr hrR)
  have h1_le_rpow : (1 : ℝ) ≤ ((R : ℝ) / (r : ℝ)) ^ s₂_r :=
    Real.one_le_rpow h1_le_Rr hs₂_pos.le
  by_cases hratio_small : (R : ℝ) / (r : ℝ) < (b : ℝ) ^ (m + 1)
  · have hreal_cov := isAssouadHomogeneous_two_one_univ_real.mono_set
      (subset_univ (survivorSet b ω)) hx hr hrR
    refine hreal_cov.trans (ENNReal.coe_le_coe.mpr ?_)
    rw [← NNReal.coe_le_coe]
    push_cast
    rw [Real.rpow_one, hC_coe, hs₂_coe]
    calc
      2 * ((R : ℝ) / (r : ℝ)) ≤ 2 * (b : ℝ) ^ (m + 1) * 1 := by linarith
      _ ≤ C_r * ((R : ℝ) / (r : ℝ)) ^ s₂_r :=
        mul_le_mul hC1_part h1_le_rpow zero_le_one hCr_pos.le
  · push Not at hratio_small
    by_cases hR_big : (1 : ℝ) ≤ (R : ℝ)
    · by_cases hr_big : (1 : ℝ) ≤ (r : ℝ)
      · have hcov_1 : IsCover r (survivorSet b ω ∩ closedBall x R) {(1 / 2 : ℝ)} := by
          rw [isCover_iff_subset_iUnion_closedBall]
          rintro y ⟨hyK, -⟩
          have hyIcc := survivorSet_subset_Icc hb0 ω hyK
          refine mem_iUnion₂.mpr ⟨1 / 2, mem_singleton _, ?_⟩
          rw [mem_closedBall, Real.dist_eq, abs_le]
          exact ⟨by linarith [hyIcc.1], by linarith [hyIcc.2]⟩
        have hext_le1 :
            (externalCoveringNumber r (survivorSet b ω ∩ closedBall x R) : ℝ≥0∞) ≤ 1 := by
          have h1 : externalCoveringNumber r (survivorSet b ω ∩ closedBall x R) ≤ 1 :=
            hcov_1.externalCoveringNumber_le_encard.trans_eq (encard_singleton _)
          simpa using ENat.toENNReal_mono h1
        refine hext_le1.trans ?_
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_coe_nnreal]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_div, hC_coe, hs₂_coe]
        exact (mul_one (1 : ℝ)).symm.trans_le
          (mul_le_mul h1_le_Cr h1_le_rpow zero_le_one hCr_pos.le)
      · push Not at hr_big
        obtain ⟨k₂, -, hk₂_lo, hk₂_hi⟩ := exists_inv_pow_bracket (k₀ := 0) hb2 hr_pos
          (by simpa using hr_big)
        have hcov_le :
            externalCoveringNumber r (survivorSet b ω ∩ closedBall x R) ≤
              (survivorWords ω (k₂ + 1)).card :=
          (externalCoveringNumber_mono_set inter_subset_left).trans
            (externalCoveringNumber_survivorSet_le_card ω (k₂ + 1) (by linarith))
        have hRr_ge : (b : ℝ) ^ k₂ ≤ (R : ℝ) / (r : ℝ) := by
          have h1 : (1 : ℝ) / ((b : ℝ) ^ k₂)⁻¹ ≤ (R : ℝ) / (r : ℝ) :=
            div_le_div₀ (NNReal.coe_nonneg R) hR_big hr_pos hk₂_hi.le
          simpa [div_inv_eq_mul] using h1
        have hrpow_ge : lam ^ k₂ ≤ ((R : ℝ) / (r : ℝ)) ^ s₂_r := by
          rw [← nat_pow_rpow_log_div_log hb2 hlam_pos k₂]
          exact Real.rpow_le_rpow (by positivity) hRr_ge hs₂_pos.le
        have hcard_hi := (hcard_univ ω (k₂ + 1)).2
        refine (ENat.toENNReal_mono hcov_le).trans ?_
        rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_coe_nnreal]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_div, hC_coe, hs₂_coe]
        calc
          ((survivorWords ω (k₂ + 1)).card : ℝ) ≤ C₁ * lam ^ (k₂ + 1) := hcard_hi
          _ = (C₁ * lam) * lam ^ k₂ := by rw [pow_succ]; ring
          _ ≤ C_r * ((R : ℝ) / (r : ℝ)) ^ s₂_r :=
            mul_le_mul hC2_part hrpow_ge (by positivity) hCr_pos.le
    · push Not at hR_big
      refine (assouad_bound_small_R_of_ratio_ge hb hm hC₂ hext_univ ω x hr hrR hratio_small
        hR_big).trans ?_
      rw [← ENNReal.ofReal_coe_nnreal]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_div, hC_coe, hs₂_coe]
      exact mul_le_mul_of_nonneg_right hC3_part (by positivity)

/-- Universal Assouad-dimension upper bound for moving-hole survivor sets: for `3 ≤ b`, `2 ≤ m`,
and any hole sequence `ω : ℕ → Fin m → Fin b`,
`Metric.assouadDim (survivorSet b ω) ≤ ENNReal.ofReal (Real.log (poRoot b m) / Real.log b)`. -/
theorem assouadDim_survivorSet_le (hb : 3 ≤ b) (hm : 2 ≤ m) (ω : ℕ → Fin m → Fin b) :
    assouadDim (survivorSet b ω) ≤ ENNReal.ofReal (Real.log (poRoot b m) / Real.log b) := by
  obtain ⟨C, -, hAss⟩ := exists_isAssouadHomogeneous_survivorSet hb hm
  exact assouadDim_le_of_isAssouadHomogeneous (hAss ω)

/-- Universal six-dimension sandwich chain for moving-hole survivor sets (`3 ≤ b`, `2 ≤ m`):
all six fractal dimensions (`lowerDim`, `dimH = lowerBoxDim`, `packingDim = upperBoxDim`,
`assouadDim`) of `survivorSet b ω` lie in the interval
`[ofReal (log (tdRoot b m) / log b), ofReal (log (poRoot b m) / log b)]`. -/
theorem survivorSet_six_dimension_bounds (hb : 3 ≤ b) (hm : 2 ≤ m)
    (ω : ℕ → Fin m → Fin b) :
    ENNReal.ofReal (Real.log (tdRoot b m) / Real.log b) ≤ lowerDim (survivorSet b ω) ∧
      lowerDim (survivorSet b ω) ≤ dimH (survivorSet b ω) ∧
      dimH (survivorSet b ω) = lowerBoxDim (survivorSet b ω) ∧
      lowerBoxDim (survivorSet b ω) ≤ packingDim (survivorSet b ω) ∧
      packingDim (survivorSet b ω) = upperBoxDim (survivorSet b ω) ∧
      upperBoxDim (survivorSet b ω) ≤ assouadDim (survivorSet b ω) ∧
      assouadDim (survivorSet b ω) ≤ ENNReal.ofReal (Real.log (poRoot b m) / Real.log b) := by
  have hchain := survivorSet_fractal_dimension_chain (by omega) (by omega) ω
  have hH := dimH_survivorSet_eq_lowerBoxDim hb (by omega) ω
  have hP := packingDim_survivorSet_eq_upperBoxDim hb (by omega) ω
  exact ⟨le_lowerDim_survivorSet hb hm ω, hchain.1, hH, hH ▸ hchain.2.2.1, hP, hchain.2.2.2.2.2,
    assouadDim_survivorSet_le hb hm ω⟩

/-- Universal four-dimension sandwich chain for moving-hole survivor sets (`3 ≤ b`, `2 ≤ m`):
`ofReal (log (tdRoot b m) / log b) ≤ lowerDim ≤ dimH ≤ packingDim ≤ assouadDim ≤
ofReal (log (poRoot b m) / log b)`. -/
theorem survivorSet_dimension_bounds (hb : 3 ≤ b) (hm : 2 ≤ m) (ω : ℕ → Fin m → Fin b) :
    ENNReal.ofReal (Real.log (tdRoot b m) / Real.log b) ≤ lowerDim (survivorSet b ω) ∧
      lowerDim (survivorSet b ω) ≤ dimH (survivorSet b ω) ∧
      dimH (survivorSet b ω) ≤ packingDim (survivorSet b ω) ∧
      packingDim (survivorSet b ω) ≤ assouadDim (survivorSet b ω) ∧
      assouadDim (survivorSet b ω) ≤ ENNReal.ofReal (Real.log (poRoot b m) / Real.log b) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := survivorSet_six_dimension_bounds hb hm ω
  exact ⟨h1, h2, h3.trans_le h4, h5.trans_le h6, h7⟩

end UniversalDimensionBounds

/-! ### 3. Exact Assouad and lower dimensions under unbounded local PO / TD stretches -/

section UnboundedLocalStretches

variable {b m : ℕ}

/-- Exact Assouad dimension under arbitrarily long local progressively overlapping stretches:
for `3 ≤ b`, `2 ≤ m`, and `ω : ℕ → Fin m → Fin b`, if for every length `L : ℕ` there exists `k : ℕ`
such that `ω` is progressively overlapping at every position `j ∈ (k, k + L]`, then
`Metric.assouadDim (survivorSet b ω) = ENNReal.ofReal (Real.log (poRoot b m) / Real.log b)`. -/
theorem assouadDim_survivorSet_eq_of_unbounded_po (hb : 3 ≤ b) (hm : 2 ≤ m)
    {ω : ℕ → Fin m → Fin b}
    (hpo : ∀ L : ℕ, ∃ k : ℕ, ∀ j : ℕ, k < j → j ≤ k + L → IsProgressivelyOverlappingAt ω j) :
    assouadDim (survivorSet b ω) = ENNReal.ofReal (Real.log (poRoot b m) / Real.log b) := by
  refine le_antisymm (assouadDim_survivorSet_le hb hm ω) ?_
  have hb2 : 2 ≤ b := by omega
  have hm1 : 1 ≤ m := by omega
  let lam : ℝ := poRoot b m
  have hlam1 : 1 < lam := one_lt_poRoot hb hm
  have hlam_pos : 0 < lam := zero_lt_one.trans hlam1
  let s₂_r : ℝ := Real.log lam / Real.log b
  have hs₂_pos : 0 < s₂_r :=
    div_pos (Real.log_pos hlam1) (Real.log_pos (by exact_mod_cast (by omega : 1 < b)))
  let s₂ : ℝ≥0 := Real.toNNReal s₂_r
  have hs₂_coe : (s₂ : ℝ) = s₂_r := Real.coe_toNNReal _ hs₂_pos.le
  change (s₂ : ℝ≥0∞) ≤ assouadDim (survivorSet b ω)
  rw [assouadDim_def]
  refine le_iInf₂ fun s ⟨C, hC⟩ ↦ ?_
  rw [ENNReal.coe_le_coe]
  by_contra! hlt
  have hlt_r : (s : ℝ) < s₂_r := hs₂_coe ▸ NNReal.coe_lt_coe.mpr hlt
  let δ : ℝ := s₂_r - (s : ℝ)
  have hδ_pos : 0 < δ := sub_pos.mpr hlt_r
  have hb_gt1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hb_pos : (0 : ℝ) < b := by positivity
  have hb3_r : (3 : ℝ) ≤ b := by exact_mod_cast hb
  obtain ⟨x₀, hx₀⟩ := survivorSet_nonempty hb2 hm1 ω
  obtain ⟨C₂, hC₂, hupto⟩ := exists_card_survivorWords_bounds_po_td_upto hb hm
  let B : ℝ := 2 * C₂ * lam ^ (m - 1) * ((C : ℝ) * ((b : ℝ) ^ 2) ^ (s : ℝ) + 1)
  have htend : Tendsto (fun L : ℕ ↦ ((b : ℝ) ^ δ) ^ L) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (Real.one_lt_rpow hb_gt1 hδ_pos)
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp (htend.eventually_gt_atTop B)
  let L : ℕ := max L₀ m
  have hL_gt_B : B < ((b : ℝ) ^ δ) ^ L := hL₀ L (le_max_left L₀ m)
  have hm_le_L : m ≤ L := le_max_right L₀ m
  obtain ⟨k, hk_po⟩ := hpo L
  let R : ℝ≥0 := ((b : ℝ≥0) ^ k)⁻¹
  let r : ℝ≥0 := ((b : ℝ≥0) ^ (k + L + 2))⁻¹
  have hr_pos : 0 < r := inv_pos.mpr (pow_pos (Nat.cast_pos.mpr (by omega)) _)
  have hrR : r ≤ R := inv_anti₀ (pow_pos (Nat.cast_pos.mpr (by omega)) _)
    (pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ b)) (by omega))
  rw [isAssouadHomogeneous_iff] at hC
  have hup := hC hx₀ hr_pos hrR
  obtain ⟨c, hc, hx₀c⟩ := (mem_survivorSet_iff b ω x₀).mp hx₀ k
  have hsub : survivorSet b ω ∩ basicInterval b c ⊆ survivorSet b ω ∩ closedBall x₀ R :=
    inter_subset_inter_right _ (basicInterval_subset_closedBall_of_mem hx₀c
      (by simp [R]))
  have h4r_lt : 4 * (r : ℝ) < ((b : ℝ) ^ (k + L))⁻¹ := by
    have hb2_gt4 : (4 : ℝ) < (b : ℝ) ^ 2 := by nlinarith
    have hr_coe : (r : ℝ) = ((b : ℝ) ^ 2)⁻¹ * ((b : ℝ) ^ (k + L))⁻¹ := by
      simp only [r, NNReal.coe_inv, NNReal.coe_pow, NNReal.coe_natCast]
      rw [show k + L + 2 = 2 + (k + L) by omega, pow_add, mul_inv]
    rw [hr_coe, ← mul_assoc]
    have h4b2 : 4 * ((b : ℝ) ^ 2)⁻¹ < 1 :=
      (mul_inv_lt_iff₀ (pow_pos hb_pos 2)).mpr (by linarith)
    exact (mul_lt_mul_of_pos_right h4b2 (inv_pos.mpr (pow_pos hb_pos (k + L)))).trans_eq
      (one_mul _)
  have hlo := (ofReal_half_card_survivorWordsExt_le_externalCoveringNumber hb2 hm1 c L h4r_lt).trans
    ((ENat.toENNReal_mono (externalCoveringNumber_mono_set hsub)).trans hup)
  rw [← ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_le_ofReal_iff (NNReal.coe_nonneg _)] at hlo
  let τ : ℕ → Fin m → Fin b := fun j ↦ ω (k + (m - 1) + j)
  have hτ_po : ∀ t : ℕ, 1 ≤ t → t ≤ L - (m - 1) → IsProgressivelyOverlappingAt τ t :=
    fun t ht1 ht2 ↦ isProgressivelyOverlappingAt_shift (hk_po _ (by omega) (by omega))
  have hcard_τ := ((hupto (L - (m - 1))).1 τ hτ_po (L - (m - 1)) (Nat.le_add_right _ m)).1
  have hext_ge : C₂⁻¹ * lam ^ (L - (m - 1)) ≤ ((survivorWordsExt ω c L).card : ℝ) :=
    hcard_τ.trans (by exact_mod_cast le_card_survivorWordsExt_shifted_pred hb hm1 L hc)
  have hRr_eq : ((R / r : ℝ≥0) : ℝ) = (b : ℝ) ^ 2 * (b : ℝ) ^ L := by
    simp only [R, r, NNReal.coe_div, NNReal.coe_inv, NNReal.coe_pow, NNReal.coe_natCast]
    rw [div_inv_eq_mul, inv_mul_eq_div, show k + L + 2 = (2 + L) + k by omega, pow_add,
      mul_div_cancel_right₀ _ (by positivity), pow_add]
  have hrpow_Rr : (((R / r : ℝ≥0) ^ (s : ℝ) : ℝ≥0) : ℝ) =
      ((b : ℝ) ^ 2) ^ (s : ℝ) * ((b : ℝ) ^ (s : ℝ)) ^ L := by
    rw [NNReal.coe_rpow, hRr_eq, Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb_pos.le, mul_comm (L : ℝ),
      Real.rpow_mul hb_pos.le, Real.rpow_natCast]
  have hcomb : (2 * C₂ * lam ^ (m - 1))⁻¹ * lam ^ L ≤
      (C : ℝ) * ((b : ℝ) ^ 2) ^ (s : ℝ) * ((b : ℝ) ^ (s : ℝ)) ^ L := by
    have hlam_split : lam ^ L = lam ^ (L - (m - 1)) * lam ^ (m - 1) := by
      rw [← pow_add]; congr 1; omega
    have h1 : (2 * C₂ * lam ^ (m - 1))⁻¹ * lam ^ L = (C₂⁻¹ * lam ^ (L - (m - 1))) / 2 := by
      rw [hlam_split]; field_simp [(zero_lt_one.trans hC₂).ne', (pow_pos hlam_pos (m - 1)).ne']
    rw [NNReal.coe_mul, hrpow_Rr, ← mul_assoc] at hlo
    exact (h1.trans_le (div_le_div_of_nonneg_right hext_ge zero_le_two)).trans hlo
  have hlam_decomp : lam ^ L = ((b : ℝ) ^ δ) ^ L * ((b : ℝ) ^ (s : ℝ)) ^ L := by
    have hbs₂ : (b : ℝ) ^ s₂_r = lam := nat_rpow_log_div_log hb2 hlam_pos
    have hsum : s₂_r = δ + (s : ℝ) := by dsimp [δ]; ring
    rw [← hbs₂, hsum, Real.rpow_add hb_pos, mul_pow]
  have hbs_pos : 0 < ((b : ℝ) ^ (s : ℝ)) ^ L := pow_pos (Real.rpow_pos_of_pos hb_pos _) L
  have hdenom_pos : 0 < 2 * C₂ * lam ^ (m - 1) := by positivity
  have hmul_le : ((b : ℝ) ^ δ) ^ L * ((b : ℝ) ^ (s : ℝ)) ^ L ≤
      (2 * C₂ * lam ^ (m - 1) * ((C : ℝ) * ((b : ℝ) ^ 2) ^ (s : ℝ))) *
        ((b : ℝ) ^ (s : ℝ)) ^ L := by
    rw [← hlam_decomp]
    have h2 := (inv_mul_le_iff₀ hdenom_pos).mp hcomb
    linarith
  have hδ_le : ((b : ℝ) ^ δ) ^ L ≤
      2 * C₂ * lam ^ (m - 1) * ((C : ℝ) * ((b : ℝ) ^ 2) ^ (s : ℝ)) :=
    le_of_mul_le_mul_right hmul_le hbs_pos
  have hB_gt : 2 * C₂ * lam ^ (m - 1) * ((C : ℝ) * ((b : ℝ) ^ 2) ^ (s : ℝ)) < B := by
    dsimp [B]; linarith
  linarith

/-- Exact lower dimension under arbitrarily long local totally distinct stretches:
for `3 ≤ b`, `2 ≤ m`, and `ω : ℕ → Fin m → Fin b`, if for every length `L : ℕ` there exists `k : ℕ`
such that `ω` is totally distinct at every position `j ∈ (k, k + L]`, then
`Metric.lowerDim (survivorSet b ω) = ENNReal.ofReal (Real.log (tdRoot b m) / Real.log b)`. -/
theorem lowerDim_survivorSet_eq_of_unbounded_td (hb : 3 ≤ b) (hm : 2 ≤ m)
    {ω : ℕ → Fin m → Fin b}
    (htd : ∀ L : ℕ, ∃ k : ℕ, ∀ j : ℕ, k < j → j ≤ k + L → IsTotallyDistinctAt ω j) :
    lowerDim (survivorSet b ω) = ENNReal.ofReal (Real.log (tdRoot b m) / Real.log b) := by
  refine le_antisymm ?_ (le_lowerDim_survivorSet hb hm ω)
  have hb2 : 2 ≤ b := by omega
  have hb0 : 0 < b := by omega
  let η : ℝ := tdRoot b m
  have hη1 : 1 < η := one_lt_tdRoot hb hm
  have hη_pos : 0 < η := zero_lt_one.trans hη1
  let s₁_r : ℝ := Real.log η / Real.log b
  have hs₁_pos : 0 < s₁_r := div_log_tdRoot_pos hb hm
  let s₁ : ℝ≥0 := Real.toNNReal s₁_r
  have hs₁_coe : (s₁ : ℝ) = s₁_r := Real.coe_toNNReal _ hs₁_pos.le
  change lowerDim (survivorSet b ω) ≤ (s₁ : ℝ≥0∞)
  rw [lowerDim_def]
  refine iSup₂_le fun s ⟨c_low, hlow⟩ ↦ ?_
  rw [ENNReal.coe_le_coe]
  by_contra! hgt
  have hgt_r : s₁_r < (s : ℝ) := hs₁_coe ▸ NNReal.coe_lt_coe.mpr hgt
  let δ : ℝ := (s : ℝ) - s₁_r
  have hδ_pos : 0 < δ := sub_pos.mpr hgt_r
  have hb_gt1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hb_pos : (0 : ℝ) < b := by positivity
  rw [hasLowerDimScaling_iff] at hlow
  rcases hlow with ⟨⟨x₀, hx₀⟩, hc_pos, hscale⟩
  obtain ⟨C₂, hC₂, hupto⟩ := exists_card_survivorWords_bounds_po_td_upto hb hm
  let B : ℝ := (3 * (b : ℝ) ^ (m - 1) * C₂ / η ^ (m - 1)) / (c_low : ℝ)
  have htend : Tendsto (fun L : ℕ ↦ ((b : ℝ) ^ δ) ^ L) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (Real.one_lt_rpow hb_gt1 hδ_pos)
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp (htend.eventually_gt_atTop B)
  let L : ℕ := max L₀ m
  have hL_gt_B : B < ((b : ℝ) ^ δ) ^ L := hL₀ L (le_max_left L₀ m)
  have hm_le_L : m ≤ L := le_max_right L₀ m
  obtain ⟨k, hk_td⟩ := htd (L + 1)
  let k₁ : ℕ := k + 1
  let ρ : ℝ≥0 := (2 : ℝ≥0)⁻¹ * ((b : ℝ≥0) ^ k₁)⁻¹
  let ε : ℝ≥0 := ((b : ℝ≥0) ^ L)⁻¹
  have hb_nn_gt1 : (1 : ℝ≥0) < b := by exact_mod_cast (by omega : 1 < b)
  have hε0 : 0 < ε := inv_pos.mpr (pow_pos (zero_lt_one.trans hb_nn_gt1) L)
  have hε1 : ε < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ hb_nn_gt1 (by omega : L ≠ 0))
  have hρ0 : 0 < ρ := mul_pos (inv_pos.mpr zero_lt_two)
    (inv_pos.mpr (pow_pos (zero_lt_one.trans hb_nn_gt1) k₁))
  have hρ1 : ρ < 1 := by
    have hpow_lt1 : ((b : ℝ≥0) ^ k₁)⁻¹ < 1 :=
      inv_lt_one_of_one_lt₀ (one_lt_pow₀ hb_nn_gt1 (by omega : k₁ ≠ 0))
    exact (mul_le_of_le_one_left zero_le (inv_le_one_of_one_le₀ one_le_two)).trans_lt hpow_lt1
  have hlo := hscale hx₀ hε0 hε1 hρ0 hρ1
  have hρ_lt_inv : (ρ : ℝ) < ((b : ℝ) ^ k₁)⁻¹ := by
    simp only [ρ, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_ofNat, NNReal.coe_pow,
      NNReal.coe_natCast]
    linarith [show (0 : ℝ) < ((b : ℝ) ^ k₁)⁻¹ by positivity]
  have h2ερ_eq : ((b : ℝ) ^ (k₁ + L))⁻¹ ≤ 2 * ((ε * ρ : ℝ≥0) : ℝ) := by
    simp only [ε, ρ, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_ofNat, NNReal.coe_pow,
      NNReal.coe_natCast]
    rw [pow_add, mul_inv]
    linarith
  obtain ⟨S, -, hS_card, hcov_S⟩ :=
    externalCoveringNumber_inter_closedBall_le_sum_ext hb0 ω k₁ L x₀ hρ_lt_inv h2ερ_eq
  have hcov_ball :
      externalCoveringNumber (ε * ρ) (survivorSet b ω ∩ ball x₀ ρ) ≤
        ((∑ c ∈ S, (survivorWordsExt ω c L).card : ℕ) : ℕ∞) :=
    (externalCoveringNumber_mono_set (inter_subset_inter_right _ ball_subset_closedBall)).trans
      hcov_S
  have hcomb_enn := hlo.trans (ENat.toENNReal_mono hcov_ball)
  rw [ENat.toENNReal_coe, ← ENNReal.coe_natCast, ENNReal.coe_le_coe,
    ← NNReal.coe_le_coe] at hcomb_enn
  let τ : ℕ → Fin m → Fin b := fun j ↦ ω (k₁ + (m - 1) + j)
  have hτ_td : ∀ t : ℕ, 1 ≤ t → t ≤ L - (m - 1) → IsTotallyDistinctAt τ t :=
    fun t ht1 ht2 ↦ isTotallyDistinctAt_shift (hk_td _ (by omega) (by omega))
  have hcard_τ := ((hupto (L - (m - 1))).2 τ hτ_td (L - (m - 1)) (Nat.le_add_right _ m)).2
  have hext_le : ∀ c ∈ S, ((survivorWordsExt ω c L).card : ℝ) ≤
      ((b : ℝ) ^ (m - 1) * C₂ / η ^ (m - 1)) * η ^ L := fun c _ ↦ by
    have h1 : ((survivorWordsExt ω c L).card : ℝ) ≤
        (b : ℝ) ^ (m - 1) * ((survivorWords τ (L - (m - 1))).card : ℝ) := by
      exact_mod_cast card_survivorWordsExt_le_pow_mul_shifted (by omega) hm_le_L ω c
    have hη_split : η ^ L = η ^ (L - (m - 1)) * η ^ (m - 1) := by
      rw [← pow_add]; congr 1; omega
    calc
      ((survivorWordsExt ω c L).card : ℝ)
        ≤ (b : ℝ) ^ (m - 1) * (C₂ * η ^ (L - (m - 1))) :=
          h1.trans (mul_le_mul_of_nonneg_left hcard_τ (by positivity))
      _ = ((b : ℝ) ^ (m - 1) * C₂ / η ^ (m - 1)) * η ^ L := by
          rw [hη_split]; field_simp [(pow_pos hη_pos (m - 1)).ne']
  have hsum_le :
      ((∑ c ∈ S, (survivorWordsExt ω c L).card : ℕ) : ℝ) ≤
        (3 * (b : ℝ) ^ (m - 1) * C₂ / η ^ (m - 1)) * η ^ L := by
    rw [Nat.cast_sum]
    calc
      ∑ c ∈ S, ((survivorWordsExt ω c L).card : ℝ)
        ≤ ∑ _c ∈ S, ((b : ℝ) ^ (m - 1) * C₂ / η ^ (m - 1)) * η ^ L :=
          Finset.sum_le_sum hext_le
      _ = (S.card : ℝ) * (((b : ℝ) ^ (m - 1) * C₂ / η ^ (m - 1)) * η ^ L) := by simp
      _ ≤ 3 * (((b : ℝ) ^ (m - 1) * C₂ / η ^ (m - 1)) * η ^ L) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hS_card) (by positivity)
      _ = (3 * (b : ℝ) ^ (m - 1) * C₂ / η ^ (m - 1)) * η ^ L := by ring
  have hε_inv_rpow : ((ε⁻¹ ^ (s : ℝ) : ℝ≥0) : ℝ) = ((b : ℝ) ^ δ) ^ L * η ^ L := by
    have hε_inv : (ε⁻¹ : ℝ≥0) = (b : ℝ≥0) ^ L := inv_inv _
    have hbs₁ : (b : ℝ) ^ s₁_r = η := nat_rpow_log_div_log hb2 hη_pos
    have hs_eq : (s : ℝ) = δ + s₁_r := by dsimp [δ]; ring
    rw [hε_inv, NNReal.coe_rpow, NNReal.coe_pow, NNReal.coe_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul hb_pos.le, mul_comm (L : ℝ), Real.rpow_mul hb_pos.le, Real.rpow_natCast,
      hs_eq, Real.rpow_add hb_pos, hbs₁, mul_pow]
  rw [NNReal.coe_mul, hε_inv_rpow, NNReal.coe_natCast] at hcomb_enn
  have hcomb_real := hcomb_enn.trans hsum_le
  have hc_pos_r : (0 : ℝ) < c_low := hc_pos
  have hηL_pos : 0 < η ^ L := pow_pos hη_pos L
  have hmul_cancel : (c_low : ℝ) * ((b : ℝ) ^ δ) ^ L ≤
      3 * (b : ℝ) ^ (m - 1) * C₂ / η ^ (m - 1) := by
    refine le_of_mul_le_mul_right ?_ hηL_pos
    simpa only [mul_assoc] using hcomb_real
  have hδ_le : ((b : ℝ) ^ δ) ^ L ≤ B := (le_div_iff₀' hc_pos_r).mpr hmul_cancel
  linarith

/-- Simultaneous extremal evaluations and strict separation `lowerDim < assouadDim` when `ω` has
arbitrarily long local totally distinct stretches and arbitrarily long local progressively
overlapping stretches (`3 ≤ b`, `2 ≤ m`). -/
theorem lowerDim_and_assouadDim_survivorSet_eq_of_unbounded_td_po (hb : 3 ≤ b) (hm : 2 ≤ m)
    {ω : ℕ → Fin m → Fin b}
    (htd : ∀ L : ℕ, ∃ k : ℕ, ∀ j : ℕ, k < j → j ≤ k + L → IsTotallyDistinctAt ω j)
    (hpo : ∀ L : ℕ, ∃ k : ℕ, ∀ j : ℕ, k < j → j ≤ k + L → IsProgressivelyOverlappingAt ω j) :
    lowerDim (survivorSet b ω) = ENNReal.ofReal (Real.log (tdRoot b m) / Real.log b) ∧
      assouadDim (survivorSet b ω) = ENNReal.ofReal (Real.log (poRoot b m) / Real.log b) ∧
      lowerDim (survivorSet b ω) < assouadDim (survivorSet b ω) := by
  have hL := lowerDim_survivorSet_eq_of_unbounded_td hb hm htd
  have hA := assouadDim_survivorSet_eq_of_unbounded_po hb hm hpo
  have hpos_po : 0 < Real.log (poRoot b m) / Real.log b :=
    (div_log_tdRoot_pos hb hm).trans (div_log_tdRoot_lt_div_log_poRoot hb hm)
  refine ⟨hL, hA, ?_⟩
  rw [hL, hA]
  exact (ENNReal.ofReal_lt_ofReal_iff hpos_po).mpr (div_log_tdRoot_lt_div_log_poRoot hb hm)

end UnboundedLocalStretches

end MovingHole

end
