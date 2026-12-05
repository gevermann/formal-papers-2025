module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akash Pareek, Supratim Shit, "A Simple PTAS
   for Weighted $k$-means and Sensor Coverage", arXiv:2508.06460,
   https://arxiv.org/abs/2508.06460. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Product
public import Papers.arxiv_2508_06460.Defs
public import Papers.arxiv_2508_06460.Sampling
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Virtual-Multiset Geometry and Rejection Coupling for Weighted $D^2$-Sampling

This module develops the geometric and probabilistic machinery underlying the unconditional
weighted $k$-means PTAS in `Papers.arxiv_2508_06460.WeightedKMeansPTAS`, adapting the
virtual-multiset technique of Jaiswal, Kumar, and Sen (2012/2014) to weighted point sets:

* **Nearest-center virtual shift (`virtualShift`)**: Given an uncovered optimal cluster `O` and a
  current center tuple `C : Fin m → E`, points in `O` whose squared distance to `C` falls below
  `θ = α · Δ^w(O, C) / W_O` are shifted to their nearest center in `C`. Both the centroid shift
  (`virtualShift_centroid_dist_sq_le`) and variance (`virtualShift_variance_le`) remain bounded
  by multiples of the cluster's 1-means variance `r = Δ₁^w(O) / W_O`.
* **Rejection coupling (`pmf_rejection_coupling`)**: Any distribution `d` on `P` dominating
  `γ · w_p / W_O` on a subset `F ⊆ O` couples via a Markov kernel `K` to `nullMixPMF qO γ`,
  returning `some p` on `F` only when `p` itself was drawn from `d`, while generating shifted
  points in `O \ F` independently of `d`.
-/

public section

namespace Papers.arxiv_2508_06460

open scoped BigOperators RealInnerProductSpace

section NearestAndShift

variable {E : Type*} [NormedAddCommGroup E]

/-- Nearest center in `C : Fin m → E` to a point `p : E`. -/
noncomputable def nearestCenter {m : ℕ} [NeZero m] (C : Fin m → E) (p : E) : E :=
  C (exists_eq_pointDistSq p C).choose

/-- `nearestCenter C p` attains `pointDistSq p C`. -/
theorem norm_sub_nearestCenter_sq {m : ℕ} [NeZero m] (C : Fin m → E) (p : E) :
    ‖p - nearestCenter C p‖ ^ 2 = pointDistSq p C :=
  (exists_eq_pointDistSq p C).choose_spec.symm

/-- `nearestCenter C p` lies in `Set.range C`. -/
theorem nearestCenter_mem_range {m : ℕ} [NeZero m] (C : Fin m → E) (p : E) :
    nearestCenter C p ∈ Set.range C :=
  ⟨(exists_eq_pointDistSq p C).choose, rfl⟩

/-- Virtual shifted point: keeps `p` if `pointDistSq p C ≥ θ`, and shifts `p` to
`nearestCenter C p` otherwise. -/
noncomputable def virtualShift {m : ℕ} [NeZero m] (C : Fin m → E) (θ : ℝ) (p : E) : E := by
  classical
  exact if θ ≤ pointDistSq p C then p else nearestCenter C p

/-- Equation for `virtualShift` when `θ ≤ pointDistSq p C`. -/
theorem virtualShift_of_le {m : ℕ} [NeZero m] (C : Fin m → E) {θ : ℝ} {p : E}
    (h : θ ≤ pointDistSq p C) : virtualShift C θ p = p := by
  classical
  simp [virtualShift, h]

/-- Equation for `virtualShift` when `pointDistSq p C < θ`. -/
theorem virtualShift_of_lt {m : ℕ} [NeZero m] (C : Fin m → E) {θ : ℝ} {p : E}
    (h : pointDistSq p C < θ) : virtualShift C θ p = nearestCenter C p := by
  classical
  simp [virtualShift, not_le.mpr h]

end NearestAndShift

section VirtualShiftGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `pmfVariance` is minimized at `pmfMean`: for any `c : E`,
`pmfVariance q v ≤ ∑ a, (q a).toReal * ‖v a - c‖²`. -/
theorem pmfVariance_le_sq_dist {α : Type*} [Fintype α] (q : PMF α) (v : α → E) (c : E) :
    pmfVariance q v ≤ ∑ a : α, (q a).toReal * ‖v a - c‖ ^ 2 := by
  set μ := pmfMean q v
  have hcenter : ∑ a : α, (q a).toReal • (v a - μ) = 0 := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, pmf_sum_toReal, one_smul]
    rw [← pmfMean_eq_sum, sub_self]
  have hcross : ∑ a : α, (q a).toReal * ⟪v a - μ, μ - c⟫ = 0 := by
    calc
      ∑ a : α, (q a).toReal * ⟪v a - μ, μ - c⟫
          = ∑ a : α, ⟪(q a).toReal • (v a - μ), μ - c⟫ := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [real_inner_smul_left]
      _ = ⟪∑ a : α, (q a).toReal • (v a - μ), μ - c⟫ := (sum_inner _ _ _).symm
      _ = 0 := by rw [hcenter, inner_zero_left]
  have hexpand : ∀ a : α, ‖v a - c‖ ^ 2 =
      ‖v a - μ‖ ^ 2 + ‖μ - c‖ ^ 2 + 2 * ⟪v a - μ, μ - c⟫ := fun a ↦ by
    have hsplit : v a - c = (v a - μ) + (μ - c) := by abel
    rw [hsplit, norm_add_sq_real]
    ring
  have hsum :
      ∑ a : α, (q a).toReal * ‖v a - c‖ ^ 2 = pmfVariance q v + ‖μ - c‖ ^ 2 := by
    calc
      ∑ a : α, (q a).toReal * ‖v a - c‖ ^ 2
          = ∑ a : α, (q a).toReal * (‖v a - μ‖ ^ 2 + ‖μ - c‖ ^ 2 + 2 * ⟪v a - μ, μ - c⟫) := by
            refine Finset.sum_congr rfl fun a _ ↦ by rw [hexpand a]
      _ = (∑ a : α, (q a).toReal * ‖v a - μ‖ ^ 2) + (∑ a : α, (q a).toReal) * ‖μ - c‖ ^ 2 +
            2 * ∑ a : α, (q a).toReal * ⟪v a - μ, μ - c⟫ := by
            simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun a _ ↦ by ring
      _ = pmfVariance q v + ‖μ - c‖ ^ 2 := by
            rw [pmfVariance_eq_sum, pmf_sum_toReal, one_mul, hcross, mul_zero, add_zero]
  rw [hsum]
  linarith [sq_nonneg ‖μ - c‖]

/-- Elementary parallelogram upper bound `‖x + y‖² ≤ 2 ‖x‖² + 2 ‖y‖²`. -/
theorem norm_add_sq_le_two_mul (x y : E) :
    ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have h1 := norm_add_sq_real x y
  have h2 := norm_sub_sq_real x y
  have hnn : 0 ≤ ‖x - y‖ ^ 2 := sq_nonneg _
  linarith

/-- Key geometric bound on the shifted near-set `B = {p ∈ O | pointDistSq p C < θ}`:
`(W_B / W) * θ ≤ 8 * α * r`, where `θ = α * (Δ^w(O, C) / W)` and `0 < α ≤ 1 / 8`. -/
private theorem near_weight_mul_thresh_le {O : Finset E} {w : E → ℝ}
    (hwO : ∀ p ∈ O, 0 ≤ w p) (hW : 0 < weightedWeight O w)
    {m : ℕ} [NeZero m] (C : Fin m → E) {α : ℝ} (hα0 : 0 < α) (hα8 : α ≤ 1 / 8) :
    let θ := α * (weightedCost O w C / weightedWeight O w)
    let r := weightedCostOne O w (weightedCentroid O w) / weightedWeight O w
    let B := by classical exact O.filter fun p ↦ pointDistSq p C < θ
    (weightedWeight B w / weightedWeight O w) * θ ≤ 8 * α * r := by
  classical
  intro θ r B
  set W := weightedWeight O w
  set c := weightedCentroid O w
  set Dsq := pointDistSq c C
  have hrnn : 0 ≤ r := div_nonneg (weightedCostOne_nonneg hwO c) hW.le
  have hDnn : 0 ≤ Dsq := pointDistSq_nonneg c C
  have hWB_le_W : weightedWeight B w ≤ W := by
    dsimp [W]
    rw [weightedWeight_eq_sum, weightedWeight_eq_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ O) fun p hp _ ↦ hwO p hp
  have hWB_nn : 0 ≤ weightedWeight B w :=
    weightedWeight_nonneg fun p hp ↦ hwO p (Finset.mem_filter.mp hp).1
  have hratio_le_one : weightedWeight B w / W ≤ 1 := (div_le_one hW).mpr hWB_le_W
  have hcost_le : weightedCost O w C / W ≤ r + Dsq := by
    have hcstar : weightedCost O w C ≤ weightedCostOne O w (nearestCenter C c) := by
      obtain ⟨idx, hidx⟩ := nearestCenter_mem_range C c
      rw [← hidx]
      exact weightedCost_le_weightedCostOne hwO C idx
    rw [weightedCostOne_eq_centroid_add (nearestCenter C c) hW.ne', norm_sub_rev,
      norm_sub_nearestCenter_sq] at hcstar
    have hdiv := div_le_div_of_nonneg_right hcstar hW.le
    rw [add_div, mul_div_cancel_left₀ _ hW.ne'] at hdiv
    exact hdiv
  have hθ_le : θ ≤ α * (r + Dsq) := mul_le_mul_of_nonneg_left hcost_le hα0.le
  have hθ_nn : 0 ≤ θ :=
    mul_nonneg hα0.le (div_nonneg (weightedCost_nonneg hwO C) hW.le)
  by_cases hDr : Dsq ≤ r
  · have hθ_r : θ ≤ 2 * α * r := by nlinarith
    calc
      (weightedWeight B w / W) * θ ≤ 1 * θ := mul_le_mul_of_nonneg_right hratio_le_one hθ_nn
      _ = θ := one_mul θ
      _ ≤ 8 * α * r := by nlinarith
  · push Not at hDr
    have hDpos : 0 < Dsq := lt_of_le_of_lt hrnn hDr
    have hθ_D : θ ≤ 2 * α * Dsq := by nlinarith
    have hθ_quarter : θ ≤ Dsq / 4 := by nlinarith
    have hsqrt_le : Real.sqrt θ ≤ Real.sqrt Dsq / 2 := by
      calc
        Real.sqrt θ ≤ Real.sqrt (Dsq / 4) := Real.sqrt_le_sqrt hθ_quarter
        _ = Real.sqrt Dsq / Real.sqrt 4 := Real.sqrt_div hDnn 4
        _ = Real.sqrt Dsq / 2 := by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    have hB_dist : ∀ p ∈ B, Dsq / 4 ≤ ‖p - c‖ ^ 2 := by
      intro p hp
      have hplt : pointDistSq p C < θ := (Finset.mem_filter.mp hp).2
      have hnear_lt : ‖p - nearestCenter C p‖ ≤ Real.sqrt θ := by
        rw [← Real.sqrt_sq (norm_nonneg _), norm_sub_nearestCenter_sq]
        exact Real.sqrt_le_sqrt hplt.le
      have hD_le : Real.sqrt Dsq ≤ ‖c - nearestCenter C p‖ := by
        obtain ⟨idx, hidx⟩ := nearestCenter_mem_range C p
        rw [← Real.sqrt_sq (norm_nonneg _), ← hidx]
        exact Real.sqrt_le_sqrt (pointDistSq_le c C idx)
      have htri : ‖c - nearestCenter C p‖ ≤ ‖p - c‖ + ‖p - nearestCenter C p‖ := by
        have hsub : c - nearestCenter C p = (c - p) + (p - nearestCenter C p) := by abel
        rw [hsub, norm_sub_rev p c]
        exact norm_add_le _ _
      have hge : Real.sqrt Dsq / 2 ≤ ‖p - c‖ := by linarith
      have hsq := pow_le_pow_left₀ (by positivity) hge 2
      rw [div_pow, Real.sq_sqrt hDnn] at hsq
      linarith
    have hWB_bound : weightedWeight B w * (Dsq / 4) ≤ W * r := by
      calc
        weightedWeight B w * (Dsq / 4)
            = ∑ p ∈ B, w p * (Dsq / 4) := by rw [weightedWeight_eq_sum, Finset.sum_mul]
        _ ≤ ∑ p ∈ B, w p * ‖p - c‖ ^ 2 :=
              Finset.sum_le_sum fun p hp ↦
                mul_le_mul_of_nonneg_left (hB_dist p hp) (hwO p (Finset.mem_filter.mp hp).1)
        _ ≤ ∑ p ∈ O, w p * ‖p - c‖ ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ O) fun p hp _ ↦
                mul_nonneg (hwO p hp) (sq_nonneg _)
        _ = W * r := by rw [← weightedCostOne_eq_sum, mul_div_cancel₀ _ hW.ne']
    have hWB_ratio : weightedWeight B w / W ≤ 4 * r / Dsq := by
      rw [div_le_div_iff₀ hW hDpos]
      linarith
    calc
      (weightedWeight B w / W) * θ
          ≤ (4 * r / Dsq) * (2 * α * Dsq) :=
            mul_le_mul hWB_ratio hθ_D hθ_nn (div_nonneg (by positivity) hDnn)
      _ = 8 * α * r := by field_simp [hDpos.ne']; ring

/-- Centroid shift bound for `virtualShift`:
`‖pmfMean qO v - weightedCentroid O w‖² ≤ 8 * α * r`. -/
theorem virtualShift_centroid_dist_sq_le {O : Finset E} {w : E → ℝ}
    (hwO : ∀ p ∈ O, 0 ≤ w p) (hW : 0 < weightedWeight O w)
    {m : ℕ} [NeZero m] (C : Fin m → E) {α : ℝ} (hα0 : 0 < α) (hα8 : α ≤ 1 / 8) :
    let θ := α * (weightedCost O w C / weightedWeight O w)
    let r := weightedCostOne O w (weightedCentroid O w) / weightedWeight O w
    let qO := weightedInitPMF O w hwO hW
    ‖pmfMean qO (fun p : {p // p ∈ O} ↦ virtualShift C θ p.1) - weightedCentroid O w‖ ^ 2 ≤
      8 * α * r := by
  classical
  intro θ r qO
  set W := weightedWeight O w
  set B := O.filter fun p ↦ pointDistSq p C < θ
  have hθ_nn : 0 ≤ θ := mul_nonneg hα0.le (div_nonneg (weightedCost_nonneg hwO C) hW.le)
  have hdiff :
      pmfMean qO (fun p : {p // p ∈ O} ↦ virtualShift C θ p.1) - weightedCentroid O w =
        W⁻¹ • ∑ p ∈ B, w p • (nearestCenter C p - p) := by
    rw [pmfMean_eq_sum, weightedCentroid_eq_smul_sum, Finset.smul_sum,
      ← Finset.sum_coe_sort O (fun p ↦ W⁻¹ • (w p • p)), ← Finset.sum_sub_distrib,
      Finset.smul_sum]
    have hO_eq :
        ∑ a : {p // p ∈ O}, ((qO a).toReal • virtualShift C θ a.1 - W⁻¹ • (w a.1 • a.1)) =
          ∑ p ∈ O, W⁻¹ • (w p • (virtualShift C θ p - p)) := by
      rw [← Finset.sum_coe_sort O (fun p ↦ W⁻¹ • (w p • (virtualShift C θ p - p)))]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [weightedInitPMF_apply_toReal, div_eq_inv_mul, mul_smul, smul_sub, smul_sub]
    rw [hO_eq, ← Finset.sum_filter_add_sum_filter_not O (fun p ↦ pointDistSq p C < θ)]
    have hnotB :
        ∑ p ∈ O.filter (fun p ↦ ¬ pointDistSq p C < θ),
            W⁻¹ • (w p • (virtualShift C θ p - p)) = 0 := by
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hge : θ ≤ pointDistSq p C := not_lt.mp (Finset.mem_filter.mp hp).2
      simp [virtualShift_of_le C hge]
    rw [hnotB, add_zero]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hlt : pointDistSq p C < θ := (Finset.mem_filter.mp hp).2
    simp [virtualShift_of_lt C hlt]
  have hnorm_le :
      ‖pmfMean qO (fun p : {p // p ∈ O} ↦ virtualShift C θ p.1) - weightedCentroid O w‖ ≤
        (weightedWeight B w / W) * Real.sqrt θ := by
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hW, div_eq_inv_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hW.le)
    calc
      ‖∑ p ∈ B, w p • (nearestCenter C p - p)‖
          ≤ ∑ p ∈ B, ‖w p • (nearestCenter C p - p)‖ := norm_sum_le _ _
      _ = ∑ p ∈ B, w p * ‖p - nearestCenter C p‖ := by
            refine Finset.sum_congr rfl fun p hp ↦ ?_
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hwO p (Finset.mem_filter.mp hp).1),
              norm_sub_rev]
      _ ≤ ∑ p ∈ B, w p * Real.sqrt θ := by
            refine Finset.sum_le_sum fun p hp ↦ ?_
            refine mul_le_mul_of_nonneg_left ?_ (hwO p (Finset.mem_filter.mp hp).1)
            rw [← Real.sqrt_sq (norm_nonneg _), norm_sub_nearestCenter_sq]
            exact Real.sqrt_le_sqrt (Finset.mem_filter.mp hp).2.le
      _ = weightedWeight B w * Real.sqrt θ := by
            rw [weightedWeight_eq_sum, Finset.sum_mul]
  have hWB_le_W : weightedWeight B w ≤ W := by
    dsimp [W]
    rw [weightedWeight_eq_sum, weightedWeight_eq_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ O) fun p hp _ ↦ hwO p hp
  have hWB_nn : 0 ≤ weightedWeight B w :=
    weightedWeight_nonneg fun p hp ↦ hwO p (Finset.mem_filter.mp hp).1
  have hsq :
      ‖pmfMean qO (fun p : {p // p ∈ O} ↦ virtualShift C θ p.1) - weightedCentroid O w‖ ^ 2 ≤
        (weightedWeight B w / W) ^ 2 * θ := by
    have hpow := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    rwa [mul_pow, Real.sq_sqrt hθ_nn] at hpow
  have hratio_le_one : weightedWeight B w / W ≤ 1 := (div_le_one hW).mpr hWB_le_W
  have hratio_sq : (weightedWeight B w / W) ^ 2 ≤ weightedWeight B w / W := by
    have hnn : 0 ≤ weightedWeight B w / W := div_nonneg hWB_nn hW.le
    nlinarith
  have hnear := near_weight_mul_thresh_le hwO hW C hα0 hα8
  exact hsq.trans ((mul_le_mul_of_nonneg_right hratio_sq hθ_nn).trans hnear)

/-- Variance bound for `virtualShift`: for `0 < α ≤ 1 / 16`, `pmfVariance qO v ≤ 3 * r`. -/
theorem virtualShift_variance_le {O : Finset E} {w : E → ℝ}
    (hwO : ∀ p ∈ O, 0 ≤ w p) (hW : 0 < weightedWeight O w)
    {m : ℕ} [NeZero m] (C : Fin m → E) {α : ℝ} (hα0 : 0 < α) (hα16 : α ≤ 1 / 16) :
    let θ := α * (weightedCost O w C / weightedWeight O w)
    let r := weightedCostOne O w (weightedCentroid O w) / weightedWeight O w
    let qO := weightedInitPMF O w hwO hW
    pmfVariance qO (fun p : {p // p ∈ O} ↦ virtualShift C θ p.1) ≤ 3 * r := by
  classical
  intro θ r qO
  set W := weightedWeight O w
  set c := weightedCentroid O w
  set B := O.filter fun p ↦ pointDistSq p C < θ
  have hnear := near_weight_mul_thresh_le hwO hW C hα0 (by linarith : α ≤ 1 / 8)
  have hle_c := pmfVariance_le_sq_dist qO (fun p : {p // p ∈ O} ↦ virtualShift C θ p.1) c
  have hpt : ∀ p ∈ O,
      ‖virtualShift C θ p - c‖ ^ 2 ≤
        2 * ‖p - c‖ ^ 2 + if pointDistSq p C < θ then 2 * θ else 0 := fun p _ ↦ by
    by_cases hlt : pointDistSq p C < θ
    · simp only [virtualShift_of_lt C hlt, hlt, ↓reduceIte]
      have hsplit : nearestCenter C p - c = (nearestCenter C p - p) + (p - c) := by abel
      rw [hsplit]
      have hpar := norm_add_sq_le_two_mul (nearestCenter C p - p) (p - c)
      rw [norm_sub_rev, norm_sub_nearestCenter_sq] at hpar
      linarith
    · simp only [virtualShift_of_le C (not_lt.mp hlt), hlt, ↓reduceIte, add_zero]
      linarith [sq_nonneg ‖p - c‖]
  have hsum_le :
      ∑ a : {p // p ∈ O}, (qO a).toReal * ‖virtualShift C θ a.1 - c‖ ^ 2 ≤
        2 * r + 2 * ((weightedWeight B w / W) * θ) := by
    calc
      ∑ a : {p // p ∈ O}, (qO a).toReal * ‖virtualShift C θ a.1 - c‖ ^ 2
          = ∑ p ∈ O, (w p / W) * ‖virtualShift C θ p - c‖ ^ 2 := by
            rw [← Finset.sum_coe_sort O (fun p ↦ (w p / W) * ‖virtualShift C θ p - c‖ ^ 2)]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [weightedInitPMF_apply_toReal]
      _ ≤ ∑ p ∈ O, (w p / W) * (2 * ‖p - c‖ ^ 2 + if pointDistSq p C < θ then 2 * θ else 0) :=
            Finset.sum_le_sum fun p hp ↦
              mul_le_mul_of_nonneg_left (hpt p hp) (div_nonneg (hwO p hp) hW.le)
      _ = 2 * (∑ p ∈ O, w p * ‖p - c‖ ^ 2) / W +
            2 * ((∑ p ∈ B, w p) / W) * θ := by
            simp only [mul_add, Finset.sum_add_distrib]
            congr 1
            · rw [Finset.mul_sum, Finset.sum_div]
              refine Finset.sum_congr rfl fun p _ ↦ by ring
            · rw [show ∑ p ∈ B, w p = ∑ p ∈ O, if pointDistSq p C < θ then w p else 0 by
                simp [B, Finset.sum_filter]]
              rw [Finset.sum_div, Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun p _ ↦ by
                split_ifs <;> ring
      _ = 2 * r + 2 * ((weightedWeight B w / W) * θ) := by
            rw [← weightedCostOne_eq_sum, ← weightedWeight_eq_sum]
            ring
  have hrnn : 0 ≤ r := div_nonneg (weightedCostOne_nonneg hwO c) hW.le
  linarith [hle_c.trans hsum_le, show 16 * α * r ≤ r by nlinarith]

end VirtualShiftGeometry

section RejectionCoupling

variable {E : Type*}

/-- **Rejection coupling**: if `d : PMF {p // p ∈ P}` dominates `γ * (w p / W)` on `F ⊆ O ⊆ P`,
then there exists a Markov kernel `K : {p // p ∈ P} → PMF (Option {p // p ∈ O})` such that
`d.bind K = nullMixPMF (weightedInitPMF O w hwO hW) γ` and every `some y` in `(K x).support`
either satisfies `y.1 ∈ F ∧ y.1 = x.1` or satisfies `y.1 ∉ F`. -/
theorem pmf_rejection_coupling {P O F : Finset E} (hOP : O ⊆ P) (hFO : F ⊆ O)
    {w : E → ℝ} (hwO : ∀ p ∈ O, 0 ≤ w p) (hW : 0 < weightedWeight O w)
    (d : PMF {p // p ∈ P}) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hdom : ∀ p (hp : p ∈ F), γ * (w p / weightedWeight O w) ≤ (d ⟨p, hOP (hFO hp)⟩).toReal) :
    ∃ K : {p // p ∈ P} → PMF (Option {p // p ∈ O}),
      d.bind K = nullMixPMF (weightedInitPMF O w hwO hW) γ hγ0.le hγ1 ∧
      ∀ (x : {p // p ∈ P}) (y : {p // p ∈ O}),
        some y ∈ (K x).support → (y.1 ∈ F ∧ y.1 = x.1) ∨ y.1 ∉ F := by
  classical
  set W := weightedWeight O w
  set WF := weightedWeight F w
  set B := O.filter fun p ↦ p ∉ F
  have hWF_add_WB : WF + weightedWeight B w = W := by
    have hunion : F ∪ B = O := by
      ext p
      simp only [Finset.mem_union, B, Finset.mem_filter]
      exact ⟨fun h ↦ h.elim (fun hp ↦ hFO hp) And.left,
        fun hp ↦ if hpF : p ∈ F then Or.inl hpF else Or.inr ⟨hp, hpF⟩⟩
    have hdisj : Disjoint F B := by
      rw [Finset.disjoint_left]
      intro p hpF hpB
      exact (Finset.mem_filter.mp hpB).2 hpF
    dsimp [WF, W]
    rw [← hunion, weightedWeight_eq_sum, weightedWeight_eq_sum, weightedWeight_eq_sum]
    exact (Finset.sum_union hdisj).symm
  have hWF_nn : 0 ≤ WF := weightedWeight_nonneg fun p hp ↦ hwO p (hFO hp)
  have hWB_nn : 0 ≤ weightedWeight B w :=
    weightedWeight_nonneg fun p hp ↦ hwO p (Finset.mem_filter.mp hp).1
  have hWF_le : WF ≤ W := by linarith
  set massRem : ℝ := 1 - γ * (WF / W)
  have hmass_ge : 0 ≤ massRem := by
    have : WF / W ≤ 1 := (div_le_one hW).mpr hWF_le
    nlinarith
  let fallback : PMF (Option {p // p ∈ O}) :=
    if hm : 0 < massRem then
      PMF.ofFintype
        (fun opt : Option {p // p ∈ O} ↦
          match opt with
          | none => ENNReal.ofReal ((1 - γ) / massRem)
          | some y => if y.1 ∈ F then 0 else ENNReal.ofReal (γ * (w y.1 / W) / massRem)) <| by
        rw [Fintype.sum_option]
        have hsum_some :
            ∑ y : {p // p ∈ O},
                (if y.1 ∈ F then (0 : ENNReal)
                  else ENNReal.ofReal (γ * (w y.1 / W) / massRem)) =
              ENNReal.ofReal (γ * (weightedWeight B w / W) / massRem) := by
          have hrew : ∀ y : {p // p ∈ O},
              (if y.1 ∈ F then (0 : ENNReal)
                else ENNReal.ofReal (γ * (w y.1 / W) / massRem)) =
                ENNReal.ofReal (if y.1 ∈ F then 0 else γ * (w y.1 / W) / massRem) := fun y ↦ by
            split_ifs <;> simp
          simp_rw [hrew]
          rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ by
            split_ifs
            · exact le_rfl
            · exact div_nonneg (mul_nonneg hγ0.le (div_nonneg (hwO y.1 y.2) hW.le)) hm.le)]
          congr 1
          rw [Finset.sum_coe_sort O (fun p ↦ if p ∈ F then 0 else γ * (w p / W) / massRem)]
          have hBsum :
              ∑ p ∈ O, (if p ∈ F then (0 : ℝ) else γ * (w p / W) / massRem) =
                ∑ p ∈ B, γ * (w p / W) / massRem := by
            simp [B, Finset.sum_filter]
          rw [hBsum, ← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_div, weightedWeight_eq_sum]
        rw [hsum_some, ← ENNReal.ofReal_add (div_nonneg (sub_nonneg.mpr hγ1) hm.le)
          (div_nonneg (mul_nonneg hγ0.le (div_nonneg hWB_nn hW.le)) hm.le)]
        have htot : (1 - γ) / massRem + γ * (weightedWeight B w / W) / massRem = 1 := by
          have hnum : (1 - γ) + γ * (weightedWeight B w / W) = massRem := by
            dsimp [massRem]
            have : weightedWeight B w / W = 1 - WF / W := by
              rw [eq_sub_iff_add_eq, ← add_div, add_comm, hWF_add_WB, div_self hW.ne']
            rw [this]
            ring
          rw [← add_div, hnum, div_self hm.ne']
        rw [htot, ENNReal.ofReal_one]
    else
      PMF.pure none
  let accProb (x : {p // p ∈ P}) : ℝ :=
    if hx : x.1 ∈ F then
      if 0 < (d x).toReal then (γ * (w x.1 / W)) / (d x).toReal else 0
    else 0
  have hacc_bounds : ∀ x : {p // p ∈ P}, 0 ≤ accProb x ∧ accProb x ≤ 1 := fun x ↦ by
    dsimp [accProb]
    split_ifs with hx hd
    · refine ⟨div_nonneg (mul_nonneg hγ0.le (div_nonneg (hwO x.1 (hFO hx)) hW.le)) hd.le, ?_⟩
      rw [div_le_one hd]
      exact hdom x.1 hx
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨le_rfl, zero_le_one⟩
  let K : {p // p ∈ P} → PMF (Option {p // p ∈ O}) := fun x ↦
    if hx : x.1 ∈ F then
      (bernoulliPMF (accProb x) (hacc_bounds x).1 (hacc_bounds x).2).bind fun b ↦
        if b then PMF.pure (some ⟨x.1, hFO hx⟩) else fallback
    else
      fallback
  have hprod_acc : ∀ x : {p // p ∈ P},
      (d x).toReal * accProb x = if x.1 ∈ F then γ * (w x.1 / W) else 0 := fun x ↦ by
    dsimp [accProb]
    split_ifs with hx hd
    · exact mul_div_cancel₀ _ hd.ne'
    · have hdx0 : (d x).toReal = 0 := le_antisymm (not_lt.mp hd) ENNReal.toReal_nonneg
      have hdom0 := hdom x.1 hx
      rw [show (⟨x.1, hOP (hFO hx)⟩ : {p // p ∈ P}) = x from Subtype.ext rfl, hdx0] at hdom0
      have hnn : 0 ≤ γ * (w x.1 / W) := mul_nonneg hγ0.le (div_nonneg (hwO x.1 (hFO hx)) hW.le)
      linarith
    · simp
  have hsum_acc : ∑ x : {p // p ∈ P}, (d x).toReal * accProb x = γ * (WF / W) := by
    simp_rw [hprod_acc]
    rw [Finset.sum_coe_sort P (fun p ↦ if p ∈ F then γ * (w p / W) else 0)]
    have hFP : P.filter (· ∈ F) = F := by
      ext p
      simp only [Finset.mem_filter, and_iff_right_iff_imp]
      exact fun hp ↦ hOP (hFO hp)
    dsimp [WF]
    rw [← Finset.sum_filter, hFP, ← Finset.mul_sum, ← Finset.sum_div, weightedWeight_eq_sum]
  have hsum_rem : ∑ x : {p // p ∈ P}, (d x).toReal * (1 - accProb x) = massRem := by
    calc
      ∑ x : {p // p ∈ P}, (d x).toReal * (1 - accProb x)
          = (∑ x : {p // p ∈ P}, (d x).toReal) - ∑ x : {p // p ∈ P}, (d x).toReal * accProb x := by
            simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
      _ = 1 - γ * (WF / W) := by rw [pmf_sum_toReal, hsum_acc]
  have hsum_rem_enn : ∑ x : {p // p ∈ P}, d x * ENNReal.ofReal (1 - accProb x) =
      ENNReal.ofReal massRem := by
    have hterm : ∀ x : {p // p ∈ P},
        d x * ENNReal.ofReal (1 - accProb x) =
          ENNReal.ofReal ((d x).toReal * (1 - accProb x)) := fun x ↦ by
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (PMF.apply_ne_top d x)]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦
      mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (hacc_bounds x).2), hsum_rem]
  have hK_apply : ∀ (x : {p // p ∈ P}) (opt : Option {p // p ∈ O}),
      K x opt =
        (if hx : x.1 ∈ F then
          if opt = some ⟨x.1, hFO hx⟩ then ENNReal.ofReal (accProb x) else 0
        else 0) + ENNReal.ofReal (1 - accProb x) * fallback opt := fun x opt ↦ by
    dsimp [K]
    by_cases hx : x.1 ∈ F
    · simp only [hx, ↓reduceDIte]
      have hbt : bernoulliPMF (accProb x) (hacc_bounds x).1 (hacc_bounds x).2 true =
          ENNReal.ofReal (accProb x) := by
        rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), bernoulliPMF_true_toReal]
      have hbf : bernoulliPMF (accProb x) (hacc_bounds x).1 (hacc_bounds x).2 false =
          ENNReal.ofReal (1 - accProb x) := by
        rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), bernoulliPMF_false_toReal]
      simp only [PMF.bind_apply, tsum_bool, ↓reduceIte, Bool.false_eq_true, hbt, hbf,
        PMF.pure_apply]
      by_cases hopt : opt = some ⟨x.1, hFO hx⟩
      · simp [hopt, add_comm]
      · simp [hopt, add_comm]
    · have hacc0 : accProb x = 0 := by simp [accProb, hx]
      simp [hx, hacc0]
  have hqO_enn : ∀ y : {p // p ∈ O},
      weightedInitPMF O w hwO hW y = ENNReal.ofReal (w y.1 / W) := fun y ↦ by
    rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ y), weightedInitPMF_apply_toReal]
  refine ⟨K, ?_, ?_⟩
  · ext opt
    rw [PMF.bind_apply, tsum_fintype]
    simp_rw [hK_apply, mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul,
      hsum_rem_enn]
    cases opt with
    | none =>
      rw [nullMixPMF_none]
      have hfirst : (∑ x : {p // p ∈ P},
          d x * if hx : x.1 ∈ F then
            if (none : Option {p // p ∈ O}) = some ⟨x.1, hFO hx⟩ then ENNReal.ofReal (accProb x)
            else 0
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        split_ifs with hx heq
        · exact heq.elim
        · simp
        · simp
      rw [hfirst, zero_add]
      by_cases hm : 0 < massRem
      · simp only [fallback, hm, ↓reduceDIte, PMF.ofFintype_apply]
        rw [← ENNReal.ofReal_mul hm.le, mul_div_cancel₀ _ hm.ne']
      · have hm0 : massRem = 0 := le_antisymm (not_lt.mp hm) hmass_ge
        have hγeq1 : γ = 1 := by
          have : WF / W ≤ 1 := (div_le_one hW).mpr hWF_le
          dsimp [massRem] at hm0
          nlinarith
        simp [hm0, hγeq1]
    | some y =>
      rw [nullMixPMF_some]
      by_cases hyF : y.1 ∈ F
      · have hfb : fallback (some y) = 0 := by
          dsimp [fallback]
          split_ifs with hm
          · simp [PMF.ofFintype_apply, hyF]
          · simp [PMF.pure_apply]
        rw [hfb, mul_zero, add_zero]
        let yP : {p // p ∈ P} := ⟨y.1, hOP y.2⟩
        rw [Finset.sum_eq_single yP]
        · have hyP_eq : (⟨yP.1, hFO hyF⟩ : {p // p ∈ O}) = y := Subtype.ext rfl
          have hyPF : yP.1 ∈ F := hyF
          simp only [hyPF, ↓reduceDIte, hyP_eq, ↓reduceIte]
          rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top d yP),
            ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, hprod_acc yP]
          simp only [yP, hyF, ↓reduceIte]
          rw [hqO_enn y, ENNReal.ofReal_mul hγ0.le]
        · intro x _ hxy
          have hne : x.1 ≠ y.1 := fun h ↦ hxy (Subtype.ext h)
          split_ifs with hxF heq
          · exact absurd (congrArg Subtype.val (Option.some.inj heq)).symm hne
          · simp
          · simp
        · intro hyP
          exact absurd (Finset.mem_univ yP) hyP
      · have hfirst : (∑ x : {p // p ∈ P},
            d x * if hx : x.1 ∈ F then
              if (some y : Option {p // p ∈ O}) = some ⟨x.1, hFO hx⟩ then
                ENNReal.ofReal (accProb x)
              else 0
            else 0) = 0 := by
          refine Finset.sum_eq_zero fun x _ ↦ ?_
          split_ifs with hxF heq
          · have hxy : y.1 = x.1 := congrArg Subtype.val (Option.some.inj heq)
            exact absurd (hxy.symm ▸ hxF) hyF
          · simp
          · simp
        rw [hfirst, zero_add]
        by_cases hm : 0 < massRem
        · simp only [fallback, hm, ↓reduceDIte, PMF.ofFintype_apply, hyF, ↓reduceIte]
          rw [← ENNReal.ofReal_mul hm.le, mul_div_cancel₀ _ hm.ne', hqO_enn y,
            ENNReal.ofReal_mul hγ0.le]
        · have hm0 : massRem = 0 := le_antisymm (not_lt.mp hm) hmass_ge
          have hWB0 : weightedWeight B w = 0 := by
            have : WF / W ≤ 1 := (div_le_one hW).mpr hWF_le
            dsimp [massRem] at hm0
            have hWF_eq_W : WF = W := by
              have : WF / W = 1 := by nlinarith
              exact (div_eq_one_iff_eq hW.ne').mp this
            linarith
          have hyB : y.1 ∈ B := Finset.mem_filter.mpr ⟨y.2, hyF⟩
          have hwy0 : w y.1 = 0 := by
            rw [weightedWeight_eq_sum] at hWB0
            exact (Finset.sum_eq_zero_iff_of_nonneg fun p hp ↦
              hwO p (Finset.mem_filter.mp hp).1).mp hWB0 y.1 hyB
          rw [hqO_enn y, hwy0, zero_div, ENNReal.ofReal_zero, mul_zero, hm0, ENNReal.ofReal_zero,
            zero_mul]
  · intro x y hsupp
    by_cases hyF : y.1 ∈ F
    · left
      refine ⟨hyF, ?_⟩
      by_contra hne
      have hfb0 : fallback (some y) = 0 := by
        dsimp [fallback]
        split_ifs with hm
        · simp [PMF.ofFintype_apply, hyF]
        · simp [PMF.pure_apply]
      have hK0 : K x (some y) = 0 := by
        rw [hK_apply, hfb0, mul_zero, add_zero]
        split_ifs with hxF heq
        · exact absurd (congrArg Subtype.val (Option.some.inj heq)) hne
        · rfl
        · rfl
      exact (PMF.mem_support_iff (K x) (some y)).mp hsupp hK0
    · right
      exact hyF

end RejectionCoupling

section SingleStepProgress

open Cslib.Probability.PMF

/-- Sample size `M = max 5 ⌈1000 / ε⌉` for unweighted candidate centroids. -/
noncomputable def jksM (ε : ℝ) : ℕ :=
  max 5 (Nat.ceil (1000 / ε))

/-- Formula for `jksM`. -/
theorem jksM_eq (ε : ℝ) : jksM ε = max 5 (Nat.ceil (1000 / ε)) := by rfl

/-- Per-iteration weighted $D^2$-sample size `N = max 1 ⌈16000 k M / ε²⌉`. -/
noncomputable def jksN (k : ℕ) (ε : ℝ) : ℕ :=
  max 1 (Nat.ceil (16000 * (k : ℝ) * (jksM ε : ℝ) / ε ^ 2))

/-- Formula for `jksN`. -/
theorem jksN_eq (k : ℕ) (ε : ℝ) :
    jksN k ε = max 1 (Nat.ceil (16000 * (k : ℝ) * (jksM ε : ℝ) / ε ^ 2)) := by rfl

/-- `jksN` is always positive. -/
theorem jksN_pos (k : ℕ) (ε : ℝ) : 0 < jksN k ε := by
  dsimp [jksN]
  omega

section NormedStepDefs

variable {E : Type*} [NormedAddCommGroup E]

/-- Deterministic selection of a minimum-cost `k`-center tuple from a finite nonempty family. -/
noncomputable def bestCenterTuple {ι : Type*} [Fintype ι] [Nonempty ι]
    (P : Finset E) (w : E → ℝ) {k : ℕ} [NeZero k] (f : ι → Fin k → E) : Fin k → E :=
  f (Finset.exists_min_image Finset.univ (fun i ↦ weightedCost P w (f i))
    Finset.univ_nonempty).choose

/-- `bestCenterTuple` equals one of the candidate tuples in the family. -/
theorem bestCenterTuple_mem_range {ι : Type*} [Fintype ι] [Nonempty ι]
    (P : Finset E) (w : E → ℝ) {k : ℕ} [NeZero k] (f : ι → Fin k → E) :
    ∃ i : ι, bestCenterTuple P w f = f i :=
  ⟨_, rfl⟩

/-- `bestCenterTuple` achieves cost at most that of every tuple in the family. -/
theorem weightedCost_bestCenterTuple_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (P : Finset E) (w : E → ℝ) {k : ℕ} [NeZero k] (f : ι → Fin k → E) (i : ι) :
    weightedCost P w (bestCenterTuple P w f) ≤ weightedCost P w (f i) :=
  (Finset.exists_min_image Finset.univ (fun j ↦ weightedCost P w (f j))
    Finset.univ_nonempty).choose_spec.2 i (Finset.mem_univ i)

/-- Single-step sampling distribution at iteration `m`: uses `weightedInitPMF` for `m = 0` and
`weightedD2PMF` (falling back to `weightedInitPMF` if `Δ^w(P, C) = 0`) for `m ≥ 1`. -/
noncomputable def jksStepSamplePMF (P : Finset E) (w : E → ℝ)
    (hw : ∀ p ∈ P, 0 ≤ w p) (hW : 0 < weightedWeight P w) :
    (m : ℕ) → (Fin m → E) → PMF {p // p ∈ P}
  | 0, _ => weightedInitPMF P w hw hW
  | _ + 1, C => by
      classical
      exact if hpos : 0 < weightedCost P w C then
        weightedD2PMF P w C hw hpos
      else
        weightedInitPMF P w hw hW

end NormedStepDefs

section InnerProductStepProgress

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Evaluate a candidate center specified by a selection `σ : Fin M → Fin N ⊕ Fin m` from a
sample `S : Fin N → {p // p ∈ P}` and current center tuple `C : Fin m → E` via the *unweighted*
arithmetic mean. -/
noncomputable def evalCandidate {P : Finset E} {N m M : ℕ}
    (S : Fin N → {p // p ∈ P}) (C : Fin m → E) (σ : Fin M → Fin N ⊕ Fin m) : E :=
  sampleMean fun j ↦ match σ j with
    | Sum.inl t => (S t : E)
    | Sum.inr idx => C idx

/-- Single-step probabilistic progress lemma: given an uncovered cluster `O ⊆ P` whose weight or
$D^2$-cost share is sufficiently large, a sample `S` of size `N = jksN k ε` yields with probability
at least `3 / 4` a candidate center `evalCandidate S C σ` within factor `1 +
  ε / 20` of `Δ₁^w(O)`. -/
theorem jks_step_progress {P O : Finset E} (hOP : O ⊆ P)
    {w : E → ℝ} (hw : ∀ p ∈ P, 0 ≤ w p) (hW : 0 < weightedWeight P w)
    (hWO : 0 < weightedWeight O w) {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (m : ℕ) (C : Fin m → E)
    (hshare :
      match m, C with
      | 0, _ => (1 : ℝ) / k ≤ weightedWeight O w / weightedWeight P w
      | _ + 1, C' =>
          0 < weightedCost P w C' ∧
            ε / (2 * k) ≤ weightedCost O w C' / weightedCost P w C') :
    let N := jksN k ε
    let M := jksM ε
    (3 / 4 : ℝ) ≤
      ((pi (fun _ : Fin N ↦ jksStepSamplePMF P w hw hW m C)).toOuterMeasure
        {S : Fin N → {p // p ∈ P} |
          ∃ σ : Fin M → Fin N ⊕ Fin m,
            weightedCostOne O w (evalCandidate S C σ) ≤
              (1 + ε / 20) * weightedCostOne O w (weightedCentroid O w)}).toReal := by
  classical
  intro N M
  have hwO : ∀ p ∈ O, 0 ≤ w p := fun p hp ↦ hw p (hOP hp)
  have hM5 : 5 ≤ M := le_max_left 5 _
  have hM_ge : 1000 / ε ≤ (M : ℝ) :=
    (Nat.le_ceil (1000 / ε)).trans (by exact_mod_cast le_max_right 5 (Nat.ceil (1000 / ε)))
  have hMpos : (0 : ℝ) < M := by
    have : 0 < 1000 / ε := by positivity
    linarith
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hN_ge : 16000 * (k : ℝ) * (M : ℝ) / ε ^ 2 ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
  cases m with
  | zero =>
    set γ : ℝ := 1 / k
    have hγ0 : 0 < γ := by positivity
    have hγ1 : γ ≤ 1 := by
      dsimp [γ]
      rw [div_le_one hkpos]
      exact_mod_cast hk
    have hdom : ∀ p (hp : p ∈ O),
        γ * (w p / weightedWeight O w) ≤
          (weightedInitPMF P w hw hW ⟨p, hOP hp⟩).toReal := fun p hp ↦ by
      rw [weightedInitPMF_apply_toReal]
      have hmul : γ * (w p / weightedWeight O w) =
          (γ * (weightedWeight P w / weightedWeight O w)) * (w p / weightedWeight P w) := by
        field_simp [hWO.ne', hW.ne']
      rw [hmul]
      have hfac : γ * (weightedWeight P w / weightedWeight O w) ≤ 1 := by
        rw [← mul_div_assoc, div_le_one hWO]
        exact (le_div_iff₀ hW).mp hshare
      calc
        γ * (weightedWeight P w / weightedWeight O w) * (w p / weightedWeight P w)
            ≤ 1 * (w p / weightedWeight P w) :=
              mul_le_mul_of_nonneg_right hfac (div_nonneg (hwO p hp) hW.le)
        _ = w p / weightedWeight P w := one_mul _
    obtain ⟨K, hKbind, hKsupp⟩ :=
      pmf_rejection_coupling hOP (Finset.Subset.refl O) hwO hWO
        (weightedInitPMF P w hw hW) hγ0 hγ1 hdom
    have hℓ : (4 : ℝ) * M ≤ (N : ℝ) * γ := by
      dsimp [γ]
      rw [mul_one_div, le_div_iff₀ hkpos]
      have h1 : 4 * (M : ℝ) * k ≤ 16000 * (k : ℝ) * (M : ℝ) / ε ^ 2 := by
        have hε2 : ε ^ 2 ≤ 1 := by nlinarith
        rw [le_div_iff₀ (sq_pos_of_pos hε0)]
        have hmul : 4 * (M : ℝ) * k * ε ^ 2 ≤ 4 * (M : ℝ) * k * 1 :=
          mul_le_mul_of_nonneg_left hε2 (by positivity)
        nlinarith [mul_pos hMpos hkpos]
      exact h1.trans hN_ge
    let qO := weightedInitPMF O w hwO hWO
    have hnull := pmf_nullMix_good_subtuple qO (fun p : {p // p ∈ O} ↦ (p : E)) hγ0.le hγ1 hM5 hℓ
    have hpi_eq :
        (pi (fun _ : Fin N ↦ weightedInitPMF P w hw hW)).bind (fun S ↦ pi fun t ↦ K (S t)) =
          pi (fun _ : Fin N ↦ nullMixPMF qO γ hγ0.le hγ1) := by
      rw [← pi_bind]
      simp_rw [hKbind]
      rfl
    have hμ : pmfMean qO (fun p : {p // p ∈ O} ↦ (p : E)) = weightedCentroid O w := by
      rw [pmfMean_eq_sum, weightedCentroid_eq_smul_sum, Finset.smul_sum,
        ← Finset.sum_coe_sort O (fun p ↦ (weightedWeight O w)⁻¹ • (w p • p))]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [weightedInitPMF_apply_toReal, smul_smul, div_eq_inv_mul]
    have hV : pmfVariance qO (fun p : {p // p ∈ O} ↦ (p : E)) =
        weightedCostOne O w (weightedCentroid O w) / weightedWeight O w := by
      rw [pmfVariance_eq_sum, hμ, weightedCostOne_eq_sum, Finset.sum_div,
        ← Finset.sum_coe_sort O
          (fun p ↦ w p * ‖p - weightedCentroid O w‖ ^ 2 / weightedWeight O w)]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [weightedInitPMF_apply_toReal]
      ring
    let GoodS : Set (Fin N → {p // p ∈ P}) :=
      {S | ∃ σ : Fin M → Fin N ⊕ Fin 0,
        weightedCostOne O w (evalCandidate S C σ) ≤
          (1 + ε / 20) * weightedCostOne O w (weightedCentroid O w)}
    let Goodω : Set (Fin N → Option {p // p ∈ O}) :=
      {ω | ∃ (idx : Fin M ↪ Fin N) (U : Fin M → {p // p ∈ O}),
        (∀ j : Fin M, ω (idx j) = some (U j)) ∧
        ‖sampleMean (fun j ↦ (U j : E)) - pmfMean qO (fun p ↦ (p : E))‖ ^ 2 ≤
          5 * pmfVariance qO (fun p ↦ (p : E)) / M}
    have htransfer :
        ((pi (fun _ : Fin N ↦ nullMixPMF qO γ hγ0.le hγ1)).toOuterMeasure Goodω).toReal ≤
          ((pi (fun _ : Fin N ↦ weightedInitPMF P w hw hW)).toOuterMeasure GoodS).toReal := by
      rw [← hpi_eq, toOuterMeasure_toReal_eq_sum_ite, sum_bind_mul, toOuterMeasure_apply_toReal]
      refine Finset.sum_le_sum fun S _ ↦ ?_
      by_cases hS : S ∈ GoodS
      · simp only [hS, ↓reduceIte]
        have hle1 : (∑ ω : Fin N → Option {p // p ∈ O},
            (pi (fun t ↦ K (S t)) ω).toReal * if ω ∈ Goodω then (1 : ℝ) else 0) ≤ 1 := by
          rw [← toOuterMeasure_toReal_eq_sum_ite]
          exact toOuterMeasure_toReal_le_one _ _
        calc
          (pi (fun _ : Fin N ↦ weightedInitPMF P w hw hW) S).toReal *
              ∑ ω : Fin N → Option {p // p ∈ O},
                (pi (fun t ↦ K (S t)) ω).toReal * (if ω ∈ Goodω then (1 : ℝ) else 0)
              ≤ (pi (fun _ : Fin N ↦ weightedInitPMF P w hw hW) S).toReal * 1 :=
                mul_le_mul_of_nonneg_left hle1 ENNReal.toReal_nonneg
          _ = (pi (fun _ : Fin N ↦ weightedInitPMF P w hw hW) S).toReal := mul_one _
      · simp only [hS, ↓reduceIte]
        have hzero : ∀ ω : Fin N → Option {p // p ∈ O},
            (pi (fun t ↦ K (S t)) ω).toReal * (if ω ∈ Goodω then (1 : ℝ) else 0) = 0 := by
          intro ω
          by_cases hω : ω ∈ Goodω
          · by_cases hsupp : ω ∈ (pi fun t ↦ K (S t)).support
            · exfalso
              apply hS
              obtain ⟨idx, U, hUeq, hUbound⟩ := hω
              refine ⟨fun j ↦ Sum.inl (idx j), ?_⟩
              have heq_pts : ∀ j : Fin M, (S (idx j) : E) = (U j : E) := fun j ↦ by
                have hmem : ω (idx j) ∈ (K (S (idx j))).support :=
                  (mem_support_pi_iff (fun t ↦ K (S t)) ω).mp hsupp (idx j)
                rw [hUeq j] at hmem
                rcases hKsupp (S (idx j)) (U j) hmem with ⟨_, hEq⟩ | hnot
                · exact hEq.symm
                · exact absurd (U j).2 hnot
              have heval : evalCandidate S C (fun j ↦ Sum.inl (idx j)) =
                  sampleMean (fun j ↦ (U j : E)) := by
                dsimp [evalCandidate]
                congr 1
                funext j
                exact heq_pts j
              rw [heval, weightedCostOne_eq_centroid_add _ hWO.ne']
              rw [hμ, hV] at hUbound
              have h5M : (5 : ℝ) / M ≤ ε / 20 := by
                rw [div_le_div_iff₀ hMpos (by norm_num)]
                have := (div_le_iff₀ hε0).mp hM_ge
                nlinarith
              have hcostnn : 0 ≤ weightedCostOne O w (weightedCentroid O w) :=
                weightedCostOne_nonneg hwO _
              have hmul :
                  weightedWeight O w *
                      ‖sampleMean (fun j ↦ (U j : E)) - weightedCentroid O w‖ ^ 2 ≤
                    (ε / 20) * weightedCostOne O w (weightedCentroid O w) := by
                calc
                  weightedWeight O w *
                      ‖sampleMean (fun j ↦ (U j : E)) - weightedCentroid O w‖ ^ 2
                      ≤ weightedWeight O w *
                          (5 * (weightedCostOne O w (weightedCentroid O w) /
                            weightedWeight O w) / M) :=
                        mul_le_mul_of_nonneg_left hUbound hWO.le
                  _ = (5 / M) * weightedCostOne O w (weightedCentroid O w) := by
                        field_simp [hWO.ne']
                  _ ≤ (ε / 20) * weightedCostOne O w (weightedCentroid O w) :=
                        mul_le_mul_of_nonneg_right h5M hcostnn
              linarith
            · rw [(PMF.apply_eq_zero_iff _ _).mpr hsupp, ENNReal.toReal_zero, zero_mul]
          · simp [hω]
        simp only [hzero, Finset.sum_const_zero, mul_zero, le_rfl]
    exact hnull.trans htransfer
  | succ m' =>
    rcases hshare with ⟨hpos, hcost_share⟩
    have hstep_eq : jksStepSamplePMF P w hw hW (m' + 1) C = weightedD2PMF P w C hw hpos := by
      simp [jksStepSamplePMF, hpos]
    rw [hstep_eq]
    set α : ℝ := ε / 2000
    have hα0 : 0 < α := by positivity
    have hα16 : α ≤ 1 / 16 := by dsimp [α]; linarith
    set θ : ℝ := α * (weightedCost O w C / weightedWeight O w)
    set γ : ℝ := ε * α / (2 * k)
    have hγ0 : 0 < γ := by positivity
    have hγ1 : γ ≤ 1 := by
      dsimp [γ, α]
      rw [div_le_one (by positivity)]
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith
    let F : Finset E := O.filter fun p ↦ θ ≤ pointDistSq p C
    have hFO : F ⊆ O := Finset.filter_subset _ O
    have hdom : ∀ p (hp : p ∈ F),
        γ * (w p / weightedWeight O w) ≤
          (weightedD2PMF P w C hw hpos ⟨p, hOP (hFO hp)⟩).toReal := fun p hp ↦ by
      rw [weightedD2PMF_apply_toReal]
      have hθp : θ ≤ pointDistSq p C := (Finset.mem_filter.mp hp).2
      have hwp : 0 ≤ w p := hwO p (hFO hp)
      have hOpos : 0 < weightedCost O w C := by
        have h1 : 0 < ε / (2 * k) := by positivity
        have h2 : 0 < weightedCost O w C / weightedCost P w C := lt_of_lt_of_le h1 hcost_share
        exact (div_pos_iff_of_pos_right hpos).mp h2
      calc
        γ * (w p / weightedWeight O w)
            = (ε / (2 * k)) * (w p * θ / weightedCost O w C) := by
              dsimp [γ, θ]
              field_simp [hWO.ne', hOpos.ne', hkpos.ne']
        _ ≤ (weightedCost O w C / weightedCost P w C) *
              (w p * pointDistSq p C / weightedCost O w C) := by
              refine mul_le_mul hcost_share ?_ (by positivity) (div_nonneg hOpos.le hpos.le)
              exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hθp hwp) hOpos.le
        _ = w p * pointDistSq p C / weightedCost P w C := by
              field_simp [hOpos.ne', hpos.ne']
    obtain ⟨K, hKbind, hKsupp⟩ :=
      pmf_rejection_coupling hOP hFO hwO hWO (weightedD2PMF P w C hw hpos) hγ0 hγ1 hdom
    have hℓ : (4 : ℝ) * M ≤ (N : ℝ) * γ := by
      have hγ_eq : γ = ε ^ 2 / (4000 * k) := by
        dsimp [γ, α]; field_simp [hkpos.ne']; ring
      rw [hγ_eq, ← mul_div_assoc, le_div_iff₀ (by positivity)]
      have hN_mul : 16000 * (k : ℝ) * (M : ℝ) ≤ (N : ℝ) * ε ^ 2 :=
        (div_le_iff₀ (sq_pos_of_pos hε0)).mp hN_ge
      linarith
    let qO := weightedInitPMF O w hwO hWO
    let v : {p // p ∈ O} → E := fun p ↦ virtualShift C θ p.1
    have hnull := pmf_nullMix_good_subtuple qO v hγ0.le hγ1 hM5 hℓ
    have hpi_eq :
        (pi (fun _ : Fin N ↦ weightedD2PMF P w C hw hpos)).bind (fun S ↦ pi fun t ↦ K (S t)) =
          pi (fun _ : Fin N ↦ nullMixPMF qO γ hγ0.le hγ1) := by
      rw [← pi_bind]
      simp_rw [hKbind]
      rfl
    have hshift := virtualShift_centroid_dist_sq_le hwO hWO C hα0 (by linarith : α ≤ 1 / 8)
    have hvar := virtualShift_variance_le hwO hWO C hα0 hα16
    let GoodS : Set (Fin N → {p // p ∈ P}) :=
      {S | ∃ σ : Fin M → Fin N ⊕ Fin (m' + 1),
        weightedCostOne O w (evalCandidate S C σ) ≤
          (1 + ε / 20) * weightedCostOne O w (weightedCentroid O w)}
    let Goodω : Set (Fin N → Option {p // p ∈ O}) :=
      {ω | ∃ (idx : Fin M ↪ Fin N) (U : Fin M → {p // p ∈ O}),
        (∀ j : Fin M, ω (idx j) = some (U j)) ∧
        ‖sampleMean (fun j ↦ v (U j)) - pmfMean qO v‖ ^ 2 ≤ 5 * pmfVariance qO v / M}
    have htransfer :
        ((pi (fun _ : Fin N ↦ nullMixPMF qO γ hγ0.le hγ1)).toOuterMeasure Goodω).toReal ≤
          ((pi (fun _ : Fin N ↦ weightedD2PMF P w C hw hpos)).toOuterMeasure GoodS).toReal := by
      rw [← hpi_eq, toOuterMeasure_toReal_eq_sum_ite, sum_bind_mul, toOuterMeasure_apply_toReal]
      refine Finset.sum_le_sum fun S _ ↦ ?_
      by_cases hS : S ∈ GoodS
      · simp only [hS, ↓reduceIte]
        have hle1 : (∑ ω : Fin N → Option {p // p ∈ O},
            (pi (fun t ↦ K (S t)) ω).toReal * if ω ∈ Goodω then (1 : ℝ) else 0) ≤ 1 := by
          rw [← toOuterMeasure_toReal_eq_sum_ite]
          exact toOuterMeasure_toReal_le_one _ _
        calc
          (pi (fun _ : Fin N ↦ weightedD2PMF P w C hw hpos) S).toReal *
              ∑ ω : Fin N → Option {p // p ∈ O},
                (pi (fun t ↦ K (S t)) ω).toReal * (if ω ∈ Goodω then (1 : ℝ) else 0)
              ≤ (pi (fun _ : Fin N ↦ weightedD2PMF P w C hw hpos) S).toReal * 1 :=
                mul_le_mul_of_nonneg_left hle1 ENNReal.toReal_nonneg
          _ = (pi (fun _ : Fin N ↦ weightedD2PMF P w C hw hpos) S).toReal := mul_one _
      · simp only [hS, ↓reduceIte]
        have hzero : ∀ ω : Fin N → Option {p // p ∈ O},
            (pi (fun t ↦ K (S t)) ω).toReal * (if ω ∈ Goodω then (1 : ℝ) else 0) = 0 := by
          intro ω
          by_cases hω : ω ∈ Goodω
          · by_cases hsupp : ω ∈ (pi fun t ↦ K (S t)).support
            · exfalso
              apply hS
              obtain ⟨idx, U, hUeq, hUbound⟩ := hω
              have hchoose : ∀ j : Fin M,
                  ∃ s : Fin N ⊕ Fin (m' + 1),
                    (match s with | Sum.inl t => (S t : E) | Sum.inr i => C i) = v (U j) := by
                intro j
                have hmem : ω (idx j) ∈ (K (S (idx j))).support :=
                  (mem_support_pi_iff (fun t ↦ K (S t)) ω).mp hsupp (idx j)
                rw [hUeq j] at hmem
                rcases hKsupp (S (idx j)) (U j) hmem with ⟨hFmem, hEq⟩ | hnotF
                · refine ⟨Sum.inl (idx j), ?_⟩
                  have hθle : θ ≤ pointDistSq (U j).1 C := (Finset.mem_filter.mp hFmem).2
                  simp [v, virtualShift_of_le C hθle, hEq]
                · have hlt : pointDistSq (U j).1 C < θ := lt_of_not_ge fun hle ↦
                    hnotF (Finset.mem_filter.mpr ⟨(U j).2, hle⟩)
                  obtain ⟨ci, hci⟩ := nearestCenter_mem_range C (U j).1
                  refine ⟨Sum.inr ci, ?_⟩
                  simp [v, virtualShift_of_lt C hlt, hci]
              let σ : Fin M → Fin N ⊕ Fin (m' + 1) := fun j ↦ (hchoose j).choose
              refine ⟨σ, ?_⟩
              have heval : evalCandidate S C σ = sampleMean (fun j ↦ v (U j)) := by
                dsimp [evalCandidate]
                congr 1
                funext j
                have hspec := (hchoose j).choose_spec
                cases h : (hchoose j).choose <;> simpa [σ, h] using hspec
              rw [heval, weightedCostOne_eq_centroid_add _ hWO.ne']
              set r := weightedCostOne O w (weightedCentroid O w) / weightedWeight O w
              have hrnn : 0 ≤ r := div_nonneg (weightedCostOne_nonneg hwO _) hWO.le
              have hsplit : sampleMean (fun j ↦ v (U j)) - weightedCentroid O w =
                  (sampleMean (fun j ↦ v (U j)) - pmfMean qO v) +
                    (pmfMean qO v - weightedCentroid O w) := by abel
              have hpar := norm_add_sq_le_two_mul
                (sampleMean (fun j ↦ v (U j)) - pmfMean qO v)
                (pmfMean qO v - weightedCentroid O w)
              rw [← hsplit] at hpar
              have h5M : (15 : ℝ) / M ≤ 3 * ε / 200 := by
                rw [div_le_div_iff₀ hMpos (by norm_num)]
                have := (div_le_iff₀ hε0).mp hM_ge
                nlinarith
              have hterm1 : ‖sampleMean (fun j ↦ v (U j)) - pmfMean qO v‖ ^ 2 ≤
                  (3 * ε / 200) * r := by
                calc
                  ‖sampleMean (fun j ↦ v (U j)) - pmfMean qO v‖ ^ 2
                      ≤ 5 * pmfVariance qO v / M := hUbound
                  _ ≤ 5 * (3 * r) / M :=
                        div_le_div_of_nonneg_right
                          (mul_le_mul_of_nonneg_left hvar (by norm_num)) hMpos.le
                  _ = (15 / M) * r := by ring
                  _ ≤ (3 * ε / 200) * r := mul_le_mul_of_nonneg_right h5M hrnn
              have hdist_le :
                  ‖sampleMean (fun j ↦ v (U j)) - weightedCentroid O w‖ ^ 2 ≤ (ε / 20) * r := by
                have hshift' : ‖pmfMean qO v - weightedCentroid O w‖ ^ 2 ≤ (ε / 250) * r := by
                  have : 8 * α * r = (ε / 250) * r := by dsimp [α]; ring
                  exact this ▸ hshift
                nlinarith
              have hmul :
                  weightedWeight O w *
                      ‖sampleMean (fun j ↦ v (U j)) - weightedCentroid O w‖ ^ 2 ≤
                    (ε / 20) * weightedCostOne O w (weightedCentroid O w) := by
                calc
                  weightedWeight O w *
                      ‖sampleMean (fun j ↦ v (U j)) - weightedCentroid O w‖ ^ 2
                      ≤ weightedWeight O w * ((ε / 20) * r) :=
                        mul_le_mul_of_nonneg_left hdist_le hWO.le
                  _ = (ε / 20) * (weightedWeight O w * r) := by ring
                  _ = (ε / 20) * weightedCostOne O w (weightedCentroid O w) := by
                        rw [mul_div_cancel₀ _ hWO.ne']
              linarith
            · rw [(PMF.apply_eq_zero_iff _ _).mpr hsupp, ENNReal.toReal_zero, zero_mul]
          · simp [hω]
        simp only [hzero, Finset.sum_const_zero, mul_zero, le_rfl]
    exact hnull.trans htransfer

end InnerProductStepProgress

end SingleStepProgress

end Papers.arxiv_2508_06460
