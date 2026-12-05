module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Le Ngoc Kien, Nguyen Van Tuyen, Tran Van
   Nghi, "Directional Subdifferentials at Infinity and Its Applications", arXiv:2510.09179,
   https://arxiv.org/abs/2510.09179. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.InfinitySubdiff
public import Papers.arxiv_2510_09179.Section4
public import Papers.arxiv_2510_09179.Errata

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Section 4.1 (Continued): Ray Minimizers, Coercivity, and Weak Sharp Minima at Infinity

Continuation of Section 4.1 of *Directional Subdifferentials at Infinity and Its Applications*
(`arXiv:2510.09179v1`, lines 898–987) on `EuclideanSpace ℝ (Fin n)` under standard Lean axioms:

1. **Existence of minimizers along an asymptotic ray (Corollaries 4.4 and 4.5, `\label{Cor-n-1}`)**:
   `raySet`, `exists_isMinOn_inter_raySet`, and `exists_isMinOn_raySet_of_convex`, together with
   `example_after_cor_n_1`.
2. **Coercivity, solution compactness, and weak sharp minimum at infinity (Theorem 4.6,
   `\label{Theorem3.3}`)**: `theorem_3_3`, together with `example_after_theorem_3_3`.
-/

public section

open Filter Set VariationalAnalysis
open scoped Topology NNReal Pointwise InnerProductSpace

namespace Papers.arxiv_2510_09179

/-! ### Private Helpers -/

private lemma lowerSemicontinuous_add_ereal {H : Type*} [TopologicalSpace H]
    {f₁ f₂ : H → EReal} (hf₁ : LowerSemicontinuous f₁) (hf₂ : LowerSemicontinuous f₂)
    (hbot₁ : ∀ x, f₁ x ≠ ⊥) (hbot₂ : ∀ x, f₂ x ≠ ⊥) : LowerSemicontinuous (f₁ + f₂) := by
  intro x y hy; change y < f₁ x + f₂ x at hy
  cases y with
  | bot => exact Filter.Eventually.of_forall fun z ↦
      bot_lt_iff_ne_bot.2 (EReal.add_ne_bot_iff.2 ⟨hbot₁ z, hbot₂ z⟩)
  | top => exact absurd hy not_top_lt
  | coe r =>
    by_cases h1 : f₁ x = ⊤
    · obtain ⟨b, hb⟩ := EReal.exists_between_coe_real (bot_lt_iff_ne_bot.2 (hbot₂ x))
      have h1' : ((r - b : ℝ) : EReal) < f₁ x := by rw [h1]; exact EReal.coe_lt_top _
      filter_upwards [hf₁ x _ h1', hf₂ x (b : EReal) hb.2] with z hz1 hz2
      have hsum : ((r : ℝ) : EReal) = ((r - b : ℝ) : EReal) + (b : EReal) := by
        rw [← EReal.coe_add]; congr 1; ring
      change ((r : ℝ) : EReal) < f₁ z + f₂ z; rw [hsum]; exact EReal.add_lt_add hz1 hz2
    · by_cases h2 : f₂ x = ⊤
      · obtain ⟨a, ha⟩ := EReal.exists_between_coe_real (bot_lt_iff_ne_bot.2 (hbot₁ x))
        have h2' : ((r - a : ℝ) : EReal) < f₂ x := by rw [h2]; exact EReal.coe_lt_top _
        filter_upwards [hf₁ x (a : EReal) ha.2, hf₂ x _ h2'] with z hz1 hz2
        have hsum : ((r : ℝ) : EReal) = (a : EReal) + ((r - a : ℝ) : EReal) := by
          rw [← EReal.coe_add]; congr 1; ring
        change ((r : ℝ) : EReal) < f₁ z + f₂ z; rw [hsum]; exact EReal.add_lt_add hz1 hz2
      · have h1_eq : f₁ x = ((f₁ x).toReal : EReal) := (EReal.coe_toReal h1 (hbot₁ x)).symm
        have h2_eq : f₂ x = ((f₂ x).toReal : EReal) := (EReal.coe_toReal h2 (hbot₂ x)).symm
        have hr_lt : r < (f₁ x).toReal + (f₂ x).toReal := by
          rw [h1_eq, h2_eq, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hy; exact hy
        let ε : ℝ := ((f₁ x).toReal + (f₂ x).toReal - r) / 2
        have hε : 0 < ε := by positivity
        filter_upwards [hf₁ x (((f₁ x).toReal - ε : ℝ) : EReal)
            ((EReal.coe_lt_coe_iff.2 (by linarith)).trans_eq h1_eq.symm),
          hf₂ x (((f₂ x).toReal - ε : ℝ) : EReal)
            ((EReal.coe_lt_coe_iff.2 (by linarith)).trans_eq h2_eq.symm)] with z hz1 hz2
        have hsum : ((r : ℝ) : EReal) =
            (((f₁ x).toReal - ε : ℝ) : EReal) + (((f₂ x).toReal - ε : ℝ) : EReal) := by
          rw [← EReal.coe_add]; congr 1; dsimp [ε]; ring
        change ((r : ℝ) : EReal) < f₁ z + f₂ z; rw [hsum]; exact EReal.add_lt_add hz1 hz2

private lemma isClosed_sublevel_of_lsc {H : Type*} [TopologicalSpace H]
    {f : H → EReal} (hf : LowerSemicontinuous f) (c : EReal) : IsClosed {x : H | f x ≤ c} := by
  have heq : {x : H | f x ≤ c} = {x : H | c < f x}ᶜ := by ext x; simp
  rw [heq]; exact (hf.isOpen_preimage c).isClosed_compl

private lemma tendsto_toReal_of_tendsto_coe {a : ℕ → EReal} {r : ℝ}
    (ha : Tendsto a atTop (𝓝 (r : EReal))) :
    (∀ᶠ k in atTop, a k ≠ ⊥ ∧ a k ≠ ⊤) ∧ Tendsto (fun k ↦ (a k).toReal) atTop (𝓝 r) := by
  have hfin : ∀ᶠ k in atTop, a k ≠ ⊥ ∧ a k ≠ ⊤ := by
    filter_upwards [ha.eventually (Ioi_mem_nhds (EReal.coe_lt_coe_iff.2 (by linarith : r - 1 < r))),
      ha.eventually (Iio_mem_nhds (EReal.coe_lt_coe_iff.2 (by linarith : r < r + 1)))] with k h1 h2
    exact ⟨fun hb ↦ not_le_of_gt h1 (hb ▸ bot_le), fun ht ↦ not_le_of_gt h2 (ht ▸ le_top)⟩
  refine ⟨hfin, Metric.tendsto_nhds.2 fun ε hε ↦ ?_⟩
  filter_upwards [hfin, ha.eventually (Ioi_mem_nhds (EReal.coe_lt_coe_iff.2 (sub_lt_self r hε))),
    ha.eventually (Iio_mem_nhds (EReal.coe_lt_coe_iff.2 (lt_add_of_pos_right r hε)))] with
    k ⟨hb, ht⟩ hk1 hk2
  have hak : a k = ((a k).toReal : EReal) := (EReal.coe_toReal ht hb).symm
  rw [hak, EReal.coe_lt_coe_iff] at hk1 hk2
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

private lemma exists_innerLimitingSubdiff_norm_le_of_ekeland {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EReal} (hf : LowerSemicontinuous f) (hbot : ∀ x, f x ≠ ⊥)
    (hbdd : ∃ m : ℝ, ∀ x, (m : EReal) ≤ f x) {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 < lam)
    {u : EuclideanSpace ℝ (Fin n)} (hu : f u ≤ sInf (Set.range f) + (ε : EReal))
    (hu_top : f u ≠ ⊤) :
    ∃ (z ξ : EuclideanSpace ℝ (Fin n)),
      f z ≤ f u ∧ ‖z - u‖ ≤ lam ∧ ξ ∈ innerLimitingSubdiff f z ∧ ‖ξ‖ ≤ ε / lam := by
  obtain ⟨z, hfz_le, hzu, hmin⟩ := exists_ekeland_ereal hf hbot hbdd hε hlam hu
  let c : ℝ := ε / lam; have hc_pos : 0 < c := div_pos hε hlam
  let ψ : EuclideanSpace ℝ (Fin n) → EReal := fun x ↦ ((c * ‖x - z‖ : ℝ) : EReal)
  have hψ_cont : Continuous ψ := continuous_coe_real_ereal.comp
    (continuous_const.mul (continuous_id.sub continuous_const).norm)
  have hψ_bot : ∀ x, ψ x ≠ ⊥ := fun _ ↦ EReal.coe_ne_bot _
  have hψz : ψ z = 0 := by simp [ψ]
  have h0_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈ innerLimitingSubdiff (f + ψ) z :=
    zero_mem_innerLimitingSubdiff_of_isLocalMin (EReal.add_ne_bot_iff.2 ⟨hbot z, hψ_bot z⟩)
      (by change f z + ψ z ≠ ⊤; rw [hψz, add_zero]; exact ne_top_of_le_ne_top hu_top hfz_le)
      (Filter.Eventually.of_forall fun x ↦ by
        change f z + ψ z ≤ f x + ψ x; rw [hψz, add_zero]; exact hmin x)
  have hψ_lip : IsLocallyLipschitzAt (fun x ↦ c * ‖x - z‖) z :=
    ⟨c, hc_pos.le, Set.univ, Filter.univ_mem, fun a _ b _ ↦ by
      rw [← mul_sub, abs_mul, abs_of_pos hc_pos]
      gcongr; simpa [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (a - z) (b - z)⟩
  have hψ_hor : innerHorizonSubdiff ψ z = {0} := by
    ext v; rw [mem_innerHorizonSubdiff_iff,
      horizonSubdiff_coe_eq_singleton_zero_of_isLocallyLipschitzAt hψ_lip,
      mem_singleton_iff, mem_singleton_iff]
    exact ⟨fun h ↦ by simpa [innerSL_apply_apply] using DFunLike.congr_fun h v, fun h ↦ by simp [h]⟩
  have hqual_z : innerHorizonSubdiff f z ∩ (-innerHorizonSubdiff ψ z) ⊆ {0} := fun v hv ↦ by
    have hv2 : -v ∈ innerHorizonSubdiff ψ z := hv.2
    rw [hψ_hor, mem_singleton_iff, neg_eq_zero] at hv2; exact mem_singleton_iff.2 hv2
  obtain ⟨ξ, hξ, η, hη, hξ_eq⟩ := innerLimitingSubdiff_add_subset_of_lowerSemicontinuous
    hf (hbot z) (ne_top_of_le_ne_top hu_top hfz_le) hψ_cont.lowerSemicontinuous
    (hψ_bot z) (EReal.coe_ne_top _) hqual_z h0_mem
  have hψ_sub : innerLimitingSubdiff ψ z =
      c • Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    have heq : ψ = fun x ↦ (c : EReal) * (‖x - z‖ : EReal) := by ext x; simp [ψ, EReal.coe_mul]
    rw [heq, innerLimitingSubdiff_smul_of_pos hc_pos,
      innerLimitingSubdiff_norm_sub_self_eq_closedBall]
  rw [hψ_sub, Set.mem_smul_set] at hη
  obtain ⟨w, hw_ball, rfl⟩ := hη
  refine ⟨z, ξ, hfz_le, hzu, hξ, ?_⟩
  rw [eq_neg_of_add_eq_zero_left hξ_eq, norm_neg, norm_smul, Real.norm_of_nonneg hc_pos.le]
  exact mul_le_of_le_one_right hc_pos.le
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hw_ball)

private lemma zero_mem_innerDirInfHorizonSubdiff {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EReal} (hf : LowerSemicontinuous f) (hbot : ∀ x, f x ≠ ⊥)
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (hu_dom : u ∈ asymptoticCone ℝ {x | f x ≠ ⊤}) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ innerDirInfHorizonSubdiff f u := by
  have hinv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  rcases nonempty_innerDirInfLimitingSubdiff_union_innerDirInfHorizonSubdiff hf hbot hu hu_dom with
    ⟨ξ, hξ | ⟨hξ, _⟩⟩
  · rw [innerDirInfLimitingSubdiff_eq_limsup_limiting] at hξ
    obtain ⟨x, ξs, hξs, hx_dir, hlim⟩ := hξ
    rw [innerDirInfHorizonSubdiff_eq_limsup_smul_limiting hf hbot]
    exact ⟨x, ξs, fun k ↦ (1 : ℝ) / ((k : ℝ) + 1), fun _ ↦ by positivity,
      hinv, hξs, hx_dir, by simpa [zero_smul] using hinv.smul hlim⟩
  · simpa [zero_smul] using smul_mem_innerDirInfHorizonSubdiff (le_refl (0 : ℝ)) hξ

private lemma sInf_add_charIndicator_eq {H : Type*} (f : H → EReal)
    (hbot : ∀ x, f x ≠ ⊥) (Ω : Set H) :
    sInf (Set.range (f + charIndicator Ω)) = sInf (f '' Ω) := by
  refine le_antisymm ?_ ?_
  · refine le_sInf ?_; rintro _ ⟨x, hxΩ, rfl⟩
    refine sInf_le ⟨x, ?_⟩; change f x + charIndicator Ω x = f x
    rw [charIndicator_of_mem hxΩ, add_zero]
  · refine le_sInf ?_; rintro _ ⟨x, rfl⟩; change sInf (f '' Ω) ≤ f x + charIndicator Ω x
    by_cases hxΩ : x ∈ Ω
    · rw [charIndicator_of_mem hxΩ, add_zero]; exact sInf_le ⟨x, hxΩ, rfl⟩
    · rw [charIndicator_of_notMem hxΩ, EReal.add_top_of_ne_bot (hbot x)]; exact le_top

private lemma exists_dirTendstoAtInf_subseq_eucl {n : ℕ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} (hx_inf : Tendsto (fun k ↦ ‖x k‖) atTop atTop) :
    ∃ (u : EuclideanSpace ℝ (Fin n)) (φ : ℕ → ℕ),
      StrictMono φ ∧ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ∧
      dirTendstoAtInf (fun k ↦ x (φ k)) u := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hx_inf.eventually (eventually_gt_atTop (0 : ℝ)))
  let y : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ ‖x (k + N)‖⁻¹ • x (k + N)
  have hy_sph : ∀ k, y k ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := fun k ↦ by
    have hpos : 0 < ‖x (k + N)‖ := hN (k + N) (Nat.le_add_left N k)
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpos.le),
      inv_mul_cancel₀ hpos.ne']
  obtain ⟨u, hu_sph, θ, hθ, hu_lim⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).tendsto_subseq hy_sph
  let φ : ℕ → ℕ := fun k ↦ θ k + N
  have hφ : StrictMono φ := fun a b hab ↦ Nat.add_lt_add_right (hθ hab) N
  exact ⟨u, φ, hφ, hu_sph, hx_inf.comp hφ.tendsto_atTop, hu_lim⟩

private lemma tendsto_nat_add_one_r : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
  tendsto_atTop_mono (fun k ↦ by linarith) tendsto_natCast_atTop_atTop

private lemma norm_le_abs_sum_r2 (x : R2) : ‖x‖ ≤ |x 0| + |x 1| := by
  have hxeq : x = (x 0) • dirE1 + (x 1) • dirE2 := by ext i; fin_cases i <;> simp
  calc ‖x‖ = ‖(x 0) • dirE1 + (x 1) • dirE2‖ := congrArg norm hxeq
    _ ≤ ‖(x 0) • dirE1‖ + ‖(x 1) • dirE2‖ := norm_add_le _ _
    _ = |x 0| + |x 1| := by simp [norm_smul, Real.norm_eq_abs]

private lemma innerFrechetSubdiff_r2_of_hasFDerivAt {f : R2 → ℝ} {g₀ g₁ : R2 → ℝ}
    (hf : ∀ x : R2, HasFDerivAt f
      (g₀ x • (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ) +
       g₁ x • (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ)) x) (x : R2) :
    innerFrechetSubdiff (fun z : R2 ↦ (f z : EReal)) x = {g₀ x • dirE1 + g₁ x • dirE2} := by
  have hfd : HasFDerivAt f (innerSL ℝ (g₀ x • dirE1 + g₁ x • dirE2)) x := by
    refine (hf x).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    rw [innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [mul_comm]
  ext ξ; rw [mem_innerFrechetSubdiff_iff, hfd.frechetSubdiff_coe_eq_singleton,
    mem_singleton_iff, mem_singleton_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have h0 := DFunLike.congr_fun h (ξ - (g₀ x • dirE1 + g₁ x • dirE2))
  rw [innerSL_apply_apply, innerSL_apply_apply] at h0
  have h1 := sub_eq_zero.mpr h0
  rw [← inner_sub_left, inner_self_eq_zero] at h1
  exact sub_eq_zero.mp h1

/-! ### Corollaries 4.4 and 4.5 (`\label{Cor-n-1}`) and Example after Corollary 4.5 -/

section Corollaries44And45

variable {n : ℕ}

/-- Half-line (ray) `xBar + pos {u}` starting at `xBar` in direction `u`. -/
def raySet (xBar u : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {z | ∃ t : ℝ, 0 ≤ t ∧ z = xBar + t • u}

private lemma isClosed_raySet {xBar u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) :
    IsClosed (raySet xBar u) := by
  refine isSeqClosed_iff_isClosed.1 fun a z ha hz ↦ ?_
  choose t ht0 hta using ha
  have ht_lim : Tendsto t atTop (𝓝 ⟪z - xBar, u⟫_ℝ) := by
    refine ((((continuous_id : Continuous (id : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n))).sub continuous_const).inner
      (continuous_const (y := u))).continuousAt.tendsto.comp hz).congr fun k ↦ ?_
    dsimp only [Function.comp_apply, Pi.sub_apply, id_eq]
    rw [hta k, add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu]; ring
  exact ⟨⟪z - xBar, u⟫_ℝ, ge_of_tendsto' ht_lim ht0, tendsto_nhds_unique hz
    (by simpa [← hta] using (tendsto_const_nhds (x := xBar)).add (ht_lim.smul_const u))⟩

private lemma dirTendstoAtInf_ray {xBar u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1)
    {t : ℕ → ℝ} (ht_pos : ∀ k, 0 < t k) (ht_inf : Tendsto t atTop atTop) :
    dirTendstoAtInf (fun k ↦ xBar + t k • u) u := by
  let x : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ xBar + t k • u
  have hx_ge : ∀ k, t k - ‖xBar‖ ≤ ‖x k‖ := fun k ↦ by
    have h1 : ‖t k • u‖ - ‖-xBar‖ ≤ ‖t k • u - (-xBar)‖ := norm_sub_norm_le _ _
    rw [norm_smul, Real.norm_of_nonneg (ht_pos k).le, hu, mul_one, norm_neg, sub_neg_eq_add,
      add_comm] at h1
    exact h1
  have hx_inf : Tendsto (fun k ↦ ‖x k‖) atTop atTop :=
    tendsto_atTop_mono hx_ge (ht_inf.atTop_add tendsto_const_nhds)
  have hinv_lim : Tendsto (fun k ↦ ‖x k‖⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hx_inf
  have hcoef : Tendsto (fun k ↦ ‖x k‖⁻¹ * t k) atTop (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hx_inf.eventually (eventually_gt_atTop (0 : ℝ)))
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (eventually_atTop.2 ⟨N, fun k hk ↦ ?_⟩) (by simpa using hinv_lim.const_mul ‖xBar‖)
    have hpos : 0 < ‖x k‖ := hN k hk
    have hdiff : |t k - ‖x k‖| ≤ ‖xBar‖ := by
      have h1 : ‖x k‖ ≤ t k + ‖xBar‖ := by
        calc ‖x k‖ ≤ ‖xBar‖ + ‖t k • u‖ := norm_add_le _ _
          _ = t k + ‖xBar‖ := by
            rw [norm_smul, Real.norm_of_nonneg (ht_pos k).le, hu, mul_one]; ring
      rw [abs_le]; exact ⟨by linarith, by linarith [hx_ge k]⟩
    have heq : ‖x k‖⁻¹ * t k - 1 = ‖x k‖⁻¹ * (t k - ‖x k‖) := by
      rw [mul_sub, inv_mul_cancel₀ hpos.ne']
    calc ‖‖x k‖⁻¹ * t k - 1‖ = |‖x k‖⁻¹ * (t k - ‖x k‖)| := by rw [heq, Real.norm_eq_abs]
      _ = ‖x k‖⁻¹ * |t k - ‖x k‖| := by rw [abs_mul, abs_of_pos (inv_pos.2 hpos)]
      _ ≤ ‖xBar‖ * ‖x k‖⁻¹ := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right hdiff (inv_nonneg.2 hpos.le)
  refine ⟨hx_inf, ?_⟩
  have hdecomp : (fun k ↦ ‖x k‖⁻¹ • x k) =
      fun k ↦ ‖x k‖⁻¹ • xBar + (‖x k‖⁻¹ * t k) • u :=
    funext fun k ↦ by dsimp [x]; rw [smul_add, mul_smul]
  rw [hdecomp]
  simpa using (hinv_lim.smul_const xBar).add (hcoef.smul_const u)

private lemma innerDirInfNormalCone_raySet_subset_orthogonal
    {xBar u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) :
    innerDirInfNormalCone (raySet xBar u) u ⊆
      ((Submodule.span ℝ {u})ᗮ : Set (EuclideanSpace ℝ (Fin n))) := by
  rintro ξ ⟨z, d, hd, hz_dir, hd_lim⟩
  choose t ht0 htz using fun k ↦ (hd k).1
  have ht_inf : Tendsto t atTop atTop := by
    refine tendsto_atTop.2 fun M ↦ ?_
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hz_dir.1.eventually (eventually_gt_atTop (M + ‖xBar‖)))
    refine eventually_atTop.2 ⟨N, fun k hk ↦ ?_⟩
    have h1 : ‖z k‖ ≤ ‖xBar‖ + t k := by
      calc ‖z k‖ = ‖xBar + t k • u‖ := congrArg norm (htz k)
        _ ≤ ‖xBar‖ + ‖t k • u‖ := norm_add_le _ _
        _ = ‖xBar‖ + t k := by rw [norm_smul, Real.norm_of_nonneg (ht0 k), hu, mul_one]
    linarith [hN k hk]
  have horth_ev : ∀ᶠ k in atTop, ⟪d k, u⟫_ℝ = 0 := by
    filter_upwards [ht_inf.eventually (eventually_gt_atTop (0 : ℝ))] with k htk
    have hdk := (mem_innerFrechetNormalCone_iff_exists_pos.1 (hd k)).2
    have hpm : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ ε > (0 : ℝ), σ * ⟪d k, u⟫_ℝ ≤ ε := fun σ hσ ε hε ↦ by
      obtain ⟨δ, hδ, hball⟩ := hdk ε hε
      let s : ℝ := min (t k / 2) (δ / 2)
      have hs : 0 < s := lt_min (half_pos htk) (half_pos hδ)
      have habs : |σ * s| = s := by rcases hσ with rfl | rfl <;> simp [abs_of_pos hs]
      have hmem : z k + (σ * s) • u ∈ raySet xBar u := by
        refine ⟨t k + σ * s, ?_, by rw [htz k, add_assoc, add_smul]⟩
        have hs_le : s ≤ t k / 2 := min_le_left _ _; rcases hσ with rfl | rfl <;> linarith
      have hlt : ‖(z k + (σ * s) • u) - z k‖ < δ := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, habs, hu, mul_one]
        exact (min_le_right _ _).trans_lt (half_lt_self hδ)
      have hineq := hball (z k + (σ * s) • u) hmem hlt
      rw [add_sub_cancel_left, real_inner_smul_right, norm_smul, Real.norm_eq_abs, habs, hu,
        mul_one, mul_assoc] at hineq
      exact (mul_le_mul_iff_right₀ hs).1 (by linarith)
    exact le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ by simpa using hpm 1 (Or.inl rfl) ε hε)
      (le_of_forall_pos_le_add fun ε hε ↦ by linarith [hpm (-1) (Or.inr rfl) ε hε])
  rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left]
  exact tendsto_nhds_unique
    (((continuous_id.inner (continuous_const (y := u))).continuousAt.tendsto).comp hd_lim)
    (tendsto_const_nhds.congr' (horth_ev.mono fun _ h ↦ h.symm))

private lemma raySet_subset_of_convex_of_isClosed {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_cl : IsClosed Ω) (hΩ_conv : Convex ℝ Ω) {xBar u : EuclideanSpace ℝ (Fin n)}
    (hxBar : xBar ∈ Ω) (hu : u ∈ asymptoticCone ℝ Ω) : raySet xBar u ⊆ Ω := by
  rintro _ ⟨t, ht0, rfl⟩
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simpa using hxBar
  · obtain ⟨s, y, hs_inf, hs_pos, hyΩ, hlim⟩ := mem_asymptoticCone_iff_exists_seq.1 hu
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hs_inf.eventually (eventually_gt_atTop t))
    have hdiv_lim : Tendsto (fun k ↦ t / s (k + N)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_inv_atTop_zero.comp (hs_inf.comp (tendsto_add_atTop_nat N))).const_mul t
    have hcomb_lim : Tendsto
        (fun k ↦ (1 - t / s (k + N)) • xBar + (t / s (k + N)) • y (k + N))
        atTop (𝓝 (xBar + t • u)) := by
      have h1 : Tendsto (fun k ↦ (1 - t / s (k + N)) • xBar) atTop (𝓝 xBar) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hdiv_lim).smul_const xBar
      have h2 : Tendsto (fun k ↦ (t / s (k + N)) • y (k + N)) atTop (𝓝 (t • u)) := by
        have heq : (fun k ↦ (t / s (k + N)) • y (k + N)) =
            fun k ↦ t • ((s (k + N))⁻¹ • y (k + N)) :=
          funext fun k ↦ by rw [div_eq_mul_inv, mul_smul]
        rw [heq]; exact (hlim.comp (tendsto_add_atTop_nat N)).const_smul t
      exact h1.add h2
    refine hΩ_cl.mem_of_tendsto hcomb_lim (Eventually.of_forall fun k ↦ ?_)
    have hsk : t < s (k + N) := hN (k + N) (Nat.le_add_left N k)
    exact hΩ_conv hxBar (hyΩ (k + N)) (sub_nonneg.2 ((div_le_one (hs_pos _)).2 hsk.le))
      (div_nonneg ht_pos.le (hs_pos _).le) (sub_add_cancel _ _)

private lemma exists_isMinOn_ray_subset_of_dirInf_conditions
    {f : EuclideanSpace ℝ (Fin n) → EReal} (hf : LowerSemicontinuous f) (hbot : ∀ x, f x ≠ ⊥)
    {C K : Set (EuclideanSpace ℝ (Fin n))} (hC : IsClosed C)
    (hbdd : ∃ m : ℝ, ∀ x ∈ C, (m : EReal) ≤ f x)
    {u xBar : EuclideanSpace ℝ (Fin n)} (hu : u ∈ Metric.sphere 0 1)
    (hxBarC : xBar ∈ C) (hxBar_top : f xBar ≠ ⊤) (hC_sub : C ⊆ raySet xBar u)
    (hcone_sub : innerDirInfNormalCone C u ⊆ K)
    (hqual : innerDirInfHorizonSubdiff f u ∩ (-K) = {0})
    (hreg : (0 : EuclideanSpace ℝ (Fin n)) ∉ innerDirInfLimitingSubdiff f u + K) :
    ∃ x ∈ C, IsMinOn f C x := by
  have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu
  by_contra hno_min; obtain ⟨m, hm⟩ := hbdd
  have hinf_bot : sInf (f '' C) ≠ ⊥ := fun hb ↦
    not_le.2 (EReal.bot_lt_coe m) (hb ▸ le_sInf (by rintro _ ⟨x, hx, rfl⟩; exact hm x hx))
  have hinf_top : sInf (f '' C) ≠ ⊤ := fun ht ↦
    hxBar_top (top_le_iff.1 (ht ▸ sInf_le ⟨xBar, hxBarC, rfl⟩))
  let fStar : ℝ := (sInf (f '' C)).toReal
  have hfStar_eq : sInf (f '' C) = (fStar : EReal) := (EReal.coe_toReal hinf_top hinf_bot).symm
  have hex_min_seq : ∀ k : ℕ, ∃ y ∈ C, f y < ((fStar + (1 : ℝ) / ((k : ℝ) + 1) : ℝ) : EReal) :=
    fun k ↦ by
      have hpos : (0 : ℝ) < (1 : ℝ) / ((k : ℝ) + 1) := by positivity
      have hlt : sInf (f '' C) < ((fStar + (1 : ℝ) / ((k : ℝ) + 1) : ℝ) : EReal) := by
        rw [hfStar_eq, EReal.coe_lt_coe_iff]; linarith
      obtain ⟨_, ⟨y, hyC, rfl⟩, hy_lt⟩ := sInf_lt_iff.1 hlt; exact ⟨y, hyC, hy_lt⟩
  choose y hyC hy_lt using hex_min_seq; choose t ht0 hty using fun k ↦ hC_sub (hyC k)
  have ht_unb : ¬ ∃ M : ℝ, ∀ k, t k ≤ M := by
    rintro ⟨M, hM⟩
    let B : Set (EuclideanSpace ℝ (Fin n)) := C ∩ Metric.closedBall xBar (max M 0)
    have hB_cpt : IsCompact B := (isCompact_closedBall xBar (max M 0)).of_isClosed_subset
      (hC.inter Metric.isClosed_closedBall) inter_subset_right
    have hyB : ∀ k, y k ∈ B := fun k ↦ ⟨hyC k, by
      rw [Metric.mem_closedBall, dist_eq_norm, hty k, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (ht0 k), hu_norm, mul_one]; exact (hM k).trans (le_max_left M 0)⟩
    obtain ⟨xStar, hxStar_B, φ, hφ_sub, hx_lim⟩ := hB_cpt.tendsto_subseq hyB
    have hle_coe : ∀ r : ℝ, fStar < r → f xStar ≤ (r : EReal) := fun r hr ↦ by
      by_contra hnot; push Not at hnot
      let r' : ℝ := (fStar + r) / 2
      have hr'_lt : r' < r := by dsimp [r']; linarith
      have hfStar_lt : fStar < r' := by dsimp [r']; linarith
      have hev : ∀ᶠ x' in 𝓝 xStar, (r' : EReal) < f x' :=
        hf xStar (r' : EReal) (lt_trans (EReal.coe_lt_coe_iff.mpr hr'_lt) hnot)
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hx_lim.eventually hev)
      obtain ⟨N₂, hN₂⟩ := eventually_atTop.1
        (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (Iio_mem_nhds (sub_pos.mpr hfStar_lt)))
      let k : ℕ := max N₁ N₂
      have hk_le : (1 : ℝ) / ((Nat.cast (φ k) : ℝ) + 1) ≤ (1 : ℝ) / ((k : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity)
          (by have : (k : ℝ) ≤ Nat.cast (φ k) := Nat.cast_le.2 (hφ_sub.id_le k); linarith)
      have h3 : (r' : EReal) < ((fStar + (1 : ℝ) / ((Nat.cast (φ k) : ℝ) + 1) : ℝ) : EReal) :=
        lt_trans (hN₁ k (le_max_left _ _)) (hy_lt (φ k))
      rw [EReal.coe_lt_coe_iff] at h3; linarith [hN₂ k (le_max_right _ _)]
    have hliminf : f xStar ≤ (fStar : EReal) := by
      refine le_of_forall_gt fun (a : EReal) ha ↦ ?_
      cases a with
      | bot => exact absurd ha not_lt_bot
      | top => exact (hle_coe (fStar + 1) (by linarith)).trans_lt (EReal.coe_lt_top _)
      | coe r =>
        have hr : fStar < r := EReal.coe_lt_coe_iff.1 ha
        exact (hle_coe ((fStar + r) / 2) (by linarith)).trans_lt
          (EReal.coe_lt_coe_iff.mpr (by linarith))
    exact hno_min ⟨xStar, hxStar_B.1, fun z hzC ↦ hliminf.trans (hfStar_eq ▸ sInf_le ⟨z, hzC, rfl⟩)⟩
  have htail : ∀ (N : ℕ) (B : ℝ), ∃ k ≥ N, B < t k := fun N B ↦ by
    by_contra h; push Not at h
    let M : ℝ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.zero_lt_succ N)⟩ t
    refine ht_unb ⟨max B M, fun k ↦ ?_⟩
    by_cases hk : k < N + 1
    · exact le_max_of_le_right (Finset.le_sup' t (Finset.mem_range.2 hk))
    · exact le_max_of_le_left (h k (by omega))
  choose next hnext_ge hnext_gt using fun (k : ℕ) (prev : ℕ) ↦ htail (prev + 1) ((k : ℝ) + 1)
  let φ : ℕ → ℕ := Nat.rec (Classical.choose (htail 0 1)) fun k pk ↦ next (k + 1) pk
  have hφ : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hnext_ge (k + 1) (φ k))
  have ht_sub_gt : ∀ k : ℕ, (k : ℝ) + 1 < t (φ k) := fun k ↦ by
    cases k with
    | zero => simpa [φ] using (Classical.choose_spec (htail 0 1)).2
    | succ k => simpa [φ] using hnext_gt (k + 1) (φ k)
  have ht_sub_inf : Tendsto (fun k ↦ t (φ k)) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ (ht_sub_gt k).le) tendsto_nat_add_one_r
  have hy_sub_dir : dirTendstoAtInf (fun k ↦ y (φ k)) u := by
    have heq : (fun k ↦ y (φ k)) = fun k ↦ xBar + t (φ k) • u := funext fun k ↦ hty (φ k)
    rw [heq]
    exact dirTendstoAtInf_ray hu_norm (fun k ↦ lt_trans (by positivity) (ht_sub_gt k)) ht_sub_inf
  have hu_cone : u ∈ asymptoticCone ℝ C :=
    (mem_asymptoticCone_iff_exists_seq_of_norm_eq_one hu_norm).2
      ⟨fun k ↦ y (φ k), fun k ↦ hyC (φ k), hy_sub_dir.1, hy_sub_dir.2⟩
  have hy_sub_lim : Tendsto (fun k ↦ f (y (φ k))) atTop (𝓝 (sInf (f '' C))) := by
    rw [hfStar_eq]
    refine tendsto_order.2 ⟨fun a ha ↦ Eventually.of_forall fun k ↦
      ha.trans_le (hfStar_eq ▸ sInf_le ⟨y (φ k), hyC (φ k), rfl⟩), fun a ha ↦ ?_⟩
    cases a with
    | bot => exact absurd ha not_lt_bot
    | top => exact Eventually.of_forall fun k ↦
        lt_top_iff_ne_top.2 (ne_top_of_le_ne_top (EReal.coe_ne_top _) (hy_lt (φ k)).le)
    | coe r =>
      have hr : fStar < r := EReal.coe_lt_coe_iff.1 ha
      obtain ⟨N, hN⟩ := eventually_atTop.1
        (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (Iio_mem_nhds (sub_pos.2 hr)))
      filter_upwards [eventually_ge_atTop N] with k hk
      have hdiv_le : (1 : ℝ) / ((Nat.cast (φ k) : ℝ) + 1) ≤ (1 : ℝ) / ((k : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity)
          (by have h1 : (k : ℝ) ≤ Nat.cast (φ k) := Nat.cast_le.2 (hφ.id_le k); linarith)
      have hlt_r : ((fStar + (1 : ℝ) / ((Nat.cast (φ k) : ℝ) + 1) : ℝ) : EReal) < (r : EReal) := by
        rw [EReal.coe_lt_coe_iff]; linarith [hN k hk]
      exact (hy_lt (φ k)).trans hlt_r
  have hqual_C : innerDirInfHorizonSubdiff f u ∩ (-innerDirInfNormalCone C u) = {0} := by
    refine Subset.antisymm
      (fun ξ hξ ↦ hqual.subset ⟨hξ.1, hcone_sub hξ.2⟩) (singleton_subset_iff.2 ⟨?_, ?_⟩)
    · exact zero_mem_innerDirInfHorizonSubdiff hf hbot hu_norm
        ((mem_asymptoticCone_iff_exists_seq_of_norm_eq_one hu_norm).2
          ⟨fun k ↦ y (φ k), fun k ↦ ne_top_of_lt (hy_lt (φ k)), hy_sub_dir.1, hy_sub_dir.2⟩)
    · rw [Set.mem_neg, neg_zero]
      exact zero_mem_innerDirInfNormalCone_of_mem_asymptoticCone hu_norm hu_cone
  obtain ⟨v, hv, w, hw, hvw⟩ := necessary_opt_at_inf hf hbot hC ⟨hu_cone, hu⟩ hqual_C
    hinf_bot hinf_top (fun k ↦ hyC (φ k)) hy_sub_dir hy_sub_lim
  exact hreg ⟨v, hv, w, hcone_sub hw, hvw⟩

/-- **Corollary 4.4 (lines 907–917)**: sufficient condition for the existence of a global minimizer
of `f` along the feasible ray `Ω_u := Ω ∩ (xBar + pos {u})` in direction `u ∈ Ω^∞ ∩ 𝕊`. -/
theorem exists_isMinOn_inter_raySet {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hf : LowerSemicontinuous f) (hbot : ∀ x, f x ≠ ⊥)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsClosed Ω)
    (hbdd : ∃ m : ℝ, ∀ x ∈ Ω, (m : EReal) ≤ f x)
    {u xBar : EuclideanSpace ℝ (Fin n)} (hu : u ∈ asymptoticCone ℝ Ω ∩ Metric.sphere 0 1)
    (hxBarΩ : xBar ∈ Ω) (hxBar_top : f xBar ≠ ⊤)
    (hnorm_orth : innerDirInfNormalCone Ω u ∩ (Submodule.span ℝ {u})ᗮ = {0})
    (hqual : innerDirInfHorizonSubdiff f u ∩
      (-innerDirInfNormalCone Ω u + (Submodule.span ℝ {u})ᗮ) = {0})
    (hreg : (0 : EuclideanSpace ℝ (Fin n)) ∉
      innerDirInfLimitingSubdiff f u + innerDirInfNormalCone Ω u + (Submodule.span ℝ {u})ᗮ) :
    ∃ x ∈ Ω ∩ raySet xBar u, IsMinOn f (Ω ∩ raySet xBar u) x := by
  have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu.2
  let W : Set (EuclideanSpace ℝ (Fin n)) := (Submodule.span ℝ {u})ᗮ
  have hW_neg : ∀ w ∈ W, -w ∈ W := fun _ hw ↦ (Submodule.span ℝ {u})ᗮ.neg_mem hw
  have hqual_inter :
      innerDirInfNormalCone Ω u ∩ (-innerDirInfNormalCone (raySet xBar u) u) ⊆ {0} :=
    fun w ⟨hw1, hw2⟩ ↦ hnorm_orth.subset
      ⟨hw1, neg_neg w ▸ hW_neg (-w) (innerDirInfNormalCone_raySet_subset_orthogonal hu_norm hw2)⟩
  have hcone_sub :
      innerDirInfNormalCone (Ω ∩ raySet xBar u) u ⊆ innerDirInfNormalCone Ω u + W :=
    (innerDirInfNormalCone_inter_subset hΩ (isClosed_raySet hu_norm) hu_norm hqual_inter).trans
      (add_subset_add_left (innerDirInfNormalCone_raySet_subset_orthogonal hu_norm))
  have hqual' : innerDirInfHorizonSubdiff f u ∩ (-(innerDirInfNormalCone Ω u + W)) = {0} := by
    refine Subset.antisymm (fun w ⟨hw1, hw2⟩ ↦ hqual.subset ⟨hw1, ?_⟩) ?_
    · obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_neg.1 hw2
      exact ⟨-a, by simpa using ha, -b, hW_neg b hb,
        by calc -a + -b = -(a + b) := (neg_add a b).symm
          _ = -(-w) := congrArg Neg.neg hab
          _ = w := neg_neg w⟩
    · intro w hw; rw [mem_singleton_iff.1 hw]
      refine ⟨(hqual.symm.subset (mem_singleton 0)).1, ?_⟩
      rw [Set.mem_neg, neg_zero]
      exact ⟨0, zero_mem_innerDirInfNormalCone_of_mem_asymptoticCone hu_norm hu.1,
        0, (Submodule.span ℝ {u})ᗮ.zero_mem, add_zero 0⟩
  obtain ⟨m, hm⟩ := hbdd
  exact exists_isMinOn_ray_subset_of_dirInf_conditions hf hbot
    (hΩ.inter (isClosed_raySet hu_norm)) ⟨m, fun x hx ↦ hm x hx.1⟩ hu.2
    ⟨hxBarΩ, ⟨0, le_rfl, by simp⟩⟩ hxBar_top inter_subset_right hcone_sub hqual'
    (by rwa [← add_assoc])

/-- **Corollary 4.5 (`\label{Cor-n-1}`, lines 928–933)**: when `Ω` is closed and convex,
`u ∈ Ω^∞ ∩ 𝕊`, `∂^∞ f(∞; u) ∩ u^⊥ = {0}`, and `∂ f(∞; u) ∩ u^⊥ = ∅`, `f` attains its minimum
along the ray `xBar + pos {u}` for every `xBar ∈ Ω ∩ dom f`. -/
theorem exists_isMinOn_raySet_of_convex {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hf : LowerSemicontinuous f) (hbot : ∀ x, f x ≠ ⊥)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsClosed Ω) (hΩ_conv : Convex ℝ Ω)
    (hbdd : ∃ m : ℝ, ∀ x ∈ Ω, (m : EReal) ≤ f x)
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ asymptoticCone ℝ Ω ∩ Metric.sphere 0 1)
    (hqual : innerDirInfHorizonSubdiff f u ∩ (Submodule.span ℝ {u})ᗮ = {0})
    (hreg : innerDirInfLimitingSubdiff f u ∩ (Submodule.span ℝ {u})ᗮ = ∅)
    {xBar : EuclideanSpace ℝ (Fin n)} (hxBarΩ : xBar ∈ Ω) (hxBar_top : f xBar ≠ ⊤) :
    ∃ x ∈ raySet xBar u, IsMinOn f (raySet xBar u) x := by
  have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu.2
  have hray_sub : raySet xBar u ⊆ Ω := raySet_subset_of_convex_of_isClosed hΩ hΩ_conv hxBarΩ hu.1
  let W : Set (EuclideanSpace ℝ (Fin n)) := (Submodule.span ℝ {u})ᗮ
  have hW_neg : ∀ w ∈ W, -w ∈ W := fun _ hw ↦ (Submodule.span ℝ {u})ᗮ.neg_mem hw
  have hqual' : innerDirInfHorizonSubdiff f u ∩ (-W) = {0} := by
    refine Subset.antisymm (fun w ⟨hw1, hw2⟩ ↦ hqual.subset ⟨hw1, neg_neg w ▸ hW_neg (-w) hw2⟩) ?_
    intro w hw; rw [mem_singleton_iff.1 hw]
    exact ⟨(hqual.symm.subset (mem_singleton 0)).1,
      by rw [Set.mem_neg, neg_zero]; exact (Submodule.span ℝ {u})ᗮ.zero_mem⟩
  have hreg' : (0 : EuclideanSpace ℝ (Fin n)) ∉ innerDirInfLimitingSubdiff f u + W := by
    rintro ⟨v, hv, w, hw, hvw⟩
    have hemp : v ∈ innerDirInfLimitingSubdiff f u ∩ W :=
      ⟨hv, (eq_neg_of_add_eq_zero_left hvw) ▸ hW_neg w hw⟩
    rw [hreg] at hemp; exact notMem_empty v hemp
  obtain ⟨m, hm⟩ := hbdd
  exact exists_isMinOn_ray_subset_of_dirInf_conditions hf hbot (isClosed_raySet hu_norm)
    ⟨m, fun x hx ↦ hm x (hray_sub hx)⟩ hu.2 ⟨0, le_rfl, by simp⟩ hxBar_top Subset.rfl
    (innerDirInfNormalCone_raySet_subset_orthogonal hu_norm) hqual' hreg'

/-- **Example after Corollary 4.5 (lines 938–940)**: for `f(x₁, x₂) = x₁² + e^{x₂}` on `Ω = ℝ²`
and `u ∈ {(1, 0), (-1, 0)}`, `∂ f(∞; u) = ∅` and `(0, 0)` is the unique global minimizer of `f`
along the ray `pos {u}`. (See `Errata.erratum_example_cor_n_1_counterexample` for the refutation
of the paper's erroneous calculation `∂^∞ f(∞; u) = ℝ × {0}`.) -/
theorem example_after_cor_n_1 :
    let f : R2 → ℝ := fun x ↦ (x 0) ^ 2 + Real.exp (x 1)
    innerDirInfLimitingSubdiff (fun x : R2 ↦ (f x : EReal)) dirE1 = ∅ ∧
      innerDirInfLimitingSubdiff (fun x : R2 ↦ (f x : EReal)) (-dirE1) = ∅ ∧
      {x ∈ raySet (0 : R2) dirE1 | IsMinOn f (raySet (0 : R2) dirE1) x} = {0} ∧
      {x ∈ raySet (0 : R2) (-dirE1) | IsMinOn f (raySet (0 : R2) (-dirE1)) x} = {0} := by
  intro f
  have hray_val : ∀ (s : ℝ), s = 1 ∨ s = -1 → ∀ t : ℝ,
      f ((0 : R2) + t • (s • dirE1)) = t ^ 2 + 1 := fun s hs t ↦ by
    have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
    dsimp [f]
    simp only [zero_add, dirE1_apply_zero, dirE1_apply_one, mul_one, mul_zero, Real.exp_zero]
    nlinarith [hss]
  have hf0 : f 0 = 1 := by dsimp [f]; simp
  have hray_min : ∀ s : ℝ, s = 1 ∨ s = -1 →
      {x ∈ raySet (0 : R2) (s • dirE1) | IsMinOn f (raySet (0 : R2) (s • dirE1)) x} = {0} := by
    intro s hs; ext x; simp only [mem_ofPred_eq, mem_singleton_iff]; constructor
    · rintro ⟨⟨t, _, rfl⟩, hmin⟩
      have hle : f ((0 : R2) + t • (s • dirE1)) ≤ f 0 := hmin ⟨0, le_rfl, by simp⟩
      rw [hray_val s hs t, hf0] at hle
      have ht_zero : t = 0 := sq_eq_zero_iff.1 (le_antisymm (by linarith) (sq_nonneg t))
      simp [ht_zero]
    · rintro rfl; refine ⟨⟨0, le_rfl, by simp⟩, fun y ⟨t, _, hy_eq⟩ ↦ ?_⟩
      subst hy_eq; change f 0 ≤ f ((0 : R2) + t • (s • dirE1))
      rw [hf0, hray_val s hs t]; linarith [sq_nonneg t]
  refine ⟨by simpa [f, one_smul] using innerDirInfLimitingSubdiff_quadExp_dirE1_pm (Or.inl rfl),
    by simpa [f, neg_one_smul] using innerDirInfLimitingSubdiff_quadExp_dirE1_pm (Or.inr rfl),
    by simpa [one_smul] using hray_min 1 (Or.inl rfl),
    by simpa [neg_one_smul] using hray_min (-1) (Or.inr rfl)⟩

end Corollaries44And45

/-! ### Theorem 4.6 (`\label{Theorem3.3}`) and Example after Theorem 4.6 -/

section Theorem46

variable {n : ℕ}

/-- **Theorem 4.6 (`\label{Theorem3.3}`, lines 943–957)**: if `f` is proper lower semicontinuous and
bounded below on closed `Ω` with `dom f ∩ Ω` unbounded, and for every `u ∈ Ω^∞ ∩ 𝕊`,
`∂^∞ f(∞; u) ∩ (-N_Ω(∞; u)) = {0}` and `0 ∉ ∂ f(∞; u) + N_Ω(∞; u)`, then:
(i) `Sol := {x ∈ Ω | IsMinOn f Ω x}` is nonempty and compact;
(ii) `f` has a weak sharp minimum at infinity on `Ω`: there exist `c > 0` and `R > 0` such that
     `inf_{Ω} f + c · dist(x, Sol) ≤ f(x)` for all `x ∈ Ω \ closedBall 0 R`;
(iii) `f` is coercive on `Ω`.
Proved directly via Ekeland's variational principle (`exists_ekeland_ereal`) and Theorem 4.1
(`necessary_opt_at_inf`) under standard Lean axioms. -/
theorem theorem_3_3 {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hf : LowerSemicontinuous f) (hbot : ∀ x, f x ≠ ⊥)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsClosed Ω)
    (hbdd : ∃ m : ℝ, ∀ x ∈ Ω, (m : EReal) ≤ f x)
    (hunb : ¬ Bornology.IsBounded (Ω ∩ {x | f x ≠ ⊤}))
    (hqual : ∀ u ∈ asymptoticCone ℝ Ω ∩ Metric.sphere 0 1,
      innerDirInfHorizonSubdiff f u ∩ (-innerDirInfNormalCone Ω u) = {0})
    (hreg : ∀ u ∈ asymptoticCone ℝ Ω ∩ Metric.sphere 0 1,
      (0 : EuclideanSpace ℝ (Fin n)) ∉ innerDirInfLimitingSubdiff f u + innerDirInfNormalCone Ω u) :
    let Sol : Set (EuclideanSpace ℝ (Fin n)) := {x ∈ Ω | IsMinOn f Ω x}
    (Sol.Nonempty ∧ IsCompact Sol) ∧
      (∃ c > (0 : ℝ), ∃ R > (0 : ℝ),
        ∀ x ∈ Ω \ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
          sInf (f '' Ω) + ((c * Metric.infDist x Sol : ℝ) : EReal) ≤ f x) ∧
      (∀ M : ℝ, ∃ R > (0 : ℝ), ∀ x ∈ Ω, R < ‖x‖ → (M : EReal) ≤ f x) := by
  intro Sol; obtain ⟨m, hm⟩ := hbdd
  have hdom_ne : (Ω ∩ {x | f x ≠ ⊤}).Nonempty := by
    by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
    exact hunb (hemp ▸ Bornology.isBounded_empty)
  obtain ⟨x₀, hx₀Ω, hx₀_top⟩ := hdom_ne
  have hinf_bot : sInf (f '' Ω) ≠ ⊥ := fun hb ↦
    not_le.2 (EReal.bot_lt_coe m) (hb ▸ le_sInf (by rintro _ ⟨x, hx, rfl⟩; exact hm x hx))
  have hinf_top : sInf (f '' Ω) ≠ ⊤ := fun ht ↦
    hx₀_top (top_le_iff.1 (ht ▸ sInf_le ⟨x₀, hx₀Ω, rfl⟩))
  let fStar : ℝ := (sInf (f '' Ω)).toReal
  have hfStar_eq : sInf (f '' Ω) = (fStar : EReal) := (EReal.coe_toReal hinf_top hinf_bot).symm
  let fTil : EuclideanSpace ℝ (Fin n) → EReal := f + charIndicator Ω
  have hfTil_lsc : LowerSemicontinuous fTil :=
    lowerSemicontinuous_add_ereal hf (isClosed_lowerSemicontinuous_charIndicator hΩ)
      hbot (charIndicator_ne_bot Ω)
  have hfTil_bot : ∀ x, fTil x ≠ ⊥ := fun x ↦
    EReal.add_ne_bot_iff.2 ⟨hbot x, charIndicator_ne_bot Ω x⟩
  have hinf_til : sInf (Set.range fTil) = (fStar : EReal) := by
    rw [sInf_add_charIndicator_eq f hbot Ω, hfStar_eq]
  have hfTil_bdd : ∃ m' : ℝ, ∀ x, (m' : EReal) ≤ fTil x :=
    ⟨fStar, fun x ↦ hinf_til ▸ sInf_le ⟨x, rfl⟩⟩
  have hcoercive : ∀ M : ℝ, ∃ R > (0 : ℝ), ∀ x ∈ Ω, R < ‖x‖ → (M : EReal) ≤ f x := by
    by_contra hnot_coerc; push Not at hnot_coerc; obtain ⟨M, hM⟩ := hnot_coerc
    let A : Set ℝ := {r : ℝ | ∃ (y : ℕ → EuclideanSpace ℝ (Fin n)),
      (∀ k, y k ∈ Ω) ∧ Tendsto (fun k ↦ ‖y k‖) atTop atTop ∧
      Tendsto (fun k ↦ f (y k)) atTop (𝓝 (r : EReal))}
    have hex_cluster : ∀ B : ℝ, (∀ k : ℕ, ∃ w ∈ Ω, (k : ℝ) + 1 < ‖w‖ ∧ f w < (B : EReal)) →
        ∃ r ∈ Set.Icc fStar B, r ∈ A := fun B hex ↦ by
      choose w hwΩ hw_norm hw_lt using hex
      have hw_fin : ∀ k, f (w k) ≠ ⊤ := fun k ↦ ne_top_of_lt (hw_lt k)
      have hw_Icc : ∀ k, (f (w k)).toReal ∈ Set.Icc fStar B := fun k ↦ by
        have hwk : f (w k) = ((f (w k)).toReal : EReal) :=
          (EReal.coe_toReal (hw_fin k) (hbot (w k))).symm
        have h1 : (fStar : EReal) ≤ f (w k) := hfStar_eq ▸ sInf_le ⟨w k, hwΩ k, rfl⟩
        have h2 := hw_lt k
        rw [hwk, EReal.coe_le_coe_iff] at h1; rw [hwk, EReal.coe_lt_coe_iff] at h2
        exact ⟨h1, h2.le⟩
      obtain ⟨r₀, hr₀_Icc, φ, hφ, hr₀_lim⟩ := isCompact_Icc.tendsto_subseq hw_Icc
      exact ⟨r₀, hr₀_Icc, fun k ↦ w (φ k), fun k ↦ hwΩ (φ k),
        tendsto_atTop_mono (fun k ↦ (hw_norm (φ k)).le)
          (tendsto_nat_add_one_r.comp hφ.tendsto_atTop),
        ((continuous_coe_real_ereal.tendsto r₀).comp hr₀_lim).congr fun k ↦
          EReal.coe_toReal (hw_fin (φ k)) (hbot (w (φ k)))⟩
    have hA_ne : A.Nonempty :=
      let ⟨r₀, _, hr₀A⟩ := hex_cluster M fun k ↦ hM ((k : ℝ) + 1) (by positivity)
      ⟨r₀, hr₀A⟩
    have hA_bdd : BddBelow A := ⟨fStar, by
      rintro r ⟨y, hyΩ, _, hy_lim⟩
      obtain ⟨hfin_y, htoReal_y⟩ := tendsto_toReal_of_tendsto_coe hy_lim
      refine ge_of_tendsto htoReal_y ?_
      filter_upwards [hfin_y] with k ⟨hb, ht⟩
      have h1 : (fStar : EReal) ≤ f (y k) := hfStar_eq ▸ sInf_le ⟨y k, hyΩ k, rfl⟩
      rw [(EReal.coe_toReal ht hb).symm, EReal.coe_le_coe_iff] at h1; exact h1⟩
    let α : ℝ := sInf A
    have hα_mem : α ∈ A := by
      have hex_k : ∀ k : ℕ, ∃ y : EuclideanSpace ℝ (Fin n),
          y ∈ Ω ∧ (k : ℝ) + 1 < ‖y‖ ∧ f y ≠ ⊤ ∧
          |(f y).toReal - α| < (1 : ℝ) / ((k : ℝ) + 1) := fun k ↦ by
        have hpos : (0 : ℝ) < (1 : ℝ) / (2 * ((k : ℝ) + 1)) := by positivity
        obtain ⟨r, hrA, hr_lt⟩ := exists_lt_of_csInf_lt hA_ne (lt_add_of_pos_right α hpos)
        obtain ⟨y, hyΩ, hy_inf, hy_lim⟩ := hrA
        obtain ⟨hfin_y, htoReal_y⟩ := tendsto_toReal_of_tendsto_coe hy_lim
        obtain ⟨m, hm1, ⟨_, hm2⟩, hm3⟩ :=
          ((hy_inf.eventually (eventually_gt_atTop ((k : ℝ) + 1))).and
            (hfin_y.and (htoReal_y.eventually (Metric.ball_mem_nhds r hpos)))).exists
        have hr_ge : α ≤ r := csInf_le hA_bdd ⟨y, hyΩ, hy_inf, hy_lim⟩
        have hdist : |(f (y m)).toReal - r| < (1 : ℝ) / (2 * ((k : ℝ) + 1)) := by
          simpa [Real.dist_eq] using Metric.mem_ball.1 hm3
        refine ⟨y m, hyΩ m, hm1, hm2, ?_⟩
        have hsum : (1 : ℝ) / (2 * ((k : ℝ) + 1)) + (1 : ℝ) / (2 * ((k : ℝ) + 1)) =
            (1 : ℝ) / ((k : ℝ) + 1) := by field_simp; ring
        have habs_r : |r - α| = r - α := abs_of_nonneg (sub_nonneg.2 hr_ge)
        have htri : |(f (y m)).toReal - α| ≤ |(f (y m)).toReal - r| + |r - α| := by
          simpa [sub_add_sub_cancel] using abs_add_le ((f (y m)).toReal - r) (r - α)
        linarith
      choose z hzΩ hz_norm hz_top hz_close using hex_k
      refine ⟨z, hzΩ, tendsto_atTop_mono (fun k ↦ (hz_norm k).le) tendsto_nat_add_one_r, ?_⟩
      have htoReal_z : Tendsto (fun k ↦ (f (z k)).toReal) atTop (𝓝 α) :=
        tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun k ↦ by simpa [Real.norm_eq_abs] using (hz_close k).le)
          tendsto_one_div_add_atTop_nhds_zero_nat)
      exact ((continuous_coe_real_ereal.tendsto α).comp htoReal_z).congr fun k ↦
        EReal.coe_toReal (hz_top k) (hbot (z k))
    have hα_lower : ∀ ε > (0 : ℝ), ∃ R > (0 : ℝ), ∀ x ∈ Ω, R < ‖x‖ →
        ((α - ε : ℝ) : EReal) ≤ f x := by
      intro ε hε; by_contra hnot; push Not at hnot
      obtain ⟨r', hr'_Icc, hr'_mem⟩ :=
        hex_cluster (α - ε) fun k ↦ hnot ((k : ℝ) + 1) (by positivity)
      have hle : α ≤ r' := csInf_le hA_bdd hr'_mem; linarith [hr'_Icc.2]
    let ε : ℕ → ℝ := fun k ↦ (1 : ℝ) / (((k : ℝ) + 1) ^ 2)
    let lam : ℕ → ℝ := fun k ↦ (1 : ℝ) / ((k : ℝ) + 1)
    have hε_pos : ∀ k, 0 < ε k := fun k ↦ by dsimp [ε]; positivity
    have hlam_pos : ∀ k, 0 < lam k := fun k ↦ by dsimp [lam]; positivity
    have hlam_le_one : ∀ k, lam k ≤ 1 := fun k ↦ by
      dsimp [lam]; exact div_le_one_of_le₀ (by linarith) (by positivity)
    have hex_step : ∀ k : ℕ, ∃ (z ξ : EuclideanSpace ℝ (Fin n)),
        z ∈ Ω ∧ (k : ℝ) + 1 < ‖z‖ ∧ ξ ∈ innerLimitingSubdiff fTil z ∧ ‖ξ‖ ≤ lam k := fun k ↦ by
      obtain ⟨R_k, _, hlow⟩ := hα_lower (ε k / 2) (half_pos (hε_pos k))
      obtain ⟨y_seq, hyΩ, hy_inf, hy_lim⟩ := hα_mem
      have hlt_top : ((α : ℝ) : EReal) < ((α + ε k / 2 : ℝ) : EReal) := by
        rw [EReal.coe_lt_coe_iff]; linarith [hε_pos k]
      obtain ⟨m, hm_norm, hm_lt⟩ := ((hy_inf.eventually
        (eventually_gt_atTop (max (R_k + 2) ((k : ℝ) + 2)))).and
        (hy_lim.eventually (Iio_mem_nhds hlt_top))).exists
      let Ω_k : Set (EuclideanSpace ℝ (Fin n)) := Ω ∩ {z | R_k + 1 ≤ ‖z‖}
      let g_k : EuclideanSpace ℝ (Fin n) → EReal := f + charIndicator Ω_k
      have hg_k_lsc : LowerSemicontinuous g_k :=
        lowerSemicontinuous_add_ereal hf
          (isClosed_lowerSemicontinuous_charIndicator
            (hΩ.inter (isClosed_le continuous_const continuous_norm)))
          hbot (charIndicator_ne_bot Ω_k)
      have hg_k_bot : ∀ x, g_k x ≠ ⊥ := fun x ↦
        EReal.add_ne_bot_iff.2 ⟨hbot x, charIndicator_ne_bot Ω_k x⟩
      have hlow_g : ∀ x, ((α - ε k / 2 : ℝ) : EReal) ≤ g_k x := fun x ↦ by
        change ((α - ε k / 2 : ℝ) : EReal) ≤ f x + charIndicator Ω_k x
        by_cases hx : x ∈ Ω_k
        · rw [charIndicator_of_mem hx, add_zero]
          have hge : R_k + 1 ≤ ‖x‖ := hx.2; exact hlow x hx.1 (by linarith)
        · rw [charIndicator_of_notMem hx, EReal.add_top_of_ne_bot (hbot x)]; exact le_top
      have hym_mem : y_seq m ∈ Ω_k := by
        have hge : R_k + 2 ≤ ‖y_seq m‖ := (le_max_left (R_k + 2) ((k : ℝ) + 2)).trans hm_norm.le
        refine ⟨hyΩ m, ?_⟩; change R_k + 1 ≤ ‖y_seq m‖; linarith
      have hgm_eq : g_k (y_seq m) = f (y_seq m) := by
        change f (y_seq m) + charIndicator Ω_k (y_seq m) = f (y_seq m)
        rw [charIndicator_of_mem hym_mem, add_zero]
      have hgm_le : g_k (y_seq m) ≤ sInf (Set.range g_k) + (ε k : EReal) := by
        have h1 : ((α - ε k / 2 : ℝ) : EReal) ≤ sInf (Set.range g_k) :=
          le_sInf (by rintro _ ⟨x, rfl⟩; exact hlow_g x)
        have h2 : ((α + ε k / 2 : ℝ) : EReal) = ((α - ε k / 2 : ℝ) : EReal) + (ε k : EReal) := by
          rw [← EReal.coe_add]; congr 1; ring
        rw [hgm_eq]; exact hm_lt.le.trans (h2 ▸ add_le_add h1 le_rfl)
      obtain ⟨z, ξ, hgz_le, hzy, hξ_g, hξ_norm⟩ :=
        exists_innerLimitingSubdiff_norm_le_of_ekeland hg_k_lsc hg_k_bot
          ⟨α - ε k / 2, hlow_g⟩ (hε_pos k) (hlam_pos k) hgm_le (hgm_eq ▸ ne_top_of_lt hm_lt)
      have hzΩ_k : z ∈ Ω_k := by
        by_contra hnot_mem
        have htop : g_k z = ⊤ := by
          change f z + charIndicator Ω_k z = ⊤
          rw [charIndicator_of_notMem hnot_mem, EReal.add_top_of_ne_bot (hbot z)]
        exact ne_top_of_le_ne_top (hgm_eq ▸ ne_top_of_lt hm_lt) hgz_le htop
      have hz_norm_gt : max (R_k + 1) ((k : ℝ) + 1) < ‖z‖ := by
        have h1 : ‖y_seq m‖ - ‖z - y_seq m‖ ≤ ‖z‖ := by
          linarith [norm_sub_norm_le (y_seq m) z, norm_sub_rev z (y_seq m)]
        have h3 : ‖z - y_seq m‖ ≤ 1 := hzy.trans (hlam_le_one k)
        exact max_lt (by linarith [le_max_left (R_k + 2) ((k : ℝ) + 2)])
          (by linarith [le_max_right (R_k + 2) ((k : ℝ) + 2)])
      have hcongr : g_k =ᶠ[𝓝 z] fTil := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
          (lt_of_le_of_lt (le_max_left (R_k + 1) ((k : ℝ) + 1)) hz_norm_gt)] with w hw
        have hw_gt : R_k + 1 < ‖w‖ := hw
        change f w + charIndicator Ω_k w = f w + charIndicator Ω w
        by_cases hwΩ : w ∈ Ω
        · rw [charIndicator_of_mem (show w ∈ Ω_k from ⟨hwΩ, hw_gt.le⟩), charIndicator_of_mem hwΩ]
        · rw [charIndicator_of_notMem (fun h : w ∈ Ω_k ↦ hwΩ h.1), charIndicator_of_notMem hwΩ]
      have hdiv_eq : ε k / lam k = lam k := by dsimp [ε, lam]; field_simp
      exact ⟨z, ξ, hzΩ_k.1, lt_of_le_of_lt (le_max_right (R_k + 1) ((k : ℝ) + 1)) hz_norm_gt,
        innerLimitingSubdiff_congr_nhds hcongr ▸ hξ_g, hdiv_eq ▸ hξ_norm⟩
    choose z ξ hzΩ hz_norm hξ_til hξ_norm using hex_step
    obtain ⟨u, φ, hφ, hu_sph, hz_dir⟩ := exists_dirTendstoAtInf_subseq_eucl
      (tendsto_atTop_mono (fun k ↦ (hz_norm k).le) tendsto_nat_add_one_r)
    have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu_sph
    have hu_cone : u ∈ asymptoticCone ℝ Ω :=
      (mem_asymptoticCone_iff_exists_seq_of_norm_eq_one hu_norm).2
        ⟨fun k ↦ z (φ k), fun k ↦ hzΩ (φ k), hz_dir.1, hz_dir.2⟩
    have h0_til : (0 : EuclideanSpace ℝ (Fin n)) ∈ innerDirInfLimitingSubdiff fTil u := by
      rw [innerDirInfLimitingSubdiff_eq_limsup_limiting]
      exact ⟨fun k ↦ z (φ k), fun k ↦ ξ (φ k), fun k ↦ hξ_til (φ k), hz_dir,
        tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun k ↦ hξ_norm (φ k)) (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop))⟩
    have hqual' : innerDirInfHorizonSubdiff f u ∩
        (-innerDirInfHorizonSubdiff (charIndicator Ω) u) ⊆ {0} := by
      rw [innerDirInfHorizonSubdiff_charIndicator_eq Ω u]; exact (hqual u ⟨hu_cone, hu_sph⟩).subset
    have hsub := innerDirInfLimitingSubdiff_add_subset hf
      (isClosed_lowerSemicontinuous_charIndicator hΩ) hbot (charIndicator_ne_bot Ω) hu_norm hqual'
    rw [innerDirInfLimitingSubdiff_charIndicator_eq Ω u] at hsub
    exact hreg u ⟨hu_cone, hu_sph⟩ (hsub h0_til)
  have hSol_eq : Sol = {x | fTil x ≤ (fStar : EReal)} := by
    ext x; simp only [Sol, mem_ofPred_eq, IsMinOn, IsMinFilter, eventually_principal]; constructor
    · rintro ⟨hxΩ, hmin⟩
      change f x + charIndicator Ω x ≤ (fStar : EReal)
      rw [charIndicator_of_mem hxΩ, add_zero, ← hfStar_eq]
      exact le_sInf (by rintro _ ⟨y, hyΩ, rfl⟩; exact hmin y hyΩ)
    · intro hle; change f x + charIndicator Ω x ≤ (fStar : EReal) at hle
      have hxΩ : x ∈ Ω := by
        by_contra hnot
        rw [charIndicator_of_notMem hnot, EReal.add_top_of_ne_bot (hbot x)] at hle
        exact not_le.2 (EReal.coe_lt_top fStar) hle
      rw [charIndicator_of_mem hxΩ, add_zero] at hle
      exact ⟨hxΩ, fun y hyΩ ↦ hle.trans (hfStar_eq ▸ sInf_le ⟨y, hyΩ, rfl⟩)⟩
  have hSol_cl : IsClosed Sol := hSol_eq ▸ isClosed_sublevel_of_lsc hfTil_lsc (fStar : EReal)
  have hSol_cpt : IsCompact Sol := by
    obtain ⟨R, _, hR⟩ := hcoercive (fStar + 1)
    refine (isCompact_closedBall 0 R).of_isClosed_subset hSol_cl fun x hx ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right]; by_contra hgt; push Not at hgt
    have hx_min : IsMinOn f Ω x := hx.2
    have h3 : ((fStar + 1 : ℝ) : EReal) ≤ (fStar : EReal) := by
      rw [← hfStar_eq]
      exact (hR x hx.1 hgt).trans (le_sInf (by rintro _ ⟨y, hyΩ, rfl⟩; exact hx_min hyΩ))
    rw [EReal.coe_le_coe_iff] at h3; linarith
  have hSol_ne : Sol.Nonempty := by
    obtain ⟨R, _, hR⟩ := hcoercive (fStar + 1)
    let K : Set (EuclideanSpace ℝ (Fin n)) := Ω ∩ Metric.closedBall 0 R
    have hK_cpt : IsCompact K := (isCompact_closedBall 0 R).of_isClosed_subset
      (hΩ.inter Metric.isClosed_closedBall) inter_subset_right
    have hlt : sInf (f '' Ω) < ((fStar + 1 : ℝ) : EReal) := by
      rw [hfStar_eq, EReal.coe_lt_coe_iff]; linarith
    obtain ⟨_, ⟨y₀, hy₀Ω, rfl⟩, hy₀_lt⟩ := sInf_lt_iff.1 hlt
    have hy₀K : y₀ ∈ K := ⟨hy₀Ω, by
      rw [Metric.mem_closedBall, dist_zero_right]; by_contra hgt; push Not at hgt
      exact not_le_of_gt hy₀_lt (hR y₀ hy₀Ω hgt)⟩
    obtain ⟨xStar, hxStar_K, hxStar_min⟩ :=
      LowerSemicontinuousOn.exists_isMinOn ⟨y₀, hy₀K⟩ hK_cpt (hf.lowerSemicontinuousOn K)
    refine ⟨xStar, hxStar_K.1, fun y hyΩ ↦ ?_⟩
    by_cases hyR : ‖y‖ ≤ R
    · exact hxStar_min ⟨hyΩ, by simpa [Metric.mem_closedBall, dist_zero_right] using hyR⟩
    · push Not at hyR; exact (hxStar_min hy₀K).trans (hy₀_lt.le.trans (hR y hyΩ hyR))
  have hwsm : ∃ c > (0 : ℝ), ∃ R > (0 : ℝ),
      ∀ x ∈ Ω \ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
        sInf (f '' Ω) + ((c * Metric.infDist x Sol : ℝ) : EReal) ≤ f x := by
    by_contra hnot_wsm; push Not at hnot_wsm
    let c : ℕ → ℝ := fun k ↦ (1 : ℝ) / (((k : ℝ) + 1) ^ 2)
    have hc_pos : ∀ k, 0 < c k := fun k ↦ by dsimp [c]; positivity
    choose x hx_diff hx_lt using fun k : ℕ ↦ hnot_wsm (c k) (hc_pos k) ((k : ℝ) + 1) (by positivity)
    have hxΩ : ∀ k : ℕ, x k ∈ Ω := fun k ↦ (hx_diff k).1
    have hx_norm : ∀ k : ℕ, (k : ℝ) + 1 < ‖x k‖ := fun k ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right] using (hx_diff k).2
    have hx_not_Sol : ∀ k : ℕ, x k ∉ Sol := fun k hxS ↦ by
      have hlt := hx_lt k
      rw [Metric.infDist_zero_of_mem hxS, mul_zero, EReal.coe_zero, add_zero] at hlt
      exact not_le_of_gt hlt (sInf_le ⟨x k, hxΩ k, rfl⟩)
    let d : ℕ → ℝ := fun k ↦ Metric.infDist (x k) Sol
    have hd_pos : ∀ k : ℕ, 0 < d k := fun k ↦
      (hSol_cl.notMem_iff_infDist_pos hSol_ne).1 (hx_not_Sol k)
    let ε : ℕ → ℝ := fun k ↦ c k * d k
    let lam : ℕ → ℝ := fun k ↦ d k / 2
    have hex_step : ∀ k : ℕ, ∃ (z ξ : EuclideanSpace ℝ (Fin n)),
        z ∈ Ω ∧ ‖z - x k‖ ≤ d k / 2 ∧ ξ ∈ innerLimitingSubdiff fTil z ∧
        ‖ξ‖ ≤ (2 : ℝ) / ((k : ℝ) + 1) := fun k ↦ by
      have hfx_eq : fTil (x k) = f (x k) := by
        change f (x k) + charIndicator Ω (x k) = f (x k)
        rw [charIndicator_of_mem (hxΩ k), add_zero]
      have hu_le : fTil (x k) ≤ sInf (Set.range fTil) + (ε k : EReal) := by
        rw [hfx_eq, hinf_til, ← hfStar_eq]; exact (hx_lt k).le
      obtain ⟨z, ξ, hfz_le, hzx, hξ_til, hξ_norm⟩ :=
        exists_innerLimitingSubdiff_norm_le_of_ekeland hfTil_lsc hfTil_bot hfTil_bdd
          (mul_pos (hc_pos k) (hd_pos k)) (half_pos (hd_pos k)) hu_le
          (hfx_eq ▸ ne_top_of_lt (hx_lt k))
      have hzΩ : z ∈ Ω := by
        by_contra hnot
        have htop : fTil z = ⊤ := by
          change f z + charIndicator Ω z = ⊤
          rw [charIndicator_of_notMem hnot, EReal.add_top_of_ne_bot (hbot z)]
        exact ne_top_of_le_ne_top (hfx_eq ▸ ne_top_of_lt (hx_lt k)) hfz_le htop
      have hdiv_eq : ε k / lam k = 2 * c k := by
        dsimp [ε, lam]; have hdk : d k ≠ 0 := (hd_pos k).ne'; field_simp [hdk]
      have hc2_le : 2 * c k ≤ (2 : ℝ) / ((k : ℝ) + 1) := by
        dsimp [c]; have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith
        have hsq : (k : ℝ) + 1 ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith
        calc 2 * ((1 : ℝ) / (((k : ℝ) + 1) ^ 2)) ≤ 2 * ((1 : ℝ) / ((k : ℝ) + 1)) := by gcongr
          _ = (2 : ℝ) / ((k : ℝ) + 1) := by ring
      exact ⟨z, ξ, hzΩ, hzx, hξ_til, (hdiv_eq ▸ hξ_norm).trans hc2_le⟩
    choose z ξ hzΩ hzx hξ_til hξ_norm using hex_step
    obtain ⟨R_Sol, hR_Sol⟩ := hSol_cpt.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
    have hs_bound : ∀ k : ℕ, ∃ s : EuclideanSpace ℝ (Fin n),
        Metric.infDist (x k) Sol = dist (x k) s ∧ ‖s‖ ≤ max R_Sol 0 := fun k ↦ by
      obtain ⟨s, hs_Sol, hdist_s⟩ := hSol_cl.exists_infDist_eq_dist hSol_ne (x k)
      have h1 := Metric.mem_closedBall.1 (hR_Sol hs_Sol)
      rw [dist_zero_right] at h1; exact ⟨s, hdist_s, h1.trans (le_max_left R_Sol 0)⟩
    have hd_inf : Tendsto d atTop atTop := by
      refine tendsto_atTop_mono (fun k ↦ ?_)
        (tendsto_nat_add_one_r.atTop_add (tendsto_const_nhds (x := -max R_Sol 0)))
      obtain ⟨s, hdist_s, hs_norm⟩ := hs_bound k
      have htri : ‖x k‖ ≤ d k + ‖s‖ :=
        calc ‖x k‖ = ‖(x k - s) + s‖ := by congr 1; abel
          _ ≤ ‖x k - s‖ + ‖s‖ := norm_add_le _ _
          _ = Metric.infDist (x k) Sol + ‖s‖ := by rw [← dist_eq_norm, hdist_s]
      linarith [hx_norm k]
    have hz_inf : Tendsto (fun k ↦ ‖z k‖) atTop atTop := by
      refine tendsto_atTop_mono (f := fun k ↦ d k / 2 - max R_Sol 0) (fun k ↦ ?_)
        (((hd_inf.atTop_mul_const (by norm_num : (0 : ℝ) < 1 / 2)).atTop_add
          (tendsto_const_nhds (x := -max R_Sol 0))).congr fun k ↦ by ring)
      obtain ⟨s, hdist_s, hs_norm⟩ := hs_bound k
      have htri : d k ≤ ‖x k - z k‖ + (‖z k‖ + ‖s‖) :=
        calc d k = ‖(x k - z k) + (z k - s)‖ := by
              rw [show d k = Metric.infDist (x k) Sol from rfl, hdist_s, dist_eq_norm]
              congr 1; abel
          _ ≤ ‖x k - z k‖ + ‖z k - s‖ := norm_add_le _ _
          _ ≤ ‖x k - z k‖ + (‖z k‖ + ‖s‖) := by linarith [norm_sub_le (z k) s]
      have hzx' : ‖x k - z k‖ ≤ d k / 2 := by rw [norm_sub_rev]; exact hzx k
      linarith
    obtain ⟨u, φ, hφ, hu_sph, hz_dir⟩ := exists_dirTendstoAtInf_subseq_eucl hz_inf
    have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu_sph
    have hu_cone : u ∈ asymptoticCone ℝ Ω :=
      (mem_asymptoticCone_iff_exists_seq_of_norm_eq_one hu_norm).2
        ⟨fun k ↦ z (φ k), fun k ↦ hzΩ (φ k), hz_dir.1, hz_dir.2⟩
    have hlim_seq : Tendsto (fun k : ℕ ↦ (2 : ℝ) / ((Nat.cast (φ k) : ℝ) + 1)) atTop (𝓝 0) :=
      ((by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ) :
        Tendsto (fun m : ℕ ↦ (2 : ℝ) * ((1 : ℝ) / ((m : ℝ) + 1))) atTop (𝓝 0)).comp
        hφ.tendsto_atTop).congr fun k ↦ by dsimp [Function.comp_def]; ring
    have h0_til : (0 : EuclideanSpace ℝ (Fin n)) ∈ innerDirInfLimitingSubdiff fTil u := by
      rw [innerDirInfLimitingSubdiff_eq_limsup_limiting]
      exact ⟨fun k ↦ z (φ k), fun k ↦ ξ (φ k), fun k ↦ hξ_til (φ k), hz_dir,
        tendsto_zero_iff_norm_tendsto_zero.2
          (squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ hξ_norm (φ k)) hlim_seq)⟩
    have hqual' : innerDirInfHorizonSubdiff f u ∩
        (-innerDirInfHorizonSubdiff (charIndicator Ω) u) ⊆ {0} := by
      rw [innerDirInfHorizonSubdiff_charIndicator_eq Ω u]; exact (hqual u ⟨hu_cone, hu_sph⟩).subset
    have hsub := innerDirInfLimitingSubdiff_add_subset hf
      (isClosed_lowerSemicontinuous_charIndicator hΩ) hbot (charIndicator_ne_bot Ω) hu_norm hqual'
    rw [innerDirInfLimitingSubdiff_charIndicator_eq Ω u] at hsub
    exact hreg u ⟨hu_cone, hu_sph⟩ (hsub h0_til)
  exact ⟨⟨hSol_ne, hSol_cpt⟩, hwsm, hcoercive⟩

/-- **Example after Theorem 4.6 (lines 978–987)**: for `f(x₁, x₂) = e^{-x₁} + (x₂ - x₁)²` and
`Ω = {x ∈ ℝ² | x₁ = 0}`:
1. `∂ f(∞) = {(r, -r) | r ∈ ℝ}` and `0 ∈ ∂ f(∞) + N_Ω(∞)`, so global criteria fail.
2. `Ω^∞ ∩ 𝕊 = {(0, 1), (0, -1)}` and `∂ f(∞; u) = ∅` for both `u = (0, ±1)`, hence
   `0 ∉ ∂ f(∞; u) + N_Ω(∞; u)` for all `u ∈ Ω^∞ ∩ 𝕊`.
3. `{x ∈ Ω | IsMinOn f Ω x} = {(0, 0)}`.
(See `Errata.erratum_example_theorem33_counterexample` regarding the omitted qualification
`\eqref{equ-n-6}` for `(-1, 0)`.) -/
theorem example_after_theorem_3_3 :
    let f : R2 → ℝ := fun x ↦ Real.exp (-x 0) + (x 1 - x 0) ^ 2
    let Ω : Set R2 := {x : R2 | x 0 = 0}
    limitingSubdiffAtInfinity (fun x : R2 ↦ (f x : EReal)) =
      {ξ : R2 | ∃ r : ℝ, ξ = r • dirE1 + (-r) • dirE2} ∧
      (0 : R2) ∈ limitingSubdiffAtInfinity (fun x : R2 ↦ (f x : EReal)) +
        normalConeAtInfinity Ω ∧
      asymptoticCone ℝ Ω ∩ Metric.sphere (0 : R2) 1 = {dirE2, -dirE2} ∧
      innerDirInfLimitingSubdiff (fun x : R2 ↦ (f x : EReal)) dirE2 = ∅ ∧
      innerDirInfLimitingSubdiff (fun x : R2 ↦ (f x : EReal)) (-dirE2) = ∅ ∧
      (∀ u ∈ asymptoticCone ℝ Ω ∩ Metric.sphere (0 : R2) 1,
        (0 : R2) ∉ innerDirInfLimitingSubdiff (fun x : R2 ↦ (f x : EReal)) u +
          innerDirInfNormalCone Ω u) ∧
      {x ∈ Ω | IsMinOn f Ω x} = {0} := by
  intro f Ω
  have hfre_eq : ∀ x : R2, innerFrechetSubdiff (fun z : R2 ↦ (f z : EReal)) x =
      {(-Real.exp (-x 0) - 2 * (x 1 - x 0)) • dirE1 + (2 * (x 1 - x 0)) • dirE2} :=
    innerFrechetSubdiff_r2_of_hasFDerivAt fun x ↦ by
      have h0 := (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).hasFDerivAt (x := x)
      have h1 := (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).hasFDerivAt (x := x)
      refine (((Real.hasDerivAt_exp (-x 0)).hasFDerivAt.comp x h0.neg).add
        ((h1.sub h0).pow 2)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, neg_apply, sub_apply,
        Pi.sub_apply, ContinuousLinearMap.toSpanSingleton_apply, PiLp.proj_apply, smul_eq_mul,
        Nat.add_one_sub_one, pow_one]; ring
  have hinf_sub : limitingSubdiffAtInfinity (fun x : R2 ↦ (f x : EReal)) =
      {ξ : R2 | ∃ r : ℝ, ξ = r • dirE1 + (-r) • dirE2} := by
    ext ξ; rw [mem_limitingSubdiffAtInfinity_iff_exists_innerFrechetSubdiff]
    simp only [hfre_eq, mem_singleton_iff, mem_ofPred_eq]; constructor
    · rintro ⟨x, ξs, hξs, hx_inf, hlim⟩
      have hξ_eq : ξs = fun k ↦
          (-Real.exp (-x k 0) - 2 * (x k 1 - x k 0)) • dirE1 + (2 * (x k 1 - x k 0)) • dirE2 :=
        funext hξs
      have h0_lim : Tendsto (fun k ↦ -Real.exp (-x k 0) - 2 * (x k 1 - x k 0)) atTop (𝓝 (ξ 0)) :=
        (((EuclideanSpace.proj (0 : Fin 2)).continuous.tendsto ξ).comp hlim).congr fun k ↦ by
          simp [hξ_eq]
      have h1_lim : Tendsto (fun k ↦ 2 * (x k 1 - x k 0)) atTop (𝓝 (ξ 1)) :=
        (((EuclideanSpace.proj (1 : Fin 2)).continuous.tendsto ξ).comp hlim).congr fun k ↦ by
          simp [hξ_eq]
      have hexp_lim : Tendsto (fun k ↦ -Real.exp (-x k 0)) atTop (𝓝 (ξ 0 + ξ 1)) := by
        simpa using h0_lim.add h1_lim
      have hsum_le : ξ 0 + ξ 1 ≤ 0 := by
        have h1 : 0 ≤ -(ξ 0 + ξ 1) :=
          ge_of_tendsto' (by simpa using hexp_lim.neg) fun k ↦ (Real.exp_pos (-x k 0)).le
        linarith
      have hsum_eq : ξ 0 + ξ 1 = 0 := by
        by_contra hne
        have hpos_lim : 0 < -(ξ 0 + ξ 1) := neg_pos.2 (lt_of_le_of_ne hsum_le hne)
        have hx0_lim : Tendsto (fun k ↦ -x k 0) atTop (𝓝 (Real.log (-(ξ 0 + ξ 1)))) :=
          ((Real.continuousAt_log hpos_lim.ne').tendsto.comp
            (by simpa using hexp_lim.neg : Tendsto (fun k ↦ Real.exp (-x k 0)) atTop _)).congr
            fun k ↦ Real.log_exp (-x k 0)
        have hx1_lim : Tendsto (fun k ↦ x k 1) atTop (𝓝 (ξ 1 / 2 - Real.log (-(ξ 0 + ξ 1)))) := by
          simpa [sub_eq_add_neg, div_eq_inv_mul] using (h1_lim.const_mul (1 / 2 : ℝ)).sub hx0_lim
        obtain ⟨N₁, hN₁⟩ := eventually_atTop.1
          (hx0_lim.eventually (Metric.ball_mem_nhds (Real.log (-(ξ 0 + ξ 1))) one_pos))
        obtain ⟨N₂, hN₂⟩ := eventually_atTop.1
          (hx1_lim.eventually (Metric.ball_mem_nhds (ξ 1 / 2 - Real.log (-(ξ 0 + ξ 1))) one_pos))
        obtain ⟨N₃, hN₃⟩ := eventually_atTop.1 (hx_inf.eventually (eventually_gt_atTop
          (|Real.log (-(ξ 0 + ξ 1))| + 1 + (|ξ 1 / 2 - Real.log (-(ξ 0 + ξ 1))| + 1) + 1)))
        let k := max N₁ (max N₂ N₃)
        have hb0 : |x k 0| ≤ |Real.log (-(ξ 0 + ξ 1))| + 1 := by
          have h1 : |-x k 0 - Real.log (-(ξ 0 + ξ 1))| < 1 := by
            simpa [Real.dist_eq] using Metric.mem_ball.1 (hN₁ k (le_max_left _ _))
          linarith [abs_sub_abs_le_abs_sub (-x k 0) (Real.log (-(ξ 0 + ξ 1))), abs_neg (x k 0)]
        have hb1 : |x k 1| ≤ |ξ 1 / 2 - Real.log (-(ξ 0 + ξ 1))| + 1 := by
          have hm := Metric.mem_ball.1 (hN₂ k ((le_max_left _ _).trans (le_max_right _ _)))
          rw [Real.dist_eq] at hm
          linarith [abs_sub_abs_le_abs_sub (x k 1) (ξ 1 / 2 - Real.log (-(ξ 0 + ξ 1)))]
        linarith [norm_le_abs_sum_r2 (x k), hN₃ k ((le_max_right _ _).trans (le_max_right _ _))]
      refine ⟨ξ 0, ?_⟩; ext i; fin_cases i
      · simp
      · simp [eq_neg_of_add_eq_zero_right hsum_eq]
    · rintro ⟨r, rfl⟩
      let x : ℕ → R2 := fun k ↦ (((k : ℝ) + 1) + r / 2) • dirE1 + ((k : ℝ) + 1) • dirE2
      refine ⟨x, fun k ↦
        (-Real.exp (-x k 0) - 2 * (x k 1 - x k 0)) • dirE1 + (2 * (x k 1 - x k 0)) • dirE2,
        fun _ ↦ rfl, ?_, ?_⟩
      · refine tendsto_atTop_mono (fun k ↦ ?_) tendsto_nat_add_one_r
        have h1 := PiLp.norm_apply_le (x k) 1
        simp only [x, PiLp.add_apply, PiLp.smul_apply, dirE1_apply_one, dirE2_apply_one,
          smul_eq_mul, mul_zero, zero_add, mul_one, Real.norm_eq_abs] at h1
        rwa [abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1)] at h1
      · have hexp0 : Tendsto (fun k : ℕ ↦ Real.exp (-(((k : ℝ) + 1) + r / 2))) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp
            (tendsto_neg_atTop_atBot.comp (tendsto_nat_add_one_r.atTop_add tendsto_const_nhds))
        have hfun : (fun k : ℕ ↦
            (-Real.exp (-x k 0) - 2 * (x k 1 - x k 0)) • dirE1 + (2 * (x k 1 - x k 0)) • dirE2) =
            fun k : ℕ ↦ (-Real.exp (-(((k : ℝ) + 1) + r / 2)) + r) • dirE1 + (-r) • dirE2 := by
          ext k i; fin_cases i <;> simp [x] <;> ring
        rw [hfun]
        exact ((by simpa using hexp0.neg.add (tendsto_const_nhds (x := r)) :
          Tendsto (fun k : ℕ ↦ -Real.exp (-(((k : ℝ) + 1) + r / 2)) + r) atTop (𝓝 r)).smul_const
          dirE1).add tendsto_const_nhds
  have haxis_mem : ∀ s : ℝ, s = 1 ∨ s = -1 → s • dirE2 ∈ asymptoticCone ℝ Ω := fun s hs ↦ by
    have hsn : ‖s • dirE2‖ = 1 := by rcases hs with rfl | rfl <;> simp
    rw [mem_asymptoticCone_iff_exists_seq_of_norm_eq_one hsn]
    exact ⟨fun k ↦ ((k : ℝ) + 1) • (s • dirE2), fun _ ↦ by dsimp [Ω]; simp,
      tendsto_nat_add_one_r.congr fun k ↦ by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), hsn, mul_one],
      tendsto_const_nhds.congr fun k ↦ by
        have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        rw [norm_smul, Real.norm_of_nonneg hk.le, hsn, mul_one, inv_smul_smul₀ hk.ne']⟩
  have h0_inf_norm : (0 : R2) ∈ normalConeAtInfinity Ω := by
    rw [normalConeAtInfinity_eq_iUnion_innerDirInfNormalCone]
    have h1 : dirE2 ∈ asymptoticCone ℝ Ω := by simpa using haxis_mem 1 (Or.inl rfl)
    exact mem_iUnion₂.2 ⟨dirE2, ⟨h1, by simp⟩,
      zero_mem_innerDirInfNormalCone_of_mem_asymptoticCone norm_dirE2 h1⟩
  have hcone_sph : asymptoticCone ℝ Ω ∩ Metric.sphere (0 : R2) 1 = {dirE2, -dirE2} := by
    ext u; simp only [mem_inter_iff, Metric.mem_sphere, dist_zero_right,
      mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hu_cone, hu_norm⟩
      obtain ⟨x, hxΩ, _, hx_dir⟩ :=
        (mem_asymptoticCone_iff_exists_seq_of_norm_eq_one hu_norm).1 hu_cone
      have hu0 : u 0 = 0 := tendsto_nhds_unique
        (((EuclideanSpace.proj (0 : Fin 2)).continuous.tendsto u).comp hx_dir)
        (tendsto_const_nhds.congr fun k ↦ by have hx0 : x k 0 = 0 := hxΩ k; simp [hx0])
      have hsq : u 1 ^ 2 = 1 := by
        have h1 : ‖u‖ ^ 2 = 1 := by rw [hu_norm, one_pow]
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h1
        simpa [hu0, Real.norm_eq_abs] using h1
      rcases sq_eq_one_iff.1 hsq with h1 | hm1
      · left; ext i; fin_cases i <;> simp [hu0, h1]
      · right; ext i; fin_cases i <;> simp [hu0, hm1]
    · rintro (rfl | rfl)
      · exact ⟨by simpa using haxis_mem 1 (Or.inl rfl), norm_dirE2⟩
      · exact ⟨by simpa using haxis_mem (-1) (Or.inr rfl), norm_neg_dirE2⟩
  have hdir_empty : ∀ s : ℝ, s = 1 ∨ s = -1 →
      innerDirInfLimitingSubdiff (fun x : R2 ↦ (f x : EReal)) (s • dirE2) = ∅ := fun s hs ↦ by
    have hs_ne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
    rw [innerDirInfLimitingSubdiff_eq_limsup_frechet, eq_empty_iff_forall_notMem]
    rintro ξ ⟨x, ξs, hξs, hdir, hlim⟩
    have hξ_eq : ξs = fun k ↦
        (-Real.exp (-x k 0) - 2 * (x k 1 - x k 0)) • dirE1 + (2 * (x k 1 - x k 0)) • dirE2 :=
      funext fun k ↦ by simpa [hfre_eq] using hξs k
    have h1_lim : Tendsto (fun k ↦ 2 * (x k 1 - x k 0)) atTop (𝓝 (ξ 1)) :=
      (((EuclideanSpace.proj (1 : Fin 2)).continuous.tendsto ξ).comp hlim).congr fun k ↦ by
        simp [hξ_eq]
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h1_lim.eventually (Metric.ball_mem_nhds (ξ 1) one_pos))
    have hdiff_bdd : ∀ k ≥ N, |x k 1 - x k 0| ≤ |ξ 1| + 1 := fun k hk ↦ by
      have h1 : |2 * (x k 1 - x k 0) - ξ 1| < 1 := by
        simpa [Real.dist_eq] using Metric.mem_ball.1 (hN k hk)
      have h2 : |2 * (x k 1 - x k 0)| ≤ |ξ 1| + 1 := by
        linarith [abs_sub_abs_le_abs_sub (2 * (x k 1 - x k 0)) (ξ 1)]
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2
      linarith [abs_nonneg (x k 1 - x k 0)]
    have hdir0 : Tendsto (fun k ↦ ‖x k‖⁻¹ * x k 0) atTop (𝓝 0) := by
      simpa [Function.comp_def, PiLp.smul_apply, smul_eq_mul] using
        ((EuclideanSpace.proj (0 : Fin 2)).continuous.tendsto (s • dirE2)).comp hdir.2
    have hdir1 : Tendsto (fun k ↦ ‖x k‖⁻¹ * x k 1) atTop (𝓝 s) := by
      simpa [Function.comp_def, PiLp.smul_apply, smul_eq_mul] using
        ((EuclideanSpace.proj (1 : Fin 2)).continuous.tendsto (s • dirE2)).comp hdir.2
    have hdir_zero : Tendsto (fun k ↦ ‖x k‖⁻¹ * (x k 1 - x k 0)) atTop (𝓝 0) := by
      obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (hdir.1.eventually (eventually_gt_atTop (0 : ℝ)))
      refine squeeze_zero_norm' (eventually_atTop.2 ⟨max N N₂, fun k hk ↦ ?_⟩)
        (by simpa using (tendsto_inv_atTop_zero.comp hdir.1).const_mul (|ξ 1| + 1))
      have hpos : 0 < ‖x k‖ := hN₂ k (le_of_max_le_right hk)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hpos), mul_comm]
      exact mul_le_mul_of_nonneg_right (hdiff_bdd k (le_of_max_le_left hk)) (inv_nonneg.2 hpos.le)
    exact hs_ne (tendsto_nhds_unique (by simpa [mul_sub] using hdir1.sub hdir0) hdir_zero)
  have hemp1 : innerDirInfLimitingSubdiff (fun x : R2 ↦ (f x : EReal)) dirE2 = ∅ := by
    simpa using hdir_empty 1 (Or.inl rfl)
  have hemp2 : innerDirInfLimitingSubdiff (fun x : R2 ↦ (f x : EReal)) (-dirE2) = ∅ := by
    simpa using hdir_empty (-1) (Or.inr rfl)
  have hf0 : f 0 = 1 := by dsimp [f]; simp
  have hsol_eq : {x ∈ Ω | IsMinOn f Ω x} = {0} := by
    ext x; simp only [mem_ofPred_eq, mem_singleton_iff]; constructor
    · rintro ⟨hxΩ, hmin⟩; have hx0 : x 0 = 0 := hxΩ; have hle : f x ≤ f 0 := hmin (by dsimp [Ω])
      have hfx : f x = 1 + (x 1) ^ 2 := by dsimp [f]; simp [hx0]
      rw [hf0, hfx] at hle
      have hx1 : x 1 = 0 := sq_eq_zero_iff.1 (le_antisymm (by linarith) (sq_nonneg (x 1)))
      ext i; fin_cases i <;> simp [hx0, hx1]
    · rintro rfl; refine ⟨by dsimp [Ω], fun y hy ↦ ?_⟩
      change f 0 ≤ f y; have hy0 : y 0 = 0 := hy
      have hfy : f y = 1 + (y 1) ^ 2 := by dsimp [f]; simp [hy0]
      rw [hf0, hfy]; linarith [sq_nonneg (y 1)]
  refine ⟨hinf_sub, ⟨0, by rw [hinf_sub]; exact ⟨0, by simp⟩, 0, h0_inf_norm, add_zero 0⟩,
    hcone_sph, hemp1, hemp2, fun u hu ↦ ?_, hsol_eq⟩
  rw [hcone_sph, mem_insert_iff, mem_singleton_iff] at hu
  rcases hu with rfl | rfl
  · rw [hemp1, empty_add]; exact notMem_empty 0
  · rw [hemp2, empty_add]; exact notMem_empty 0
end Theorem46
end Papers.arxiv_2510_09179
