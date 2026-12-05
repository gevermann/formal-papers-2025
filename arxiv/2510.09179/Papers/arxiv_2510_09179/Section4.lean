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
public import Papers.arxiv_2510_09179.Section2
public import Papers.arxiv_2510_09179.Errata

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Section 4.1: Directional Optimality Conditions at Infinity

Formalization of the first part of Section 4.1 of *Directional Subdifferentials at Infinity and
Its Applications* (`arXiv:2510.09179v1`, lines 820–903) on `EuclideanSpace ℝ (Fin n)` under
standard Lean axioms:

1. **Necessary optimality condition at infinity (Theorem 4.1, `\label{Necessary-Theorem}`)**:
   `necessary_opt_at_inf` via Ekeland's variational principle (`exists_ekeland_ereal`) and the
   directional limiting subdifferential sum rule (`innerDirInfLimitingSubdiff_add_subset`).
2. **Automatic qualification remark**: `dirInfQual_of_isDirLipschitzAtInf` and
   `dirInfQual_of_notMem_asymptoticCone_frontier`.
3. **Counterexample to directional cone attainment `(Q)` (Example 4.3, `\label{Example-4.3}`)**:
   `example_4_3` for `f(x₁, x₂) = x₁² + e^{x₂}` on `ℝ²` in direction `u = (1, 0)`.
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

/-! ### Theorem 4.1 (`\label{Necessary-Theorem}`) and Qualification Remark -/

section Theorem41

variable {n : ℕ}

private lemma necessary_opt_at_inf_univ {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hf : LowerSemicontinuous f) (hbot : ∀ x, f x ≠ ⊥)
    {u : EuclideanSpace ℝ (Fin n)}
    (hfin_bot : sInf (Set.range f) ≠ ⊥) (hfin_top : sInf (Set.range f) ≠ ⊤)
    {x : ℕ → EuclideanSpace ℝ (Fin n)} (hx_dir : dirTendstoAtInf x u)
    (hx_lim : Tendsto (fun k ↦ f (x k)) atTop (𝓝 (sInf (Set.range f)))) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ innerDirInfLimitingSubdiff f u := by
  let fStar : ℝ := (sInf (Set.range f)).toReal
  have hfStar_eq : sInf (Set.range f) = (fStar : EReal) :=
    (EReal.coe_toReal hfin_top hfin_bot).symm
  have hbdd : ∃ m : ℝ, ∀ y, (m : EReal) ≤ f y :=
    ⟨fStar, fun y ↦ hfStar_eq ▸ sInf_le ⟨y, rfl⟩⟩
  rw [hfStar_eq] at hx_lim
  obtain ⟨hfin_seq, htoReal_lim⟩ := tendsto_toReal_of_tendsto_coe hx_lim
  obtain ⟨N, hN⟩ := eventually_atTop.1 hfin_seq
  let ε : ℕ → ℝ := fun k ↦ ((f (x (k + N))).toReal - fStar) + (1 : ℝ) / ((k : ℝ) + 1)
  have hε_pos : ∀ k, 0 < ε k := fun k ↦ by
    have hle : (fStar : EReal) ≤ f (x (k + N)) := hfStar_eq ▸ sInf_le ⟨x (k + N), rfl⟩
    rw [(EReal.coe_toReal (hN (k + N) (Nat.le_add_left N k)).2
      (hN (k + N) (Nat.le_add_left N k)).1).symm, EReal.coe_le_coe_iff] at hle
    have hpos : (0 : ℝ) < (1 : ℝ) / ((k : ℝ) + 1) := by positivity
    dsimp [ε]; linarith
  have hε_lim : Tendsto ε atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ (f (x (k + N))).toReal - fStar) atTop (𝓝 0) := by
      simpa using (htoReal_lim.comp (tendsto_add_atTop_nat N)).sub (tendsto_const_nhds (x := fStar))
    simpa [ε] using h1.add tendsto_one_div_add_atTop_nhds_zero_nat
  let lam : ℕ → ℝ := fun k ↦ Real.sqrt (ε k)
  have hlam_pos : ∀ k, 0 < lam k := fun k ↦ Real.sqrt_pos.2 (hε_pos k)
  have hlam_lim : Tendsto lam atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ Real.sqrt (ε k)) atTop (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp hε_lim
    simpa [lam] using h1
  have hex_step : ∀ k : ℕ, ∃ (z ξ : EuclideanSpace ℝ (Fin n)),
      ‖z - x (k + N)‖ ≤ lam k ∧ ξ ∈ innerLimitingSubdiff f z ∧ ‖ξ‖ ≤ lam k := fun k ↦ by
    have hu_le : f (x (k + N)) ≤ sInf (Set.range f) + (ε k : EReal) := by
      rw [(EReal.coe_toReal (hN (k + N) (Nat.le_add_left N k)).2
        (hN (k + N) (Nat.le_add_left N k)).1).symm, hfStar_eq, ← EReal.coe_add,
        EReal.coe_le_coe_iff]
      have hpos : (0 : ℝ) < (1 : ℝ) / ((k : ℝ) + 1) := by positivity
      dsimp [ε]; linarith
    obtain ⟨z, ξ, _, hzu, hξ, hξ_norm⟩ :=
      exists_innerLimitingSubdiff_norm_le_of_ekeland hf hbot hbdd (hε_pos k) (hlam_pos k) hu_le
        (hN (k + N) (Nat.le_add_left N k)).2
    have hdiv : ε k / lam k = lam k := by
      dsimp [lam]; rw [div_eq_iff (hlam_pos k).ne', Real.mul_self_sqrt (hε_pos k).le]
    exact ⟨z, ξ, hzu, hξ, hdiv ▸ hξ_norm⟩
  choose z ξ hzx hξ_mem hξ_norm using hex_step
  rw [innerDirInfLimitingSubdiff_eq_limsup_limiting]
  exact ⟨z, ξ, hξ_mem,
    dirTendstoAtInf_of_sub_tendsto_zero
      ⟨hx_dir.1.comp (tendsto_add_atTop_nat N), hx_dir.2.comp (tendsto_add_atTop_nat N)⟩
      (squeeze_zero (fun _ ↦ norm_nonneg _) hzx hlam_lim),
    tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _) hξ_norm hlam_lim)⟩

/-- **Theorem 4.1 (`\label{Necessary-Theorem}`)**: necessary optimality condition at infinity in
direction `u ∈ Ω^∞ ∩ 𝕊`. If `f` is proper lower semicontinuous, `Ω` is closed, the directional
singular qualification `∂^∞ f(∞; u) ∩ (-N_Ω(∞; u)) = {0}` holds, and a sequence `x_k →_{Ω, u} ∞`
achieves `f(x_k) → inf_{x ∈ Ω} f(x) ∈ ℝ`, then `0 ∈ ∂ f(∞; u) + N_Ω(∞; u)`. -/
theorem necessary_opt_at_inf {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hf : LowerSemicontinuous f) (hbot : ∀ x, f x ≠ ⊥)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsClosed Ω)
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ asymptoticCone ℝ Ω ∩ Metric.sphere 0 1)
    (hqual : innerDirInfHorizonSubdiff f u ∩ (-innerDirInfNormalCone Ω u) = {0})
    (hfin_bot : sInf (f '' Ω) ≠ ⊥) (hfin_top : sInf (f '' Ω) ≠ ⊤)
    {x : ℕ → EuclideanSpace ℝ (Fin n)} (hxΩ : ∀ k, x k ∈ Ω)
    (hx_dir : dirTendstoAtInf x u)
    (hx_lim : Tendsto (fun k ↦ f (x k)) atTop (𝓝 (sInf (f '' Ω)))) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈
      innerDirInfLimitingSubdiff f u + innerDirInfNormalCone Ω u := by
  have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu.2
  let fTil : EuclideanSpace ℝ (Fin n) → EReal := f + charIndicator Ω
  have hinf_eq : sInf (Set.range fTil) = sInf (f '' Ω) := sInf_add_charIndicator_eq f hbot Ω
  have h0_sum : (0 : EuclideanSpace ℝ (Fin n)) ∈ innerDirInfLimitingSubdiff fTil u := by
    refine necessary_opt_at_inf_univ
      (lowerSemicontinuous_add_ereal hf (isClosed_lowerSemicontinuous_charIndicator hΩ)
        hbot (charIndicator_ne_bot Ω))
      (fun y ↦ EReal.add_ne_bot_iff.2 ⟨hbot y, charIndicator_ne_bot Ω y⟩)
      (hinf_eq ▸ hfin_bot) (hinf_eq ▸ hfin_top) hx_dir ?_
    rw [hinf_eq]
    exact hx_lim.congr fun k ↦ by dsimp [fTil]; rw [charIndicator_of_mem (hxΩ k), add_zero]
  have hqual' : innerDirInfHorizonSubdiff f u ∩ (-innerDirInfHorizonSubdiff (charIndicator Ω) u) ⊆
      {0} := by
    rw [innerDirInfHorizonSubdiff_charIndicator_eq Ω u]; exact hqual.subset
  have hsub := innerDirInfLimitingSubdiff_add_subset hf
    (isClosed_lowerSemicontinuous_charIndicator hΩ) hbot (charIndicator_ne_bot Ω) hu_norm hqual'
  rw [innerDirInfLimitingSubdiff_charIndicator_eq Ω u] at hsub
  exact hsub h0_sum

/-- **Remark (lines 879–880, directional Lipschitzness case)**: when `f` is real-valued and
Lipschitz at infinity in direction `u ∈ Ω^∞ ∩ 𝕊`, the qualification condition
`∂^∞ f(∞; u) ∩ (-N_Ω(∞; u)) = {0}` holds automatically. -/
theorem dirInfQual_of_isDirLipschitzAtInf {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ asymptoticCone ℝ Ω ∩ Metric.sphere 0 1)
    (hf : IsDirLipschitzAtInf f u) :
    innerDirInfHorizonSubdiff (fun x ↦ (f x : EReal)) u ∩ (-innerDirInfNormalCone Ω u) = {0} := by
  have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu.2
  refine Subset.antisymm (inter_subset_left.trans
      (hf.innerDirInfHorizonSubdiff_subset_singleton_zero hu_norm))
    (singleton_subset_iff.2 ⟨?_, ?_⟩)
  · obtain ⟨L, hL0, R, _, δ, hδ, hlip⟩ := hf
    let R' : ℝ := max R 0
    have hR' : 0 ≤ R' := le_max_right R 0
    let x : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ (R' + 1 + ((k : ℝ) + 1)) • u
    have hx_dir : dirTendstoAtInf x u := ⟨
      (tendsto_nat_add_one_r.atTop_add (tendsto_const_nhds (x := R' + 1))).congr fun k ↦ by
        have hpos : 0 < R' + 1 + ((k : ℝ) + 1) := by positivity
        dsimp [x]; rw [norm_smul, Real.norm_of_nonneg hpos.le, hu_norm, mul_one]; ring,
      tendsto_const_nhds.congr fun k ↦ by
        have hpos : 0 < R' + 1 + ((k : ℝ) + 1) := by positivity
        dsimp [x]; rw [norm_smul, Real.norm_of_nonneg hpos.le, hu_norm, mul_one,
          inv_smul_smul₀ hpos.ne']⟩
    have hx_int : ∀ k, x k ∈ interior (dirInfNhds R' δ u) := fun k ↦ by
      have hpos : 0 < R' + 1 + ((k : ℝ) + 1) := by positivity
      have hnorm_xk : ‖x k‖ = R' + 1 + ((k : ℝ) + 1) := by
        dsimp [x]; rw [norm_smul, Real.norm_of_nonneg hpos.le, hu_norm, mul_one]
      have hgt_R' : R' < ‖x k‖ := by linarith [Nat.cast_nonneg (α := ℝ) k]
      refine mem_dirInfNhds_interior_of_lt hR' (lt_add_one R') (half_lt_self hδ) hu_norm
        ((mem_dirInfNhds_of_norm_eq_one_iff hu_norm (by linarith)).2 ⟨by linarith, ?_⟩)
      dsimp [x]; rw [hnorm_xk, inv_smul_smul₀ hpos.ne', sub_self, norm_zero]; positivity
    have hnhds : ∀ k, dirInfNhds R' δ u ∈ 𝓝 (x k) := fun k ↦
      mem_nhds_iff.mpr ⟨interior (dirInfNhds R' δ u), interior_subset, isOpen_interior, hx_int k⟩
    have hx_lip : ∀ k, IsLocallyLipschitzWithAt L f (x k) := fun k ↦
      ⟨hL0.le, dirInfNhds R' δ u, hnhds k,
        fun a ha b hb ↦ hlip a (dirInfNhds_mono (le_max_left R 0) le_rfl ha)
          b (dirInfNhds_mono (le_max_left R 0) le_rfl hb)⟩
    choose ξs hξs using fun k ↦ nonempty_innerLimitingSubdiff_of_isLocallyLipschitzAt ⟨L, hx_lip k⟩
    have hξs_bd : ∀ k, ‖ξs k‖ ≤ L + 1 := fun k ↦ by
      obtain ⟨_, _, y, g, hg, hy_lim, _, hg_lim⟩ :=
        mem_innerLimitingSubdiff_iff_exists_seq.1 (hξs k)
      obtain ⟨ρ, hρ, hlip_ball⟩ := Metric.nhds_basis_ball.mem_iff.1 (hnhds k)
      obtain ⟨N, hN⟩ := eventually_atTop.1
        (hy_lim.eventually (Metric.ball_mem_nhds (x k) (half_pos hρ)))
      refine le_of_tendsto ((continuous_norm.tendsto (ξs k)).comp hg_lim)
        (eventually_atTop.2 ⟨N, fun m hm ↦ ?_⟩)
      by_cases hgm : g m = 0
      · simp [hgm]; linarith
      · have hgnorm : 0 < ‖g m‖ := norm_pos_iff.2 hgm
        let v : EuclideanSpace ℝ (Fin n) := ‖g m‖⁻¹ • g m
        have hv : ‖v‖ = 1 := by
          dsimp [v]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hgnorm.le),
            inv_mul_cancel₀ hgnorm.ne']
        obtain ⟨_, _, hfre⟩ := mem_innerFrechetSubdiff_iff.1 (hg m)
        obtain ⟨δ', hδ', hsub_ineq⟩ := Metric.eventually_nhds_iff.1 (hfre 1 zero_lt_one)
        let s : ℝ := min (ρ / 4) (δ' / 2)
        have hs : 0 < s := lt_min (by positivity) (half_pos hδ')
        have hym_ball : y m ∈ Metric.ball (x k) ρ :=
          Metric.ball_subset_ball (by linarith) (hN m hm)
        have hys_ball : y m + s • v ∈ Metric.ball (x k) ρ := by
          rw [Metric.mem_ball, dist_eq_norm] at hym_ball ⊢
          calc ‖(y m + s • v) - x k‖ = ‖(y m - x k) + s • v‖ := by congr 1; abel
            _ ≤ ‖y m - x k‖ + ‖s • v‖ := norm_add_le _ _
            _ = ‖y m - x k‖ + s := by
              rw [norm_smul, Real.norm_of_nonneg hs.le, hv, mul_one]
            _ < ρ / 2 + ρ / 4 := add_lt_add_of_lt_of_le
              (by simpa [Metric.mem_ball, dist_eq_norm] using hN m hm) (min_le_left _ _)
            _ < ρ := by linarith
        have hlt_δ' : dist (y m + s • v) (y m) < δ' := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.le, hv, mul_one]
          exact (min_le_right _ _).trans_lt (half_lt_self hδ')
        have h1 := hsub_ineq hlt_δ'
        simp only [EReal.toReal_coe, EReal.coe_le_coe_iff, add_sub_cancel_left, innerSL_apply_apply,
          real_inner_smul_right, norm_smul, Real.norm_of_nonneg hs.le, hv, mul_one] at h1
        have hinner_eq : ⟪g m, v⟫_ℝ = ‖g m‖ := by
          dsimp [v]; rw [inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
            inv_mul_cancel₀ hgnorm.ne', one_mul]
        have hlip_val := hlip (y m + s • v)
          (dirInfNhds_mono (le_max_left R 0) le_rfl (hlip_ball hys_ball))
          (y m)
          (dirInfNhds_mono (le_max_left R 0) le_rfl (hlip_ball hym_ball))
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.le, hv, mul_one] at hlip_val
        have hmul : s * ‖g m‖ ≤ s * (L + 1) := by
          rw [← hinner_eq]; linarith [(abs_le.1 hlip_val).2]
        exact (mul_le_mul_iff_right₀ hs).1 hmul
    let t : ℕ → ℝ := fun k ↦ (1 : ℝ) / ((k : ℝ) + 1)
    have ht_lim : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    rw [mem_innerDirInfHorizonSubdiff_iff_exists_seq_limiting (fun _ ↦ EReal.coe_ne_bot _)]
    refine ⟨x, fun k ↦ t k • ξs k, fun k ↦ -t k, fun _ ↦ ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩,
      hx_dir, fun k ↦ ?_,
      tendsto_zero_iff_norm_tendsto_zero.2
        (squeeze_zero (g := fun k ↦ t k * (L + 1)) (fun _ ↦ norm_nonneg _)
          (fun k ↦ by
            rw [norm_smul, Real.norm_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_left (hξs_bd k) (by positivity))
          (by simpa only [zero_mul] using ht_lim.mul_const (L + 1))),
      by simpa using ht_lim.neg⟩
    have hn := (mem_innerLimitingSubdiff_iff_prodLp_mem_innerLimitingNormalCone_epigraph
      (f := fun z ↦ (f z : EReal)) (r := f (x k)) rfl).1 (hξs k)
    convert smul_mem_innerLimitingNormalCone (by positivity : (0 : ℝ) ≤ t k) hn using 2
    · congr 1
    · exact Prod.ext rfl (mul_neg_one (t k)).symm
  · rw [Set.mem_neg, neg_zero]
    exact zero_mem_innerDirInfNormalCone_of_mem_asymptoticCone hu_norm hu.1

/-- **Remark (lines 879–880, non-boundary direction case)**: when `Ω` is closed and
`u ∈ (Ω^∞ \ (bd Ω)^∞) ∩ 𝕊` with `u ∈ (dom f)^∞`, `N_Ω(∞; u) = {0}` and the qualification
condition `∂^∞ f(∞; u) ∩ (-N_Ω(∞; u)) = {0}` holds automatically. -/
theorem dirInfQual_of_notMem_asymptoticCone_frontier {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hf : LowerSemicontinuous f) (hbot : ∀ x, f x ≠ ⊥)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsClosed Ω)
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ asymptoticCone ℝ Ω ∩ Metric.sphere 0 1)
    (hu_dom : u ∈ asymptoticCone ℝ {x | f x ≠ ⊤})
    (hu_not_bd : u ∉ asymptoticCone ℝ (frontier Ω)) :
    innerDirInfHorizonSubdiff f u ∩ (-innerDirInfNormalCone Ω u) = {0} := by
  have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu.2
  have hnorm_eq : innerDirInfNormalCone Ω u = {0} := by
    by_contra hne
    exact hu_not_bd ((innerDirInfNormalCone_ne_singleton_zero_iff hΩ hu.2 hu.1).1 hne)
  refine Subset.antisymm (fun ξ hξ ↦ ?_) (singleton_subset_iff.2
    ⟨zero_mem_innerDirInfHorizonSubdiff hf hbot hu_norm hu_dom,
      by rw [Set.mem_neg, neg_zero, hnorm_eq]; exact mem_singleton 0⟩)
  have hξ2 : -ξ ∈ innerDirInfNormalCone Ω u := hξ.2
  rw [hnorm_eq, mem_singleton_iff, neg_eq_zero] at hξ2; exact mem_singleton_iff.2 hξ2

end Theorem41

/-! ### Example 4.3 (`\label{Example-4.3}`) -/

section Example43

private lemma innerFrechetSubdiff_quadExp (x : R2) :
    innerFrechetSubdiff (fun z : R2 ↦ (((z 0) ^ 2 + Real.exp (z 1) : ℝ) : EReal)) x =
      {(2 * x 0) • dirE1 + (Real.exp (x 1)) • dirE2} :=
  innerFrechetSubdiff_r2_of_hasFDerivAt
    (f := fun z ↦ (z 0) ^ 2 + Real.exp (z 1))
    (g₀ := fun z ↦ 2 * z 0) (g₁ := fun z ↦ Real.exp (z 1))
    (fun z ↦ by
      have h0 := (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).hasFDerivAt (x := z)
      have h1 := (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).hasFDerivAt (x := z)
      refine ((h0.pow 2).add ((Real.hasDerivAt_exp (z 1)).hasFDerivAt.comp z h1)).congr_fderiv ?_
      ext v; simp [mul_comm]) x

/-- Directional limiting subdifferential at infinity of `x ↦ x₀² + exp(x₁)` in directions
`±e₁` is empty. -/
theorem innerDirInfLimitingSubdiff_quadExp_dirE1_pm {s : ℝ} (hs : s = 1 ∨ s = -1) :
    innerDirInfLimitingSubdiff (fun x : R2 ↦ (((x 0) ^ 2 + Real.exp (x 1) : ℝ) : EReal))
      (s • dirE1) = ∅ := by
  have hs_ne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  rw [innerDirInfLimitingSubdiff_eq_limsup_frechet, eq_empty_iff_forall_notMem]
  rintro ξ ⟨x, ξs, hξs, hdir, hlim⟩
  have hξ_eq : ξs = fun k ↦ (2 * x k 0) • dirE1 + (Real.exp (x k 1)) • dirE2 := funext fun k ↦ by
    have hk := hξs k
    rwa [innerFrechetSubdiff_quadExp, mem_singleton_iff] at hk
  have h0_lim : Tendsto (fun k ↦ 2 * x k 0) atTop (𝓝 (ξ 0)) :=
    (((EuclideanSpace.proj (0 : Fin 2)).continuous.tendsto ξ).comp hlim).congr fun k ↦ by
      simp [hξ_eq]
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h0_lim.eventually (Metric.ball_mem_nhds (ξ 0) one_pos))
  have hx0_bdd : ∀ k ≥ N, |x k 0| ≤ |ξ 0| + 1 := fun k hk ↦ by
    have h1 : |2 * x k 0 - ξ 0| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.1 (hN k hk)
    have h2 : |2 * x k 0| ≤ |ξ 0| + 1 := by linarith [abs_sub_abs_le_abs_sub (2 * x k 0) (ξ 0)]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2; linarith [abs_nonneg (x k 0)]
  have hdir0 : Tendsto (fun k ↦ ‖x k‖⁻¹ * x k 0) atTop (𝓝 s) := by
    simpa [Function.comp_def, PiLp.smul_apply, smul_eq_mul] using
      ((EuclideanSpace.proj (0 : Fin 2)).continuous.tendsto (s • dirE1)).comp hdir.2
  have hdir_zero : Tendsto (fun k ↦ ‖x k‖⁻¹ * x k 0) atTop (𝓝 0) := by
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (hdir.1.eventually (eventually_gt_atTop (0 : ℝ)))
    refine squeeze_zero_norm' (eventually_atTop.2 ⟨max N N₂, fun k hk ↦ ?_⟩)
      (by simpa using (tendsto_inv_atTop_zero.comp hdir.1).const_mul (|ξ 0| + 1))
    have hpos : 0 < ‖x k‖ := hN₂ k (le_of_max_le_right hk)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hpos), mul_comm]
    exact mul_le_mul_of_nonneg_right (hx0_bdd k (le_of_max_le_left hk)) (inv_nonneg.2 hpos.le)
  exact hs_ne (tendsto_nhds_unique hdir0 hdir_zero)

private lemma mkR2_exp_neg_tendsto_zero :
    Tendsto (fun k : ℕ ↦
      let x : R2 := (0 : ℝ) • dirE1 + (-((k : ℝ) + 1)) • dirE2
      (x 0) ^ 2 + Real.exp (x 1)) atTop (𝓝 0) :=
  (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_nat_add_one_r)).congr
    fun _ ↦ by dsimp only; simp

/-- **Example 4.3 (`\label{Example-4.3}`, lines 896–903)**: for `f(x₁, x₂) = x₁² + e^{x₂}` on
`Ω = ℝ²` and `u = (1, 0)`:
1. `inf_{ℝ²} f = 0`, `f(x) > 0` everywhere (`argmin_{ℝ²} f = ∅`), and `0 ∈ ∂ f(∞) = ℝ × {0}`.
2. `∂ f(∞; u) = ∅` and `N_Ω(∞; u) = {0}`, so both `\eqref{equ-n-6}` and `\eqref{equ-n-10}` hold.
3. For every `δ ≥ √2`, `inf_{V_δ(u)} f = 0` and `argmin_{V_δ(u)} f = ∅`, refuting `(Q)` for
   arbitrary `δ > 0`. -/
theorem example_4_3 :
    let f : R2 → ℝ := fun x ↦ (x 0) ^ 2 + Real.exp (x 1)
    (∀ x : R2, 0 < f x) ∧
      sInf (Set.range f) = 0 ∧
      sInf (Set.range (fun x : R2 ↦ (f x : EReal))) = 0 ∧
      (∀ x : R2, ¬ IsMinOn f Set.univ x) ∧
      limitingSubdiffAtInfinity (fun x : R2 ↦ (f x : EReal)) = {ξ : R2 | ξ 1 = 0} ∧
      (0 : R2) ∈ limitingSubdiffAtInfinity (fun x : R2 ↦ (f x : EReal)) ∧
      innerDirInfLimitingSubdiff (fun x : R2 ↦ (f x : EReal)) dirE1 = ∅ ∧
      innerDirInfNormalCone (Set.univ : Set R2) dirE1 = {0} ∧
      innerDirInfHorizonSubdiff (fun x : R2 ↦ (f x : EReal)) dirE1 ∩
        (-innerDirInfNormalCone (Set.univ : Set R2) dirE1) = {0} ∧
      (0 : R2) ∉ innerDirInfLimitingSubdiff (fun x : R2 ↦ (f x : EReal)) dirE1 +
        innerDirInfNormalCone (Set.univ : Set R2) dirE1 ∧
      (∀ δ : ℝ, Real.sqrt 2 ≤ δ →
        sInf (f '' dirCone δ dirE1) = 0 ∧
          ∀ x ∈ dirCone δ dirE1, ¬ IsMinOn f (dirCone δ dirE1) x) := by
  intro f
  have hfre_f : ∀ x : R2, innerFrechetSubdiff (fun z : R2 ↦ (f z : EReal)) x =
      {(2 * x 0) • dirE1 + (Real.exp (x 1)) • dirE2} := innerFrechetSubdiff_quadExp
  have hpos : ∀ x : R2, 0 < f x := fun x ↦ by
    dsimp [f]; linarith [sq_nonneg (x 0), Real.exp_pos (x 1)]
  have hbdd_univ : BddBelow (Set.range f) := ⟨0, by rintro _ ⟨x, rfl⟩; exact (hpos x).le⟩
  have hinf_real : sInf (Set.range f) = 0 := by
    refine le_antisymm ?_
      (le_csInf (Set.range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact (hpos x).le))
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := eventually_atTop.1 (mkR2_exp_neg_tendsto_zero.eventually (Iio_mem_nhds hε))
    exact (csInf_le hbdd_univ ⟨(0 : ℝ) • dirE1 + (-((N : ℝ) + 1)) • dirE2, rfl⟩).trans
      (by linarith [hN N le_rfl])
  have hinf_ereal : sInf (Set.range (fun x : R2 ↦ (f x : EReal))) = 0 := by
    refine le_antisymm ?_ (le_sInf (by rintro _ ⟨x, rfl⟩; exact EReal.coe_nonneg.2 (hpos x).le))
    refine le_of_forall_gt fun (a : EReal) ha ↦ ?_
    cases a with
    | bot => exact absurd ha not_lt_bot
    | top => exact (sInf_le (Set.mem_range.2 ⟨0, rfl⟩)).trans_lt (EReal.coe_lt_top (f 0))
    | coe r =>
      have hr : (0 : ℝ) < r := EReal.coe_lt_coe_iff.1 ha
      obtain ⟨N, hN⟩ := eventually_atTop.1 (mkR2_exp_neg_tendsto_zero.eventually (Iio_mem_nhds hr))
      let yN : R2 := (0 : ℝ) • dirE1 + (-((N : ℝ) + 1)) • dirE2
      have hmem : (f yN : EReal) ∈ Set.range (fun x : R2 ↦ (f x : EReal)) := ⟨yN, rfl⟩
      exact (sInf_le hmem).trans_lt (EReal.coe_lt_coe_iff.2 (hN N le_rfl))
  have hno_min : ∀ x : R2, ¬ IsMinOn f Set.univ x := fun x hmin ↦ by
    linarith [hpos x, hinf_real,
      le_csInf (Set.range_nonempty _) (by rintro _ ⟨y, rfl⟩; exact hmin (mem_univ y))]
  have hinf_sub : limitingSubdiffAtInfinity (fun x : R2 ↦ (f x : EReal)) =
      {ξ : R2 | ξ 1 = 0} := by
    ext ξ; rw [mem_limitingSubdiffAtInfinity_iff_exists_innerFrechetSubdiff]
    simp only [mem_ofPred_eq]; constructor
    · rintro ⟨x, ξs, hξs, hx_inf, hlim⟩
      have hξ_eq : ξs = fun k ↦ (2 * x k 0) • dirE1 + (Real.exp (x k 1)) • dirE2 :=
        funext fun k ↦ by have hk := hξs k; rwa [hfre_f, mem_singleton_iff] at hk
      have h0_lim : Tendsto (fun k ↦ 2 * x k 0) atTop (𝓝 (ξ 0)) :=
        (((EuclideanSpace.proj (0 : Fin 2)).continuous.tendsto ξ).comp hlim).congr fun k ↦ by
          simp [hξ_eq]
      have h1_lim : Tendsto (fun k ↦ Real.exp (x k 1)) atTop (𝓝 (ξ 1)) :=
        (((EuclideanSpace.proj (1 : Fin 2)).continuous.tendsto ξ).comp hlim).congr fun k ↦ by
          simp [hξ_eq]
      have hξ1_nn : 0 ≤ ξ 1 := ge_of_tendsto' h1_lim fun k ↦ (Real.exp_pos _).le
      by_contra hξ1_ne
      have hξ1_pos : 0 < ξ 1 := lt_of_le_of_ne hξ1_nn (Ne.symm hξ1_ne)
      have hx1_lim : Tendsto (fun k ↦ x k 1) atTop (𝓝 (Real.log (ξ 1))) :=
        ((Real.continuousAt_log hξ1_pos.ne').tendsto.comp h1_lim).congr fun k ↦
          Real.log_exp (x k 1)
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.1
        (h0_lim.eventually (Metric.ball_mem_nhds (ξ 0) one_pos))
      obtain ⟨N₂, hN₂⟩ := eventually_atTop.1
        (hx1_lim.eventually (Metric.ball_mem_nhds (Real.log (ξ 1)) one_pos))
      obtain ⟨N₃, hN₃⟩ := eventually_atTop.1
        (hx_inf.eventually (eventually_gt_atTop (|ξ 0| + 1 + |Real.log (ξ 1)| + 1)))
      let k := max N₁ (max N₂ N₃)
      have hb0 : |x k 0| ≤ |ξ 0| + 1 := by
        have h1 : |2 * x k 0 - ξ 0| < 1 := by
          simpa [Real.dist_eq] using Metric.mem_ball.1 (hN₁ k (le_max_left _ _))
        have h2 : |2 * x k 0| ≤ |ξ 0| + 1 := by linarith [abs_sub_abs_le_abs_sub (2 * x k 0) (ξ 0)]
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2; linarith [abs_nonneg (x k 0)]
      have hb1 : |x k 1| ≤ |Real.log (ξ 1)| + 1 := by
        have h1 : |x k 1 - Real.log (ξ 1)| < 1 := by
          simpa [Real.dist_eq] using Metric.mem_ball.1
            (hN₂ k ((le_max_left _ _).trans (le_max_right _ _)))
        linarith [abs_sub_abs_le_abs_sub (x k 1) (Real.log (ξ 1))]
      linarith [norm_le_abs_sum_r2 (x k), hN₃ k ((le_max_right _ _).trans (le_max_right _ _))]
    · intro hξ1
      let x : ℕ → R2 := fun k ↦ (ξ 0 / 2) • dirE1 + (-((k : ℝ) + 1)) • dirE2
      refine ⟨x, fun k ↦ (2 * x k 0) • dirE1 + (Real.exp (x k 1)) • dirE2,
        fun k ↦ by rw [hfre_f, mem_singleton_iff], ?_, ?_⟩
      · refine tendsto_atTop_mono (fun k ↦ ?_) tendsto_nat_add_one_r
        have h1 := PiLp.norm_apply_le (x k) 1
        simp only [x, PiLp.add_apply, PiLp.smul_apply, dirE1_apply_one, dirE2_apply_one,
          smul_eq_mul, mul_zero, zero_add, mul_one, Real.norm_eq_abs, abs_neg] at h1
        rwa [abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1)] at h1
      · have hexp0 : Tendsto (fun k : ℕ ↦ Real.exp (-((k : ℝ) + 1))) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_nat_add_one_r)
        have hξ_eq : ξ = (ξ 0) • dirE1 + (0 : ℝ) • dirE2 := by ext i; fin_cases i <;> simp [hξ1]
        have hfun : (fun k : ℕ ↦ (2 * x k 0) • dirE1 + (Real.exp (x k 1)) • dirE2) =
            fun k : ℕ ↦ (ξ 0) • dirE1 + (Real.exp (-((k : ℝ) + 1))) • dirE2 := by
          ext k i; fin_cases i <;> simp [x]; ring
        rw [hξ_eq, hfun]; exact tendsto_const_nhds.add (hexp0.smul_const dirE2)
  have hnorm_univ : innerDirInfNormalCone (Set.univ : Set R2) dirE1 = {0} :=
    innerDirInfNormalCone_univ norm_dirE1
  have hemp_dirE1 : innerDirInfLimitingSubdiff (fun x : R2 ↦ (f x : EReal)) dirE1 = ∅ := by
    simpa [f, one_smul] using innerDirInfLimitingSubdiff_quadExp_dirE1_pm (Or.inl rfl)
  have hqual_ex : innerDirInfHorizonSubdiff (fun x : R2 ↦ (f x : EReal)) dirE1 ∩
      (-innerDirInfNormalCone (Set.univ : Set R2) dirE1) = {0} := by
    refine Subset.antisymm (fun ξ hξ ↦ ?_) (singleton_subset_iff.2 ⟨?_, ?_⟩)
    · have h2 : -ξ ∈ innerDirInfNormalCone (Set.univ : Set R2) dirE1 := hξ.2
      rw [hnorm_univ, mem_singleton_iff, neg_eq_zero] at h2; exact mem_singleton_iff.2 h2
    · exact zero_mem_innerDirInfHorizonSubdiff
        (continuous_coe_real_ereal.comp (by continuity)).lowerSemicontinuous
        (fun _ ↦ EReal.coe_ne_bot _) norm_dirE1
        ((mem_asymptoticCone_iff_exists_seq_of_norm_eq_one norm_dirE1).2
          ⟨fun k ↦ ((k : ℝ) + 1) • dirE1, fun _ ↦ EReal.coe_ne_top _, tendsto_nat_add_one_r.congr
            fun k ↦ by rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_dirE1, mul_one],
            tendsto_const_nhds.congr fun k ↦ by
              have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
              rw [norm_smul, Real.norm_of_nonneg hk.le, norm_dirE1, mul_one,
                inv_smul_smul₀ hk.ne']⟩)
    · rw [Set.mem_neg, neg_zero, hnorm_univ]; exact mem_singleton 0
  have hreg_ex : (0 : R2) ∉ innerDirInfLimitingSubdiff (fun x : R2 ↦ (f x : EReal)) dirE1 +
      innerDirInfNormalCone (Set.univ : Set R2) dirE1 := by
    rw [hemp_dirE1, empty_add]; exact notMem_empty 0
  refine ⟨hpos, hinf_real, hinf_ereal, hno_min, hinf_sub, by rw [hinf_sub]; simp,
    hemp_dirE1, hnorm_univ, hqual_ex, hreg_ex, fun δ hδ ↦ ?_⟩
  have hcone_mem : ∀ k : ℕ,
      ((0 : ℝ) • dirE1 + (-((k : ℝ) + 1)) • dirE2 : R2) ∈ dirCone δ dirE1 := by
    intro k; let y : R2 := (0 : ℝ) • dirE1 + (-((k : ℝ) + 1)) • dirE2
    have hy_norm : ‖y‖ = (k : ℝ) + 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [y, PiLp.add_apply, PiLp.smul_apply, dirE1_apply_zero, dirE1_apply_one,
        dirE2_apply_zero, dirE2_apply_one, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add,
        Real.norm_eq_abs, abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        abs_neg, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
    have hdiff_norm : ‖‖dirE1‖ • y - ‖y‖ • dirE1‖ = Real.sqrt 2 * ((k : ℝ) + 1) := by
      rw [norm_dirE1, one_smul, hy_norm, ← sq_eq_sq₀ (norm_nonneg _) (by positivity),
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      simp only [y, zero_smul, zero_add, PiLp.sub_apply, PiLp.smul_apply, dirE1_apply_zero,
        dirE1_apply_one, dirE2_apply_zero, dirE2_apply_one, smul_eq_mul, mul_zero, sub_zero,
        mul_one, zero_sub, Real.norm_eq_abs, abs_neg,
        abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
      nlinarith [sq_nonneg ((k : ℝ) + 1)]
    rw [mem_dirCone_iff, hdiff_norm, hy_norm, norm_dirE1, mul_one]
    exact mul_le_mul_of_nonneg_right hδ (by positivity)
  have hcone_ne : (f '' dirCone δ dirE1).Nonempty := ⟨_, ⟨0, by simp, rfl⟩⟩
  have hbdd_cone : BddBelow (f '' dirCone δ dirE1) :=
    ⟨0, by rintro _ ⟨x, _, rfl⟩; exact (hpos x).le⟩
  have hinf_cone : sInf (f '' dirCone δ dirE1) = 0 := by
    refine le_antisymm ?_ (le_csInf hcone_ne (by rintro _ ⟨x, _, rfl⟩; exact (hpos x).le))
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := eventually_atTop.1 (mkR2_exp_neg_tendsto_zero.eventually (Iio_mem_nhds hε))
    exact (csInf_le hbdd_cone ⟨_, hcone_mem N, rfl⟩).trans (by linarith [hN N le_rfl])
  refine ⟨hinf_cone, fun x _ hmin ↦ ?_⟩
  linarith [hpos x, hinf_cone, le_csInf hcone_ne (by rintro _ ⟨y, hy, rfl⟩; exact hmin hy)]

end Example43

end Papers.arxiv_2510_09179
