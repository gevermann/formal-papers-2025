module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jens Göbel, Dario Dennstädt, Lukas Lanza,
   Karl Worthmann, Thomas Berger, Tobias Damm, "On Model Predictive Funnel Control with
   Equilibrium Endpoint Constraints", arXiv:2505.20090, https://arxiv.org/abs/2505.20090.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_20090.Defs
public import PaperLib.Analysis.ODE.NonautonomousPeano

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Exact Finite-Time Funnel Control (Lemma 3)

Direct proof of Lemma 3 (`Thm:ExactFunnelControl`, adapting Lanza 2024, Thm. 3.1) under standard
Lean axioms via `ODE.exists_isNonautODESolIco_of_compact_trap_of_continuousOn` and the high-gain
barrier contradiction, together with universal funnel invariance for all Carathéodory solutions on
`[0, ω)`, zero-equilibrium continuation on `[T, H]`, local absolute continuity and `L^∞` control
boundedness, and the standard admissible witnesses `α_c(s) = 2c/(1-s)` and `N(s) = s cos s`.
-/

namespace Papers.arxiv_2505_20090

open Filter Function intervalIntegral MeasureTheory Metric Set
open scoped InnerProductSpace Topology

public section

section AlphaNussbaum

/-- An admissible bijection `α : [0, 1) → [2c, ∞)` is strictly monotone on `[0, 1)`. -/
private lemma isAdmissibleAlpha_strictMonoOn {c : ℝ} {α : ℝ → ℝ}
    (hα : IsAdmissibleAlpha c α) : StrictMonoOn α (Ico 0 1) := by
  rw [isAdmissibleAlpha_iff] at hα
  have hcont := hα.1
  have hinj := hα.2.injOn
  have hmem0 : (0 : ℝ) ∈ Ico 0 1 := ⟨le_rfl, zero_lt_one⟩
  have himg := hα.2.image_eq
  have h0_eq : α 0 = 2 * c := by
    by_contra hne
    obtain ⟨s₀, hs₀_mem, hs₀_eq⟩ : ∃ s ∈ Ico (0 : ℝ) 1, α s = 2 * c := by
      have : (2 * c : ℝ) ∈ α '' Ico 0 1 := himg.symm ▸ (le_rfl : 2 * c ≤ 2 * c)
      simpa using this
    have hs₀_pos : 0 < s₀ :=
      lt_of_le_of_ne hs₀_mem.1 (by rintro rfl; exact hne hs₀_eq)
    have hα0_ge : 2 * c ≤ α 0 := hα.2.mapsTo hmem0
    obtain ⟨x, hx_mem, hx_gt⟩ : ∃ x ∈ Ico (0 : ℝ) 1, α 0 < α x := by
      have hmem_im : α 0 + 1 ∈ α '' Ico 0 1 := himg.symm ▸ show 2 * c ≤ α 0 + 1 by linarith
      rcases hmem_im with ⟨x, hx, hxeq⟩
      exact ⟨x, hx, by linarith⟩
    have hx_ne : x ≠ 0 := by rintro rfl; linarith
    have hx_pos : 0 < x := lt_of_le_of_ne hx_mem.1 hx_ne.symm
    rcases lt_trichotomy x s₀ with hxs | hxs | hsx
    · have hsub : Icc x s₀ ⊆ Ico 0 1 := fun z hz ↦
        ⟨hx_mem.1.trans hz.1, hz.2.trans_lt hs₀_mem.2⟩
      have hmid : α 0 ∈ Set.Icc (α s₀) (α x) := by
        rw [hs₀_eq]; exact ⟨hα0_ge, hx_gt.le⟩
      obtain ⟨y, hy_mem, hy_eq⟩ := intermediate_value_Icc' hxs.le (hcont.mono hsub) hmid
      have hy_ne0 : y ≠ 0 := by linarith [hy_mem.1, hx_pos]
      exact hy_ne0 (hinj (hsub hy_mem) hmem0 hy_eq)
    · have : α x = 2 * c := hxs ▸ hs₀_eq
      linarith [lt_of_le_of_ne hα0_ge (Ne.symm hne)]
    · have hsub : Icc s₀ x ⊆ Ico 0 1 := fun z hz ↦
        ⟨hs₀_mem.1.trans hz.1, hz.2.trans_lt hx_mem.2⟩
      have hmid : α 0 ∈ Set.Icc (α s₀) (α x) := by
        rw [hs₀_eq]; exact ⟨hα0_ge, hx_gt.le⟩
      obtain ⟨y, hy_mem, hy_eq⟩ := intermediate_value_Icc hsx.le (hcont.mono hsub) hmid
      have hy_ne0 : y ≠ 0 := by linarith [hy_mem.1, hs₀_pos]
      exact hy_ne0 (hinj (hsub hy_mem) hmem0 hy_eq)
  intro a ha b hb hab
  by_contra hnot
  have hle : α b ≤ α a := not_lt.mp hnot
  have hne : α b ≠ α a := fun heq ↦ hab.ne' (hinj hb ha heq)
  have hlt : α b < α a := lt_of_le_of_ne hle hne
  rcases eq_or_lt_of_le ha.1 with rfl | ha_pos
  · have h2c : 2 * c ≤ α b := hα.2.mapsTo hb
    linarith
  · have hmid : α b ∈ Set.Icc (α 0) (α a) := ⟨by rw [h0_eq]; exact hα.2.mapsTo hb, hlt.le⟩
    have hsub : Icc 0 a ⊆ Ico 0 1 := fun z hz ↦ ⟨hz.1, hz.2.trans_lt ha.2⟩
    obtain ⟨y, hy_mem, hy_eq⟩ := intermediate_value_Icc ha_pos.le (hcont.mono hsub) hmid
    have hy_ne : y ≠ b := by linarith [hy_mem.2, hab]
    exact hy_ne (hinj (hsub hy_mem) hb hy_eq)

/-- An admissible bijection `α : [0, 1) → [2c, ∞)` diverges to `+∞` as `s → 1⁻`. -/
private lemma isAdmissibleAlpha_tendsto_atTop {c : ℝ} {α : ℝ → ℝ}
    (hα : IsAdmissibleAlpha c α) : Tendsto α (𝓝[<] 1) atTop := by
  have hmono := isAdmissibleAlpha_strictMonoOn hα
  rw [isAdmissibleAlpha_iff] at hα
  rw [Filter.tendsto_atTop]
  intro M
  have hM' : max M (2 * c) ∈ α '' Ico 0 1 :=
    hα.2.image_eq.symm ▸ le_max_right M (2 * c)
  obtain ⟨s₀, hs₀, hs₀_eq⟩ := hM'
  filter_upwards [Ioo_mem_nhdsLT hs₀.2] with s hs
  have hs_mem : s ∈ Ico (0 : ℝ) 1 := ⟨hs₀.1.trans hs.1.le, hs.2⟩
  have hlt : α s₀ < α s := hmono hs₀ hs_mem hs.1
  linarith [le_max_left M (2 * c)]

/-- Extract a high-gain gain parameter `s*` satisfying both `|s*| > B` and the dissipation
estimate `⟨v, f(z, s* • v)⟩ ≤ -threshold` for all `z ∈ K` and `ν ≤ ‖v‖ ≤ 1`, using the given `ν`. -/
private lemma highGain_exists_large_dissipative_with {m : ℕ} [NeZero m]
    {f : StateVec m × StateVec m → StateVec m} (hf_cont : Continuous f)
    {ν : ℝ} (hν_pos : 0 < ν) (hν_lt : ν < 1)
    (hHG : ∀ K : Set (StateVec m), IsCompact K → ∀ M : ℝ, ∃ s : ℝ,
      ∀ z ∈ K, ∀ v : StateVec m, ν ≤ ‖v‖ → ‖v‖ ≤ 1 → M ≤ inner ℝ v (f (z, -(s • v))))
    {K : Set (StateVec m)} (hK : IsCompact K) (B threshold : ℝ) :
    ∃ sStar : ℝ, B < |sStar| ∧
      ∀ z ∈ K, ∀ v : StateVec m, ν ≤ ‖v‖ → ‖v‖ ≤ 1 →
        inner ℝ v (f (z, sStar • v)) ≤ -threshold := by
  by_cases hKne : K.Nonempty
  · let V : Set (StateVec m) := {v | ν ≤ ‖v‖ ∧ ‖v‖ ≤ 1}
    have hV_comp : IsCompact V := by
      have hcl : IsClosed V :=
        (isClosed_le continuous_const continuous_norm).inter
          (isClosed_le continuous_norm continuous_const)
      exact (isCompact_closedBall (0 : StateVec m) 1).of_isClosed_subset hcl
        (fun v hv ↦ by simpa [dist_zero_right] using hv.2)
    have hV_ne : V.Nonempty := by
      let i0 : Fin m := ⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩
      refine ⟨EuclideanSpace.single i0 1, ?_⟩
      change ν ≤ ‖EuclideanSpace.single i0 (1 : ℝ)‖ ∧ ‖EuclideanSpace.single i0 (1 : ℝ)‖ ≤ 1
      rw [PiLp.norm_single, norm_one]
      exact ⟨hν_lt.le, le_rfl⟩
    let D : Set (StateVec m × ℝ × StateVec m) := K ×ˢ (Icc (-|B|) |B| ×ˢ V)
    have hD_comp : IsCompact D := hK.prod (isCompact_Icc.prod hV_comp)
    let Φ : StateVec m × ℝ × StateVec m → ℝ :=
      fun p ↦ inner ℝ p.2.2 (f (p.1, -(p.2.1 • p.2.2)))
    have hΦ_cont : Continuous Φ :=
      Continuous.inner (continuous_snd.comp continuous_snd)
        (hf_cont.comp (continuous_fst.prodMk
          (((continuous_fst.comp continuous_snd).smul
            (continuous_snd.comp continuous_snd)).neg)))
    obtain ⟨M₀, hM₀⟩ := hD_comp.exists_bound_of_continuousOn hΦ_cont.continuousOn
    let M : ℝ := max (M₀ + 1) threshold
    obtain ⟨sStar, hsStar⟩ := hHG K hK M
    have hBs : |B| < |sStar| := by
      by_contra hle
      push Not at hle
      obtain ⟨z₀, hz₀⟩ := hKne
      obtain ⟨v₀, hv₀⟩ := hV_ne
      have hmem : (z₀, sStar, v₀) ∈ D := ⟨hz₀, abs_le.mp hle, hv₀⟩
      have h1 : ‖Φ (z₀, sStar, v₀)‖ ≤ M₀ := hM₀ _ hmem
      have h2 : M ≤ Φ (z₀, sStar, v₀) := hsStar z₀ hz₀ v₀ hv₀.1 hv₀.2
      have h3 : Φ (z₀, sStar, v₀) ≤ ‖Φ (z₀, sStar, v₀)‖ := Real.le_norm_self _
      have h4 : M₀ + 1 ≤ M := le_max_left _ _
      linarith
    refine ⟨sStar, (le_abs_self B).trans_lt hBs, fun z hz v hv_lo hv_hi ↦ ?_⟩
    have hval := hsStar z hz (-v) (by simpa only [norm_neg] using hv_lo)
      (by simpa only [norm_neg] using hv_hi)
    have heq : inner ℝ (-v) (f (z, -(sStar • (-v)))) = -inner ℝ v (f (z, sStar • v)) := by
      rw [smul_neg, neg_neg, inner_neg_left]
    rw [heq] at hval
    have hthr : threshold ≤ M := le_max_right _ _
    linarith
  · rw [not_nonempty_iff_eq_empty] at hKne
    refine ⟨max (|B| + 1) 1, ?_, fun z hz ↦ ?_⟩
    · calc B ≤ |B| := le_abs_self B
        _ < |B| + 1 := lt_add_one _
        _ ≤ max (|B| + 1) 1 := le_max_left _ _
        _ ≤ |max (|B| + 1) 1| := le_abs_self _
    · rw [hKne] at hz; exact False.elim hz

private lemma exists_gt_of_isAdmissibleNussbaum_eq {N : ℝ → ℝ} (hN : IsAdmissibleNussbaum N)
    {k₀ B sStar : ℝ} (hB : ∀ s ∈ Icc 0 k₀, ‖N s‖ ≤ B) (hsStar : B < |sStar|) :
    ∃ kStar : ℝ, k₀ < kStar ∧ N kStar = sStar := by
  rw [isAdmissibleNussbaum_iff] at hN
  obtain ⟨kStar, hkStar_nn, hkStar_eq⟩ := hN.2 (mem_univ sStar)
  refine ⟨kStar, ?_, hkStar_eq⟩
  by_contra hle
  push Not at hle
  have h1 : ‖N kStar‖ ≤ B := hB kStar ⟨hkStar_nn, hle⟩
  rw [hkStar_eq, Real.norm_eq_abs] at h1
  linarith

private lemma continuousOn_of_isCaratheodorySolIco {m : ℕ}
    {f : StateVec m × StateVec m → StateVec m} {u : ℝ → StateVec m}
    {ω : ℝ} {y : ℝ → StateVec m}
    (hy : IsCaratheodorySolIco f u 0 ω y) : ContinuousOn y (Ico 0 ω) := by
  rw [isCaratheodorySolIco_iff] at hy
  intro t ht
  obtain ⟨b, hb_gt, hb_lt⟩ : ∃ b, t < b ∧ b < ω := exists_between ht.2
  have hsol_b := hy b ⟨ht.1.trans_lt hb_gt, hb_lt⟩
  rw [isCaratheodorySolOn_iff] at hsol_b
  have hmem : Icc 0 b ∈ 𝓝[Ico 0 ω] t :=
    mem_nhdsWithin.mpr ⟨Iio b, isOpen_Iio, hb_gt, fun s hs ↦ ⟨hs.2.1, hs.1.le⟩⟩
  exact (hsol_b.1 t ⟨ht.1, hb_gt.le⟩).mono_of_mem_nhdsWithin hmem

end AlphaNussbaum

section ClosedLoopInvariance

/-- **Universal strict funnel invariance** for any half-open Carathéodory solution `y` on
`[0, ω)` (`0 < ω ≤ T`) of a system in class `𝒮` under the exact funnel feedback law `u(t)`:
if `‖y t‖ < c * (T - t)` for all `t ∈ [0, ω)`, then there exists
`θ < 1` (depending on `ω` and `y`) such that `‖y t‖ ≤ θ * (c * (T - t))` on `[0, ω)`. -/
theorem exactFunnel_subfunnel_bound {m : ℕ}
    {f : StateVec m × StateVec m → StateVec m} (hf : InSystemClassS f)
    {c T ω : ℝ} (hc : 0 < c) (hω_pos : 0 < ω) (hω_le : ω ≤ T)
    {α N : ℝ → ℝ} (hα : IsAdmissibleAlpha c α) (hN : IsAdmissibleNussbaum N)
    {y : ℝ → StateVec m}
    (hy_sol : IsCaratheodorySolIco f (fun t ↦ funnelFeedback N α c T t (y t)) 0 ω y)
    (hy_fun : ∀ t ∈ Ico 0 ω, ‖y t‖ < funnelBoundary c T t) :
    ∃ θ : ℝ, θ < 1 ∧ ∀ t ∈ Ico 0 ω, ‖y t‖ ≤ θ * funnelBoundary c T t := by
  by_cases hm : m = 0
  · subst hm
    refine ⟨1 / 2, by norm_num, fun t ht ↦ ?_⟩
    have hy0 : y t = 0 := Subsingleton.elim _ _
    rw [hy0, norm_zero]
    have hφ : 0 < funnelBoundary c T t := (norm_nonneg (y t)).trans_lt (hy_fun t ht)
    positivity
  have : NeZero m := ⟨hm⟩
  have hy_cont : ContinuousOn y (Ico 0 ω) := continuousOn_of_isCaratheodorySolIco hy_sol
  rw [inSystemClassS_iff, highGainProperty_iff] at hf
  have hα_full := hα
  rw [isAdmissibleAlpha_iff] at hα
  have hN_full := hN
  rw [isAdmissibleNussbaum_iff] at hN
  rw [isCaratheodorySolIco_iff] at hy_sol
  set φ : ℝ → ℝ := funnelBoundary c T
  let e : ℝ → StateVec m := fun t ↦ (φ t)⁻¹ • y t
  have hφ_pos : ∀ t ∈ Ico 0 ω, 0 < φ t := fun t ht ↦
    (norm_nonneg (y t)).trans_lt (hy_fun t ht)
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (-c) t := fun t ↦ by
    have h : φ = fun s ↦ c * (T - s) := funext fun s ↦ funnelBoundary_apply c T s
    rw [h]
    have hsub : HasDerivAt (fun s : ℝ ↦ T - s) (-1) t := by
      have h1 := (hasDerivAt_id t).const_sub T
      simpa only [zero_sub, id_eq] using h1
    simpa only [mul_neg, mul_one] using hsub.const_mul c
  have he_norm_lt : ∀ t ∈ Ico 0 ω, ‖e t‖ < 1 := fun t ht ↦ by
    dsimp only [e]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hφ_pos t ht))]
    calc (φ t)⁻¹ * ‖y t‖
      _ < (φ t)⁻¹ * φ t := mul_lt_mul_of_pos_left (hy_fun t ht) (inv_pos.mpr (hφ_pos t ht))
      _ = 1 := inv_mul_cancel₀ (hφ_pos t ht).ne'
  have he_cont : ContinuousOn e (Ico 0 ω) := fun t ht ↦
    (((continuousAt_inv₀ (hφ_pos t ht).ne').comp (hφ_deriv t).continuousAt).continuousWithinAt).smul
      (hy_cont t ht)
  have hK_comp : IsCompact (closedBall (0 : StateVec m) (c * T)) := isCompact_closedBall _ _
  by_contra hno
  push Not at hno
  have hsup_ge : ∀ θ < 1, ∃ t ∈ Ico 0 ω, θ ≤ ‖e t‖ := fun θ hθ ↦ by
    obtain ⟨t, ht, hgt⟩ := hno θ hθ
    refine ⟨t, ht, ?_⟩
    dsimp only [e]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hφ_pos t ht)), inv_mul_eq_div]
    exact (le_div_iff₀ (hφ_pos t ht)).mpr hgt.le
  let k : ℝ → ℝ := fun t ↦ α (‖e t‖ ^ 2)
  have hk_cont : ContinuousOn k (Ico 0 ω) := fun t ht ↦ by
    have hsq : ‖e t‖ ^ 2 ∈ Ico (0 : ℝ) 1 :=
      ⟨sq_nonneg _, (sq_lt_one_iff₀ (norm_nonneg _)).mpr (he_norm_lt t ht)⟩
    have hcont_sq : ContinuousWithinAt (fun s ↦ ‖e s‖ ^ 2) (Ico 0 ω) t :=
      (he_cont t ht).norm.pow 2
    have hmaps : MapsTo (fun s ↦ ‖e s‖ ^ 2) (Ico 0 ω) (Ico 0 1) := fun s hs ↦
      ⟨sq_nonneg _, (sq_lt_one_iff₀ (norm_nonneg _)).mpr (he_norm_lt s hs)⟩
    exact ContinuousWithinAt.comp (f := fun s ↦ ‖e s‖ ^ 2) (g := α) (hα.1 _ hsq) hcont_sq hmaps
  have h0_mem : (0 : ℝ) ∈ Ico 0 ω := ⟨le_rfl, hω_pos⟩
  obtain ⟨ν, hν_pos, hν_lt, hHG⟩ := hf.1.2
  let k₀ : ℝ := max (k 0) (α (ν ^ 2))
  have hk₀_nonneg : 0 ≤ k₀ := by
    have h0_sq : ‖e 0‖ ^ 2 ∈ Ico (0 : ℝ) 1 :=
      ⟨sq_nonneg _, (sq_lt_one_iff₀ (norm_nonneg _)).mpr (he_norm_lt 0 h0_mem)⟩
    have hα0 : 2 * c ≤ k 0 := hα.2.mapsTo h0_sq
    linarith [le_max_left (k 0) (α (ν ^ 2))]
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hN.1.mono fun s (hs : s ∈ Icc 0 k₀) ↦ hs.1)
  obtain ⟨sStar, hBs, hsStar⟩ :=
    highGain_exists_large_dissipative_with hf.1.1 hν_pos hν_lt hHG hK_comp B (c + 1)
  obtain ⟨kStar, hkStar_gt, hkStar_eq⟩ := exists_gt_of_isAdmissibleNussbaum_eq hN_full hB hBs
  have hk_reaches : ∃ t₁ ∈ Ico 0 ω, kStar < k t₁ := by
    have htend := isAdmissibleAlpha_tendsto_atTop hα_full
    rw [Filter.tendsto_atTop] at htend
    obtain ⟨δ, hδ_lt, hδ_prop⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (htend (kStar + 1))
    have hmax_lt : max δ 0 < 1 := max_lt hδ_lt zero_lt_one
    let r₁ : ℝ := (1 + max δ 0) / 2
    have hr₁_gt : δ < r₁ := by
      dsimp only [r₁]
      linarith [le_max_left δ 0, hδ_lt]
    have hr₁_lt : r₁ < 1 := by
      dsimp only [r₁]
      linarith [hmax_lt]
    have hr₁_nn : 0 ≤ r₁ := by
      dsimp only [r₁]
      linarith [le_max_right δ 0]
    have hsqrt_lt : Real.sqrt r₁ < 1 := by
      rw [Real.sqrt_lt' zero_lt_one, one_pow]
      exact hr₁_lt
    obtain ⟨t₂, ht₂, he₂⟩ := hsup_ge (Real.sqrt r₁) hsqrt_lt
    have hsq_mem : ‖e t₂‖ ^ 2 ∈ Ioo δ 1 := by
      refine ⟨?_, (sq_lt_one_iff₀ (norm_nonneg _)).mpr (he_norm_lt t₂ ht₂)⟩
      calc δ < r₁ := hr₁_gt
        _ = (Real.sqrt r₁) ^ 2 := (Real.sq_sqrt hr₁_nn).symm
        _ ≤ ‖e t₂‖ ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg r₁]) he₂
    exact ⟨t₂, ht₂, by linarith [show kStar + 1 ≤ α (‖e t₂‖ ^ 2) from hδ_prop hsq_mem]⟩
  obtain ⟨t₁, ht₁, hk₁_gt⟩ := hk_reaches
  have hk_ivt : ∃ t₀ ∈ Icc 0 t₁, k t₀ = kStar := by
    have hsub : Icc 0 t₁ ⊆ Ico 0 ω := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht₁.2⟩
    have hmid : kStar ∈ Set.Icc (k 0) (k t₁) :=
      ⟨(le_max_left (k 0) (α (ν ^ 2))).trans hkStar_gt.le, hk₁_gt.le⟩
    exact intermediate_value_Icc ht₁.1 (hk_cont.mono hsub) hmid
  let hitSet : Set ℝ := {t ∈ Icc 0 t₁ | kStar ≤ k t}
  have hitSet_ne : hitSet.Nonempty := by
    obtain ⟨t₀, ht₀, hkt₀⟩ := hk_ivt
    exact ⟨t₀, ht₀, hkt₀.symm.le⟩
  have hitSet_bdd : BddBelow hitSet := ⟨0, fun _ h ↦ h.1.1⟩
  let tStar : ℝ := sInf hitSet
  have hsub₁ : Icc 0 t₁ ⊆ Ico 0 ω := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht₁.2⟩
  have hhit_closed : IsClosed hitSet :=
    (hk_cont.mono hsub₁).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have htStar_mem : tStar ∈ hitSet := hhit_closed.csInf_mem hitSet_ne hitSet_bdd
  have htStar_pos : 0 < tStar := by
    refine lt_of_le_of_ne htStar_mem.1.1 ?_
    rintro h0
    have hk0 : kStar ≤ k 0 := h0 ▸ htStar_mem.2
    linarith [le_max_left (k 0) (α (ν ^ 2))]
  have htStar_lt : tStar < ω := htStar_mem.1.2.trans_lt ht₁.2
  have htStar_Ico : tStar ∈ Ico 0 ω := ⟨htStar_pos.le, htStar_lt⟩
  have hkt_le_on : ∀ t ∈ Ico 0 tStar, k t < kStar := fun t ht ↦ by
    by_contra hge
    push Not at hge
    have hmem : t ∈ hitSet := ⟨⟨ht.1, ht.2.le.trans htStar_mem.1.2⟩, hge⟩
    exact absurd (csInf_le hitSet_bdd hmem) (not_le.mpr ht.2)
  have hktStar_eq : k tStar = kStar := by
    refine le_antisymm ?_ htStar_mem.2
    have hlim : Tendsto k (𝓝[<] tStar) (𝓝 (k tStar)) := by
      have hle_f : 𝓝[<] tStar ≤ 𝓝[Ico 0 ω] tStar :=
        le_inf inf_le_left (le_principal_iff.mpr
          (mem_of_superset (Ioo_mem_nhdsLT htStar_pos) fun s hs ↦
            ⟨hs.1.le, hs.2.trans htStar_lt⟩))
      exact (hk_cont tStar htStar_Ico).tendsto.mono_left hle_f
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT htStar_pos] with t ht
    exact (hkt_le_on t ⟨ht.1.le, ht.2⟩).le
  have hmono_α := isAdmissibleAlpha_strictMonoOn hα_full
  have he_sq_tStar : ν ^ 2 < ‖e tStar‖ ^ 2 := by
    have hν_sq_mem : ν ^ 2 ∈ Ico (0 : ℝ) 1 :=
      ⟨sq_nonneg _, (sq_lt_one_iff₀ hν_pos.le).mpr hν_lt⟩
    have ht_sq_mem : ‖e tStar‖ ^ 2 ∈ Ico (0 : ℝ) 1 :=
      ⟨sq_nonneg _, (sq_lt_one_iff₀ (norm_nonneg _)).mpr (he_norm_lt tStar htStar_Ico)⟩
    have hα_lt : α (ν ^ 2) < α (‖e tStar‖ ^ 2) := by
      change α (ν ^ 2) < k tStar
      rw [hktStar_eq]
      exact (le_max_right (k 0) (α (ν ^ 2))).trans_lt hkStar_gt
    by_contra hle
    push Not at hle
    rcases hle.eq_or_lt with heq | hlt
    · rw [heq] at hα_lt; exact lt_irrefl _ hα_lt
    · exact absurd (hmono_α ht_sq_mem hν_sq_mem hlt) (not_lt.mpr hα_lt.le)
  have he_ge_ν : ν ≤ ‖e tStar‖ := by
    by_contra hlt
    push Not at hlt
    have h1 : ‖e tStar‖ ^ 2 < ν ^ 2 := sq_lt_sq' (by linarith [norm_nonneg (e tStar)]) hlt
    linarith
  have he_lt_one : ‖e tStar‖ ≤ 1 := (he_norm_lt tStar htStar_Ico).le
  have he_sq_ge_on : ∀ t ∈ Ico 0 tStar, ‖e t‖ ^ 2 < ‖e tStar‖ ^ 2 := fun t ht ↦ by
    have hlt_k : α (‖e t‖ ^ 2) < α (‖e tStar‖ ^ 2) := by
      change k t < k tStar
      rw [hktStar_eq]; exact hkt_le_on t ht
    have hlt_ω : t < ω := ht.2.trans htStar_lt
    have ht_sq : ‖e t‖ ^ 2 ∈ Ico (0 : ℝ) 1 :=
      ⟨sq_nonneg _, (sq_lt_one_iff₀ (norm_nonneg _)).mpr (he_norm_lt t ⟨ht.1, hlt_ω⟩)⟩
    have hs_sq : ‖e tStar‖ ^ 2 ∈ Ico (0 : ℝ) 1 :=
      ⟨sq_nonneg _, (sq_lt_one_iff₀ (norm_nonneg _)).mpr (he_norm_lt tStar htStar_Ico)⟩
    by_contra hle
    push Not at hle
    rcases hle.eq_or_lt with heq | hlt
    · rw [heq] at hlt_k; exact lt_irrefl _ hlt_k
    · exact absurd (hmono_α hs_sq ht_sq hlt) (not_lt.mpr hlt_k.le)
  obtain ⟨b, hb_gt, hb_lt⟩ : ∃ b, tStar < b ∧ b < ω := exists_between htStar_lt
  have hsol_b := hy_sol b ⟨htStar_pos.trans hb_gt, hb_lt⟩
  rw [isCaratheodorySolOn_iff] at hsol_b
  let u_cl : ℝ → StateVec m := fun t ↦ funnelFeedback N α c T t (y t)
  have hu_cont : ContinuousOn u_cl (Ico 0 ω) := fun t ht ↦ by
    have hcongr : EqOn u_cl (fun s ↦ (N (k s)) • e s) (Ico 0 ω) := fun s hs ↦ by
      have hsT : s < T := hs.2.trans_le hω_le
      simp only [u_cl, funnelFeedback_apply_of_lt N α hsT (y s), e, k, φ]
      have hdiv : ‖y s‖ ^ 2 / funnelBoundary c T s ^ 2 =
          ‖(funnelBoundary c T s)⁻¹ • y s‖ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hφ_pos s hs)), mul_pow, inv_pow]
        ring
      rw [hdiv, smul_smul, div_eq_mul_inv]
    have hN_cont : ContinuousWithinAt (fun s ↦ N (k s)) (Ico 0 ω) t := by
      have hk_nn : k t ∈ Ici (0 : ℝ) := by
        have hsq : ‖e t‖ ^ 2 ∈ Ico (0 : ℝ) 1 :=
          ⟨sq_nonneg _, (sq_lt_one_iff₀ (norm_nonneg _)).mpr (he_norm_lt t ht)⟩
        exact hα.2.mapsTo hsq |>.trans' (by linarith [hc] : (0 : ℝ) ≤ 2 * c)
      have hmaps : MapsTo k (Ico 0 ω) (Ici 0) := fun s hs ↦ by
        have hsq : ‖e s‖ ^ 2 ∈ Ico (0 : ℝ) 1 :=
          ⟨sq_nonneg _, (sq_lt_one_iff₀ (norm_nonneg _)).mpr (he_norm_lt s hs)⟩
        exact (hα.2.mapsTo hsq).trans' (by linarith [hc] : (0 : ℝ) ≤ 2 * c)
      exact (hN.1 (k t) hk_nn).comp (hk_cont t ht) hmaps
    have hprod_cont : ContinuousWithinAt (fun s ↦ (N (k s)) • e s) (Ico 0 ω) t :=
      hN_cont.smul (he_cont t ht)
    exact hprod_cont.congr hcongr (hcongr ht)
  have hrhs_cont : ContinuousOn (fun s ↦ f (y s, u_cl s)) (Ico 0 ω) :=
    hf.1.1.continuousOn.comp (hy_cont.prodMk hu_cont) fun _ _ ↦ mem_univ _
  have hy_deriv_tStar : HasDerivAt y (f (y tStar, u_cl tStar)) tStar := by
    have hsub : Icc 0 b ⊆ Ico 0 ω := Icc_subset_Ico_right hb_lt
    have h0b_le : (0 : ℝ) ≤ b := htStar_pos.le.trans hb_gt.le
    have hint_b : IntervalIntegrable (fun s ↦ f (y s, u_cl s)) volume 0 b :=
      (hrhs_cont.mono hsub).intervalIntegrable_of_Icc h0b_le
    have hprim_d : HasDerivAt (fun τ ↦ y 0 + ∫ s in (0 : ℝ)..τ, f (y s, u_cl s))
        (f (y tStar, u_cl tStar)) tStar := by
      have htStar_nhds_Icc : (Icc 0 b) ∈ 𝓝 tStar := Icc_mem_nhds htStar_pos hb_gt
      have htStar_nhds_Ico : (Ico 0 ω) ∈ 𝓝 tStar := Ico_mem_nhds htStar_pos htStar_lt
      have hmeas : StronglyMeasurableAtFilter (fun s ↦ f (y s, u_cl s)) (𝓝 tStar) volume :=
        ⟨Icc 0 b, htStar_nhds_Icc, (hrhs_cont.mono hsub).aestronglyMeasurable measurableSet_Icc⟩
      have hsub_t : uIcc 0 tStar ⊆ uIcc 0 b := by
        rw [uIcc_of_le htStar_pos.le, uIcc_of_le h0b_le]
        exact Icc_subset_Icc_right hb_gt.le
      have hd := intervalIntegral.integral_hasDerivAt_right
        (hint_b.mono_set hsub_t) hmeas ((hrhs_cont tStar htStar_Ico).continuousAt htStar_nhds_Ico)
      exact hd.const_add (y 0)
    refine hprim_d.congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds htStar_pos hb_gt] with τ hτ
    exact hsol_b.2.2 τ hτ
  have he_deriv_tStar :
      HasDerivAt e ((φ tStar)⁻¹ • f (y tStar, u_cl tStar) + (c / φ tStar) • e tStar) tStar := by
    have hinv_d : HasDerivAt (fun t ↦ (φ t)⁻¹) (-(-c) / φ tStar ^ 2) tStar :=
      HasDerivAt.inv (hφ_deriv tStar) (hφ_pos tStar htStar_Ico).ne'
    have hprod := HasDerivAt.smul hinv_d hy_deriv_tStar
    have hderiv_eq : (φ tStar)⁻¹ • f (y tStar, u_cl tStar) + (-(-c) / φ tStar ^ 2) • y tStar =
        (φ tStar)⁻¹ • f (y tStar, u_cl tStar) + (c / φ tStar) • e tStar := by
      have hφne := (hφ_pos tStar htStar_Ico).ne'
      simp only [e, smul_smul]
      congr 1
      congr 1
      field_simp [hφne]
    exact hprod.congr_deriv hderiv_eq
  have hnorm_sq_deriv : HasDerivAt (fun t ↦ ‖e t‖ ^ 2)
      ((2 / φ tStar) * (inner ℝ (e tStar) (f (y tStar, u_cl tStar)) + c * ‖e tStar‖ ^ 2))
      tStar := by
    have hsq_eq : (fun t ↦ ‖e t‖ ^ 2) = fun t ↦ inner ℝ (e t) (e t) := by
      ext t; exact (real_inner_self_eq_norm_sq _).symm
    rw [hsq_eq]
    have hd := he_deriv_tStar.inner ℝ he_deriv_tStar
    have hsimp :
        inner ℝ (e tStar) ((φ tStar)⁻¹ • f (y tStar, u_cl tStar) + (c / φ tStar) • e tStar) +
        inner ℝ ((φ tStar)⁻¹ • f (y tStar, u_cl tStar) + (c / φ tStar) • e tStar) (e tStar) =
        (2 / φ tStar) * (inner ℝ (e tStar) (f (y tStar, u_cl tStar)) + c * ‖e tStar‖ ^ 2) := by
      generalize e tStar = e0
      rw [inner_add_right, inner_add_left, real_inner_smul_right, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, real_inner_comm (f (y tStar, u_cl tStar)) e0]
      have hφne := (hφ_pos tStar htStar_Ico).ne'
      field_simp [hφne]
      ring
    exact hd.congr_deriv hsimp
  have hderiv_nonneg :
      0 ≤ (2 / φ tStar) * (inner ℝ (e tStar) (f (y tStar, u_cl tStar)) + c * ‖e tStar‖ ^ 2) := by
    have hle_lim : ∀ᶠ t in 𝓝[<] tStar,
        (‖e t‖ ^ 2 - ‖e tStar‖ ^ 2) / (t - tStar) ≥ 0 := by
      filter_upwards [Ioo_mem_nhdsLT htStar_pos] with t ht
      have hnum : ‖e t‖ ^ 2 - ‖e tStar‖ ^ 2 < 0 :=
        sub_neg.mpr (he_sq_ge_on t ⟨ht.1.le, ht.2⟩)
      have hden : t - tStar < 0 := sub_neg.mpr ht.2
      exact div_nonneg_of_nonpos hnum.le hden.le
    have htend_slope : Tendsto (fun t ↦ (‖e t‖ ^ 2 - ‖e tStar‖ ^ 2) / (t - tStar))
        (𝓝[<] tStar)
        (𝓝 ((2 / φ tStar) *
          (inner ℝ (e tStar) (f (y tStar, u_cl tStar)) + c * ‖e tStar‖ ^ 2))) := by
      rw [hasDerivAt_iff_tendsto_slope] at hnorm_sq_deriv
      have heq_slope : slope (fun t ↦ ‖e t‖ ^ 2) tStar =
          fun t ↦ (‖e t‖ ^ 2 - ‖e tStar‖ ^ 2) / (t - tStar) := by
        ext t; simp [slope_def_field]
      rw [heq_slope] at hnorm_sq_deriv
      exact hnorm_sq_deriv.mono_left (nhdsWithin_mono tStar fun _ hs ↦ ne_of_lt hs)
    exact ge_of_tendsto htend_slope hle_lim
  have hy_mem_K : y tStar ∈ closedBall (0 : StateVec m) (c * T) := by
    rw [mem_closedBall, dist_zero_right]
    have hlt := hy_fun tStar htStar_Ico
    have hφ_le : φ tStar ≤ c * T := by
      dsimp only [φ]
      rw [funnelBoundary_apply]
      nlinarith [htStar_pos.le, hc]
    linarith
  have hu_eq : u_cl tStar = sStar • e tStar := by
    have htT : tStar < T := htStar_lt.trans_le hω_le
    simp only [u_cl, funnelFeedback_apply_of_lt N α htT (y tStar)]
    have hdiv : ‖y tStar‖ ^ 2 / funnelBoundary c T tStar ^ 2 = ‖e tStar‖ ^ 2 := by
      dsimp only [e, φ]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hφ_pos tStar htStar_Ico)),
        mul_pow, inv_pow]
      ring
    change (N (α (‖y tStar‖ ^ 2 / funnelBoundary c T tStar ^ 2)) / φ tStar) • y tStar = _
    rw [hdiv]
    change (N (k tStar) / φ tStar) • y tStar = _
    rw [hktStar_eq, hkStar_eq, div_eq_mul_inv, mul_smul]
  have hdiss : inner ℝ (e tStar) (f (y tStar, u_cl tStar)) ≤ -(c + 1) := by
    rw [hu_eq]
    exact hsStar (y tStar) hy_mem_K (e tStar) he_ge_ν he_lt_one
  have hneg_rhs : inner ℝ (e tStar) (f (y tStar, u_cl tStar)) + c * ‖e tStar‖ ^ 2 < 0 := by
    have hcsq : c * ‖e tStar‖ ^ 2 ≤ c := by
      have h1 : ‖e tStar‖ ^ 2 ≤ 1 := by
        rw [sq_le_one_iff_abs_le_one, abs_of_nonneg (norm_nonneg _)]
        exact he_lt_one
      nlinarith
    linarith
  have h2φ_pos : 0 < 2 / φ tStar := div_pos zero_lt_two (hφ_pos tStar htStar_Ico)
  have hneg_prod : (2 / φ tStar) *
      (inner ℝ (e tStar) (f (y tStar, u_cl tStar)) + c * ‖e tStar‖ ^ 2) < 0 :=
    mul_neg_of_pos_of_neg h2φ_pos hneg_rhs
  linarith

/-- Bridge from `ODE.IsNonautODESolIco` on the funnel domain `Ω` to `IsCaratheodorySolIco`. -/
private lemma isCaratheodorySolIco_of_isNonautODESolIco {m : ℕ}
    {f : StateVec m × StateVec m → StateVec m} {N α : ℝ → ℝ} {c T ω : ℝ}
    {y₀ : StateVec m} {y : ℝ → StateVec m}
    (hΩf : ContinuousOn (uncurry fun t z ↦ f (z, funnelFeedback N α c T t z))
      {p : ℝ × StateVec m | p.1 < T ∧ ‖p.2‖ < funnelBoundary c T p.1})
    (hsol : ODE.IsNonautODESolIco (fun t z ↦ f (z, funnelFeedback N α c T t z))
      {p : ℝ × StateVec m | p.1 < T ∧ ‖p.2‖ < funnelBoundary c T p.1} 0 ω y₀ y) :
    IsCaratheodorySolIco f (fun t ↦ funnelFeedback N α c T t (y t)) 0 ω y := by
  rw [isCaratheodorySolIco_iff]
  intro b hb
  rw [isCaratheodorySolOn_iff]
  refine ⟨hsol.continuousOn.mono (Icc_subset_Ico_right hb.2), fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have ht_mem : t ∈ Ico 0 ω := ⟨ht.1, ht.2.trans_lt hb.2⟩
    exact hsol.intervalIntegrable hΩf ht_mem
  · have ht_mem : t ∈ Ico 0 ω := ⟨ht.1, ht.2.trans_lt hb.2⟩
    simpa only [hsol.apply_zero] using hsol.eq_add_intervalIntegral hΩf ht_mem

/-- Continuity of the closed-loop funnel vector field `(t, z) ↦ f(z, funnelFeedback N α c T t z)`
on the open funnel domain `Ω = {(t, z) | t < T ∧ ‖z‖ < c * (T - t)}`. -/
private lemma continuousOn_funnelVectorField {m : ℕ}
    {f : StateVec m × StateVec m → StateVec m} (hf : Continuous f)
    {c T : ℝ} (hc : 0 < c) {α N : ℝ → ℝ}
    (hα : IsAdmissibleAlpha c α) (hN : IsAdmissibleNussbaum N) :
    ContinuousOn (uncurry fun t z ↦ f (z, funnelFeedback N α c T t z))
      {p : ℝ × StateVec m | p.1 < T ∧ ‖p.2‖ < funnelBoundary c T p.1} := by
  rw [isAdmissibleAlpha_iff] at hα
  rw [isAdmissibleNussbaum_iff] at hN
  let Ω : Set (ℝ × StateVec m) := {p | p.1 < T ∧ ‖p.2‖ < funnelBoundary c T p.1}
  have hφ_pos : ∀ p ∈ Ω, 0 < funnelBoundary c T p.1 := fun p hp ↦
    (norm_nonneg p.2).trans_lt hp.2
  have hφ_cont : Continuous (fun p : ℝ × StateVec m ↦ funnelBoundary c T p.1) := by
    have heq : (fun p : ℝ × StateVec m ↦ funnelBoundary c T p.1) = fun p ↦ c * (T - p.1) :=
      funext fun p ↦ funnelBoundary_apply c T p.1
    rw [heq]
    exact continuous_const.mul (continuous_const.sub continuous_fst)
  have h_inv_cont : ContinuousOn (fun p : ℝ × StateVec m ↦ (funnelBoundary c T p.1)⁻¹) Ω :=
    hφ_cont.continuousOn.inv₀ fun p hp ↦ (hφ_pos p hp).ne'
  have h_e_cont : ContinuousOn (fun p : ℝ × StateVec m ↦ (funnelBoundary c T p.1)⁻¹ • p.2) Ω :=
    h_inv_cont.smul continuous_snd.continuousOn
  have h_ratio_lt : ∀ p ∈ Ω, ‖p.2‖ ^ 2 / funnelBoundary c T p.1 ^ 2 ∈ Ico (0 : ℝ) 1 := by
    intro p hp
    have hφ := hφ_pos p hp
    refine ⟨div_nonneg (sq_nonneg _) (sq_nonneg _), ?_⟩
    rw [div_lt_one (sq_pos_of_pos hφ)]
    exact sq_lt_sq' (by linarith [norm_nonneg p.2]) hp.2
  have h_ratio_cont : ContinuousOn
      (fun p : ℝ × StateVec m ↦ ‖p.2‖ ^ 2 / funnelBoundary c T p.1 ^ 2) Ω :=
    (continuous_snd.norm.pow 2).continuousOn.div (hφ_cont.pow 2).continuousOn
      fun p hp ↦ pow_ne_zero 2 (hφ_pos p hp).ne'
  have hα_comp : ContinuousOn
      (fun p : ℝ × StateVec m ↦ α (‖p.2‖ ^ 2 / funnelBoundary c T p.1 ^ 2)) Ω :=
    hα.1.comp h_ratio_cont h_ratio_lt
  have hN_comp : ContinuousOn
      (fun p : ℝ × StateVec m ↦ N (α (‖p.2‖ ^ 2 / funnelBoundary c T p.1 ^ 2))) Ω :=
    hN.1.comp hα_comp fun p hp ↦
      (hα.2.mapsTo (h_ratio_lt p hp)).trans' (by linarith [hc] : (0 : ℝ) ≤ 2 * c)
  have hu_cont : ContinuousOn (fun p : ℝ × StateVec m ↦ funnelFeedback N α c T p.1 p.2) Ω := by
    have hcongr : EqOn (fun p : ℝ × StateVec m ↦ funnelFeedback N α c T p.1 p.2)
        (fun p : ℝ × StateVec m ↦
          N (α (‖p.2‖ ^ 2 / funnelBoundary c T p.1 ^ 2)) •
            ((funnelBoundary c T p.1)⁻¹ • p.2)) Ω := by
      intro p hp
      simp only [funnelFeedback_apply_of_lt N α hp.1 p.2, smul_smul, div_eq_mul_inv]
    exact (hN_comp.smul h_e_cont).congr hcongr
  exact hf.continuousOn.comp (continuous_snd.continuousOn.prodMk hu_cont) fun _ _ ↦ mem_univ _

/-- **Lemma 3 (`Thm:ExactFunnelControl`)**: Exact finite-time funnel control for systems in
class `𝒮` (`InSystemClassS f`) with arbitrary admissible `α_c` and `N`, proved under standard
Lean axioms via `ODE.exists_isNonautODESolIco_of_compact_trap_of_continuousOn`.
Produces `y : ℝ → StateVec m` solving `ẏ(t) = f(y(t), u(t))` on `[0, T)` with `y(0) = y₀`,
`‖y(t)‖ < c * (T - t)` on `[0, T)`, `Tendsto y (𝓝[<] T) (𝓝 0)`, and essentially bounded
control input `u` on `[0, T]` (`∀ t ∈ [0, T], ‖u t‖ ≤ M`). -/
theorem exact_funnel_control {m : ℕ}
    {f : StateVec m × StateVec m → StateVec m} (hf : InSystemClassS f)
    {c T : ℝ} (hc : 0 < c) (hT : 0 < T)
    {α N : ℝ → ℝ} (hα : IsAdmissibleAlpha c α) (hN : IsAdmissibleNussbaum N)
    {y₀ : StateVec m} (hy₀ : ‖y₀‖ < funnelBoundary c T 0) :
    ∃ y : ℝ → StateVec m,
      y 0 = y₀ ∧
      IsCaratheodorySolIco f (fun t ↦ funnelFeedback N α c T t (y t)) 0 T y ∧
      (∀ t ∈ Ico 0 T, ‖y t‖ < funnelBoundary c T t) ∧
      Tendsto y (𝓝[<] T) (𝓝 0) ∧
      ∃ M : ℝ, ∀ t ∈ Icc 0 T, ‖funnelFeedback N α c T t (y t)‖ ≤ M := by
  have hf_full := hf
  rw [inSystemClassS_iff, highGainProperty_iff] at hf
  have hα_full := hα
  rw [isAdmissibleAlpha_iff] at hα
  have hN_full := hN
  rw [isAdmissibleNussbaum_iff] at hN
  let Ω : Set (ℝ × StateVec m) := {p | p.1 < T ∧ ‖p.2‖ < funnelBoundary c T p.1}
  have hΩ_open : IsOpen Ω := by
    have heq : Ω = {p : ℝ × StateVec m | p.1 < T} ∩
        {p : ℝ × StateVec m | ‖p.2‖ < c * (T - p.1)} := by
      ext p; simp [Ω, funnelBoundary_apply]
    rw [heq]
    exact (isOpen_Iio.preimage continuous_fst).inter
      (isOpen_lt continuous_snd.norm
        (continuous_const.mul (continuous_const.sub continuous_fst)))
  have hΩf := continuousOn_funnelVectorField (T := T) hf.1.1 hc hα_full hN_full
  have hy₀_mem : (0, y₀) ∈ Ω := ⟨hT, hy₀⟩
  obtain ⟨y_raw, hy_raw_sol⟩ :=
    ODE.exists_isNonautODESolIco_of_compact_trap_of_continuousOn hΩ_open hΩf hT hy₀_mem
      fun ω y_p hωT hy_p_sol ↦ by
        have hcar := isCaratheodorySolIco_of_isNonautODESolIco hΩf hy_p_sol
        have hfun : ∀ t ∈ Ico 0 ω, ‖y_p t‖ < funnelBoundary c T t := fun t ht ↦
          (hy_p_sol.mem_domain ht).2
        obtain ⟨θ, hθ_lt, hθ_bd⟩ := exactFunnel_subfunnel_bound hf_full hc hy_p_sol.lt hωT.le
          hα_full hN_full hcar hfun
        let θ₀ : ℝ := max θ 0
        have hθ₀_lt : θ₀ < 1 := max_lt hθ_lt zero_lt_one
        let K : Set (ℝ × StateVec m) :=
          {p | p.1 ∈ Icc 0 ω ∧ ‖p.2‖ ≤ θ₀ * funnelBoundary c T p.1}
        have hK_sub : K ⊆ Icc 0 ω ×ˢ closedBall (0 : StateVec m) (θ₀ * (c * T)) := fun p hp ↦ by
          refine ⟨hp.1, ?_⟩
          rw [mem_closedBall, dist_zero_right]
          have hφ_le : funnelBoundary c T p.1 ≤ c * T := by
            rw [funnelBoundary_apply]; nlinarith [hp.1.1, hc]
          exact hp.2.trans (mul_le_mul_of_nonneg_left hφ_le (le_max_right θ 0))
        have hK_closed : IsClosed K := by
          have heq : K = {p : ℝ × StateVec m | p.1 ∈ Icc 0 ω} ∩
              {p : ℝ × StateVec m | ‖p.2‖ ≤ θ₀ * (c * (T - p.1))} := by
            ext p; simp [K, funnelBoundary_apply]
          rw [heq]
          exact (isClosed_Icc.preimage continuous_fst).inter
            (isClosed_le continuous_snd.norm
              (continuous_const.mul (continuous_const.mul (continuous_const.sub continuous_fst))))
        have hK_comp : IsCompact K :=
          (isCompact_Icc.prod (isCompact_closedBall _ _)).of_isClosed_subset hK_closed hK_sub
        refine ⟨K, hK_comp, fun p hp ↦ ?_, fun t ht ↦ ?_⟩
        · have htT : p.1 < T := hp.1.2.trans_lt hωT
          refine ⟨htT, ?_⟩
          have hφ_pos : 0 < funnelBoundary c T p.1 := by
            rw [funnelBoundary_apply]; exact mul_pos hc (sub_pos.mpr htT)
          exact hp.2.trans_lt (mul_lt_of_lt_one_left hφ_pos hθ₀_lt)
        · refine ⟨⟨ht.1, ht.2.le⟩, ?_⟩
          have hltT : t < T := ht.2.trans hωT
          have hφ_nn : 0 ≤ funnelBoundary c T t := by
            rw [funnelBoundary_apply]; nlinarith [hltT, hc]
          exact (hθ_bd t ht).trans (mul_le_mul_of_nonneg_right (le_max_left θ 0) hφ_nn)
  have hcar_raw : IsCaratheodorySolIco f (fun t ↦ funnelFeedback N α c T t (y_raw t)) 0 T y_raw :=
    isCaratheodorySolIco_of_isNonautODESolIco hΩf hy_raw_sol
  have hfun_raw : ∀ t ∈ Ico 0 T, ‖y_raw t‖ < funnelBoundary c T t := fun t ht ↦
    (hy_raw_sol.mem_domain ht).2
  obtain ⟨θ, hθ_lt, hθ_bd⟩ :=
    exactFunnel_subfunnel_bound hf_full hc hT le_rfl hα_full hN_full hcar_raw hfun_raw
  have htend_zero : Tendsto y_raw (𝓝[<] T) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (g := fun t ↦ θ * funnelBoundary c T t)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
    · filter_upwards [Ioo_mem_nhdsLT hT] with t ht
      exact hθ_bd t ⟨ht.1.le, ht.2⟩
    · have hcont_r : Continuous (fun t ↦ θ * funnelBoundary c T t) := by
        have heq : (fun t ↦ θ * funnelBoundary c T t) = fun t ↦ θ * (c * (T - t)) :=
          funext fun t ↦ by rw [funnelBoundary_apply]
        rw [heq]
        exact continuous_const.mul (continuous_const.mul (continuous_const.sub continuous_id))
      have h0 : θ * funnelBoundary c T T = 0 := by rw [funnelBoundary_self, mul_zero]
      simpa only [h0] using (hcont_r.tendsto T).mono_left nhdsWithin_le_nhds
  let θ₀ : ℝ := max θ 0
  have hα_img_comp : IsCompact (α '' Icc 0 (θ₀ ^ 2)) := by
    refine IsCompact.image_of_continuousOn isCompact_Icc (hα.1.mono fun s hs ↦ ?_)
    have hsq_lt : θ₀ ^ 2 < 1 := by
      have : 0 ≤ θ₀ := le_max_right θ 0
      have : θ₀ < 1 := max_lt hθ_lt zero_lt_one
      nlinarith
    exact ⟨hs.1, hs.2.trans_lt hsq_lt⟩
  have hα_img_sub : α '' Icc 0 (θ₀ ^ 2) ⊆ Ici 0 := by
    rintro _ ⟨s, hs, rfl⟩
    have hsq_lt : θ₀ ^ 2 < 1 := by
      have : 0 ≤ θ₀ := le_max_right θ 0
      have : θ₀ < 1 := max_lt hθ_lt zero_lt_one
      nlinarith
    exact (hα.2.mapsTo ⟨hs.1, hs.2.trans_lt hsq_lt⟩).trans' (by linarith [hc] : (0 : ℝ) ≤ 2 * c)
  obtain ⟨B_N, hB_N⟩ := hα_img_comp.exists_bound_of_continuousOn (hN.1.mono hα_img_sub)
  let M : ℝ := max B_N 0 * θ₀
  refine ⟨y_raw, hy_raw_sol.apply_zero, hcar_raw, hfun_raw, htend_zero, M, fun t ht ↦ ?_⟩
  rcases lt_or_ge t T with ht_lt | ht_ge
  · rw [funnelFeedback_apply_of_lt N α ht_lt (y_raw t), norm_smul, Real.norm_eq_abs]
    have hφ_pos : 0 < funnelBoundary c T t := by
      rw [funnelBoundary_apply]; exact mul_pos hc (sub_pos.mpr ht_lt)
    have h1 : ‖y_raw t‖ ≤ θ₀ * funnelBoundary c T t :=
      (hθ_bd t ⟨ht.1, ht_lt⟩).trans (mul_le_mul_of_nonneg_right (le_max_left θ 0) hφ_pos.le)
    have hratio_sq : ‖y_raw t‖ ^ 2 / funnelBoundary c T t ^ 2 ≤ θ₀ ^ 2 := by
      rw [div_le_iff₀ (sq_pos_of_pos hφ_pos)]
      nlinarith [norm_nonneg (y_raw t)]
    have hmem_α : α (‖y_raw t‖ ^ 2 / funnelBoundary c T t ^ 2) ∈ α '' Icc 0 (θ₀ ^ 2) :=
      ⟨_, ⟨div_nonneg (sq_nonneg _) (sq_nonneg _), hratio_sq⟩, rfl⟩
    have hN_le : |N (α (‖y_raw t‖ ^ 2 / funnelBoundary c T t ^ 2))| ≤ max B_N 0 := by
      have hbd := hB_N _ hmem_α
      rw [Real.norm_eq_abs] at hbd
      exact hbd.trans (le_max_left B_N 0)
    have hdiv_abs : |N (α (‖y_raw t‖ ^ 2 / funnelBoundary c T t ^ 2)) / funnelBoundary c T t| =
        |N (α (‖y_raw t‖ ^ 2 / funnelBoundary c T t ^ 2))| / funnelBoundary c T t := by
      rw [abs_div, abs_of_pos hφ_pos]
    rw [hdiv_abs, div_mul_eq_mul_div, div_le_iff₀ hφ_pos]
    calc |N (α (‖y_raw t‖ ^ 2 / funnelBoundary c T t ^ 2))| * ‖y_raw t‖
      _ ≤ max B_N 0 * (θ₀ * funnelBoundary c T t) :=
          mul_le_mul hN_le h1 (norm_nonneg _) (le_max_right B_N 0)
      _ = M * funnelBoundary c T t := by dsimp only [M]; ring
  · rw [funnelFeedback_apply_of_ge N α ht_ge (y_raw t), norm_zero]
    exact mul_nonneg (le_max_right B_N 0) (le_max_right θ 0)

private lemma intervalIntegrable_zero_extend_aux {m : ℕ}
    {f : StateVec m × StateVec m → StateVec m} (hf_cont : Continuous f) (hf0 : f (0, 0) = 0)
    {c T : ℝ} (hc : 0 < c) (hT : 0 < T)
    {α N : ℝ → ℝ} (hα : IsAdmissibleAlpha c α) (hN : IsAdmissibleNussbaum N)
    {y_raw : ℝ → StateVec m} (hcont_raw : ContinuousOn y_raw (Ico 0 T))
    (hfun : ∀ t ∈ Ico 0 T, ‖y_raw t‖ < funnelBoundary c T t)
    {M₀ : ℝ} (hM₀ : ∀ t ∈ Icc 0 T, ‖funnelFeedback N α c T t (y_raw t)‖ ≤ M₀) :
    IntervalIntegrable (fun s ↦ f ((if s < T then y_raw s else 0),
      funnelFeedback N α c T s (if s < T then y_raw s else 0))) volume 0 T := by
  let g : ℝ → StateVec m := fun s ↦
    f ((if s < T then y_raw s else 0), funnelFeedback N α c T s (if s < T then y_raw s else 0))
  change IntervalIntegrable g volume 0 T
  have hg_cont : ContinuousOn g (Ico 0 T) := by
    have hΩf := continuousOn_funnelVectorField (T := T) hf_cont hc hα hN
    have hmaps : MapsTo (fun s ↦ (s, y_raw s)) (Ico 0 T)
        {p : ℝ × StateVec m | p.1 < T ∧ ‖p.2‖ < funnelBoundary c T p.1} := fun s hs ↦
      ⟨hs.2, hfun s hs⟩
    have hcomp : ContinuousOn (fun s ↦ f (y_raw s, funnelFeedback N α c T s (y_raw s)))
        (Ico 0 T) :=
      hΩf.comp (continuous_id.continuousOn.prodMk hcont_raw) hmaps
    refine hcomp.congr fun s hs ↦ ?_
    change g s = f (y_raw s, funnelFeedback N α c T s (y_raw s))
    simp only [g, ite_eq_left hs.2]
  have haesm : AEStronglyMeasurable g (volume.restrict (Ioc 0 T)) := by
    have h1 : AEStronglyMeasurable g (volume.restrict (Ioo 0 T)) :=
      (hg_cont.mono Ioo_subset_Ico_self).aestronglyMeasurable measurableSet_Ioo
    have heq_ae : volume.restrict (Ioc 0 T) = volume.restrict (Ioo 0 T) :=
      (Measure.restrict_congr_set Ioo_ae_eq_Ioc).symm
    rwa [heq_ae]
  have hK_comp : IsCompact
      (closedBall (0 : StateVec m) (c * T) ×ˢ closedBall (0 : StateVec m) (max M₀ 0)) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨M_f, hM_f⟩ := hK_comp.exists_bound_of_continuousOn hf_cont.continuousOn
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
  refine IntegrableOn.of_bound measure_Ioc_lt_top haesm (max M_f 0) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rcases lt_or_eq_of_le hs.2 with hlt | heq
  · have hy_mem : y_raw s ∈ closedBall (0 : StateVec m) (c * T) := by
      rw [mem_closedBall, dist_zero_right]
      have h1 := (hfun s ⟨hs.1.le, hlt⟩).le
      have h2 : funnelBoundary c T s ≤ c * T := by
        rw [funnelBoundary_apply]; nlinarith [hs.1.le, hc]
      exact h1.trans h2
    have hu_mem :
        funnelFeedback N α c T s (y_raw s) ∈ closedBall (0 : StateVec m) (max M₀ 0) := by
      rw [mem_closedBall, dist_zero_right]
      exact (hM₀ s ⟨hs.1.le, hlt.le⟩).trans (le_max_left M₀ 0)
    have hval : g s = f (y_raw s, funnelFeedback N α c T s (y_raw s)) := by
      change f ((if s < T then y_raw s else 0),
        funnelFeedback N α c T s (if s < T then y_raw s else 0)) = _
      simp only [ite_eq_left hlt]
    calc ‖g s‖
      _ = ‖f (y_raw s, funnelFeedback N α c T s (y_raw s))‖ := congrArg norm hval
      _ ≤ M_f := hM_f _ ⟨hy_mem, hu_mem⟩
      _ ≤ max M_f 0 := le_max_left M_f 0
  · have hval : g s = 0 := by
      change f ((if s < T then y_raw s else 0),
        funnelFeedback N α c T s (if s < T then y_raw s else 0)) = 0
      simp only [heq, lt_irrefl, ↓reduceIte, funnelFeedback_apply_of_ge N α le_rfl, hf0]
    calc ‖g s‖
      _ = ‖(0 : StateVec m)‖ := congrArg norm hval
      _ = 0 := norm_zero
      _ ≤ max M_f 0 := le_max_right M_f 0

/-- Extension of the exact funnel closed-loop trajectory to `[0, H]` (`T ≤ H`) by `0` on `[T, H]`,
satisfying the Carathéodory ODE on `[0, H]` with `y(t) = 0` and `u(t) = 0` for `t ∈ [T, H]`,
used in Theorem 5 Step 2 and Lemma 6 (`thm:boundedCosts`). -/
theorem exact_funnel_control_extend {m : ℕ}
    {f : StateVec m × StateVec m → StateVec m} (hf : InSystemClassS f)
    {c T H : ℝ} (hc : 0 < c) (hT : 0 < T) (hTH : T ≤ H)
    {α N : ℝ → ℝ} (hα : IsAdmissibleAlpha c α) (hN : IsAdmissibleNussbaum N)
    {y₀ : StateVec m} (hy₀ : ‖y₀‖ < funnelBoundary c T 0) :
    ∃ y : ℝ → StateVec m,
      y 0 = y₀ ∧
      IsCaratheodorySolOn f (fun t ↦ funnelFeedback N α c T t (y t)) 0 H y ∧
      (∀ t ∈ Ico 0 T, ‖y t‖ < funnelBoundary c T t) ∧
      (∀ t ∈ Icc T H, y t = 0 ∧ funnelFeedback N α c T t (y t) = 0) ∧
      ∃ M : ℝ, ∀ t ∈ Icc 0 H, ‖funnelFeedback N α c T t (y t)‖ ≤ M := by
  obtain ⟨y_raw, hy0_eq, hcar, hfun, htend, M₀, hM₀⟩ :=
    exact_funnel_control hf hc hT hα hN hy₀
  have hcont_raw : ContinuousOn y_raw (Ico 0 T) := continuousOn_of_isCaratheodorySolIco hcar
  have hf_full := hf
  rw [inSystemClassS_iff, highGainProperty_iff] at hf
  have hcar_raw := hcar
  rw [isCaratheodorySolIco_iff] at hcar
  let y : ℝ → StateVec m := fun t ↦ if t < T then y_raw t else 0
  let u : ℝ → StateVec m := fun t ↦ funnelFeedback N α c T t (y t)
  have hy_lt : ∀ t, t < T → y t = y_raw t := fun _ ht ↦ ite_eq_left ht
  have hy_ge : ∀ t, T ≤ t → y t = 0 := fun _ ht ↦ ite_eq_right (not_lt.mpr ht)
  have hy_cont_T : ContinuousAt y T := by
    rw [← continuousWithinAt_univ, show (Set.univ : Set ℝ) = Iio T ∪ Ici T from Iio_union_Ici.symm]
    refine ContinuousWithinAt.union ?_ ?_
    · change Tendsto y (𝓝[<] T) (𝓝 (y T))
      rw [hy_ge T le_rfl]
      exact Tendsto.congr' (by
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact (hy_lt t ht).symm) htend
    · exact (continuousWithinAt_const (b := (0 : StateVec m))).congr
        (fun s hs ↦ hy_ge s hs) (hy_ge T le_rfl)
  have hy_cont_Icc : ContinuousOn y (Icc 0 H) := by
    intro t ht
    rcases lt_trichotomy t T with hlt | rfl | hgt
    · have hmem : Ico 0 T ∈ 𝓝[Icc 0 H] t :=
        mem_nhdsWithin.mpr ⟨Iio T, isOpen_Iio, hlt, fun _ hs ↦ ⟨hs.2.1, hs.1⟩⟩
      exact ((hcont_raw t ⟨ht.1, hlt⟩).congr (fun _ hs ↦ hy_lt _ hs.2)
        (hy_lt t hlt)).mono_of_mem_nhdsWithin hmem
    · exact hy_cont_T.continuousWithinAt
    · have hmem : Ici T ∈ 𝓝[Icc 0 H] t :=
        mem_nhdsWithin.mpr ⟨Ioi T, isOpen_Ioi, hgt, fun _ hs ↦ hs.1.le⟩
      exact (continuousWithinAt_const.congr (fun s (hs : T ≤ s) ↦ hy_ge s hs)
        (hy_ge t hgt.le)).mono_of_mem_nhdsWithin hmem
  have hu_eq : ∀ t ∈ Icc 0 H, u t = funnelFeedback N α c T t (y_raw t) := fun t _ ↦ by
    rcases lt_or_ge t T with hlt | hge
    · simp only [u, hy_lt t hlt]
    · simp only [u, funnelFeedback_apply_of_ge N α hge]
  have hu_bdd : ∀ t ∈ Icc 0 H, ‖u t‖ ≤ max M₀ 0 := fun t ht ↦ by
    rcases le_or_gt t T with hle | hgt
    · rw [hu_eq t ht]; exact (hM₀ t ⟨ht.1, hle⟩).trans (le_max_left M₀ 0)
    · simp only [u, funnelFeedback_apply_of_ge N α hgt.le, norm_zero, le_max_right M₀ 0]
  have hrhs_zero : ∀ t, T ≤ t → f (y t, u t) = 0 := fun t hge ↦ by
    rw [hy_ge t hge]
    simp only [u, funnelFeedback_apply_of_ge N α hge, hf.2]
  have hrhs_int_T : IntervalIntegrable (fun s ↦ f (y s, u s)) volume 0 T :=
    intervalIntegrable_zero_extend_aux hf.1.1 hf.2 hc hT hα hN hcont_raw hfun hM₀
  have hcar_T : ∀ t ∈ Ico 0 T,
      y t = y 0 + ∫ s in (0 : ℝ)..t, f (y s, u s) := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp
    · obtain ⟨b, hb_gt, hb_lt⟩ := exists_between ht.2
      have hsol_b := hcar b ⟨ht_pos.trans hb_gt, hb_lt⟩
      rw [isCaratheodorySolOn_iff] at hsol_b
      have heq_b := hsol_b.2.2 t ⟨ht.1, hb_gt.le⟩
      rw [hy_lt t ht.2, hy_lt 0 hT, heq_b]
      congr 1
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht.1] at hs
      rw [hy_lt s (hs.2.trans_lt ht.2)]
      simp only [u, hy_lt s (hs.2.trans_lt ht.2)]
  have hy_T_int : y T = y 0 + ∫ s in (0 : ℝ)..T, f (y s, u s) := by
    have hpc := intervalIntegral.continuousOn_primitive_interval' hrhs_int_T left_mem_uIcc
    rw [uIcc_of_le hT.le] at hpc
    have hle_nhds : 𝓝[<] T ≤ 𝓝[Icc 0 T] T :=
      le_inf inf_le_left (le_principal_iff.mpr
        (mem_of_superset (Ioo_mem_nhdsLT hT) Ioo_subset_Icc_self))
    have hprim_tend : Tendsto (fun τ ↦ y 0 + ∫ s in (0 : ℝ)..τ, f (y s, u s)) (𝓝[<] T)
        (𝓝 (y 0 + ∫ s in (0 : ℝ)..T, f (y s, u s))) :=
      tendsto_const_nhds.add ((hpc T ⟨hT.le, le_rfl⟩).tendsto.mono_left hle_nhds)
    have hy_tend : Tendsto y (𝓝[<] T) (𝓝 (y T)) :=
      (hy_cont_T.continuousWithinAt.mono Iio_subset_Iic_self).tendsto
    exact tendsto_nhds_unique hy_tend (hprim_tend.congr' (by
      filter_upwards [Ioo_mem_nhdsLT hT] with τ hτ
      exact (hcar_T τ (Ioo_subset_Ico_self hτ)).symm))
  have hrhs_int_H : IntervalIntegrable (fun s ↦ f (y s, u s)) volume 0 H := by
    have htail : IntervalIntegrable (fun s ↦ f (y s, u s)) volume T H :=
      (intervalIntegrable_const (c := (0 : StateVec m))).congr (fun s hs ↦ by
        rw [uIoc_of_le hTH] at hs
        exact (hrhs_zero s hs.1.le).symm)
    exact hrhs_int_T.trans htail
  refine ⟨y, by rw [hy_lt 0 hT, hy0_eq], ?_, fun t ht ↦ by rw [hy_lt t ht.2]; exact hfun t ht,
    fun t ht ↦ ⟨hy_ge t ht.1, funnelFeedback_apply_of_ge N α ht.1 _⟩,
    max M₀ 0, hu_bdd⟩
  rw [isCaratheodorySolOn_iff]
  refine ⟨hy_cont_Icc, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · exact hrhs_int_H.mono_set (by
      rw [uIcc_of_le ht.1, uIcc_of_le (hT.le.trans hTH)]
      exact Icc_subset_Icc_right ht.2)
  · rcases lt_or_ge t T with hlt | hge
    · exact hcar_T t ⟨ht.1, hlt⟩
    · have htail_int : IntervalIntegrable (fun s ↦ f (y s, u s)) volume T t :=
        (intervalIntegrable_const (c := (0 : StateVec m))).congr (fun s hs ↦ by
          rw [uIoc_of_le hge] at hs
          exact (hrhs_zero s hs.1.le).symm)
      have htail_zero : (∫ s in T..t, f (y s, u s)) = 0 := by
        have hcongr : EqOn (fun s ↦ f (y s, u s)) (fun _ ↦ (0 : StateVec m)) (uIcc T t) := by
          intro s hs; rw [uIcc_of_le hge] at hs; exact hrhs_zero s hs.1
        rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_zero]
      have hT_int_eq := intervalIntegral.integral_add_adjacent_intervals hrhs_int_T htail_int
      rw [← hT_int_eq, htail_zero, add_zero, hy_ge t hge, (hy_ge T le_rfl).symm]
      exact hy_T_int

/-- Standard admissible gain bijection `α_c(s) = 2 * c / (1 - s)` on `[0, 1) → [2c, ∞)`
(Section 3.1, line 293, and Section 5, line 803). -/
theorem isAdmissibleAlpha_standard {c : ℝ} (hc : 0 < c) :
    IsAdmissibleAlpha c (fun s ↦ 2 * c / (1 - s)) := by
  rw [isAdmissibleAlpha_iff]
  refine ⟨?_, ⟨?_, ?_, ?_⟩⟩
  · exact continuousOn_const.div (continuous_const.sub continuous_id).continuousOn
      fun s hs ↦ sub_ne_zero.mpr hs.2.ne'
  · intro s hs
    have hden : 0 < 1 - s := sub_pos.mpr hs.2
    have hle : 1 - s ≤ 1 := by linarith [hs.1]
    have h1 : 2 * c / 1 ≤ 2 * c / (1 - s) :=
      div_le_div_of_nonneg_left (by positivity) hden hle
    simpa only [div_one, mem_Ici] using h1
  · intro a ha b hb hab
    have ha1 : 1 - a ≠ 0 := sub_ne_zero.mpr ha.2.ne'
    have hb1 : 1 - b ≠ 0 := sub_ne_zero.mpr hb.2.ne'
    field_simp [ha1, hb1] at hab
    linarith
  · intro y hy
    have hy_pos : 0 < y := by linarith [mem_Ici.mp hy]
    refine ⟨1 - 2 * c / y, ⟨?_, ?_⟩, ?_⟩
    · have hle : 2 * c / y ≤ 1 := (div_le_one hy_pos).mpr (mem_Ici.mp hy)
      linarith
    · have hpos : 0 < 2 * c / y := div_pos (by positivity) hy_pos
      linarith
    · have hne : (2 * c / y : ℝ) ≠ 0 := (div_pos (by positivity) hy_pos).ne'
      field_simp [hne]
      ring

/-- Standard continuous surjection `N(s) = s * cos s` on `[0, ∞) → ℝ`
(Section 3.1, line 293). -/
theorem isAdmissibleNussbaum_mul_cos :
    IsAdmissibleNussbaum (fun s ↦ s * Real.cos s) := by
  rw [isAdmissibleNussbaum_iff]
  refine ⟨(continuous_id.mul Real.continuous_cos).continuousOn, fun y _ ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (|y| / (2 * Real.pi) + 1)
  let a : ℝ := 2 * Real.pi * ((k : ℝ) + 1)
  let b : ℝ := a + Real.pi
  have ha_nn : 0 ≤ a := by positivity
  have hab : a ≤ b := by dsimp only [b]; linarith [Real.pi_pos]
  have ha_ge : |y| ≤ a := by
    have hk' : |y| / (2 * Real.pi) + 1 < k := hk
    have hmul := mul_lt_mul_of_pos_left hk' (by positivity : 0 < 2 * Real.pi)
    rw [mul_add, mul_div_cancel₀ _ (by positivity)] at hmul
    dsimp only [a]
    linarith [Real.pi_pos]
  have hcos_a : Real.cos a = 1 := by
    dsimp only [a]
    rw [show 2 * Real.pi * ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring]
    exact Real.cos_nat_mul_two_pi (k + 1)
  have hcos_b : Real.cos b = -1 := by
    dsimp only [b]
    rw [Real.cos_add_pi, hcos_a]
  have hmid : y ∈ Set.Icc (b * Real.cos b) (a * Real.cos a) := by
    rw [hcos_a, mul_one, hcos_b, mul_neg_one]
    have hy_abs := abs_le.mp ha_ge
    refine ⟨?_, hy_abs.2⟩
    dsimp only [b]
    linarith [Real.pi_pos, hy_abs.1]
  have hcont : ContinuousOn (fun s ↦ s * Real.cos s) (Icc a b) :=
    (continuous_id.mul Real.continuous_cos).continuousOn
  obtain ⟨s, hs_mem, hs_eq⟩ := intermediate_value_Icc' hab hcont hmid
  exact ⟨s, ha_nn.trans hs_mem.1, hs_eq⟩

/-- Companion regularity conclusion for Lemma 3 (`Thm:ExactFunnelControl`): the closed-loop
trajectory `y` is locally absolutely continuous on `[0, T)` and the extended control `u` lies in
`L^∞([0, T]; ℝ^m)`. -/
theorem exact_funnel_control_absCont_memLp {m : ℕ}
    {f : StateVec m × StateVec m → StateVec m} (hf : InSystemClassS f)
    {c T : ℝ} (hc : 0 < c) (hT : 0 < T)
    {α N : ℝ → ℝ} (hα : IsAdmissibleAlpha c α) (hN : IsAdmissibleNussbaum N)
    {y₀ : StateVec m} (hy₀ : ‖y₀‖ < funnelBoundary c T 0) :
    ∃ y : ℝ → StateVec m,
      y 0 = y₀ ∧
      IsCaratheodorySolIco f (fun t ↦ funnelFeedback N α c T t (y t)) 0 T y ∧
      (∀ b ∈ Ioo 0 T, AbsolutelyContinuousOnInterval y 0 b) ∧
      (∀ t ∈ Ico 0 T, ‖y t‖ < funnelBoundary c T t) ∧
      Tendsto (fun t ↦ ‖y t‖) (𝓝[<] T) (𝓝 0) ∧
      MemLp (fun t ↦ funnelFeedback N α c T t (y t)) ⊤ (volume.restrict (Icc 0 T)) := by
  obtain ⟨y, hy0, hcar, hfun, htend, M, hM⟩ := exact_funnel_control hf hc hT hα hN hy₀
  have hcont_y : ContinuousOn y (Ico 0 T) := continuousOn_of_isCaratheodorySolIco hcar
  have hf_cont : Continuous f := (highGainProperty_iff.mp (inSystemClassS_iff.mp hf).1).1
  let u : ℝ → StateVec m := fun t ↦ funnelFeedback N α c T t (y t)
  have hu_cont : ContinuousOn u (Ico 0 T) := by
    intro t ht
    rw [isAdmissibleAlpha_iff] at hα
    rw [isAdmissibleNussbaum_iff] at hN
    have hφ_pos : ∀ s ∈ Ico 0 T, 0 < funnelBoundary c T s := fun s hs ↦
      (norm_nonneg (y s)).trans_lt (hfun s hs)
    have hφ_cont : Continuous (funnelBoundary c T) := by
      have heq : funnelBoundary c T = fun s ↦ c * (T - s) :=
        funext fun s ↦ funnelBoundary_apply c T s
      rw [heq]; exact continuous_const.mul (continuous_const.sub continuous_id)
    have hratio : ContinuousOn (fun s ↦ ‖y s‖ ^ 2 / funnelBoundary c T s ^ 2) (Ico 0 T) :=
      (hcont_y.norm.pow 2).div (hφ_cont.pow 2).continuousOn
        fun s hs ↦ pow_ne_zero 2 (hφ_pos s hs).ne'
    have hmaps1 : MapsTo (fun s ↦ ‖y s‖ ^ 2 / funnelBoundary c T s ^ 2) (Ico 0 T) (Ico 0 1) :=
      fun s hs ↦ ⟨div_nonneg (sq_nonneg _) (sq_nonneg _),
        (div_lt_one (sq_pos_of_pos (hφ_pos s hs))).mpr
          (sq_lt_sq' (by linarith [norm_nonneg (y s), hφ_pos s hs]) (hfun s hs))⟩
    have hα_c : ContinuousOn
        (fun s ↦ α (‖y s‖ ^ 2 / funnelBoundary c T s ^ 2)) (Ico 0 T) :=
      hα.1.comp hratio hmaps1
    have hN_c : ContinuousOn
        (fun s ↦ N (α (‖y s‖ ^ 2 / funnelBoundary c T s ^ 2))) (Ico 0 T) :=
      hN.1.comp hα_c fun s hs ↦
        (hα.2.mapsTo (hmaps1 hs)).trans' (by linarith [hc] : (0 : ℝ) ≤ 2 * c)
    have hdiv_c : ContinuousOn (fun s ↦ (funnelBoundary c T s)⁻¹) (Ico 0 T) :=
      hφ_cont.continuousOn.inv₀ fun s hs ↦ (hφ_pos s hs).ne'
    have he_c : ContinuousOn (fun s ↦ (funnelBoundary c T s)⁻¹ • y s) (Ico 0 T) :=
      hdiv_c.smul hcont_y
    have hcongr : EqOn u
        (fun s ↦ N (α (‖y s‖ ^ 2 / funnelBoundary c T s ^ 2)) •
          ((funnelBoundary c T s)⁻¹ • y s)) (Ico 0 T) := fun s hs ↦ by
      simp only [u, funnelFeedback_apply_of_lt N α hs.2 (y s), smul_smul, div_eq_mul_inv]
    exact ((hN_c.smul he_c).congr hcongr) t ht
  have habsCont : ∀ b ∈ Ioo 0 T, AbsolutelyContinuousOnInterval y 0 b := by
    intro b hb
    have hsub : Icc 0 b ⊆ Ico 0 T := Icc_subset_Ico_right hb.2
    have hrhs_cont : ContinuousOn (fun s ↦ f (y s, u s)) (Icc 0 b) :=
      hf_cont.continuousOn.comp ((hcont_y.mono hsub).prodMk (hu_cont.mono hsub))
        fun _ _ ↦ mem_univ _
    obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hrhs_cont
    let K₀ : ℝ := max K 0
    have hK₀_nn : 0 ≤ K₀ := le_max_right K 0
    have hlip : LipschitzOnWith K₀.toNNReal y (uIcc 0 b) := by
      rw [uIcc_of_le hb.1.le, lipschitzOnWith_iff_norm_sub_le]
      intro s hs t ht
      rw [Real.coe_toNNReal K₀ hK₀_nn]
      have hsol_b := (isCaratheodorySolIco_iff.mp hcar) b hb
      rw [isCaratheodorySolOn_iff] at hsol_b
      have hsub_eq : y s - y t = ∫ τ in t..s, f (y τ, u τ) := by
        rw [hsol_b.2.2 s hs, hsol_b.2.2 t ht, add_sub_add_left_eq_sub]
        simpa only [u] using intervalIntegral.integral_interval_sub_left
          (hsol_b.2.1 s hs) (hsol_b.2.1 t ht)
      rw [hsub_eq, Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ ?_
      have hτ_u := uIoc_subset_uIcc hτ
      have hτ_mem : τ ∈ Icc 0 b :=
        ⟨(le_min ht.1 hs.1).trans hτ_u.1, hτ_u.2.trans (max_le ht.2 hs.2)⟩
      exact (hK τ hτ_mem).trans (le_max_left K 0)
    exact hlip.absolutelyContinuousOnInterval
  have hmemLp : MemLp u ⊤ (volume.restrict (Icc 0 T)) := by
    have haesm : AEStronglyMeasurable u (volume.restrict (Icc 0 T)) := by
      have h1 : AEStronglyMeasurable u (volume.restrict (Ico 0 T)) :=
        hu_cont.aestronglyMeasurable measurableSet_Ico
      have heq_ae : volume.restrict (Icc 0 T) = volume.restrict (Ico 0 T) :=
        Measure.restrict_congr_set Ico_ae_eq_Icc.symm
      rwa [heq_ae]
    refine memLp_top_of_bound haesm (max M 0) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact (hM t ht).trans (le_max_left M 0)
  exact ⟨y, hy0, hcar, habsCont, hfun, by simpa only [norm_zero] using htend.norm, hmemLp⟩

end ClosedLoopInvariance

end

end Papers.arxiv_2505_20090
