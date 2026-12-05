module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simão Correia, José Natário, Jorge Drumond
   Silva, "Elastic rigid rod in an expanding universe", arXiv:2507.21227 (v1),
   https://arxiv.org/abs/2507.21227. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_21227.Basic

import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Papers.arxiv_2507_21227.CharacteristicFubini

/-!
# Characteristic Domain-of-Dependence Uniqueness

Gronwall-type uniqueness on the future Cauchy development `cauchyDevOn τ₀ a b` for `C^1`
solutions of the characteristic wave equation `L⁻ L⁺ u = L⁺ L⁻ u = -K e^{-2u}`, formalized from
Simão Correia, José Natário, and Jorge Drumond Silva, *"Elastic rigid rod in an expanding
universe"*, `arXiv:2507.21227v1`.

## Main declarations

- `Papers.«arxiv-2507.21227».eqOn_and_null_eqOn_cauchyDevOn_of_characteristicWave`: uniqueness of
  `u`, `L⁺ u`, and `L⁻ u` on `cauchyDevOn τ₀ a b ∩ ({τ | τ ≤ τ₁} ×ˢ Set.univ)` for `a < b`.
- `Papers.«arxiv-2507.21227».eqOn_cauchyDevOn_of_characteristicWave`: uniqueness of `u` on
  `cauchyDevOn τ₀ a b ∩ ({τ | τ ≤ τ₁} ×ˢ Set.univ)` for general `a ≤ b`.

## Source correspondence

- `Expanding_rod.tex`, Section 3 (`\label{section3}`) and Section 4 (`\label{section4}`):
  finite speed of propagation and domain-of-dependence uniqueness on `𝒟` and `𝒟'`.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_21227

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Interval Topology

/-! ### 1. Characteristic Domain-of-Dependence Uniqueness -/

private theorem abs_clamp_sub_le {y lo hi lo' hi' : ℝ}
    (hy : y ∈ Set.Icc lo hi) (hlohi : lo' ≤ hi') :
    |y - min (max y lo') hi'| ≤ max |lo - lo'| |hi - hi'| := by
  by_cases h1 : y ≤ lo'
  · rw [max_eq_right h1, min_eq_left hlohi, abs_sub_comm, abs_of_nonneg (by linarith)]
    exact (by linarith [hy.1, le_abs_self (lo' - lo), abs_sub_comm lo lo'] :
      lo' - y ≤ |lo - lo'|).trans (le_max_left _ _)
  · push Not at h1; rw [max_eq_left h1.le]
    by_cases h2 : hi' ≤ y
    · rw [min_eq_right h2, abs_of_nonneg (by linarith)]
      exact (by linarith [hy.2, le_abs_self (hi - hi')] : y - hi' ≤ |hi - hi'|).trans
        (le_max_right _ _)
    · push Not at h2; rw [min_eq_left h2.le, sub_self, abs_zero]; positivity

private theorem null_char_diff_le {J : Set ℝ} {K u₁ u₂ : ℝ × ℝ → ℝ}
    {S : Set (ℝ × ℝ)} {D : ℝ → ℝ} {τ₀ τ C₀ : ℝ}
    (hK : ContinuousOn K (J ×ˢ rodInterval)) (hu₁ : ContDiffOn ℝ 1 u₁ (J ×ˢ rodInterval))
    (hu₂ : ContDiffOn ℝ 1 u₂ (J ×ˢ rodInterval)) (hS_sub : S ⊆ J ×ˢ rodInterval)
    (hlip : ∀ p ∈ S, |K p * Real.exp (-2 * u₁ p) - K p * Real.exp (-2 * u₂ p)| ≤
      C₀ * |u₁ p - u₂ p|)
    (hC₀ : 0 ≤ C₀) (hτ : τ₀ ≤ τ) (hD_int : IntervalIntegrable D volume τ₀ τ)
    {γ : ℝ → ℝ} (hγ_cont : ContinuousOn γ (Set.Icc τ₀ τ))
    (hγ_S : ∀ s ∈ Set.Icc τ₀ τ, (s, γ s) ∈ S)
    (hle_D : ∀ s ∈ Set.Icc τ₀ τ, |u₁ (s, γ s) - u₂ (s, γ s)| ≤ D s)
    {n₁ n₂ : ℝ × ℝ → ℝ}
    (hwave₁ : n₁ (τ, γ τ) - n₁ (τ₀, γ τ₀) =
      -∫ s in τ₀..τ, K (s, γ s) * Real.exp (-2 * u₁ (s, γ s)))
    (hwave₂ : n₂ (τ, γ τ) - n₂ (τ₀, γ τ₀) =
      -∫ s in τ₀..τ, K (s, γ s) * Real.exp (-2 * u₂ (s, γ s)))
    (hinit : n₁ (τ₀, γ τ₀) - n₂ (τ₀, γ τ₀) = 0) :
    |n₁ (τ, γ τ) - n₂ (τ, γ τ)| ≤ C₀ * ∫ s in τ₀..τ, D s := by
  have hiF : ∀ u' : ℝ × ℝ → ℝ, ContDiffOn ℝ 1 u' (J ×ˢ rodInterval) →
      IntervalIntegrable (fun s ↦ K (s, γ s) * Real.exp (-2 * u' (s, γ s))) volume τ₀ τ :=
    fun u' hu' ↦ ii_Icc hτ ((hK.mul
      (Real.continuous_exp.comp_continuousOn (hu'.continuousOn.const_smul (-2 : ℝ)))).comp
      (continuousOn_id.prodMk hγ_cont) fun s hs ↦ hS_sub (hγ_S s hs))
  have hdiff : n₁ (τ, γ τ) - n₂ (τ, γ τ) = -∫ s in τ₀..τ,
      (K (s, γ s) * Real.exp (-2 * u₁ (s, γ s)) - K (s, γ s) * Real.exp (-2 * u₂ (s, γ s))) := by
    rw [intervalIntegral.integral_sub (hiF u₁ hu₁) (hiF u₂ hu₂)]; linarith
  rw [hdiff, abs_neg]
  refine (intervalIntegral.abs_integral_le_integral_abs hτ).trans ?_
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on hτ ((hiF u₁ hu₁).sub (hiF u₂ hu₂)).abs
    (hD_int.const_mul C₀) fun s hs ↦
      (hlip (s, γ s) (hγ_S s hs)).trans (mul_le_mul_of_nonneg_left (hle_D s hs) hC₀)

/-- Characteristic domain-of-dependence uniqueness on `cauchyDevOn τ₀ a b` when `a < b`: if two
`C^1` characteristic wave solutions agree in `u` and `∂_τ u` on `{τ₀} × [a, b]`, then `u₁ = u₂`,
`L⁺ u₁ = L⁺ u₂`, and `L⁻ u₁ = L⁻ u₂` on `cauchyDevOn τ₀ a b ∩ ({τ | τ ≤ τ₁} ×ˢ Set.univ)`. -/
theorem eqOn_and_null_eqOn_cauchyDevOn_of_characteristicWave {K u₁ u₂ : ℝ × ℝ → ℝ} {T : ℝ≥0∞}
    {τ₀ τ₁ a b : ℝ} (hT : 0 < T) (hK : ContinuousOn K (stripDomain T))
    (hu₁ : ContDiffOn ℝ 1 u₁ (stripDomain T)) (hu₂ : ContDiffOn ℝ 1 u₂ (stripDomain T))
    (hw₁ : SatisfiesCharacteristicWaveOn (timeInterval T) K u₁)
    (hw₂ : SatisfiesCharacteristicWaveOn (timeInterval T) K u₂)
    (hτ₀ : τ₀ ∈ timeInterval T) (hτ₁ : τ₁ ∈ timeInterval T)
    (ha : a ∈ rodInterval) (hb : b ∈ rodInterval) (hab : a < b)
    (hinit_u : ∀ y ∈ Set.Icc a b, u₁ (τ₀, y) = u₂ (τ₀, y))
    (hinit_ut : ∀ y ∈ Set.Icc a b,
      partialTauOn (timeInterval T) u₁ (τ₀, y) = partialTauOn (timeInterval T) u₂ (τ₀, y)) :
    let R := cauchyDevOn τ₀ a b ∩ ({τ : ℝ | τ ≤ τ₁} ×ˢ Set.univ)
    Set.EqOn u₁ u₂ R ∧
      Set.EqOn (nullPlusOn (timeInterval T) u₁) (nullPlusOn (timeInterval T) u₂) R ∧
      Set.EqOn (nullMinusOn (timeInterval T) u₁) (nullMinusOn (timeInterval T) u₂) R := by
  intro R
  by_cases hτle : τ₁ < τ₀
  · have hR_empty : R = ∅ := by
      ext p; simp only [R, Set.mem_inter_iff, mem_cauchyDevOn_iff, Set.mem_prod,
        Set.mem_ofPred_eq, Set.mem_univ, and_true, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨h1, _⟩, h2⟩; linarith
    simp [hR_empty]
  push Not at hτle; rw [mem_rodInterval_iff] at ha hb
  let τmax : ℝ := min τ₁ (τ₀ + (b - a) / 2)
  have hτ₀_max : τ₀ ≤ τmax := le_min hτle (by linarith)
  have hτmax_mem : τmax ∈ timeInterval T :=
    Icc_subset_timeInterval hτ₁ ⟨(mem_timeInterval_iff.mp hτ₀).1.trans hτ₀_max, min_le_left _ _⟩
  have hIcc_J : Set.Icc τ₀ τmax ⊆ timeInterval T := fun s hs ↦
    Icc_subset_timeInterval hτmax_mem ⟨(mem_timeInterval_iff.mp hτ₀).1.trans hs.1, hs.2⟩
  let S : Set (ℝ × ℝ) := cauchyDevOn τ₀ a b ∩ ({τ : ℝ | τ ≤ τmax} ×ˢ Set.univ)
  have hR_sub_S : R ⊆ S := fun p ⟨hp_dev, hp_le⟩ ↦ by
    have hd := mem_cauchyDevOn_iff.mp hp_dev; have hp1 : p.1 ≤ τ₁ := hp_le.1
    exact ⟨hp_dev, ⟨le_min hp1 (by linarith [hd.2.1, hd.2.2]), trivial⟩⟩
  let J : Set ℝ := timeInterval T; have hJ := uniqueDiffOn_timeInterval hT
  have hS_eq : stripDomain T = J ×ˢ rodInterval := stripDomain_def T
  have hu₁' : ContDiffOn ℝ 1 u₁ (J ×ˢ rodInterval) := by rwa [← hS_eq]
  have hu₂' : ContDiffOn ℝ 1 u₂ (J ×ˢ rodInterval) := by rwa [← hS_eq]
  have hK' : ContinuousOn K (J ×ˢ rodInterval) := by rwa [← hS_eq]
  have hS_sub_strip : S ⊆ J ×ˢ rodInterval := fun ⟨_, _⟩ ⟨hp_dev, hs_le, _⟩ ↦ by
    have hd := mem_cauchyDevOn_iff.mp hp_dev
    exact ⟨hIcc_J ⟨hd.1, hs_le⟩, mem_rodInterval_iff.mpr
      ⟨by linarith [ha.1, hd.1, hd.2.1], by linarith [hb.2, hd.1, hd.2.2]⟩⟩
  have hS_compact : IsCompact S := by
    have hS_closed : IsClosed S := by
      have heq : S = ({p : ℝ × ℝ | τ₀ ≤ p.1} ∩ {p | a + (p.1 - τ₀) ≤ p.2} ∩
          {p | p.2 ≤ b - (p.1 - τ₀)}) ∩ ({τ : ℝ | τ ≤ τmax} ×ˢ Set.univ) := by
        ext p; simp [S, cauchyDevOn_def, and_assoc]
      rw [heq]
      exact (((isClosed_le continuous_const continuous_fst).inter
        (isClosed_le (continuous_const.add (continuous_fst.sub continuous_const))
          continuous_snd)).inter (isClosed_le continuous_snd (continuous_const.sub
            (continuous_fst.sub continuous_const)))).inter (isClosed_Iic.prod isClosed_univ)
    exact (isCompact_Icc.prod isCompact_rodInterval).of_isClosed_subset hS_closed fun p hp ↦
      ⟨⟨(mem_cauchyDevOn_iff.mp hp.1).1, hp.2.1⟩, (hS_sub_strip hp).2⟩
  let du : ℝ × ℝ → ℝ := fun p ↦ u₁ p - u₂ p
  let dv : ℝ × ℝ → ℝ := fun p ↦ nullPlusOn J u₁ p - nullPlusOn J u₂ p
  let dw : ℝ × ℝ → ℝ := fun p ↦ nullMinusOn J u₁ p - nullMinusOn J u₂ p
  let f : ℝ × ℝ → ℝ := fun p ↦ |du p| + |dv p| + |dw p|
  have hf_cont : ContinuousOn f S :=
    ((((hu₁'.continuousOn.sub hu₂'.continuousOn).abs).add
      (((continuousOn_nullPlusOn hJ hu₁').sub (continuousOn_nullPlusOn hJ hu₂')).abs)).add
      (((continuousOn_nullMinusOn hJ hu₁').sub (continuousOn_nullMinusOn hJ hu₂')).abs)).mono
      hS_sub_strip
  have hinit_lam : ∀ y ∈ Set.Icc a b, partialLambda u₁ (τ₀, y) = partialLambda u₂ (τ₀, y) := by
    intro y hy
    have hsub : Set.Icc a b ⊆ rodInterval := by
      rw [rodInterval_def]; exact Set.Icc_subset_Icc ha.1 hb.2
    exact ((uniqueDiffOn_Icc hab) y hy).eq_deriv _
      ((hasDerivWithinAt_partialLambda hu₁' (p := (τ₀, y)) ⟨hτ₀, hsub hy⟩).mono hsub)
      (((hasDerivWithinAt_partialLambda hu₂' (p := (τ₀, y)) ⟨hτ₀, hsub hy⟩).mono hsub).congr
        hinit_u (hinit_u y hy))
  have hinit_zero : ∀ y ∈ Set.Icc a b, du (τ₀, y) = 0 ∧ dv (τ₀, y) = 0 ∧ dw (τ₀, y) = 0 :=
    fun y hy ↦ ⟨sub_eq_zero.mpr (hinit_u y hy),
      by dsimp only [dv]
         rw [nullPlusOn_def, nullPlusOn_def, hinit_ut y hy, hinit_lam y hy, sub_self],
      by dsimp only [dw]
         rw [nullMinusOn_def, nullMinusOn_def, hinit_ut y hy, hinit_lam y hy, sub_self]⟩
  have hMK : BddAbove ((fun p ↦ ‖K p‖) '' S) :=
    hS_compact.bddAbove_image (hK'.mono hS_sub_strip).norm
  have hMu : BddAbove ((fun p ↦ max ‖u₁ p‖ ‖u₂ p‖) '' S) :=
    hS_compact.bddAbove_image
      ((hu₁'.continuousOn.norm.sup hu₂'.continuousOn.norm).mono hS_sub_strip)
  let M_K := max (sSup ((fun p ↦ ‖K p‖) '' S)) 0
  let M_u := max (sSup ((fun p ↦ max ‖u₁ p‖ ‖u₂ p‖) '' S)) 0
  let C₀ := 2 * M_K * Real.exp (2 * M_u); have hC₀_nonneg : 0 ≤ C₀ := by positivity
  have hlip : ∀ p ∈ S,
      |K p * Real.exp (-2 * u₁ p) - K p * Real.exp (-2 * u₂ p)| ≤ C₀ * |du p| := fun p hp ↦ by
    have hKp : |K p| ≤ M_K := (le_csSup hMK ⟨p, hp, rfl⟩).trans (le_max_left _ 0)
    have hu_bd : max |u₁ p| |u₂ p| ≤ M_u := (le_csSup hMu ⟨p, hp, rfl⟩).trans (le_max_left _ 0)
    have hexp := abs_exp_sub_exp_le
      (by linarith [(le_max_left |u₁ p| |u₂ p|).trans hu_bd, neg_le_abs (u₁ p)] :
        -2 * u₁ p ≤ 2 * M_u)
      (by linarith [(le_max_right |u₁ p| |u₂ p|).trans hu_bd, neg_le_abs (u₂ p)] :
        -2 * u₂ p ≤ 2 * M_u)
    rw [show -2 * u₁ p - -2 * u₂ p = -2 * du p by ring, abs_mul,
      show |(-2 : ℝ)| = 2 by norm_num] at hexp
    calc |K p * Real.exp (-2 * u₁ p) - K p * Real.exp (-2 * u₂ p)|
        = |K p| * |Real.exp (-2 * u₁ p) - Real.exp (-2 * u₂ p)| := by rw [← mul_sub, abs_mul]
      _ ≤ M_K * (Real.exp (2 * M_u) * (2 * |du p|)) :=
          mul_le_mul hKp hexp (abs_nonneg _) (le_max_right _ 0)
      _ = C₀ * |du p| := by dsimp only [C₀]; ring
  let slice : ℝ → Set ℝ := fun s ↦ Set.Icc (a + (s - τ₀)) (b - (s - τ₀))
  let D : ℝ → ℝ := fun s ↦ sSup ((fun y ↦ f (s, y)) '' slice s)
  have hslice_ne : ∀ s ∈ Set.Icc τ₀ τmax, (slice s).Nonempty := fun s hs ↦
    ⟨a + (s - τ₀), le_rfl, by linarith [hs.2.trans (min_le_right _ _)]⟩
  have hslice_mem_S : ∀ s ∈ Set.Icc τ₀ τmax, ∀ y ∈ slice s, (s, y) ∈ S := fun s hs y hy ↦
    ⟨mem_cauchyDevOn_iff.mpr ⟨hs.1, hy.1, hy.2⟩, hs.2, trivial⟩
  have hD_bdd : ∀ s ∈ Set.Icc τ₀ τmax, BddAbove ((fun y ↦ f (s, y)) '' slice s) := fun s hs ↦
    (isCompact_Icc.image_of_continuousOn
      (hf_cont.comp (continuousOn_const.prodMk continuousOn_id) (hslice_mem_S s hs))).bddAbove
  have hf_le_D : ∀ s ∈ Set.Icc τ₀ τmax, ∀ y ∈ slice s, f (s, y) ≤ D s := fun s hs y hy ↦
    le_csSup (hD_bdd s hs) ⟨y, hy, rfl⟩
  have hD_nonneg : ∀ s ∈ Set.Icc τ₀ τmax, 0 ≤ D s := fun s hs ↦ by
    obtain ⟨y, hy⟩ := hslice_ne s hs
    exact (by dsimp only [f]; positivity : 0 ≤ f (s, y)).trans (hf_le_D s hs y hy)
  have hD_cont : ContinuousOn D (Set.Icc τ₀ τmax) := by
    rw [Metric.continuousOn_iff]; intro s₀ hs₀ ε hε
    obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
      (hS_compact.uniformContinuousOn_of_continuous hf_cont) (ε / 2) (by linarith)
    refine ⟨δ, hδpos, fun s hs hsdist ↦ ?_⟩
    have hbound : ∀ t₁ ∈ Set.Icc τ₀ τmax, ∀ t₂ ∈ Set.Icc τ₀ τmax, |t₁ - t₂| < δ →
        D t₁ ≤ D t₂ + ε / 2 := fun t₁ ht₁ t₂ ht₂ htd ↦ by
      refine csSup_le ((hslice_ne t₁ ht₁).image _) ?_; rintro _ ⟨y, hy, rfl⟩
      let y' := min (max y (a + (t₂ - τ₀))) (b - (t₂ - τ₀))
      have hlohi : a + (t₂ - τ₀) ≤ b - (t₂ - τ₀) := by linarith [ht₂.2.trans (min_le_right _ _)]
      have hy' : y' ∈ slice t₂ := ⟨le_min (le_max_right _ _) hlohi, min_le_right _ _⟩
      have hdiff_eq : max |a + (t₁ - τ₀) - (a + (t₂ - τ₀))| |b - (t₁ - τ₀) - (b - (t₂ - τ₀))| =
          |t₁ - t₂| := by
        rw [show a + (t₁ - τ₀) - (a + (t₂ - τ₀)) = t₁ - t₂ by ring,
          show b - (t₁ - τ₀) - (b - (t₂ - τ₀)) = -(t₁ - t₂) by ring, abs_neg, max_self]
      have hdist : dist (t₁, y) (t₂, y') < δ := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        exact max_lt htd (((abs_clamp_sub_le hy hlohi).trans_eq hdiff_eq).trans_lt htd)
      linarith [(abs_lt.mp (hδ (t₁, y) (hslice_mem_S t₁ ht₁ y hy) (t₂, y')
        (hslice_mem_S t₂ ht₂ y' hy') hdist)).2, hf_le_D t₂ ht₂ y' hy']
    have hs_diff : |s - s₀| < δ := by simpa [Real.dist_eq] using hsdist
    rw [Real.dist_eq]
    exact (abs_le.mpr ⟨by linarith [hbound s₀ hs₀ s hs (by rwa [abs_sub_comm])],
      by linarith [hbound s hs s₀ hs₀ hs_diff]⟩).trans_lt (half_lt_self hε)
  have hD_int := ii_Icc hτ₀_max hD_cont
  have hgronwall_step : ∀ τ ∈ Set.Icc τ₀ τmax, D τ ≤ (1 + 2 * C₀) * ∫ s in τ₀..τ, D s := by
    intro τ hτ_mem
    refine csSup_le ((hslice_ne τ hτ_mem).image _) ?_; rintro _ ⟨y, hy, rfl⟩
    have hIcc_τ : Set.Icc τ₀ τ ⊆ Set.Icc τ₀ τmax := Set.Icc_subset_Icc_right hτ_mem.2
    have hIcc_τJ := hIcc_τ.trans hIcc_J
    have hD_int_τ := ii_sub hD_int hτ_mem.1 hτ₀_max hIcc_τ
    have hdu_le : |du (τ, y)| ≤ ∫ s in τ₀..τ, D s := by
      have hy_ab : y ∈ Set.Icc a b := ⟨by linarith [hτ_mem.1, hy.1], by linarith [hτ_mem.1, hy.2]⟩
      have hmaps_line : MapsTo (fun s ↦ (s, y)) (Set.Icc τ₀ τ) (J ×ˢ rodInterval) := fun s hs ↦
        ⟨hIcc_τJ hs, (hS_sub_strip (hslice_mem_S s (hIcc_τ hs) y
          ⟨by linarith [hs.2, hy.1], by linarith [hs.2, hy.2]⟩)).2⟩
      have hint_dt := ii_Icc hτ_mem.1 (((((continuousOn_nullPlusOn hJ hu₁').sub
        (continuousOn_nullPlusOn hJ hu₂')).add ((continuousOn_nullMinusOn hJ hu₁').sub
          (continuousOn_nullMinusOn hJ hu₂'))).comp
        (continuousOn_id.prodMk continuousOn_const) hmaps_line).const_mul (1 / 2 : ℝ))
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτ_mem.1
        ((hu₁'.continuousOn.sub hu₂'.continuousOn).comp
          (continuousOn_id.prodMk continuousOn_const) hmaps_line)
        (fun s hs ↦ by
          have hsm : (s, y) ∈ J ×ˢ rodInterval := hmaps_line (Set.Ioo_subset_Icc_self hs)
          have hIcc := Icc_mem_nhds hs.1 hs.2
          have hd1 := ((hasDerivWithinAt_partialTauOn hJ hu₁' hsm).mono hIcc_τJ).hasDerivAt hIcc
          have hd2 := ((hasDerivWithinAt_partialTauOn hJ hu₂' hsm).mono hIcc_τJ).hasDerivAt hIcc
          have h1 := add_nullPlusOn_nullMinusOn J u₁ (s, y)
          have h2 := add_nullPlusOn_nullMinusOn J u₂ (s, y)
          exact (hd1.sub hd2).congr_deriv (by
            change partialTauOn J u₁ (s, y) - partialTauOn J u₂ (s, y) =
              1 / 2 * ((nullPlusOn J u₁ (s, y) - nullPlusOn J u₂ (s, y)) +
                (nullMinusOn J u₁ (s, y) - nullMinusOn J u₂ (s, y)))
            linarith)) hint_dt
      change ∫ s in τ₀..τ, 1 / 2 * (dv (s, y) + dw (s, y)) = du (τ, y) - du (τ₀, y) at hftc
      rw [(hinit_zero y hy_ab).1, sub_zero] at hftc; rw [← hftc]
      refine (intervalIntegral.abs_integral_le_integral_abs hτ_mem.1).trans
        (intervalIntegral.integral_mono_on hτ_mem.1 hint_dt.abs hD_int_τ fun s hs ↦ ?_)
      have htri := abs_add_le (dv (s, y)) (dw (s, y))
      have hle_sum : |1 / 2 * (dv (s, y) + dw (s, y))| ≤ |dv (s, y)| + |dw (s, y)| := by
        rw [abs_mul, show |(1 : ℝ) / 2| = 1 / 2 by norm_num]
        linarith [abs_nonneg (dv (s, y)), abs_nonneg (dw (s, y))]
      exact hle_sum.trans ((by dsimp only [f]; linarith [abs_nonneg (du (s, y))] :
        |dv (s, y)| + |dw (s, y)| ≤ f (s, y)).trans
        (hf_le_D s (hIcc_τ hs) y ⟨by linarith [hs.2, hy.1], by linarith [hs.2, hy.2]⟩))
    have hle_u_S : ∀ p ∈ S, p.1 ∈ Set.Icc τ₀ τmax → |du p| ≤ D p.1 := fun p hp hpτ ↦
      (by dsimp only [f]; linarith [abs_nonneg (dv p), abs_nonneg (dw p)] :
        |du p| ≤ f p).trans (hf_le_D p.1 hpτ p.2 (mem_cauchyDevOn_iff.mp hp.1).2)
    have hdv_le : |dv (τ, y)| ≤ C₀ * ∫ s in τ₀..τ, D s := by
      let ξ : ℝ := y + τ
      have hy0_ab : ξ - τ₀ ∈ Set.Icc a b := ⟨by linarith [hτ_mem.1, hy.1], by linarith [hy.2]⟩
      simpa [ξ, dv] using null_char_diff_le hK' hu₁' hu₂' hS_sub_strip hlip hC₀_nonneg hτ_mem.1
        hD_int_τ (γ := fun s ↦ ξ - s) (continuousOn_const.sub continuousOn_id)
        (fun s hs ↦ hslice_mem_S s (hIcc_τ hs) (ξ - s)
          ⟨by dsimp only [ξ]; linarith [hy.1, hs.2], by dsimp only [ξ]; linarith [hy.2, hs.2]⟩)
        (fun s hs ↦ hle_u_S _ (hslice_mem_S s (hIcc_τ hs) (ξ - s)
          ⟨by dsimp only [ξ]; linarith [hy.1, hs.2], by dsimp only [ξ]; linarith [hy.2, hs.2]⟩)
          (hIcc_τ hs))
        (hw₁.nullPlus_along_minus hτ_mem.1 (hIcc_τJ ⟨le_rfl, hτ_mem.1⟩)
          (hIcc_τJ ⟨hτ_mem.1, le_rfl⟩)
          (mem_rodInterval_iff.mpr ⟨ha.1.trans hy0_ab.1, hy0_ab.2.trans hb.2⟩)
          (by simpa [ξ] using (hS_sub_strip (hslice_mem_S τ hτ_mem y hy)).2))
        (hw₂.nullPlus_along_minus hτ_mem.1 (hIcc_τJ ⟨le_rfl, hτ_mem.1⟩)
          (hIcc_τJ ⟨hτ_mem.1, le_rfl⟩)
          (mem_rodInterval_iff.mpr ⟨ha.1.trans hy0_ab.1, hy0_ab.2.trans hb.2⟩)
          (by simpa [ξ] using (hS_sub_strip (hslice_mem_S τ hτ_mem y hy)).2))
        ((hinit_zero (ξ - τ₀) hy0_ab).2.1)
    have hdw_le : |dw (τ, y)| ≤ C₀ * ∫ s in τ₀..τ, D s := by
      let η : ℝ := y - τ
      have hy0_ab : η + τ₀ ∈ Set.Icc a b := ⟨by linarith [hy.1], by linarith [hτ_mem.1, hy.2]⟩
      simpa [η, dw] using null_char_diff_le hK' hu₁' hu₂' hS_sub_strip hlip hC₀_nonneg hτ_mem.1
        hD_int_τ (γ := fun s ↦ η + s) (continuousOn_const.add continuousOn_id)
        (fun s hs ↦ hslice_mem_S s (hIcc_τ hs) (η + s)
          ⟨by dsimp only [η]; linarith [hy.1, hs.2], by dsimp only [η]; linarith [hy.2, hs.2]⟩)
        (fun s hs ↦ hle_u_S _ (hslice_mem_S s (hIcc_τ hs) (η + s)
          ⟨by dsimp only [η]; linarith [hy.1, hs.2], by dsimp only [η]; linarith [hy.2, hs.2]⟩)
          (hIcc_τ hs))
        (hw₁.nullMinus_along_plus hτ_mem.1 (hIcc_τJ ⟨le_rfl, hτ_mem.1⟩)
          (hIcc_τJ ⟨hτ_mem.1, le_rfl⟩)
          (mem_rodInterval_iff.mpr ⟨ha.1.trans hy0_ab.1, hy0_ab.2.trans hb.2⟩)
          (by simpa [η] using (hS_sub_strip (hslice_mem_S τ hτ_mem y hy)).2))
        (hw₂.nullMinus_along_plus hτ_mem.1 (hIcc_τJ ⟨le_rfl, hτ_mem.1⟩)
          (hIcc_τJ ⟨hτ_mem.1, le_rfl⟩)
          (mem_rodInterval_iff.mpr ⟨ha.1.trans hy0_ab.1, hy0_ab.2.trans hb.2⟩)
          (by simpa [η] using (hS_sub_strip (hslice_mem_S τ hτ_mem y hy)).2))
        ((hinit_zero (η + τ₀) hy0_ab).2.2)
    dsimp only [f]; linarith
  let Φ : ℝ → ℝ := fun τ ↦ ∫ s in τ₀..τ, D s
  have hΦ_cont : ContinuousOn Φ (Set.Icc τ₀ τmax) := by
    have hc := intervalIntegral.continuousOn_primitive_interval (a := τ₀) (b := τmax)
      (μ := volume) (hD_cont.integrableOn_Icc.mono_set (by rw [Set.uIcc_of_le hτ₀_max]))
    rwa [Set.uIcc_of_le hτ₀_max] at hc
  have hΦ_deriv : ∀ τ ∈ Set.Ico τ₀ τmax, HasDerivWithinAt Φ (D τ) (Set.Ici τ) τ := fun τ hτm ↦ by
    have hIcc_nhds : Set.Icc τ₀ τmax ∈ 𝓝[Set.Ioi τ] τ := mem_nhdsWithin.mpr
      ⟨Set.Iio τmax, isOpen_Iio, hτm.2, fun s hs ↦ ⟨hτm.1.trans hs.2.le, hs.1.le⟩⟩
    exact intervalIntegral.integral_hasDerivWithinAt_right
      (ii_sub hD_int hτm.1 hτ₀_max (Set.Icc_subset_Icc_right hτm.2.le))
      ⟨Set.Icc τ₀ τmax, hIcc_nhds, hD_cont.aestronglyMeasurable measurableSet_Icc⟩
      ((hD_cont τ (Set.Ico_subset_Icc_self hτm)).mono_of_mem_nhdsWithin hIcc_nhds)
  have hΦ_nonneg : ∀ τ ∈ Set.Icc τ₀ τmax, 0 ≤ Φ τ := fun τ hτm ↦
    intervalIntegral.integral_nonneg hτm.1 fun s hs ↦ hD_nonneg s ⟨hs.1, hs.2.trans hτm.2⟩
  have hΦ_zero : ∀ τ ∈ Set.Icc τ₀ τmax, Φ τ = 0 := by
    refine eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := 1 + 2 * C₀) hΦ_cont
      hΦ_deriv (by simp [Φ]) fun τ hτm ↦ ?_
    have hτIcc := Set.Ico_subset_Icc_self hτm
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hD_nonneg τ hτIcc),
      abs_of_nonneg (hΦ_nonneg τ hτIcc)]
    exact hgronwall_step τ hτIcc
  have hS_zero : ∀ p ∈ S, u₁ p = u₂ p ∧ nullPlusOn J u₁ p = nullPlusOn J u₂ p ∧
      nullMinusOn J u₁ p = nullMinusOn J u₂ p := by
    rintro ⟨τ, y⟩ hp
    have hτIcc : τ ∈ Set.Icc τ₀ τmax := ⟨(mem_cauchyDevOn_iff.mp hp.1).1, hp.2.1⟩
    have hf_le : f (τ, y) ≤ 0 := (hf_le_D τ hτIcc y (mem_cauchyDevOn_iff.mp hp.1).2).trans
      ((hgronwall_step τ hτIcc).trans (by rw [show ∫ s in τ₀..τ, D s = Φ τ from rfl,
        hΦ_zero τ hτIcc, mul_zero]))
    have ha0 : |du (τ, y)| = 0 ∧ |dv (τ, y)| = 0 ∧ |dw (τ, y)| = 0 := by
      dsimp only [f] at hf_le
      have h1 := abs_nonneg (du (τ, y)); have h2 := abs_nonneg (dv (τ, y))
      have h3 := abs_nonneg (dw (τ, y)); exact ⟨by linarith, by linarith, by linarith⟩
    exact ⟨sub_eq_zero.mp (abs_eq_zero.mp ha0.1), sub_eq_zero.mp (abs_eq_zero.mp ha0.2.1),
      sub_eq_zero.mp (abs_eq_zero.mp ha0.2.2)⟩
  exact ⟨fun p hp ↦ (hS_zero p (hR_sub_S hp)).1, fun p hp ↦ (hS_zero p (hR_sub_S hp)).2.1,
    fun p hp ↦ (hS_zero p (hR_sub_S hp)).2.2⟩

/-- Characteristic domain-of-dependence uniqueness for `u₁ = u₂` on `cauchyDevOn τ₀ a b` for
general `a ≤ b`. -/
theorem eqOn_cauchyDevOn_of_characteristicWave {K u₁ u₂ : ℝ × ℝ → ℝ} {T : ℝ≥0∞}
    {τ₀ τ₁ a b : ℝ} (hT : 0 < T) (hK : ContinuousOn K (stripDomain T))
    (hu₁ : ContDiffOn ℝ 1 u₁ (stripDomain T)) (hu₂ : ContDiffOn ℝ 1 u₂ (stripDomain T))
    (hw₁ : SatisfiesCharacteristicWaveOn (timeInterval T) K u₁)
    (hw₂ : SatisfiesCharacteristicWaveOn (timeInterval T) K u₂)
    (hτ₀ : τ₀ ∈ timeInterval T) (hτ₁ : τ₁ ∈ timeInterval T)
    (ha : a ∈ rodInterval) (hb : b ∈ rodInterval) (hab : a ≤ b)
    (hinit_u : ∀ y ∈ Set.Icc a b, u₁ (τ₀, y) = u₂ (τ₀, y))
    (hinit_ut : ∀ y ∈ Set.Icc a b,
      partialTauOn (timeInterval T) u₁ (τ₀, y) = partialTauOn (timeInterval T) u₂ (τ₀, y)) :
    Set.EqOn u₁ u₂ (cauchyDevOn τ₀ a b ∩ ({τ : ℝ | τ ≤ τ₁} ×ˢ Set.univ)) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rintro ⟨τ, y⟩ ⟨hp_dev, _⟩; rw [mem_cauchyDevOn_iff] at hp_dev
    have hτeq : τ = τ₀ := by linarith [hp_dev.1, hp_dev.2.1, hp_dev.2.2]
    have hyeq : y = a := by linarith [hp_dev.1, hp_dev.2.1, hp_dev.2.2]
    subst hτeq; subst hyeq; exact hinit_u _ ⟨le_rfl, le_rfl⟩
  · exact (eqOn_and_null_eqOn_cauchyDevOn_of_characteristicWave hT hK hu₁ hu₂ hw₁ hw₂
      hτ₀ hτ₁ ha hb hlt hinit_u hinit_ut).1

end Papers.arxiv_2507_21227
