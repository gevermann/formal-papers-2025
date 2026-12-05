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

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2507_21227.CharacteristicFubini

/-!
# Characteristic Energy Identity and Monotonicity for the Free-Endpoint Rod IBVP

Characteristic energy identity `H(τ₂) - H(τ₁) = -∫_{τ₁}^{τ₂} ∫_0^1 ∂_τ K e^{-2u} dλ ds` and
monotonicity `H(τ₂) ≤ H(τ₁)` when `K̇ ≥ 0` for `C^1` characteristic solutions of the
free-endpoint rigid rod IBVP (`\label{IBVP}`), formalized from Simão Correia, José Natário, and
Jorge Drumond Silva, *"Elastic rigid rod in an expanding universe"*, `arXiv:2507.21227v1`.

## Main declarations

- `Papers.«arxiv-2507.21227».rodEnergy_sub_rodEnergy_of_step_le_one`: energy identity on `[τ₁, τ₂]`
  of length `τ₂ - τ₁ ≤ 1` for `IsSolutionIBVP`.
- `Papers.«arxiv-2507.21227».rodEnergy_sub_rodEnergy_eq_on_strip`: energy identity on general
  `[τ₁, τ₂] ⊆ timeInterval T` with `K ∈ C^1(stripDomain T)`.
- `Papers.«arxiv-2507.21227».rodEnergy_sub_rodEnergy_eq`: energy identity for
  `K ∈ C^1([0, ∞) × [0, 1])`.
- `Papers.«arxiv-2507.21227».rodEnergy_antitone`: monotonicity `H(τ₂) ≤ H(τ₁)` when `K̇ ≥ 0`.

## Source correspondence

- `Expanding_rod.tex`, Section 3 (`\label{section3}`): characteristic energy identity
  `\label{energycalculation}` and monotonicity for IBVP (`\label{IBVP}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2507_21227

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Interval Topology

private theorem partialTauOn_bdry_zero {J : Set ℝ} (hJ : UniqueDiffOn ℝ J)
    {u : ℝ × ℝ → ℝ} {y : ℝ} (hbdry : ∀ τ ∈ J, u (τ, y) = 0) {τ : ℝ} (hτ : τ ∈ J) :
    partialTauOn J u (τ, y) = 0 := by
  rw [partialTauOn_def]
  exact ((hasDerivWithinAt_const τ J (0 : ℝ)).congr (fun s hs ↦ hbdry s hs)
    (hbdry τ hτ)).derivWithin (hJ τ hτ)

private theorem nullPlus_energy_step {J : Set ℝ} (hJ : UniqueDiffOn ℝ J)
    {K u : ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ 1 u (J ×ˢ rodInterval))
    (hK : ContinuousOn K (J ×ˢ rodInterval))
    (hwave : ∀ ⦃s₁ s₂ ξ : ℝ⦄, s₁ ≤ s₂ → s₁ ∈ J → s₂ ∈ J →
      ξ - s₁ ∈ rodInterval → ξ - s₂ ∈ rodInterval →
      nullPlusOn J u (s₂, ξ - s₂) - nullPlusOn J u (s₁, ξ - s₁) =
        -∫ s in s₁..s₂, K (s, ξ - s) * Real.exp (-2 * u (s, ξ - s)))
    {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂) (hsubJ : Set.Icc τ₁ τ₂ ⊆ J) (hstep : τ₂ - τ₁ ≤ 1) :
    (∫ y in (0 : ℝ)..1, 1 / 2 * nullPlusOn J u (τ₂, y) ^ 2) -
        (∫ y in (0 : ℝ)..1, 1 / 2 * nullPlusOn J u (τ₁, y) ^ 2) =
      (∫ s in τ₁..τ₂, 1 / 2 * nullPlusOn J u (s, 1) ^ 2) -
        (∫ s in τ₁..τ₂, 1 / 2 * nullPlusOn J u (s, 0) ^ 2) -
        ∫ s in τ₁..τ₂, ∫ x in (0 : ℝ)..1,
          nullPlusOn J u (s, x) * (K (s, x) * Real.exp (-2 * u (s, x))) := by
  let v := nullPlusOn J u
  let F : ℝ × ℝ → ℝ := fun p ↦ K p * Real.exp (-2 * u p)
  have hv_cont : ContinuousOn v (J ×ˢ rodInterval) := continuousOn_nullPlusOn hJ hu
  have hF_cont : ContinuousOn F (J ×ˢ rodInterval) :=
    hK.mul (Real.continuous_exp.comp_continuousOn (hu.continuousOn.const_smul (-2 : ℝ)))
  let h : ℝ := τ₂ - τ₁
  have hh0 : 0 ≤ h := sub_nonneg.mpr hτ
  have h1h0 : 0 ≤ 1 - h := sub_nonneg.mpr hstep
  have h1h1 : 1 - h ≤ 1 := sub_le_self 1 hh0
  have hτ₁ : τ₁ ∈ J := hsubJ ⟨le_rfl, hτ⟩; have hτ₂ : τ₂ ∈ J := hsubJ ⟨hτ, le_rfl⟩
  have h1h_rod : 1 - h ∈ rodInterval := mem_rodInterval_iff.mpr ⟨h1h0, h1h1⟩
  have hh_rod : h ∈ rodInterval := mem_rodInterval_iff.mpr ⟨hh0, hstep⟩
  have hv_int_at : ∀ τ ∈ J, ∀ a b : ℝ, a ∈ rodInterval → b ∈ rodInterval →
      IntervalIntegrable (fun y ↦ 1 / 2 * v (τ, y) ^ 2) volume a b := fun τ hτm a b ha hb ↦ by
    rw [mem_rodInterval_iff] at ha hb
    refine ContinuousOn.intervalIntegrable (continuousOn_const.mul ((hv_cont.comp
      (continuousOn_const.prodMk continuousOn_id) fun y hy ↦ ⟨hτm, ?_⟩).pow 2))
    rw [mem_rodInterval_iff]; exact Set.uIcc_subset_Icc ha hb hy
  have hhalf_minus : ∀ ⦃s₁ s₂ ξ : ℝ⦄, s₁ ≤ s₂ → Set.Icc s₁ s₂ ⊆ J →
      MapsTo (fun r ↦ ξ - r) (Set.Icc s₁ s₂) rodInterval →
      1 / 2 * v (s₂, ξ - s₂) ^ 2 - 1 / 2 * v (s₁, ξ - s₁) ^ 2 =
        -∫ s in s₁..s₂, v (s, ξ - s) * F (s, ξ - s) := by
    intro s₁ s₂ ξ hs hsub hmaps_y
    have hmaps : MapsTo (fun r ↦ (r, ξ - r)) (Set.Icc s₁ s₂) (J ×ˢ rodInterval) :=
      fun r hr ↦ ⟨hsub hr, hmaps_y hr⟩
    have hcurve : ContinuousOn (fun r : ℝ ↦ (r, ξ - r)) (Set.Icc s₁ s₂) := by fun_prop
    have hftc : ∀ r ∈ Set.Icc s₁ s₂,
        v (r, ξ - r) = v (s₁, ξ - s₁) + ∫ s in s₁..r, -F (s, ξ - s) := fun r hr ↦ by
      have hw := hwave hr.1 (hsub ⟨le_rfl, hs⟩) (hsub hr) (hmaps_y ⟨le_rfl, hs⟩) (hmaps_y hr)
      rw [← intervalIntegral.integral_neg] at hw; linarith
    have hres := half_sq_eq_integral_mul hs (hv_cont.comp hcurve hmaps)
      (hF_cont.comp hcurve hmaps).neg hftc
    dsimp only [Function.comp_def] at hres
    rw [hres, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun s _ ↦ by dsimp only [F]; simp [mul_neg]
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    (hv_int_at τ₂ hτ₂ 0 (1 - h) zero_mem_rodInterval h1h_rod)
    (hv_int_at τ₂ hτ₂ (1 - h) 1 h1h_rod one_mem_rodInterval)
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
    (hv_int_at τ₁ hτ₁ 0 h zero_mem_rodInterval hh_rod)
    (hv_int_at τ₁ hτ₁ h 1 hh_rod one_mem_rodInterval)
  have hrect : (∫ y in (0 : ℝ)..(1 - h), 1 / 2 * v (τ₂, y) ^ 2) -
      (∫ z in h..1, 1 / 2 * v (τ₁, z) ^ 2) =
      -∫ y in (0 : ℝ)..(1 - h), ∫ s in τ₁..τ₂, v (s, y + τ₂ - s) * F (s, y + τ₂ - s) := by
    have hshift : (∫ y in (0 : ℝ)..(1 - h), 1 / 2 * v (τ₁, y + h) ^ 2) =
        ∫ z in h..1, 1 / 2 * v (τ₁, z) ^ 2 := by
      have hc := intervalIntegral.integral_comp_add_right (fun z ↦ 1 / 2 * v (τ₁, z) ^ 2) h
        (a := 0) (b := 1 - h)
      simp only [zero_add, show 1 - h + h = 1 by ring] at hc; exact hc
    have hint_R : IntervalIntegrable (fun y ↦ 1 / 2 * v (τ₁, y + h) ^ 2) volume 0 (1 - h) :=
      ii_Icc h1h0 (((hv_cont.comp (Continuous.continuousOn (by fun_prop))
        fun y hy ↦ ⟨hτ₁, mem_rodInterval_iff.mpr
          ⟨by linarith [hy.1, hh0], by dsimp only [h] at hy; linarith [hy.2]⟩⟩).pow 2).const_mul
        (1 / 2 : ℝ))
    rw [← hshift, ← intervalIntegral.integral_sub
      (hv_int_at τ₂ hτ₂ 0 (1 - h) zero_mem_rodInterval h1h_rod) hint_R,
      ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [Set.uIcc_of_le h1h0] at hy
    have hs := hhalf_minus hτ hsubJ (ξ := y + τ₂) fun r hr ↦ mem_rodInterval_iff.mpr
      ⟨by linarith [hy.1, hr.2], by dsimp only [h] at hy; linarith [hy.2, hr.1]⟩
    rw [show y + τ₂ - τ₂ = y by ring, show y + τ₂ - τ₁ = y + h by dsimp only [h]; ring] at hs
    linarith
  have htri_top : (∫ y in (1 - h)..1, 1 / 2 * v (τ₂, y) ^ 2) =
      (∫ s in τ₁..τ₂, 1 / 2 * v (s, 1) ^ 2) -
        ∫ y in (1 - h)..1, ∫ s in (τ₂ - (1 - y))..τ₂, v (s, y + τ₂ - s) * F (s, y + τ₂ - s) := by
    have hshift : (∫ y in (1 - h)..1, 1 / 2 * v (τ₂ - (1 - y), 1) ^ 2) =
        ∫ s in τ₁..τ₂, 1 / 2 * v (s, 1) ^ 2 := by
      have hre : (∫ y in (1 - h)..1, 1 / 2 * v (τ₂ - (1 - y), 1) ^ 2) =
          ∫ y in (1 - h)..1, 1 / 2 * v (y + (τ₂ - 1), 1) ^ 2 :=
        intervalIntegral.integral_congr fun _ _ ↦ by ring_nf
      rw [hre, intervalIntegral.integral_comp_add_right (fun s ↦ 1 / 2 * v (s, 1) ^ 2) (τ₂ - 1)]
      simp only [h]; ring_nf
    have hint_R :
        IntervalIntegrable (fun y ↦ 1 / 2 * v (τ₂ - (1 - y), 1) ^ 2) volume (1 - h) 1 :=
      ii_Icc h1h1 (((hv_cont.comp (Continuous.continuousOn (by fun_prop))
        fun y hy ↦ ⟨hsubJ ⟨by dsimp only [h] at hy; linarith [hy.1], by linarith [hy.2]⟩,
          one_mem_rodInterval⟩).pow 2).const_mul (1 / 2 : ℝ))
    have hsub_eq : (∫ y in (1 - h)..1, 1 / 2 * v (τ₂, y) ^ 2) -
        ∫ y in (1 - h)..1, 1 / 2 * v (τ₂ - (1 - y), 1) ^ 2 =
        -∫ y in (1 - h)..1, ∫ s in (τ₂ - (1 - y))..τ₂,
          v (s, y + τ₂ - s) * F (s, y + τ₂ - s) := by
      rw [← intervalIntegral.integral_sub
        (hv_int_at τ₂ hτ₂ (1 - h) 1 h1h_rod one_mem_rodInterval) hint_R,
        ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [Set.uIcc_of_le h1h1] at hy
      have hs := hhalf_minus (by linarith [hy.2] : τ₂ - (1 - y) ≤ τ₂)
        ((Set.Icc_subset_Icc_left (by dsimp only [h] at hy; linarith [hy.1])).trans hsubJ)
        (ξ := y + τ₂) fun r hr ↦ mem_rodInterval_iff.mpr
          ⟨by linarith [hy.1, hr.2], by linarith [hr.1]⟩
      rw [show y + τ₂ - τ₂ = y by ring, show y + τ₂ - (τ₂ - (1 - y)) = 1 by ring] at hs; linarith
    linarith
  have htri_bot : -(∫ z in (0 : ℝ)..h, 1 / 2 * v (τ₁, z) ^ 2) =
      -(∫ s in τ₁..τ₂, 1 / 2 * v (s, 0) ^ 2) -
        ∫ z in (0 : ℝ)..h, ∫ s in τ₁..(τ₁ + z), v (s, z + τ₁ - s) * F (s, z + τ₁ - s) := by
    have hshift : (∫ z in (0 : ℝ)..h, 1 / 2 * v (τ₁ + z, 0) ^ 2) =
        ∫ s in τ₁..τ₂, 1 / 2 * v (s, 0) ^ 2 := by
      have hc := intervalIntegral.integral_comp_add_left (fun s ↦ 1 / 2 * v (s, 0) ^ 2) τ₁
        (a := 0) (b := h)
      simp only [add_zero, h, add_sub_cancel] at hc; exact hc
    have hint_L : IntervalIntegrable (fun z ↦ 1 / 2 * v (τ₁ + z, 0) ^ 2) volume 0 h :=
      ii_Icc hh0 (((hv_cont.comp (Continuous.continuousOn (by fun_prop))
        fun z hz ↦ ⟨hsubJ ⟨by linarith [hz.1], by dsimp only [h] at hz; linarith [hz.2]⟩,
          zero_mem_rodInterval⟩).pow 2).const_mul (1 / 2 : ℝ))
    have hsub_eq : (∫ z in (0 : ℝ)..h, 1 / 2 * v (τ₁ + z, 0) ^ 2) -
        ∫ z in (0 : ℝ)..h, 1 / 2 * v (τ₁, z) ^ 2 =
        -∫ z in (0 : ℝ)..h, ∫ s in τ₁..(τ₁ + z), v (s, z + τ₁ - s) * F (s, z + τ₁ - s) := by
      rw [← intervalIntegral.integral_sub hint_L
        (hv_int_at τ₁ hτ₁ 0 h zero_mem_rodInterval hh_rod), ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun z hz ↦ ?_
      rw [Set.uIcc_of_le hh0] at hz
      have hs := hhalf_minus (by linarith [hz.1] : τ₁ ≤ τ₁ + z)
        ((Set.Icc_subset_Icc_right (by dsimp only [h] at hz; linarith [hz.2])).trans hsubJ)
        (ξ := z + τ₁) fun r hr ↦ mem_rodInterval_iff.mpr
          ⟨by linarith [hr.2], by linarith [hz.2, hr.1]⟩
      rw [show z + τ₁ - (τ₁ + z) = 0 by ring, show z + τ₁ - τ₁ = z by ring] at hs; linarith
    linarith
  have hfub := leftward_char_fubini (f := fun p ↦ v p * F p) hτ hstep
    ((hv_cont.mul hF_cont).mono (Set.prod_mono hsubJ Subset.rfl))
  linarith

/-- Characteristic energy identity on `[τ₁, τ₂]` of step `τ₂ - τ₁ ≤ 1` for any `C^1` solution
of IBVP (`\label{IBVP}`). -/
theorem rodEnergy_sub_rodEnergy_of_step_le_one {K u : ℝ × ℝ → ℝ} {T : ℝ≥0∞}
    (hu : IsSolutionIBVP K T u) (hK : ContDiffOn ℝ 1 K (stripDomain T))
    {τ₁ τ₂ : ℝ} (h0 : 0 ≤ τ₁) (hτ : τ₁ ≤ τ₂) (hτ₂ : τ₂ ∈ timeInterval T)
    (hstep : τ₂ - τ₁ ≤ 1) :
    rodEnergy (timeInterval T) K u τ₂ - rodEnergy (timeInterval T) K u τ₁ =
      -∫ s in τ₁..τ₂, ∫ y in (0 : ℝ)..1,
        partialTauOn (timeInterval T) K (s, y) * Real.exp (-2 * u (s, y)) := by
  let J : Set ℝ := timeInterval T
  have hJ : UniqueDiffOn ℝ J := uniqueDiffOn_timeInterval hu.pos_T
  have hu1 : ContDiffOn ℝ 1 u (J ×ˢ rodInterval) := by
    rw [← stripDomain_def T]; exact hu.contDiffOn
  have hK1 : ContDiffOn ℝ 1 K (J ×ˢ rodInterval) := by rw [← stripDomain_def T]; exact hK
  have hIcc_J : Set.Icc τ₁ τ₂ ⊆ J := fun s hs ↦ Icc_subset_timeInterval hτ₂ ⟨h0.trans hs.1, hs.2⟩
  let v := nullPlusOn J u; let w := nullMinusOn J u
  let F : ℝ × ℝ → ℝ := fun p ↦ K p * Real.exp (-2 * u p)
  have hv_cont := continuousOn_nullPlusOn hJ hu1
  have hw_cont := continuousOn_nullMinusOn hJ hu1
  have hF_cont : ContinuousOn F (J ×ˢ rodInterval) :=
    hK1.continuousOn.mul (Real.continuous_exp.comp_continuousOn
      (hu1.continuousOn.const_smul (-2 : ℝ)))
  have hsplit_energy : ∀ τ ∈ J, rodEnergy J K u τ =
      (∫ y in (0 : ℝ)..1, 1 / 2 * v (τ, y) ^ 2) +
        (∫ y in (0 : ℝ)..1, 1 / 2 * w (τ, y) ^ 2) - ∫ y in (0 : ℝ)..1, F (τ, y) := fun τ hτm ↦ by
    have hvi := ii_slice (φ := fun p ↦ 1 / 2 * v p ^ 2)
      (continuousOn_const.mul (hv_cont.pow 2)) hτm
    have hwi := ii_slice (φ := fun p ↦ 1 / 2 * w p ^ 2)
      (continuousOn_const.mul (hw_cont.pow 2)) hτm
    rw [rodEnergy_def, ← intervalIntegral.integral_add hvi hwi,
      ← intervalIntegral.integral_sub (hvi.add hwi) (ii_slice hF_cont hτm)]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    have hsq := sq_nullPlusOn_add_sq_nullMinusOn J u (τ, y); dsimp only [v, w, F]; linarith
  have hv_diff := nullPlus_energy_step hJ hu1 hK1.continuousOn hu.wave.nullPlus_along_minus
    hτ hIcc_J hstep
  let u_rev : ℝ × ℝ → ℝ := fun p ↦ u (p.1, 1 - p.2)
  let K_rev : ℝ × ℝ → ℝ := fun p ↦ K (p.1, 1 - p.2)
  have hrev_maps : MapsTo (fun p : ℝ × ℝ ↦ (p.1, 1 - p.2))
      (J ×ˢ rodInterval) (J ×ˢ rodInterval) := fun ⟨_, _⟩ ⟨hτm, hym⟩ ↦
    ⟨hτm, mem_rodInterval_iff.mpr ⟨by linarith [(mem_rodInterval_iff.mp hym).2],
      by linarith [(mem_rodInterval_iff.mp hym).1]⟩⟩
  have hrev_cd : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ (p.1, 1 - p.2)) :=
    contDiff_fst.prodMk (contDiff_const.sub contDiff_snd)
  have hu_rev1 : ContDiffOn ℝ 1 u_rev (J ×ˢ rodInterval) := hu1.comp hrev_cd.contDiffOn hrev_maps
  have hplus_rev : ∀ p ∈ J ×ˢ rodInterval, nullPlusOn J u_rev p = w (p.1, 1 - p.2) := by
    rintro ⟨τ, y⟩ ⟨hτm, hym⟩; have hy' := mem_rodInterval_iff.mp hym
    have hd : HasDerivWithinAt (fun z ↦ u_rev (τ, z)) (-partialLambda u (τ, 1 - y))
        rodInterval y := by
      simpa [u_rev, Function.comp_def] using
        (hasDerivWithinAt_partialLambda hu1 (p := (τ, 1 - y))
          ⟨hτm, mem_rodInterval_iff.mpr ⟨by linarith [hy'.2], by linarith [hy'.1]⟩⟩).comp y
            ((hasDerivAt_id y).const_sub 1).hasDerivWithinAt fun z hz ↦ by
              have hz' := mem_rodInterval_iff.mp hz; dsimp only [id_eq]
              exact mem_rodInterval_iff.mpr ⟨by linarith [hz'.2], by linarith [hz'.1]⟩
    rw [nullPlusOn_def, partialTauOn_def, partialLambda_def,
      hd.derivWithin (uniqueDiffOn_rodInterval y hym)]
    dsimp only [w]; rw [nullMinusOn_def, partialTauOn_def]; ring
  have hwave_rev : ∀ ⦃s₁ s₂ ξ : ℝ⦄, s₁ ≤ s₂ → s₁ ∈ J → s₂ ∈ J →
      ξ - s₁ ∈ rodInterval → ξ - s₂ ∈ rodInterval →
      nullPlusOn J u_rev (s₂, ξ - s₂) - nullPlusOn J u_rev (s₁, ξ - s₁) =
        -∫ s in s₁..s₂, K_rev (s, ξ - s) * Real.exp (-2 * u_rev (s, ξ - s)) := by
    intro s₁ s₂ ξ hs hs₁ hs₂ hy₁ hy₂
    have hy₁' := mem_rodInterval_iff.mp hy₁; have hy₂' := mem_rodInterval_iff.mp hy₂
    rw [hplus_rev _ ⟨hs₂, hy₂⟩, hplus_rev _ ⟨hs₁, hy₁⟩,
      show 1 - (ξ - s₂) = (1 - ξ) + s₂ by ring, show 1 - (ξ - s₁) = (1 - ξ) + s₁ by ring,
      hu.wave.nullMinus_along_plus hs hs₁ hs₂
        (mem_rodInterval_iff.mpr ⟨by linarith [hy₁'.2], by linarith [hy₁'.1]⟩)
        (mem_rodInterval_iff.mpr ⟨by linarith [hy₂'.2], by linarith [hy₂'.1]⟩)]
    congr 1; refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp [K_rev, u_rev, show 1 - (ξ - s) = (1 - ξ) + s by ring]
  have hw_step := nullPlus_energy_step hJ hu_rev1
    (show ContinuousOn K_rev (J ×ˢ rodInterval) from
      hK1.continuousOn.comp hrev_cd.continuous.continuousOn hrev_maps) hwave_rev hτ hIcc_J hstep
  have hw_diff :
      (∫ y in (0 : ℝ)..1, 1 / 2 * w (τ₂, y) ^ 2) - (∫ y in (0 : ℝ)..1, 1 / 2 * w (τ₁, y) ^ 2) =
        (∫ s in τ₁..τ₂, 1 / 2 * w (s, 0) ^ 2) - (∫ s in τ₁..τ₂, 1 / 2 * w (s, 1) ^ 2) -
          ∫ s in τ₁..τ₂, ∫ x in (0 : ℝ)..1, w (s, x) * F (s, x) := by
    have hL : ∀ τ ∈ J, (∫ y in (0 : ℝ)..1, 1 / 2 * nullPlusOn J u_rev (τ, y) ^ 2) =
        ∫ y in (0 : ℝ)..1, 1 / 2 * w (τ, y) ^ 2 := fun τ hτm ↦ by
      have hc := intervalIntegral.integral_comp_sub_left (fun x ↦ 1 / 2 * w (τ, x) ^ 2) 1
        (a := 0) (b := 1)
      simp only [sub_zero, sub_self] at hc; rw [← hc]
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [Set.uIcc_of_le zero_le_one, ← rodInterval_def] at hy; rw [hplus_rev (τ, y) ⟨hτm, hy⟩]
    have hB : ∀ y₀ : ℝ, y₀ ∈ rodInterval →
        (∫ s in τ₁..τ₂, 1 / 2 * nullPlusOn J u_rev (s, y₀) ^ 2) =
          ∫ s in τ₁..τ₂, 1 / 2 * w (s, 1 - y₀) ^ 2 := fun y₀ hy₀ ↦
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [Set.uIcc_of_le hτ] at hs; rw [hplus_rev (s, y₀) ⟨hIcc_J hs, hy₀⟩]
    have hBulk : (∫ s in τ₁..τ₂, ∫ x in (0 : ℝ)..1,
          nullPlusOn J u_rev (s, x) * (K_rev (s, x) * Real.exp (-2 * u_rev (s, x)))) =
        ∫ s in τ₁..τ₂, ∫ x in (0 : ℝ)..1, w (s, x) * F (s, x) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [Set.uIcc_of_le hτ] at hs
        have hc := intervalIntegral.integral_comp_sub_left (fun x ↦ w (s, x) * F (s, x)) 1
          (a := 0) (b := 1)
        simp only [sub_zero, sub_self] at hc; rw [← hc]
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [Set.uIcc_of_le zero_le_one, ← rodInterval_def] at hx
        rw [hplus_rev (s, x) ⟨hIcc_J hs, hx⟩]
    have hB1 := hB 1 one_mem_rodInterval; have hB0 := hB 0 zero_mem_rodInterval
    rw [show (1 : ℝ) - 1 = 0 by norm_num] at hB1; rw [sub_zero] at hB0
    rw [hL τ₂ hτ₂, hL τ₁ (hIcc_J ⟨le_rfl, hτ⟩), hB1, hB0, hBulk] at hw_step; exact hw_step
  have hbdry_eq : ∀ y ∈ rodInterval, (∀ s ∈ J, u (s, y) = 0) →
      (∫ s in τ₁..τ₂, 1 / 2 * v (s, y) ^ 2) = ∫ s in τ₁..τ₂, 1 / 2 * w (s, y) ^ 2 :=
    fun y _ hy_zero ↦ intervalIntegral.integral_congr fun s hs ↦ by
      rw [Set.uIcc_of_le hτ] at hs
      have h0' := partialTauOn_bdry_zero hJ hy_zero (hIcc_J hs)
      have hadd := add_nullPlusOn_nullMinusOn J u (s, y)
      rw [show v (s, y) = -w (s, y) by dsimp only [v, w]; linarith, neg_sq]
  have hbdry_eq0 := hbdry_eq 0 zero_mem_rodInterval hu.bdry_left
  have hbdry_eq1 := hbdry_eq 1 one_mem_rodInterval hu.bdry_right
  let G : ℝ × ℝ → ℝ := fun p ↦
    partialTauOn J K p * Real.exp (-2 * u p) - 2 * partialTauOn J u p * F p
  have hG_cont : ContinuousOn G (J ×ˢ rodInterval) :=
    ((continuousOn_partialTauOn hJ hK1).mul (Real.continuous_exp.comp_continuousOn
      (hu1.continuousOn.const_smul (-2 : ℝ)))).sub
      ((continuousOn_const.mul (continuousOn_partialTauOn hJ hu1)).mul hF_cont)
  have hpot_diff : (∫ y in (0 : ℝ)..1, F (τ₂, y)) - (∫ y in (0 : ℝ)..1, F (τ₁, y)) =
      ∫ s in τ₁..τ₂, ∫ y in (0 : ℝ)..1, G (s, y) := by
    rw [← intervalIntegral.integral_sub (ii_slice hF_cont hτ₂)
      (ii_slice hF_cont (hIcc_J ⟨le_rfl, hτ⟩))]
    have hftc_y : ∀ y ∈ rodInterval, F (τ₂, y) - F (τ₁, y) = ∫ s in τ₁..τ₂, G (s, y) := by
      intro y hy
      refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτ
        (hF_cont.comp (continuousOn_id.prodMk continuousOn_const) (fun s hs ↦ ⟨hIcc_J hs, hy⟩))
        (fun s hs ↦ ?_) (ii_Icc hτ (hG_cont.comp (continuousOn_id.prodMk continuousOn_const)
          (fun s hs ↦ ⟨hIcc_J hs, hy⟩)))).symm
      have hIcc_nhds : Set.Icc τ₁ τ₂ ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
      have hd : ∀ {φ : ℝ × ℝ → ℝ}, ContDiffOn ℝ 1 φ (J ×ˢ rodInterval) →
          HasDerivAt (fun τ ↦ φ (τ, y)) (partialTauOn J φ (s, y)) s := fun hφ ↦
        ((hasDerivWithinAt_partialTauOn hJ hφ (p := (s, y))
          ⟨hIcc_J (Set.Ioo_subset_Icc_self hs), hy⟩).mono hIcc_J).hasDerivAt hIcc_nhds
      change HasDerivAt (fun τ ↦ K (τ, y) * Real.exp (-2 * u (τ, y))) (G (s, y)) s
      refine ((hd hK1).mul ((hd hu1).const_mul (-2 : ℝ)).exp).congr_deriv ?_
      dsimp only [G, F]; ring
    have hG_int : IntegrableOn (Function.uncurry fun y s ↦ G (s, y))
        (Set.uIoc 0 1 ×ˢ Set.uIoc τ₁ τ₂) := by
      rw [Set.uIoc_of_le zero_le_one, Set.uIoc_of_le hτ]
      refine ((hG_cont.comp (continuousOn_snd.prodMk continuousOn_fst)
        fun ⟨y, s⟩ ⟨hy, hs⟩ ↦ ⟨hIcc_J hs, hy⟩).integrableOn_compact
        (isCompact_rodInterval.prod isCompact_Icc)).mono_set
        (Set.prod_mono (by rw [rodInterval_def]; exact Set.Ioc_subset_Icc_self)
          Set.Ioc_subset_Icc_self)
    rw [intervalIntegral.integral_congr fun y hy ↦
      hftc_y y (by rwa [Set.uIcc_of_le zero_le_one, ← rodInterval_def] at hy),
      intervalIntegral_intervalIntegral_swap hG_int]
  have hii_J : ∀ {φ : ℝ × ℝ → ℝ}, ContinuousOn φ (J ×ˢ rodInterval) →
      IntervalIntegrable (fun s ↦ ∫ y in (0 : ℝ)..1, φ (s, y)) volume τ₁ τ₂ := fun hφ ↦
    (cont_rodIntegral (hφ.mono (Set.prod_mono hIcc_J Subset.rfl))).intervalIntegrable_of_Icc hτ
  have hvF_int := hii_J (φ := fun p ↦ v p * F p) (hv_cont.mul hF_cont)
  have hwF_int := hii_J (φ := fun p ↦ w p * F p) (hw_cont.mul hF_cont)
  have hG_int_s := hii_J hG_cont
  have hsum_all :
      (∫ s in τ₁..τ₂, ∫ x in (0 : ℝ)..1, v (s, x) * F (s, x)) +
          (∫ s in τ₁..τ₂, ∫ x in (0 : ℝ)..1, w (s, x) * F (s, x)) +
          (∫ s in τ₁..τ₂, ∫ y in (0 : ℝ)..1, G (s, y)) =
        ∫ s in τ₁..τ₂, ∫ y in (0 : ℝ)..1,
          partialTauOn J K (s, y) * Real.exp (-2 * u (s, y)) := by
    rw [← intervalIntegral.integral_add hvF_int hwF_int,
      ← intervalIntegral.integral_add (hvF_int.add hwF_int) hG_int_s]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hτ] at hs; have hsm : s ∈ J := hIcc_J hs
    have hi1 := ii_slice (φ := fun p ↦ v p * F p) (hv_cont.mul hF_cont) hsm
    have hi2 := ii_slice (φ := fun p ↦ w p * F p) (hw_cont.mul hF_cont) hsm
    rw [← intervalIntegral.integral_add hi1 hi2,
      ← intervalIntegral.integral_add (hi1.add hi2) (ii_slice hG_cont hsm)]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have hadd := add_nullPlusOn_nullMinusOn J u (s, x)
    dsimp only [v, w, G, F]
    have hmul : (nullPlusOn J u (s, x) + nullMinusOn J u (s, x)) * F (s, x) =
        2 * partialTauOn J u (s, x) * F (s, x) := by rw [hadd]
    dsimp only [F] at hmul; linarith
  rw [hsplit_energy τ₂ hτ₂, hsplit_energy τ₁ (hIcc_J ⟨le_rfl, hτ⟩)]; linarith

/-- Characteristic energy identity on `[τ₁, τ₂]` for any `C^1` solution of IBVP (`\label{IBVP}`)
and `C^1` curvature `K` on `stripDomain T`. -/
theorem rodEnergy_sub_rodEnergy_eq_on_strip {K u : ℝ × ℝ → ℝ} {T : ℝ≥0∞}
    (hu : IsSolutionIBVP K T u) (hK : ContDiffOn ℝ 1 K (stripDomain T))
    {τ₁ τ₂ : ℝ} (h0 : 0 ≤ τ₁) (hτ : τ₁ ≤ τ₂) (hτ₂ : τ₂ ∈ timeInterval T) :
    rodEnergy (timeInterval T) K u τ₂ - rodEnergy (timeInterval T) K u τ₁ =
      -∫ s in τ₁..τ₂, ∫ y in (0 : ℝ)..1,
        partialTauOn (timeInterval T) K (s, y) * Real.exp (-2 * u (s, y)) := by
  obtain ⟨k, hk⟩ := exists_nat_ge (τ₂ - τ₁)
  induction k generalizing τ₁ with
  | zero => have heq : τ₁ = τ₂ := by linarith [(by simpa using hk : τ₂ - τ₁ ≤ 0)]
            subst heq; simp
  | succ k ih =>
    by_cases hstep : τ₂ - τ₁ ≤ 1
    · exact rodEnergy_sub_rodEnergy_of_step_le_one hu hK h0 hτ hτ₂ hstep
    · let τm : ℝ := τ₁ + 1
      have hτm₂ : τm ≤ τ₂ := by linarith [lt_of_not_ge hstep]
      have h1 := rodEnergy_sub_rodEnergy_of_step_le_one hu hK h0 (by linarith : τ₁ ≤ τm)
        (Icc_subset_timeInterval hτ₂ ⟨by linarith, hτm₂⟩) (by simp [τm])
      have h2 := ih (by linarith) hτm₂ (by
        have hk' : τ₂ - τ₁ ≤ (k : ℝ) + 1 := by exact_mod_cast hk
        dsimp only [τm]; linarith)
      have hu1 : ContDiffOn ℝ 1 u (timeInterval T ×ˢ rodInterval) := by
        rw [← stripDomain_def]; exact hu.contDiffOn
      have hK1 : ContDiffOn ℝ 1 K (timeInterval T ×ˢ rodInterval) := by
        rw [← stripDomain_def]; exact hK
      have hIcc_J : Set.Icc τ₁ τ₂ ⊆ timeInterval T := fun s hs ↦
        Icc_subset_timeInterval hτ₂ ⟨h0.trans hs.1, hs.2⟩
      have hint : IntervalIntegrable (fun s ↦ ∫ y in (0 : ℝ)..1,
          partialTauOn (timeInterval T) K (s, y) * Real.exp (-2 * u (s, y))) volume τ₁ τ₂ :=
        (cont_rodIntegral
          (φ := fun p ↦ partialTauOn (timeInterval T) K p * Real.exp (-2 * u p))
          (((continuousOn_partialTauOn (uniqueDiffOn_timeInterval hu.pos_T) hK1).mul
            (Real.continuous_exp.comp_continuousOn
              (hu1.continuousOn.const_smul (-2 : ℝ)))).mono
            (Set.prod_mono hIcc_J Subset.rfl))).intervalIntegrable_of_Icc hτ
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (ii_sub hint (by linarith : τ₁ ≤ τm) hτ (Set.Icc_subset_Icc_right hτm₂))
        (ii_sub hint hτm₂ hτ (Set.Icc_subset_Icc_left (by linarith : τ₁ ≤ τm)))
      linarith

/-- Characteristic energy identity on `[τ₁, τ₂]` for any `C^1` solution of IBVP (`\label{IBVP}`)
with `C^1` curvature `K` on `[0, ∞) × [0, 1]`. -/
theorem rodEnergy_sub_rodEnergy_eq {K u : ℝ × ℝ → ℝ} {T : ℝ≥0∞}
    (hu : IsSolutionIBVP K T u) (hK : ContDiffOn ℝ 1 K nonnegHalfPlaneStrip)
    {τ₁ τ₂ : ℝ} (h0 : 0 ≤ τ₁) (hτ : τ₁ ≤ τ₂) (hτ₂ : τ₂ ∈ timeInterval T) :
    rodEnergy (timeInterval T) K u τ₂ - rodEnergy (timeInterval T) K u τ₁ =
      -∫ s in τ₁..τ₂, ∫ y in (0 : ℝ)..1,
        partialTauOn (Set.Ici 0) K (s, y) * Real.exp (-2 * u (s, y)) := by
  obtain ⟨hK_strip, heq⟩ := strip_integral_partialTauOn_eq_Ici u hu.pos_T hK h0 hτ hτ₂
  rw [rodEnergy_sub_rodEnergy_eq_on_strip hu hK_strip h0 hτ hτ₂, heq]

/-- Energy monotonicity `H(τ₂) ≤ H(τ₁)` for any `C^1` solution of IBVP (`\label{IBVP}`) when
`K̇ ≥ 0`. -/
theorem rodEnergy_antitone {K u : ℝ × ℝ → ℝ} {T : ℝ≥0∞}
    (hu : IsSolutionIBVP K T u) (hK : IsTimeMonotoneCurvature K)
    {τ₁ τ₂ : ℝ} (h0 : 0 ≤ τ₁) (hτ : τ₁ ≤ τ₂) (hτ₂ : τ₂ ∈ timeInterval T) :
    rodEnergy (timeInterval T) K u τ₂ ≤ rodEnergy (timeInterval T) K u τ₁ := by
  rw [isTimeMonotoneCurvature_iff] at hK
  have hid := rodEnergy_sub_rodEnergy_eq hu hK.1 h0 hτ hτ₂
  have hnonneg := timeMonotone_integral_nonneg u hK.2 h0 hτ
  linarith

end Papers.arxiv_2507_21227
